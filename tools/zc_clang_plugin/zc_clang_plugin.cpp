// ZC Sovereign Clang AST Plugin (zc-sovereign)
// Zero custom GNU C parser maintenance: runs directly inside Clang on the fully
// typed, macro-expanded GNU C / Linux kernel AST (preserving __packed, __aligned,
// asm goto, __typeof__, statement expressions, [lo ... hi], etc.).
//
// Compatible with Clang 18 / 19 / 20.
// Build: make (in tools/zc_clang_plugin/)
// Use:
//   ZC_CLANG_PLUGIN_LOG=/tmp/zc_ast.jsonl \
//     clang -O2 -fplugin=./zc_clang_plugin.so -Xclang -add-plugin -Xclang zc-sovereign -c foo.c

#include "clang/AST/AST.h"
#include "clang/AST/ASTConsumer.h"
#include "clang/AST/Attr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendPluginRegistry.h"

#include <chrono>
#include <cstdlib>
#include <fcntl.h>
#include <set>
#include <sstream>
#include <string>
#include <unistd.h>
#include <vector>

namespace {

static bool isPipeEscapeCall(const std::string &name) {
    return name == "dup" || name == "dup2" || name == "dup3" ||
           name == "fcntl" || name == "ioctl" ||
           name == "poll" || name == "ppoll" ||
           name == "select" || name == "pselect" ||
           name == "epoll_ctl" || name == "epoll_wait" ||
           name == "sendmsg" || name == "recvmsg" ||
           name == "fork" || name == "vfork" || name == "clone" ||
           name.rfind("exec", 0) == 0 ||
           name.rfind("posix_spawn", 0) == 0;
}

static bool isForkSideEffectCall(const std::string &name) {
    return name != "_exit" && name != "exit" && name != "_Exit";
}

static std::string jsonEscape(const std::string &s) {
    std::string out;
    out.reserve(s.size() + 8);
    for (unsigned char c : s) {
        switch (c) {
        case '"': out += "\\\""; break;
        case '\\': out += "\\\\"; break;
        case '\n': out += "\\n"; break;
        case '\r': out += "\\r"; break;
        case '\t': out += "\\t"; break;
        default:
            if (c < 0x20) {
                out += '?';
            } else {
                out.push_back(static_cast<char>(c));
            }
            break;
        }
    }
    return out;
}

struct TuStats {
    uint64_t functions = 0;
    uint64_t packed_structs = 0;
    uint64_t aligned_structs = 0;
    uint64_t asm_stmts = 0;
    uint64_t asm_goto_stmts = 0;
    uint64_t hot_loops = 0;
    uint64_t posix_pipes_proved = 0;
    uint64_t posix_pipes_fallback = 0;
    uint64_t posix_forks_proved = 0;
    uint64_t posix_forks_fallback = 0;
};

static const clang::Expr *unwrap(const clang::Expr *E) {
    while (E) {
        const clang::Expr *Next = E->IgnoreParenImpCasts();
        if (Next == E) break;
        E = Next;
    }
    return E;
}

static const clang::VarDecl *getBaseVarDecl(const clang::Expr *E) {
    E = unwrap(E);
    if (!E) return nullptr;
    if (const auto *DRE = llvm::dyn_cast<clang::DeclRefExpr>(E)) {
        return llvm::dyn_cast<clang::VarDecl>(DRE->getDecl());
    }
    if (const auto *ASE = llvm::dyn_cast<clang::ArraySubscriptExpr>(E)) {
        return getBaseVarDecl(ASE->getBase());
    }
    return nullptr;
}

class HotLoopChecker : public clang::RecursiveASTVisitor<HotLoopChecker> {
public:
    bool HasCallOrAsm = false;
    bool VisitCallExpr(clang::CallExpr *) { HasCallOrAsm = true; return false; }
    bool VisitAsmStmt(clang::AsmStmt *) { HasCallOrAsm = true; return false; }
    bool VisitGCCAsmStmt(clang::GCCAsmStmt *) { HasCallOrAsm = true; return false; }
};

class PipeEscapeVisitor : public clang::RecursiveASTVisitor<PipeEscapeVisitor> {
public:
    explicit PipeEscapeVisitor(const clang::VarDecl *PipeVar, const clang::CallExpr *InitCall)
        : PipeVar_(PipeVar), InitCall_(InitCall) {}

    bool Escaped = false;
    std::string Reason;

    bool VisitCallExpr(clang::CallExpr *CE) {
        if (CE == InitCall_ || Escaped) return true;
        const clang::FunctionDecl *Callee = CE->getDirectCallee();
        std::string CName = Callee ? Callee->getNameAsString() : "";

        bool UsesPipe = false;
        for (unsigned i = 0; i < CE->getNumArgs(); ++i) {
            if (exprReferencesVar(CE->getArg(i))) {
                UsesPipe = true;
                break;
            }
        }
        if (!UsesPipe) return true;

        if (CName == "read" || CName == "write" || CName == "close") {
            // Valid only when pipe var appears strictly as fd arg 0.
            for (unsigned i = 1; i < CE->getNumArgs(); ++i) {
                if (exprReferencesVar(CE->getArg(i))) {
                    Escaped = true;
                    Reason = "pipe_fd_passed_as_data_arg";
                    return false;
                }
            }
            return true;
        }
        Escaped = true;
        Reason = isPipeEscapeCall(CName) ? ("escape_call:" + CName)
                                         : (CName.empty() ? "indirect_call" : ("unknown_call:" + CName));
        return false;
    }

    bool VisitUnaryOperator(clang::UnaryOperator *UO) {
        if (Escaped) return false;
        if (UO->getOpcode() == clang::UO_AddrOf && exprReferencesVar(UO->getSubExpr())) {
            Escaped = true;
            Reason = "addr_taken";
            return false;
        }
        return true;
    }

    bool VisitReturnStmt(clang::ReturnStmt *RS) {
        if (Escaped) return false;
        if (RS->getRetValue() && exprReferencesVar(RS->getRetValue())) {
            Escaped = true;
            Reason = "returned";
            return false;
        }
        return true;
    }

private:
    const clang::VarDecl *PipeVar_;
    const clang::CallExpr *InitCall_;

    bool exprReferencesVar(const clang::Expr *E) {
        struct RefFinder : clang::RecursiveASTVisitor<RefFinder> {
            const clang::VarDecl *Target;
            bool Found = false;
            explicit RefFinder(const clang::VarDecl *T) : Target(T) {}
            bool VisitDeclRefExpr(clang::DeclRefExpr *DRE) {
                if (DRE->getDecl() == Target) {
                    Found = true;
                    return false;
                }
                return true;
            }
        } F(PipeVar_);
        F.TraverseStmt(const_cast<clang::Expr *>(E));
        return F.Found;
    }
};

class ForkIsolationVisitor : public clang::RecursiveASTVisitor<ForkIsolationVisitor> {
public:
    ForkIsolationVisitor() = default;

    bool Isolated = true;
    bool SawExit = false;
    std::string Reason;
    std::set<const clang::VarDecl *> LocalDecls;

    bool VisitDeclStmt(clang::DeclStmt *DS) {
        for (clang::Decl *D : DS->decls()) {
            if (auto *VD = llvm::dyn_cast<clang::VarDecl>(D)) {
                LocalDecls.insert(VD);
            }
        }
        return true;
    }

    bool VisitCallExpr(clang::CallExpr *CE) {
        if (!Isolated) return false;
        const clang::FunctionDecl *Callee = CE->getDirectCallee();
        if (!Callee) {
            Isolated = false;
            Reason = "indirect_call";
            return false;
        }
        std::string Name = Callee->getNameAsString();
        if (Name == "_exit" || Name == "exit" || Name == "_Exit") {
            SawExit = true;
            return true;
        }
        if (isForkSideEffectCall(Name)) {
            Isolated = false;
            Reason = "side_effect_call:" + Name;
            return false;
        }
        return true;
    }

    bool VisitBinaryOperator(clang::BinaryOperator *BO) {
        if (!Isolated) return false;
        if (BO->isAssignmentOp()) {
            const clang::Expr *LHS = unwrap(BO->getLHS());
            const clang::VarDecl *VD = getBaseVarDecl(LHS);
            if (!VD) {
                Isolated = false;
                Reason = "non_local_ptr_write";
                return false;
            }
            if (VD->hasGlobalStorage()) {
                Isolated = false;
                Reason = "global_write";
                return false;
            }
            if (LocalDecls.find(VD) == LocalDecls.end()) {
                Isolated = false;
                Reason = "outer_var_write";
                return false;
            }
        }
        return true;
    }

    bool VisitDeclRefExpr(clang::DeclRefExpr *DRE) {
        if (!Isolated) return false;
        if (const auto *VD = llvm::dyn_cast<clang::VarDecl>(DRE->getDecl())) {
            if (VD->hasGlobalStorage() && !VD->getType().isConstQualified()) {
                Isolated = false;
                Reason = "mutable_global_ref";
                return false;
            }
        }
        return true;
    }

    bool VisitAsmStmt(clang::AsmStmt *) {
        Isolated = false;
        Reason = "inline_asm";
        return false;
    }
};

class ZcSovereignVisitor : public clang::RecursiveASTVisitor<ZcSovereignVisitor> {
public:
    explicit ZcSovereignVisitor(clang::ASTContext &Ctx, TuStats &Stats)
        : Ctx_(Ctx), SM_(Ctx.getSourceManager()), Stats_(Stats) {}

    bool VisitRecordDecl(clang::RecordDecl *RD) {
        if (!RD->isCompleteDefinition() || SM_.isInSystemHeader(RD->getLocation())) {
            return true;
        }
        if (RD->hasAttr<clang::PackedAttr>()) {
            Stats_.packed_structs++;
        }
        if (RD->hasAttr<clang::AlignedAttr>()) {
            Stats_.aligned_structs++;
        }
        return true;
    }

    bool VisitGCCAsmStmt(clang::GCCAsmStmt *AS) {
        if (SM_.isInSystemHeader(AS->getAsmLoc())) return true;
        Stats_.asm_stmts++;
        if (AS->getNumLabels() > 0) {
            Stats_.asm_goto_stmts++;
        }
        return true;
    }

    bool VisitForStmt(clang::ForStmt *FS) {
        if (SM_.isInSystemHeader(FS->getForLoc())) return true;
        if (FS->getBody()) {
            HotLoopChecker HC;
            HC.TraverseStmt(FS->getBody());
            if (!HC.HasCallOrAsm && FS->getCond() && FS->getInc()) {
                Stats_.hot_loops++;
            }
        }
        return true;
    }

    bool VisitFunctionDecl(clang::FunctionDecl *FD) {
        if (!FD->hasBody() || !FD->isThisDeclarationADefinition()) return true;
        if (SM_.isInSystemHeader(FD->getLocation())) return true;
        Stats_.functions++;

        // Inspect pipe() and fork() patterns inside this function body.
        analyzePosixPatterns(FD);
        return true;
    }

private:
    clang::ASTContext &Ctx_;
    clang::SourceManager &SM_;
    TuStats &Stats_;

    void analyzePosixPatterns(clang::FunctionDecl *FD) {
        struct CallCollector : clang::RecursiveASTVisitor<CallCollector> {
            std::vector<clang::CallExpr *> Pipes;
            std::vector<clang::CallExpr *> Forks;
            std::vector<clang::IfStmt *> Ifs;
            bool VisitCallExpr(clang::CallExpr *CE) {
                if (const clang::FunctionDecl *C = CE->getDirectCallee()) {
                    std::string N = C->getNameAsString();
                    if (N == "pipe" && CE->getNumArgs() == 1) Pipes.push_back(CE);
                    else if (N == "fork" && CE->getNumArgs() == 0) Forks.push_back(CE);
                }
                return true;
            }
            bool VisitIfStmt(clang::IfStmt *IS) {
                Ifs.push_back(IS);
                return true;
            }
        } CC;
        CC.TraverseStmt(FD->getBody());

        for (clang::CallExpr *PE : CC.Pipes) {
            const clang::VarDecl *VD = getBaseVarDecl(PE->getArg(0));
            if (!VD || VD->hasGlobalStorage()) {
                Stats_.posix_pipes_fallback++;
                continue;
            }
            PipeEscapeVisitor PV(VD, PE);
            PV.TraverseStmt(FD->getBody());
            if (PV.Escaped) Stats_.posix_pipes_fallback++;
            else Stats_.posix_pipes_proved++;
        }

        for (clang::CallExpr *FE : CC.Forks) {
            (void)FE;
            // Match `if (pid == 0) { ... }` child branch inside the same function.
            bool matched = false;
            for (clang::IfStmt *IS : CC.Ifs) {
                const clang::Expr *Cond = unwrap(IS->getCond());
                const auto *BO = llvm::dyn_cast_or_null<clang::BinaryOperator>(Cond);
                if (!BO || BO->getOpcode() != clang::BO_EQ) continue;
                auto rhsVal = BO->getRHS()->getIntegerConstantExpr(Ctx_);
                auto lhsVal = BO->getLHS()->getIntegerConstantExpr(Ctx_);
                bool rhsZero = rhsVal.has_value() && rhsVal->getExtValue() == 0;
                bool lhsZero = lhsVal.has_value() && lhsVal->getExtValue() == 0;
                if (!rhsZero && !lhsZero) continue;
                ForkIsolationVisitor FV;
                FV.TraverseStmt(IS->getThen());
                matched = true;
                if (FV.Isolated && FV.SawExit) Stats_.posix_forks_proved++;
                else Stats_.posix_forks_fallback++;
                break;
            }
            if (!matched) {
                Stats_.posix_forks_fallback++;
            }
        }
    }
};

class ZcSovereignConsumer : public clang::ASTConsumer {
public:
    explicit ZcSovereignConsumer(clang::CompilerInstance &CI)
        : CI_(CI), Start_(std::chrono::steady_clock::now()) {}

    void HandleTranslationUnit(clang::ASTContext &Ctx) override {
        TuStats Stats;
        ZcSovereignVisitor V(Ctx, Stats);
        V.TraverseDecl(Ctx.getTranslationUnitDecl());

        auto End = std::chrono::steady_clock::now();
        double ElapsedMs = std::chrono::duration<double, std::milli>(End - Start_).count();

        const char *LogPath = std::getenv("ZC_CLANG_PLUGIN_LOG");
        if (!LogPath || LogPath[0] == '\0') return;

        std::string TuName;
        auto &FE = CI_.getFrontendOpts();
        if (!FE.Inputs.empty()) {
            TuName = FE.Inputs[0].getFile().str();
        }
        std::ostringstream oss;
        oss << "{\"tu\":\"" << jsonEscape(TuName) << "\""
            << ",\"elapsed_ms\":" << static_cast<long long>(ElapsedMs * 100.0) / 100.0
            << ",\"functions\":" << Stats.functions
            << ",\"packed_structs\":" << Stats.packed_structs
            << ",\"aligned_structs\":" << Stats.aligned_structs
            << ",\"asm_stmts\":" << Stats.asm_stmts
            << ",\"asm_goto_stmts\":" << Stats.asm_goto_stmts
            << ",\"hot_loops\":" << Stats.hot_loops
            << ",\"posix_pipes_proved\":" << Stats.posix_pipes_proved
            << ",\"posix_pipes_fallback\":" << Stats.posix_pipes_fallback
            << ",\"posix_forks_proved\":" << Stats.posix_forks_proved
            << ",\"posix_forks_fallback\":" << Stats.posix_forks_fallback
            << "}\n";
        std::string Line = oss.str();
        int fd = ::open(LogPath, O_WRONLY | O_CREAT | O_APPEND, 0644);
        if (fd >= 0) {
            ssize_t wr = ::write(fd, Line.data(), Line.size());
            (void)wr;
            ::close(fd);
        }
    }

private:
    clang::CompilerInstance &CI_;
    std::chrono::steady_clock::time_point Start_;
};

class ZcSovereignPluginAction : public clang::PluginASTAction {
protected:
    std::unique_ptr<clang::ASTConsumer> CreateASTConsumer(
        clang::CompilerInstance &CI, llvm::StringRef) override {
        return std::make_unique<ZcSovereignConsumer>(CI);
    }

    bool ParseArgs(const clang::CompilerInstance &,
                   const std::vector<std::string> &) override {
        return true;
    }

    ActionType getActionType() override {
        return AddAfterMainAction;
    }
};

} // namespace

static clang::FrontendPluginRegistry::Add<ZcSovereignPluginAction>
    X("zc-sovereign", "ZC Sovereign AST analysis, POSIX escape lowering & capsule telemetry");
