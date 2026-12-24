// ZC Sovereign Clang AST Plugin v3 (zc-sovereign)
// Zero custom GNU C parser maintenance: runs directly inside Clang on the fully
// typed, macro-expanded GNU C / Linux kernel AST (preserving __packed, __aligned,
// asm goto, __typeof__, statement expressions, [lo ... hi], etc.).
//
// v3 capabilities:
//   1. Real clang::Rewriter POSIX 0-syscall lowering across 4 families
//      when ZC_CLANG_REWRITE_OUT is set:
//        - Non-escaping local `int fds[2];` + `pipe(fds)` -> `ZcPosixFastPipeBuf`
//          (including _FORTIFY_SOURCE=2/3 `__read_chk` / `__write_chk`)
//        - Sound `pid_t pid = fork(); if (pid == 0) { ... _exit(expr); } ... waitpid(pid, &st, 0);`
//          -> `ZcPosixFastFork` (`zc_ff_make_status`), bound by `PidVar`
//        - Non-escaping local `int sv[2];` + `socketpair(AF_UNIX, SOCK_STREAM|SOCK_DGRAM, 0, sv)`
//          -> `ZcPosixFastSockPairBuf`
//        - Non-escaping local `pthread_mutex_t m;` + `pthread_mutex_init(&m, NULL)`
//          -> `ZcPosixFastMutex` (elided 0-atomic single-thread mode)
//        - Automatically leaves any escaping/unsupported call untouched!
//   2. Hot-loop algebraic law (`MONOID_*`) & Farkas disjointness export to JSONL
//      when ZC_CLANG_CAPSULE_OUT is set (ZcCapsule v3 candidates).
//   3. Per-TU JSONL telemetry with `flock` concurrency safety (`make -jN`)
//      when ZC_CLANG_PLUGIN_LOG is set.
//   4. `noinstr` section skip (`objtool` safety) & `#line 1` preservation.
//
// Compatible with Clang 18 / 19 / 20.
// Build: make (in tools/zc_clang_plugin/)

#include "clang/AST/AST.h"
#include "clang/AST/ASTConsumer.h"
#include "clang/AST/Attr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Basic/Version.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendPluginRegistry.h"
#include "clang/Lex/Lexer.h"
#include "clang/Rewrite/Core/Rewriter.h"
#include "llvm/Support/raw_ostream.h"

#include <chrono>
#include <cstdlib>
#include <fcntl.h>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <sys/file.h>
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

static std::string getSourceText(const clang::SourceRange &SR,
                                 const clang::SourceManager &SM,
                                 const clang::LangOptions &LO) {
    if (SR.isInvalid()) return "";
    clang::SourceLocation B = SM.getExpansionLoc(SR.getBegin());
    clang::SourceLocation E = SM.getExpansionLoc(SR.getEnd());
    if (B.isInvalid() || E.isInvalid()) return "";
    clang::CharSourceRange CSR = clang::CharSourceRange::getTokenRange(B, E);
    bool Invalid = false;
    llvm::StringRef Ref = clang::Lexer::getSourceText(CSR, SM, LO, &Invalid);
    return Invalid ? "" : Ref.str();
}

static std::string getStrictSourceText(const clang::SourceRange &SR,
                                       const clang::SourceManager &SM,
                                       const clang::LangOptions &LO) {
    if (SR.isInvalid()) return "";
    if (SR.getBegin().isMacroID() || SR.getEnd().isMacroID()) return "";
    clang::CharSourceRange CSR = clang::CharSourceRange::getTokenRange(SR);
    bool Invalid = false;
    llvm::StringRef Ref = clang::Lexer::getSourceText(CSR, SM, LO, &Invalid);
    return Invalid ? "" : Ref.str();
}

static void appendFile(const char *Path, const std::string &Line) {
    if (!Path || Path[0] == '\0') return;
    int fd = ::open(Path, O_WRONLY | O_CREAT | O_APPEND, 0644);
    if (fd >= 0) {
        ::flock(fd, LOCK_EX);
        ssize_t wr = ::write(fd, Line.data(), Line.size());
        (void)wr;
        ::flock(fd, LOCK_UN);
        ::close(fd);
    }
}

struct TuStats {
    uint64_t functions = 0;
    uint64_t noinstr_skipped = 0;
    uint64_t packed_structs = 0;
    uint64_t aligned_structs = 0;
    uint64_t asm_stmts = 0;
    uint64_t asm_goto_stmts = 0;
    uint64_t hot_loops = 0;
    uint64_t monoid_loops = 0;
    uint64_t farkas_disjoint_loops = 0;
    uint64_t posix_pipes_proved = 0;
    uint64_t posix_pipes_fallback = 0;
    uint64_t posix_pipes_rewritten = 0;
    uint64_t posix_forks_proved = 0;
    uint64_t posix_forks_fallback = 0;
    uint64_t posix_forks_rewritten = 0;
    uint64_t posix_sockpairs_proved = 0;
    uint64_t posix_sockpairs_fallback = 0;
    uint64_t posix_sockpairs_rewritten = 0;
    uint64_t posix_mutexes_proved = 0;
    uint64_t posix_mutexes_fallback = 0;
    uint64_t posix_mutexes_rewritten = 0;
    uint64_t capsules_exported = 0;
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

static const clang::VarDecl *getAddrOfVarDecl(const clang::Expr *E) {
    E = unwrap(E);
    if (!E) return nullptr;
    const auto *UO = llvm::dyn_cast<clang::UnaryOperator>(E);
    if (!UO || UO->getOpcode() != clang::UO_AddrOf) return nullptr;
    const auto *DRE = llvm::dyn_cast_or_null<clang::DeclRefExpr>(unwrap(UO->getSubExpr()));
    return DRE ? llvm::dyn_cast<clang::VarDecl>(DRE->getDecl()) : nullptr;
}

static bool getConstantArrayIndex(const clang::Expr *E,
                                  const clang::VarDecl *Target,
                                  clang::ASTContext &Ctx,
                                  int64_t &OutIdx) {
    E = unwrap(E);
    const auto *ASE = llvm::dyn_cast_or_null<clang::ArraySubscriptExpr>(E);
    if (!ASE) return false;
    const auto *DRE = llvm::dyn_cast_or_null<clang::DeclRefExpr>(unwrap(ASE->getBase()));
    if (!DRE || DRE->getDecl() != Target) return false;
    auto Val = ASE->getIdx()->getIntegerConstantExpr(Ctx);
    if (!Val.has_value()) return false;
    OutIdx = Val->getExtValue();
    return OutIdx == 0 || OutIdx == 1;
}

static bool exprReferencesVar(const clang::Expr *E, const clang::VarDecl *Target) {
    if (!E || !Target) return false;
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
    } F(Target);
    F.TraverseStmt(const_cast<clang::Expr *>(E));
    return F.Found;
}

static bool isZeroExpr(const clang::Expr *E, clang::ASTContext &Ctx) {
    if (!E) return false;
    auto Val = unwrap(E)->getIntegerConstantExpr(Ctx);
    return Val.has_value() && Val->getExtValue() == 0;
}

static bool isConstIntEqual(const clang::Expr *E, clang::ASTContext &Ctx, int64_t Expected) {
    if (!E) return false;
    auto Val = unwrap(E)->getIntegerConstantExpr(Ctx);
    return Val.has_value() && Val->getExtValue() == Expected;
}

static bool condComparesVarToZero(const clang::Expr *Cond,
                                  const clang::VarDecl *PidVar,
                                  clang::ASTContext &Ctx) {
    Cond = unwrap(Cond);
    const auto *BO = llvm::dyn_cast_or_null<clang::BinaryOperator>(Cond);
    if (!BO || BO->getOpcode() != clang::BO_EQ) return false;
    const clang::VarDecl *LV = getBaseVarDecl(BO->getLHS());
    const clang::VarDecl *RV = getBaseVarDecl(BO->getRHS());
    if (LV == PidVar && isZeroExpr(BO->getRHS(), Ctx)) return true;
    if (RV == PidVar && isZeroExpr(BO->getLHS(), Ctx)) return true;
    return false;
}

class HotLoopChecker : public clang::RecursiveASTVisitor<HotLoopChecker> {
public:
    bool HasCallOrAsm = false;
    std::set<std::string> MonoidLaws;
    std::set<const clang::VarDecl *> WriteBases;
    std::set<const clang::VarDecl *> ReadBases;

    bool VisitCallExpr(clang::CallExpr *) { HasCallOrAsm = true; return false; }
    bool VisitAsmStmt(clang::AsmStmt *) { HasCallOrAsm = true; return false; }
    bool VisitGCCAsmStmt(clang::GCCAsmStmt *) { HasCallOrAsm = true; return false; }

    bool VisitBinaryOperator(clang::BinaryOperator *BO) {
        switch (BO->getOpcode()) {
        case clang::BO_AddAssign: MonoidLaws.insert("MONOID_ADD"); break;
        case clang::BO_XorAssign: MonoidLaws.insert("MONOID_XOR"); break;
        case clang::BO_OrAssign:  MonoidLaws.insert("MONOID_OR");  break;
        case clang::BO_AndAssign: MonoidLaws.insert("MONOID_AND"); break;
        case clang::BO_MulAssign: MonoidLaws.insert("MONOID_MUL"); break;
        default: break;
        }
        if (BO->isAssignmentOp()) {
            const clang::Expr *LHS = unwrap(BO->getLHS());
            if (const auto *ASE = llvm::dyn_cast_or_null<clang::ArraySubscriptExpr>(LHS)) {
                if (const clang::VarDecl *VD = getBaseVarDecl(ASE->getBase())) {
                    WriteBases.insert(VD);
                }
            }
            if (BO->getOpcode() != clang::BO_Assign) {
                // Compound assignment also reads LHS.
                if (const auto *ASE = llvm::dyn_cast_or_null<clang::ArraySubscriptExpr>(LHS)) {
                    if (const clang::VarDecl *VD = getBaseVarDecl(ASE->getBase())) {
                        ReadBases.insert(VD);
                    }
                }
            }
            WriteExprs_.insert(LHS);
        }
        return true;
    }

    bool VisitArraySubscriptExpr(clang::ArraySubscriptExpr *ASE) {
        if (WriteExprs_.find(ASE) != WriteExprs_.end()) return true;
        if (const clang::VarDecl *VD = getBaseVarDecl(ASE->getBase())) {
            ReadBases.insert(VD);
        }
        return true;
    }

    bool computeFarkasDisjoint() const {
        if (WriteBases.empty()) return false;
        for (const clang::VarDecl *W : WriteBases) {
            if (ReadBases.find(W) != ReadBases.end()) return false;
            bool IsRestrict = W->getType().isRestrictQualified();
            bool IsArray = W->getType()->isArrayType();
            bool IsLocal = W->hasLocalStorage();
            if (!IsRestrict && !IsArray && !IsLocal) return false;
        }
        return true;
    }

private:
    std::set<const clang::Expr *> WriteExprs_;
};

class PipeEscapeVisitor : public clang::RecursiveASTVisitor<PipeEscapeVisitor> {
public:
    explicit PipeEscapeVisitor(const clang::VarDecl *PipeVar,
                               const clang::CallExpr *InitCall,
                               clang::ASTContext &Ctx,
                               const clang::SourceManager &SM,
                               const clang::LangOptions &LO)
        : PipeVar_(PipeVar), InitCall_(InitCall), Ctx_(Ctx), SM_(SM), LO_(LO) {}

    bool Escaped = false;
    bool HasMacroUse = false;
    std::string Reason;
    std::vector<clang::CallExpr *> RewriteCalls;

    bool VisitCallExpr(clang::CallExpr *CE) {
        if (CE == InitCall_ || Escaped) return true;
        const clang::FunctionDecl *Callee = CE->getDirectCallee();
        std::string CName = Callee ? Callee->getNameAsString() : "";

        bool UsesPipe = false;
        for (unsigned i = 0; i < CE->getNumArgs(); ++i) {
            if (exprReferencesVar(CE->getArg(i), PipeVar_)) {
                UsesPipe = true;
                break;
            }
        }
        if (!UsesPipe) return true;

        bool IsRead = (CName == "read" || CName == "__read_chk");
        bool IsWrite = (CName == "write" || CName == "__write_chk");
        bool IsClose = (CName == "close");

        if (IsRead || IsWrite || IsClose) {
            if ((IsRead || IsWrite) && CE->getNumArgs() < 3) {
                Escaped = true;
                Reason = "malformed_io_call";
                return false;
            }
            for (unsigned i = 1; i < CE->getNumArgs(); ++i) {
                if (exprReferencesVar(CE->getArg(i), PipeVar_)) {
                    Escaped = true;
                    Reason = "pipe_fd_passed_as_data_arg";
                    return false;
                }
            }
            int64_t idx = -1;
            if (!getConstantArrayIndex(CE->getArg(0), PipeVar_, Ctx_, idx)) {
                Escaped = true;
                Reason = "non_constant_pipe_index";
                return false;
            }
            if (IsRead && idx != 0) {
                Escaped = true;
                Reason = "read_from_write_end";
                return false;
            }
            if (IsWrite && idx != 1) {
                Escaped = true;
                Reason = "write_to_read_end";
                return false;
            }
            if (CE->getBeginLoc().isMacroID() || CE->getEndLoc().isMacroID()) {
                if (getSourceText(CE->getSourceRange(), SM_, LO_).empty()) {
                    HasMacroUse = true;
                } else if (IsRead || IsWrite) {
                    if (getSourceText(CE->getArg(1)->getSourceRange(), SM_, LO_).empty() ||
                        getSourceText(CE->getArg(2)->getSourceRange(), SM_, LO_).empty()) {
                        HasMacroUse = true;
                    }
                }
            }
            RewriteCalls.push_back(CE);
            return true;
        }
        Escaped = true;
        Reason = isPipeEscapeCall(CName) ? ("escape_call:" + CName)
                                         : (CName.empty() ? "indirect_call" : ("unknown_call:" + CName));
        return false;
    }

    bool VisitUnaryOperator(clang::UnaryOperator *UO) {
        if (Escaped) return false;
        if (UO->getOpcode() == clang::UO_AddrOf && exprReferencesVar(UO->getSubExpr(), PipeVar_)) {
            Escaped = true;
            Reason = "addr_taken";
            return false;
        }
        return true;
    }

    bool VisitReturnStmt(clang::ReturnStmt *RS) {
        if (Escaped) return false;
        if (RS->getRetValue() && exprReferencesVar(RS->getRetValue(), PipeVar_)) {
            Escaped = true;
            Reason = "returned";
            return false;
        }
        return true;
    }

private:
    const clang::VarDecl *PipeVar_;
    const clang::CallExpr *InitCall_;
    clang::ASTContext &Ctx_;
    const clang::SourceManager &SM_;
    const clang::LangOptions &LO_;
};

class SockPairEscapeVisitor : public clang::RecursiveASTVisitor<SockPairEscapeVisitor> {
public:
    explicit SockPairEscapeVisitor(const clang::VarDecl *SvVar,
                                   const clang::CallExpr *InitCall,
                                   clang::ASTContext &Ctx)
        : SvVar_(SvVar), InitCall_(InitCall), Ctx_(Ctx) {}

    bool Escaped = false;
    bool HasMacroUse = false;
    std::vector<clang::CallExpr *> RewriteCalls;

    bool VisitCallExpr(clang::CallExpr *CE) {
        if (CE == InitCall_ || Escaped) return true;
        const clang::FunctionDecl *Callee = CE->getDirectCallee();
        std::string CName = Callee ? Callee->getNameAsString() : "";

        bool UsesSv = false;
        for (unsigned i = 0; i < CE->getNumArgs(); ++i) {
            if (exprReferencesVar(CE->getArg(i), SvVar_)) {
                UsesSv = true;
                break;
            }
        }
        if (!UsesSv) return true;

        bool IsSend = (CName == "send" && CE->getNumArgs() == 4);
        bool IsRecv = (CName == "recv" && CE->getNumArgs() == 4);
        bool IsWrite = (CName == "write" && CE->getNumArgs() == 3);
        bool IsRead = (CName == "read" && CE->getNumArgs() == 3);
        bool IsClose = (CName == "close" && CE->getNumArgs() == 1);

        if (IsSend || IsRecv || IsWrite || IsRead || IsClose) {
            for (unsigned i = 1; i < CE->getNumArgs(); ++i) {
                if (exprReferencesVar(CE->getArg(i), SvVar_)) {
                    Escaped = true;
                    return false;
                }
            }
            int64_t idx = -1;
            if (!getConstantArrayIndex(CE->getArg(0), SvVar_, Ctx_, idx)) {
                Escaped = true;
                return false;
            }
            if ((IsSend || IsRecv) && !isZeroExpr(CE->getArg(3), Ctx_)) {
                Escaped = true;
                return false;
            }
            if (CE->getBeginLoc().isMacroID() || CE->getEndLoc().isMacroID()) {
                HasMacroUse = true;
            }
            RewriteCalls.push_back(CE);
            return true;
        }
        Escaped = true;
        return false;
    }

    bool VisitUnaryOperator(clang::UnaryOperator *UO) {
        if (Escaped) return false;
        if (UO->getOpcode() == clang::UO_AddrOf && exprReferencesVar(UO->getSubExpr(), SvVar_)) {
            Escaped = true;
            return false;
        }
        return true;
    }

    bool VisitReturnStmt(clang::ReturnStmt *RS) {
        if (Escaped) return false;
        if (RS->getRetValue() && exprReferencesVar(RS->getRetValue(), SvVar_)) {
            Escaped = true;
            return false;
        }
        return true;
    }

private:
    const clang::VarDecl *SvVar_;
    const clang::CallExpr *InitCall_;
    clang::ASTContext &Ctx_;
};

class MutexEscapeVisitor : public clang::RecursiveASTVisitor<MutexEscapeVisitor> {
public:
    explicit MutexEscapeVisitor(const clang::VarDecl *MVar,
                                const clang::CallExpr *InitCall)
        : MVar_(MVar), InitCall_(InitCall) {}

    bool Escaped = false;
    bool HasMacroUse = false;
    std::vector<clang::CallExpr *> RewriteCalls;

    bool VisitCallExpr(clang::CallExpr *CE) {
        if (Escaped) return false;
        const clang::FunctionDecl *Callee = CE->getDirectCallee();
        std::string CName = Callee ? Callee->getNameAsString() : "";

        bool UsesM = false;
        for (unsigned i = 0; i < CE->getNumArgs(); ++i) {
            if (exprReferencesVar(CE->getArg(i), MVar_)) {
                UsesM = true;
                break;
            }
        }
        if (!UsesM) return true;

        bool AllowedFn =
            (CName == "pthread_mutex_init" && CE->getNumArgs() == 2) ||
            (CName == "pthread_mutex_lock" && CE->getNumArgs() == 1) ||
            (CName == "pthread_mutex_trylock" && CE->getNumArgs() == 1) ||
            (CName == "pthread_mutex_unlock" && CE->getNumArgs() == 1) ||
            (CName == "pthread_mutex_destroy" && CE->getNumArgs() == 1);

        if (!AllowedFn) {
            Escaped = true;
            return false;
        }
        if (getAddrOfVarDecl(CE->getArg(0)) != MVar_) {
            Escaped = true;
            return false;
        }
        for (unsigned i = 1; i < CE->getNumArgs(); ++i) {
            if (exprReferencesVar(CE->getArg(i), MVar_)) {
                Escaped = true;
                return false;
            }
        }
        if (CE->getBeginLoc().isMacroID() || CE->getEndLoc().isMacroID()) {
            HasMacroUse = true;
        }
        if (CE != InitCall_) {
            RewriteCalls.push_back(CE);
        }
        AllowedAddrExprs_.insert(unwrap(CE->getArg(0)));
        return true;
    }

    bool VisitUnaryOperator(clang::UnaryOperator *UO) {
        if (Escaped) return false;
        if (UO->getOpcode() == clang::UO_AddrOf && exprReferencesVar(UO->getSubExpr(), MVar_)) {
            if (AllowedAddrExprs_.find(unwrap(UO)) == AllowedAddrExprs_.end()) {
                Escaped = true;
                return false;
            }
        }
        return true;
    }

    bool VisitReturnStmt(clang::ReturnStmt *RS) {
        if (Escaped) return false;
        if (RS->getRetValue() && exprReferencesVar(RS->getRetValue(), MVar_)) {
            Escaped = true;
            return false;
        }
        return true;
    }

private:
    const clang::VarDecl *MVar_;
    const clang::CallExpr *InitCall_;
    std::set<const clang::Expr *> AllowedAddrExprs_;
};

class ForkIsolationVisitor : public clang::RecursiveASTVisitor<ForkIsolationVisitor> {
public:
    ForkIsolationVisitor() = default;

    bool Isolated = true;
    bool SawExit = false;
    std::string Reason;
    std::set<const clang::VarDecl *> LocalDecls;
    clang::CallExpr *ExitCall = nullptr;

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
            ExitCall = CE;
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
    explicit ZcSovereignVisitor(clang::ASTContext &Ctx,
                                TuStats &Stats,
                                clang::Rewriter *RW,
                                const std::string &TuName,
                                const char *CapsuleLog)
        : Ctx_(Ctx),
          SM_(Ctx.getSourceManager()),
          LO_(Ctx.getLangOpts()),
          Stats_(Stats),
          RW_(RW),
          TuName_(TuName),
          CapsuleLog_(CapsuleLog) {}

    bool NeedFastPipeHeader = false;
    bool NeedFastForkHeader = false;
    bool NeedFastIpcHeader = false;
    bool NeedFastSyncHeader = false;

    bool VisitRecordDecl(clang::RecordDecl *RD) {
        if (!RD->isCompleteDefinition() || SM_.isInSystemHeader(RD->getLocation())) {
            return true;
        }
        if (RD->hasAttr<clang::PackedAttr>()) Stats_.packed_structs++;
        if (RD->hasAttr<clang::AlignedAttr>()) Stats_.aligned_structs++;
        return true;
    }

    bool VisitGCCAsmStmt(clang::GCCAsmStmt *AS) {
        if (SM_.isInSystemHeader(AS->getAsmLoc())) return true;
        Stats_.asm_stmts++;
        if (AS->getNumLabels() > 0) Stats_.asm_goto_stmts++;
        return true;
    }

    bool VisitForStmt(clang::ForStmt *FS) {
        if (SM_.isInSystemHeader(FS->getForLoc())) return true;
        if (FS->getBody()) {
            HotLoopChecker HC;
            HC.TraverseStmt(FS->getBody());
            if (!HC.HasCallOrAsm && FS->getCond() && FS->getInc()) {
                Stats_.hot_loops++;
                bool HasMonoid = !HC.MonoidLaws.empty();
                bool FarkasDisjoint = HC.computeFarkasDisjoint();
                if (HasMonoid) Stats_.monoid_loops++;
                if (FarkasDisjoint) Stats_.farkas_disjoint_loops++;
                bool SimdCandidate = FarkasDisjoint || HasMonoid;

                if (CapsuleLog_ && CapsuleLog_[0] != '\0') {
                    unsigned Line = SM_.getSpellingLineNumber(FS->getForLoc());
                    std::string Snippet = getStrictSourceText(FS->getSourceRange(), SM_, LO_);
                    if (Snippet.size() > 240) Snippet.resize(240);
                    std::ostringstream oss;
                    oss << "{\"tu\":\"" << jsonEscape(TuName_) << "\""
                        << ",\"function\":\"" << jsonEscape(CurrentFn_) << "\""
                        << ",\"line\":" << Line
                        << ",\"monoid_laws\":[";
                    bool first = true;
                    for (const std::string &law : HC.MonoidLaws) {
                        if (!first) oss << ",";
                        oss << "\"" << law << "\"";
                        first = false;
                    }
                    oss << "]"
                        << ",\"farkas_disjoint\":" << (FarkasDisjoint ? "true" : "false")
                        << ",\"simd_candidate\":" << (SimdCandidate ? "true" : "false")
                        << ",\"snippet\":\"" << jsonEscape(Snippet) << "\""
                        << "}\n";
                    appendFile(CapsuleLog_, oss.str());
                    Stats_.capsules_exported++;
                }
            }
        }
        return true;
    }

    bool VisitFunctionDecl(clang::FunctionDecl *FD) {
        if (!FD->hasBody() || !FD->isThisDeclarationADefinition()) return true;
        if (SM_.isInSystemHeader(FD->getLocation())) return true;
        if (const auto *SA = FD->getAttr<clang::SectionAttr>()) {
            if (SA->getName().contains("noinstr")) {
                Stats_.noinstr_skipped++;
                return true;
            }
        }
        Stats_.functions++;
        std::string PrevFn = CurrentFn_;
        CurrentFn_ = FD->getNameAsString();
        analyzePosixPatterns(FD);
        CurrentFn_ = PrevFn;
        return true;
    }

private:
    clang::ASTContext &Ctx_;
    clang::SourceManager &SM_;
    const clang::LangOptions &LO_;
    TuStats &Stats_;
    clang::Rewriter *RW_;
    std::string TuName_;
    const char *CapsuleLog_;
    std::string CurrentFn_;
    std::set<const clang::Stmt *> RewrittenStmts_;

    void analyzePosixPatterns(clang::FunctionDecl *FD) {
        struct Collector : clang::RecursiveASTVisitor<Collector> {
            std::vector<clang::CallExpr *> Pipes;
            std::vector<clang::CallExpr *> SockPairs;
            std::vector<clang::CallExpr *> MutexInits;
            std::vector<clang::CallExpr *> Forks;
            std::vector<clang::CallExpr *> Waits;
            std::vector<clang::IfStmt *> Ifs;
            std::vector<clang::DeclStmt *> DeclStmts;
            std::map<const clang::CallExpr *, const clang::VarDecl *> ForkPidVar;

            bool VisitCallExpr(clang::CallExpr *CE) {
                if (const clang::FunctionDecl *C = CE->getDirectCallee()) {
                    std::string N = C->getNameAsString();
                    if (N == "pipe" && CE->getNumArgs() == 1) Pipes.push_back(CE);
                    else if (N == "socketpair" && CE->getNumArgs() == 4) SockPairs.push_back(CE);
                    else if (N == "pthread_mutex_init" && CE->getNumArgs() == 2) MutexInits.push_back(CE);
                    else if (N == "fork" && CE->getNumArgs() == 0) Forks.push_back(CE);
                    else if (N == "waitpid" && CE->getNumArgs() == 3) Waits.push_back(CE);
                }
                return true;
            }
            bool VisitIfStmt(clang::IfStmt *IS) { Ifs.push_back(IS); return true; }
            bool VisitDeclStmt(clang::DeclStmt *DS) {
                DeclStmts.push_back(DS);
                for (clang::Decl *D : DS->decls()) {
                    if (const auto *VD = llvm::dyn_cast<clang::VarDecl>(D)) {
                        if (VD->hasInit()) {
                            if (const auto *CE = llvm::dyn_cast_or_null<clang::CallExpr>(unwrap(VD->getInit()))) {
                                if (const clang::FunctionDecl *C = CE->getDirectCallee()) {
                                    if (C->getNameAsString() == "fork" && CE->getNumArgs() == 0) {
                                        ForkPidVar[CE] = VD;
                                    }
                                }
                            }
                        }
                    }
                }
                return true;
            }
            bool VisitBinaryOperator(clang::BinaryOperator *BO) {
                if (BO->getOpcode() == clang::BO_Assign) {
                    if (const clang::VarDecl *VD = getBaseVarDecl(BO->getLHS())) {
                        if (const auto *CE = llvm::dyn_cast_or_null<clang::CallExpr>(unwrap(BO->getRHS()))) {
                            if (const clang::FunctionDecl *C = CE->getDirectCallee()) {
                                if (C->getNameAsString() == "fork" && CE->getNumArgs() == 0) {
                                    ForkPidVar[CE] = VD;
                                }
                            }
                        }
                    }
                }
                return true;
            }
        } CC;
        CC.TraverseStmt(FD->getBody());

        auto findSingleDeclStmt = [&](const clang::VarDecl *VD) -> clang::DeclStmt * {
            for (clang::DeclStmt *DS : CC.DeclStmts) {
                if (DS->isSingleDecl() && DS->getSingleDecl() == VD) return DS;
            }
            return nullptr;
        };

        // 1. POSIX pipe() (including _FORTIFY_SOURCE=2/3 __read_chk / __write_chk)
        for (clang::CallExpr *PE : CC.Pipes) {
            const clang::VarDecl *VD = getBaseVarDecl(PE->getArg(0));
            if (!VD || VD->hasGlobalStorage()) {
                Stats_.posix_pipes_fallback++;
                continue;
            }
            PipeEscapeVisitor PV(VD, PE, Ctx_, SM_, LO_);
            PV.TraverseStmt(FD->getBody());
            if (PV.Escaped) {
                Stats_.posix_pipes_fallback++;
                continue;
            }
            Stats_.posix_pipes_proved++;

            if (RW_ && !PV.HasMacroUse &&
                !PE->getBeginLoc().isMacroID() &&
                SM_.isWrittenInMainFile(PE->getBeginLoc()) &&
                SM_.isWrittenInMainFile(VD->getLocation())) {
                clang::DeclStmt *PipeDS = findSingleDeclStmt(VD);
                if (PipeDS && !PipeDS->getBeginLoc().isMacroID() &&
                    RewrittenStmts_.find(PipeDS) == RewrittenStmts_.end() &&
                    RewrittenStmts_.find(PE) == RewrittenStmts_.end()) {
                    std::string WrapperName = "__zc_fp_" + VD->getNameAsString();
                    bool allOk = true;
                    for (clang::CallExpr *CE : PV.RewriteCalls) {
                        if (RewrittenStmts_.find(CE) != RewrittenStmts_.end()) { allOk = false; break; }
                        const clang::FunctionDecl *C = CE->getDirectCallee();
                        std::string N = C ? C->getNameAsString() : "";
                        if (N == "read" || N == "write" || N == "__read_chk" || N == "__write_chk") {
                            std::string A1 = getSourceText(CE->getArg(1)->getSourceRange(), SM_, LO_);
                            std::string A2 = getSourceText(CE->getArg(2)->getSourceRange(), SM_, LO_);
                            if (A1.empty() || A2.empty()) { allOk = false; break; }
                        }
                    }
                    if (allOk) {
                        RW_->ReplaceText(
                            PipeDS->getSourceRange(),
                            "ZcPosixFastPipeBuf " + WrapperName + ";");
                        RW_->ReplaceText(
                            PE->getSourceRange(),
                            "zc_fp_buf_init(&" + WrapperName + ", false)");
                        RewrittenStmts_.insert(PipeDS);
                        RewrittenStmts_.insert(PE);
                        for (clang::CallExpr *CE : PV.RewriteCalls) {
                            const clang::FunctionDecl *C = CE->getDirectCallee();
                            std::string N = C->getNameAsString();
                            int64_t idx = -1;
                            getConstantArrayIndex(CE->getArg(0), VD, Ctx_, idx);
                            if (N == "write" || N == "__write_chk") {
                                std::string A1 = getSourceText(CE->getArg(1)->getSourceRange(), SM_, LO_);
                                std::string A2 = getSourceText(CE->getArg(2)->getSourceRange(), SM_, LO_);
                                RW_->ReplaceText(
                                    CE->getSourceRange(),
                                    "zc_fp_buf_write(&" + WrapperName + ", " + A1 + ", " + A2 + ")");
                            } else if (N == "read" || N == "__read_chk") {
                                std::string A1 = getSourceText(CE->getArg(1)->getSourceRange(), SM_, LO_);
                                std::string A2 = getSourceText(CE->getArg(2)->getSourceRange(), SM_, LO_);
                                RW_->ReplaceText(
                                    CE->getSourceRange(),
                                    "zc_fp_buf_read(&" + WrapperName + ", " + A1 + ", " + A2 + ")");
                            } else if (N == "close") {
                                std::string CloseFn = (idx == 0) ? "zc_fp_buf_close_read" : "zc_fp_buf_close_write";
                                RW_->ReplaceText(
                                    CE->getSourceRange(),
                                    CloseFn + "(&" + WrapperName + ")");
                            }
                            RewrittenStmts_.insert(CE);
                        }
                        NeedFastPipeHeader = true;
                        Stats_.posix_pipes_rewritten++;
                    }
                }
            }
        }

        // 2. POSIX isolated fork() + _exit() + waitpid() with SOUND PidVar binding
        std::set<const clang::CallExpr *> ConsumedWaits;
        for (clang::CallExpr *FE : CC.Forks) {
            auto PidIt = CC.ForkPidVar.find(FE);
            if (PidIt == CC.ForkPidVar.end()) {
                Stats_.posix_forks_fallback++;
                continue;
            }
            const clang::VarDecl *PidVar = PidIt->second;

            clang::IfStmt *MatchedIf = nullptr;
            std::string ChildExitExpr;
            bool Proved = false;
            clang::CallExpr *ExitCE = nullptr;

            for (clang::IfStmt *IS : CC.Ifs) {
                if (!condComparesVarToZero(IS->getCond(), PidVar, Ctx_)) continue;
                ForkIsolationVisitor FV;
                FV.TraverseStmt(IS->getThen());
                MatchedIf = IS;
                if (FV.Isolated && FV.SawExit) {
                    Proved = true;
                    ExitCE = FV.ExitCall;
                    if (ExitCE && ExitCE->getNumArgs() == 1) {
                        ChildExitExpr = getStrictSourceText(ExitCE->getArg(0)->getSourceRange(), SM_, LO_);
                    }
                }
                break;
            }

            if (!Proved) {
                Stats_.posix_forks_fallback++;
                continue;
            }
            Stats_.posix_forks_proved++;

            clang::CallExpr *MatchedWait = nullptr;
            for (clang::CallExpr *WC : CC.Waits) {
                if (ConsumedWaits.find(WC) != ConsumedWaits.end()) continue;
                if (getBaseVarDecl(WC->getArg(0)) == PidVar) {
                    if (MatchedWait != nullptr) {
                        // Ambiguous multiple waitpid() on same pid variable -> do not rewrite.
                        MatchedWait = nullptr;
                        break;
                    }
                    MatchedWait = WC;
                }
            }

            if (RW_ && MatchedIf && MatchedWait && ExitCE && !ChildExitExpr.empty() &&
                !FE->getBeginLoc().isMacroID() &&
                !MatchedIf->getBeginLoc().isMacroID() &&
                !MatchedWait->getBeginLoc().isMacroID() &&
                !MatchedIf->getElse() &&
                SM_.isWrittenInMainFile(FE->getBeginLoc()) &&
                SM_.isWrittenInMainFile(MatchedIf->getBeginLoc()) &&
                SM_.isWrittenInMainFile(MatchedWait->getBeginLoc()) &&
                RewrittenStmts_.find(FE) == RewrittenStmts_.end() &&
                RewrittenStmts_.find(MatchedIf) == RewrittenStmts_.end() &&
                RewrittenStmts_.find(MatchedWait) == RewrittenStmts_.end()) {
                std::string StatusPtr = getStrictSourceText(MatchedWait->getArg(1)->getSourceRange(), SM_, LO_);
                std::string BodyText = getStrictSourceText(MatchedIf->getThen()->getSourceRange(), SM_, LO_);
                if (!StatusPtr.empty() && !BodyText.empty() &&
                    BodyText.front() == '{' && BodyText.back() == '}') {
                    std::string StatusStore = "__zc_ff_st_" + std::to_string(Stats_.posix_forks_rewritten);
                    std::string InlineBlock =
                        "int " + StatusStore + " = 0; { " +
                        BodyText.substr(1, BodyText.size() - 2);
                    std::string ExitOrig = getStrictSourceText(ExitCE->getSourceRange(), SM_, LO_);
                    size_t pos = InlineBlock.find(ExitOrig);
                    if (!ExitOrig.empty() && pos != std::string::npos) {
                        InlineBlock.replace(
                            pos, ExitOrig.size(),
                            StatusStore + " = zc_ff_make_status(" + ChildExitExpr + ")");
                        InlineBlock += " }";
                        RW_->ReplaceText(FE->getSourceRange(), "((pid_t)1001)");
                        RW_->ReplaceText(MatchedIf->getSourceRange(), InlineBlock);
                        RW_->ReplaceText(
                            MatchedWait->getSourceRange(),
                            "((*(" + StatusPtr + ") = " + StatusStore + "), ((pid_t)1001))");
                        RewrittenStmts_.insert(FE);
                        RewrittenStmts_.insert(MatchedIf);
                        RewrittenStmts_.insert(MatchedWait);
                        ConsumedWaits.insert(MatchedWait);
                        NeedFastForkHeader = true;
                        Stats_.posix_forks_rewritten++;
                    }
                }
            }
        }

        // 3. POSIX socketpair(AF_UNIX, SOCK_STREAM|SOCK_DGRAM, 0, sv) -> ZcPosixFastSockPairBuf
        for (clang::CallExpr *SE : CC.SockPairs) {
            bool IsUnix = isConstIntEqual(SE->getArg(0), Ctx_, 1); // AF_UNIX == 1
            bool IsStreamOrDgram = isConstIntEqual(SE->getArg(1), Ctx_, 1) ||
                                   isConstIntEqual(SE->getArg(1), Ctx_, 2);
            bool IsProto0 = isZeroExpr(SE->getArg(2), Ctx_);
            const clang::VarDecl *VD = getBaseVarDecl(SE->getArg(3));
            if (!IsUnix || !IsStreamOrDgram || !IsProto0 || !VD || VD->hasGlobalStorage()) {
                Stats_.posix_sockpairs_fallback++;
                continue;
            }
            SockPairEscapeVisitor SV(VD, SE, Ctx_);
            SV.TraverseStmt(FD->getBody());
            if (SV.Escaped) {
                Stats_.posix_sockpairs_fallback++;
                continue;
            }
            Stats_.posix_sockpairs_proved++;

            if (RW_ && !SV.HasMacroUse &&
                !SE->getBeginLoc().isMacroID() &&
                SM_.isWrittenInMainFile(SE->getBeginLoc()) &&
                SM_.isWrittenInMainFile(VD->getLocation())) {
                clang::DeclStmt *SvDS = findSingleDeclStmt(VD);
                if (SvDS && !SvDS->getBeginLoc().isMacroID() &&
                    RewrittenStmts_.find(SvDS) == RewrittenStmts_.end() &&
                    RewrittenStmts_.find(SE) == RewrittenStmts_.end()) {
                    std::string WrapperName = "__zc_fsp_" + VD->getNameAsString();
                    bool allOk = true;
                    for (clang::CallExpr *CE : SV.RewriteCalls) {
                        if (RewrittenStmts_.find(CE) != RewrittenStmts_.end()) { allOk = false; break; }
                        std::string N = CE->getDirectCallee()->getNameAsString();
                        if (N != "close") {
                            std::string A1 = getStrictSourceText(CE->getArg(1)->getSourceRange(), SM_, LO_);
                            std::string A2 = getStrictSourceText(CE->getArg(2)->getSourceRange(), SM_, LO_);
                            if (A1.empty() || A2.empty()) { allOk = false; break; }
                        }
                    }
                    if (allOk) {
                        RW_->ReplaceText(
                            SvDS->getSourceRange(),
                            "ZcPosixFastSockPairBuf " + WrapperName + ";");
                        RW_->ReplaceText(
                            SE->getSourceRange(),
                            "zc_fsp_buf_init(&" + WrapperName + ", false)");
                        RewrittenStmts_.insert(SvDS);
                        RewrittenStmts_.insert(SE);
                        for (clang::CallExpr *CE : SV.RewriteCalls) {
                            std::string N = CE->getDirectCallee()->getNameAsString();
                            int64_t idx = -1;
                            getConstantArrayIndex(CE->getArg(0), VD, Ctx_, idx);
                            std::string IdxStr = std::to_string(idx);
                            if (N == "send" || N == "write") {
                                std::string A1 = getStrictSourceText(CE->getArg(1)->getSourceRange(), SM_, LO_);
                                std::string A2 = getStrictSourceText(CE->getArg(2)->getSourceRange(), SM_, LO_);
                                RW_->ReplaceText(
                                    CE->getSourceRange(),
                                    "zc_fsp_send(&" + WrapperName + ".sp, " + IdxStr + ", " + A1 + ", " + A2 + ")");
                            } else if (N == "recv" || N == "read") {
                                std::string A1 = getStrictSourceText(CE->getArg(1)->getSourceRange(), SM_, LO_);
                                std::string A2 = getStrictSourceText(CE->getArg(2)->getSourceRange(), SM_, LO_);
                                RW_->ReplaceText(
                                    CE->getSourceRange(),
                                    "zc_fsp_recv(&" + WrapperName + ".sp, " + IdxStr + ", " + A1 + ", " + A2 + ")");
                            } else if (N == "close") {
                                RW_->ReplaceText(
                                    CE->getSourceRange(),
                                    "zc_fsp_close(&" + WrapperName + ".sp, " + IdxStr + ")");
                            }
                            RewrittenStmts_.insert(CE);
                        }
                        NeedFastIpcHeader = true;
                        Stats_.posix_sockpairs_rewritten++;
                    }
                }
            }
        }

        // 4. POSIX non-escaping local pthread_mutex_t -> elided ZcPosixFastMutex
        for (clang::CallExpr *ME : CC.MutexInits) {
            const clang::VarDecl *VD = getAddrOfVarDecl(ME->getArg(0));
            bool AttrIsNull =
                ME->getArg(1)->isNullPointerConstant(Ctx_, clang::Expr::NPC_ValueDependentIsNull) !=
                clang::Expr::NPCK_NotNull;
            if (!VD || VD->hasGlobalStorage() || !AttrIsNull) {
                Stats_.posix_mutexes_fallback++;
                continue;
            }
            MutexEscapeVisitor MV(VD, ME);
            MV.TraverseStmt(FD->getBody());
            if (MV.Escaped) {
                Stats_.posix_mutexes_fallback++;
                continue;
            }
            Stats_.posix_mutexes_proved++;

            if (RW_ && !MV.HasMacroUse &&
                !ME->getBeginLoc().isMacroID() &&
                SM_.isWrittenInMainFile(ME->getBeginLoc()) &&
                SM_.isWrittenInMainFile(VD->getLocation())) {
                clang::DeclStmt *MtxDS = findSingleDeclStmt(VD);
                if (MtxDS && !MtxDS->getBeginLoc().isMacroID() &&
                    RewrittenStmts_.find(MtxDS) == RewrittenStmts_.end() &&
                    RewrittenStmts_.find(ME) == RewrittenStmts_.end()) {
                    bool allOk = true;
                    for (clang::CallExpr *CE : MV.RewriteCalls) {
                        if (RewrittenStmts_.find(CE) != RewrittenStmts_.end()) { allOk = false; break; }
                    }
                    if (allOk) {
                        std::string WrapperName = "__zc_fm_" + VD->getNameAsString();
                        RW_->ReplaceText(
                            MtxDS->getSourceRange(),
                            "ZcPosixFastMutex " + WrapperName + ";");
                        RW_->ReplaceText(
                            ME->getSourceRange(),
                            "zc_fm_init(&" + WrapperName + ", true)");
                        RewrittenStmts_.insert(MtxDS);
                        RewrittenStmts_.insert(ME);
                        for (clang::CallExpr *CE : MV.RewriteCalls) {
                            std::string N = CE->getDirectCallee()->getNameAsString();
                            std::string Fn;
                            if (N == "pthread_mutex_lock") Fn = "zc_fm_lock";
                            else if (N == "pthread_mutex_trylock") Fn = "zc_fm_trylock";
                            else if (N == "pthread_mutex_unlock") Fn = "zc_fm_unlock";
                            else if (N == "pthread_mutex_destroy") Fn = "zc_fm_destroy";
                            if (!Fn.empty()) {
                                RW_->ReplaceText(
                                    CE->getSourceRange(),
                                    Fn + "(&" + WrapperName + ")");
                                RewrittenStmts_.insert(CE);
                            }
                        }
                        NeedFastSyncHeader = true;
                        Stats_.posix_mutexes_rewritten++;
                    }
                }
            }
        }
    }
};

class ZcSovereignConsumer : public clang::ASTConsumer {
public:
    explicit ZcSovereignConsumer(clang::CompilerInstance &CI)
        : CI_(CI), Start_(std::chrono::steady_clock::now()) {}

    void HandleTranslationUnit(clang::ASTContext &Ctx) override {
        const char *RewriteOut = std::getenv("ZC_CLANG_REWRITE_OUT");
        const char *CapsuleLog = std::getenv("ZC_CLANG_CAPSULE_OUT");
        const char *LogPath = std::getenv("ZC_CLANG_PLUGIN_LOG");

        std::string TuName;
        auto &FE = CI_.getFrontendOpts();
        if (!FE.Inputs.empty()) TuName = FE.Inputs[0].getFile().str();

        clang::Rewriter RW;
        clang::Rewriter *RWPtr = nullptr;
        if (RewriteOut && RewriteOut[0] != '\0') {
            RW.setSourceMgr(Ctx.getSourceManager(), Ctx.getLangOpts());
            RWPtr = &RW;
        }

        TuStats Stats;
        ZcSovereignVisitor V(Ctx, Stats, RWPtr, TuName, CapsuleLog);
        V.TraverseDecl(Ctx.getTranslationUnitDecl());

        bool AnyRewritten =
            Stats.posix_pipes_rewritten > 0 ||
            Stats.posix_forks_rewritten > 0 ||
            Stats.posix_sockpairs_rewritten > 0 ||
            Stats.posix_mutexes_rewritten > 0;

        if (RWPtr && AnyRewritten) {
            clang::SourceManager &SM = Ctx.getSourceManager();
            clang::FileID MainID = SM.getMainFileID();
            std::string HeaderPre;
            if (V.NeedFastPipeHeader || V.NeedFastIpcHeader) {
                HeaderPre += "#include \"zc_posix_fastpipe.h\"\n";
            }
            if (V.NeedFastForkHeader) HeaderPre += "#include \"zc_posix_fastfork.h\"\n";
            if (V.NeedFastIpcHeader) HeaderPre += "#include \"zc_posix_fastipc.h\"\n";
            if (V.NeedFastSyncHeader) HeaderPre += "#include \"zc_posix_fastsync.h\"\n";
            if (!HeaderPre.empty()) {
                HeaderPre += "#line 1 \"" + jsonEscape(TuName) + "\"\n";
                RW.InsertTextBefore(SM.getLocForStartOfFile(MainID), HeaderPre);
            }
            const clang::RewriteBuffer *Buf = RW.getRewriteBufferFor(MainID);
            if (Buf) {
                std::error_code EC;
                llvm::raw_fd_ostream OS(RewriteOut, EC);
                if (!EC) {
                    Buf->write(OS);
                    OS.flush();
                }
            }
        }

        if (LogPath && LogPath[0] != '\0') {
            auto End = std::chrono::steady_clock::now();
            double ElapsedMs = std::chrono::duration<double, std::milli>(End - Start_).count();
            std::ostringstream oss;
            oss << "{\"tu\":\"" << jsonEscape(TuName) << "\""
                << ",\"elapsed_ms\":" << static_cast<long long>(ElapsedMs * 100.0) / 100.0
                << ",\"functions\":" << Stats.functions
                << ",\"noinstr_skipped\":" << Stats.noinstr_skipped
                << ",\"packed_structs\":" << Stats.packed_structs
                << ",\"aligned_structs\":" << Stats.aligned_structs
                << ",\"asm_stmts\":" << Stats.asm_stmts
                << ",\"asm_goto_stmts\":" << Stats.asm_goto_stmts
                << ",\"hot_loops\":" << Stats.hot_loops
                << ",\"monoid_loops\":" << Stats.monoid_loops
                << ",\"farkas_disjoint_loops\":" << Stats.farkas_disjoint_loops
                << ",\"capsules_exported\":" << Stats.capsules_exported
                << ",\"posix_pipes_proved\":" << Stats.posix_pipes_proved
                << ",\"posix_pipes_fallback\":" << Stats.posix_pipes_fallback
                << ",\"posix_pipes_rewritten\":" << Stats.posix_pipes_rewritten
                << ",\"posix_forks_proved\":" << Stats.posix_forks_proved
                << ",\"posix_forks_fallback\":" << Stats.posix_forks_fallback
                << ",\"posix_forks_rewritten\":" << Stats.posix_forks_rewritten
                << ",\"posix_sockpairs_proved\":" << Stats.posix_sockpairs_proved
                << ",\"posix_sockpairs_fallback\":" << Stats.posix_sockpairs_fallback
                << ",\"posix_sockpairs_rewritten\":" << Stats.posix_sockpairs_rewritten
                << ",\"posix_mutexes_proved\":" << Stats.posix_mutexes_proved
                << ",\"posix_mutexes_fallback\":" << Stats.posix_mutexes_fallback
                << ",\"posix_mutexes_rewritten\":" << Stats.posix_mutexes_rewritten
                << "}\n";
            appendFile(LogPath, oss.str());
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
    X("zc-sovereign", "ZC Sovereign v3 AST rewriter (4-family POSIX 0-syscall + Monoid/Farkas)");

extern "C" const char *zc_clang_plugin_built_version(void) {
    return CLANG_VERSION_STRING;
}
