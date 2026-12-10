#define _POSIX_C_SOURCE 200809L

#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__unix__) || defined(__APPLE__)
#include <sys/wait.h>
#include <unistd.h>
#define ZC_HAVE_POSIX 1
#else
#define ZC_HAVE_POSIX 0
#endif

/* =========================================================================
 * ZC-Core 1.0 Native Standalone Zero-Heap C11 Bootstrap Compiler
 * Fixed-arena static storage: zero dynamic heap allocations, instant start.
 * ========================================================================= */

#define MAX_SRC        (512u * 1024u)
#define MAX_STR_POOL   (512u * 1024u)
#define MAX_TOKS       65536u
#define MAX_TYPES      4096u
#define MAX_STRUCTS    256u
#define MAX_FIELDS     2048u
#define MAX_ENUMS      128u
#define MAX_EVARS      1024u
#define MAX_CONSTS     512u
#define MAX_FNS        512u
#define MAX_PARAMS     2048u
#define MAX_EXPRS      32768u
#define MAX_STMTS      16384u
#define MAX_IDX_POOL   65536u
#define MAX_ARMS       2048u
#define MAX_SINIT      4096u
#define MAX_LOCALS     2048u
#define MAX_CIMPORTS   64u
#define MAX_OUT        (2u * 1024u * 1024u)
#define MAX_LOOPS      128u
#define MAX_FACTS      512u
#define MAX_EMIT_VALS  1024u

typedef struct {
    uint32_t off;
    uint32_t len;
    uint8_t  in_pool; /* 0 = inside G.src, 1 = inside G.str_pool */
} StrRef;

typedef enum {
    TOK_EOF = 0,
    TOK_IDENT,
    TOK_INT,
    TOK_FLOAT,
    TOK_STR,

    /* Keywords */
    TOK_KW_FN,
    TOK_KW_STRUCT,
    TOK_KW_PACKED,
    TOK_KW_EXTERN,
    TOK_KW_ENUM,
    TOK_KW_CONST,
    TOK_KW_MUT,
    TOK_KW_IF,
    TOK_KW_COLD,
    TOK_KW_HOT,
    TOK_KW_ELSE,
    TOK_KW_WHILE,
    TOK_KW_FOR,
    TOK_KW_IN,
    TOK_KW_SWITCH,
    TOK_KW_STOP,
    TOK_KW_NEXT,
    TOK_KW_RETURN,
    TOK_KW_AND,
    TOK_KW_OR,
    TOK_KW_NOT,
    TOK_KW_TRUE,
    TOK_KW_FALSE,
    TOK_KW_PUB,
    TOK_KW_CIMPORT,
    TOK_KW_IMPORT,
    TOK_KW_AS,
    TOK_KW_BOOL,
    TOK_KW_VOID,
    TOK_KW_F32,
    TOK_KW_F64,

    /* Multi-char operators */
    TOK_COLON_EQ,
    TOK_FAT_ARROW,
    TOK_ARROW,
    TOK_DOT_DOT,
    TOK_EQ_EQ,
    TOK_BANG_EQ,
    TOK_LT_EQ,
    TOK_GT_EQ,
    TOK_PLUS_PCT,
    TOK_MINUS_PCT,
    TOK_STAR_PCT,
    TOK_PLUS_PIPE,
    TOK_MINUS_PIPE,
    TOK_SHL_EQ,
    TOK_SHR_EQ,
    TOK_SHL,
    TOK_SHR,
    TOK_PLUS_EQ,
    TOK_MINUS_EQ,
    TOK_STAR_EQ,
    TOK_SLASH_EQ,
    TOK_PCT_EQ,
    TOK_AMP_EQ,
    TOK_PIPE_EQ,
    TOK_CARET_EQ,

    /* Single-char operators / delimiters */
    TOK_PLUS,
    TOK_MINUS,
    TOK_STAR,
    TOK_SLASH,
    TOK_PCT,
    TOK_AMP,
    TOK_PIPE,
    TOK_CARET,
    TOK_TILDE,
    TOK_BANG,
    TOK_QUESTION,
    TOK_EQ,
    TOK_LT,
    TOK_GT,
    TOK_LPAREN,
    TOK_RPAREN,
    TOK_LBRACE,
    TOK_RBRACE,
    TOK_LBRACKET,
    TOK_RBRACKET,
    TOK_COMMA,
    TOK_COLON,
    TOK_SEMI,
    TOK_DOT
} TokKind;

typedef struct {
    TokKind  kind;
    StrRef   text;
    uint32_t line;
    uint32_t col;
    uint64_t ival;
    double   fval;
    int16_t  suffix_bits;   /* 0 = unsuffixed, >0 = width (1..64) or 32/64 for float */
    uint8_t  suffix_signed; /* 1 = iW, 0 = uW */
    uint8_t  suffix_float;  /* 1 = f32/f64 */
} Token;

/* ---------------- Types ---------------- */

typedef enum {
    TY_INVALID = 0,
    TY_VOID,
    TY_BOOL,
    TY_UNTYPED_INT,
    TY_UNTYPED_FLOAT,
    TY_UINT,   /* u1..u64 */
    TY_SINT,   /* i1..i64 */
    TY_F32,
    TY_F64,
    TY_ARRAY,  /* T[N] */
    TY_SLICE,  /* T[] or const T[] */
    TY_STRUCT,
    TY_ENUM,
    TY_CSTR,
    TY_NEVER   /* diverging expr (return/stop/next) */
} TypeKind;

typedef struct {
    TypeKind kind;
    uint16_t bits;     /* for TY_UINT / TY_SINT: 1..64 */
    uint8_t  is_const; /* for TY_SLICE: 1 = const T[], 0 = T[] */
    int32_t  elem_ty;  /* for TY_ARRAY / TY_SLICE */
    uint64_t arr_len;  /* for TY_ARRAY */
    int32_t  def_id;   /* for TY_STRUCT / TY_ENUM */
} Type;

typedef enum {
    LAYOUT_AUTO = 0,
    LAYOUT_EXTERN,
    LAYOUT_PACKED
} StructLayout;

typedef struct {
    StrRef   name;
    int32_t  ty;
    uint32_t decl_order;
    uint32_t emit_order;
    uint32_t bit_offset;
    uint32_t bit_width;
    uint32_t line;
} FieldDef;

typedef struct {
    StrRef       name;
    StructLayout layout;
    uint8_t      is_pub;
    uint8_t      defined;
    uint32_t     field_start;
    uint32_t     field_count;
    uint32_t     total_bits;
    uint32_t     byte_size;
    uint32_t     byte_align;
    int32_t      ty_id;
    uint32_t     line;
} StructDef;

typedef struct {
    StrRef  name;
    int64_t val;
} EnumVar;

typedef struct {
    StrRef   name;
    uint8_t  is_pub;
    uint8_t  defined;
    uint32_t var_start;
    uint32_t var_count;
    int32_t  ty_id;
    uint32_t line;
} EnumDef;

typedef struct {
    StrRef   name;
    int32_t  decl_ty; /* -1 if inferred */
    int32_t  ty;
    int32_t  init_expr;
    int64_t  ival;
    uint64_t uval;
    double   fval;
    uint8_t  is_pub;
    uint8_t  has_const_int;
    uint8_t  is_unsigned_const;
    uint8_t  evaluated;
    uint32_t line;
} ConstDef;

typedef struct {
    StrRef   name;
    int32_t  ty;
    uint8_t  is_mut;
    uint32_t line;
} ParamDef;

typedef struct {
    StrRef   name;
    uint8_t  is_pub;
    uint32_t param_start;
    uint32_t param_count;
    int32_t  ret_ty;
    int32_t  body_stmt; /* STMT_BLOCK */
    uint32_t line;
} FnDef;

/* ---------------- AST Expressions ---------------- */

typedef enum {
    EXPR_INT = 1,
    EXPR_FLOAT,
    EXPR_BOOL,
    EXPR_STR,
    EXPR_IDENT,
    EXPR_UNARY,
    EXPR_BINARY,
    EXPR_CHAIN_CMP,
    EXPR_TERNARY,
    EXPR_CALL,
    EXPR_METHOD_CALL, /* recv.method(args) -> UFCS */
    EXPR_FIELD,       /* recv.field or Enum.Variant */
    EXPR_INDEX,       /* recv[idx] */
    EXPR_SLICE,       /* recv[lo..hi] */
    EXPR_STRUCT_LIT,
    EXPR_ARRAY_LIT,
    EXPR_ARRAY_REP,   /* [val; N] */
    EXPR_SIZEOF,      /* sizeof(Type) */
    EXPR_CAST,        /* u8(x), i32(x), ... */
    EXPR_SWITCH,      /* switch expr { ... } */
    EXPR_IF           /* if cond { ... } else { ... } */
} ExprKind;

typedef enum {
    UOP_NEG = 1,
    UOP_NOT,
    UOP_BITNOT
} UnaryOp;

typedef enum {
    BOP_ADD = 1,
    BOP_SUB,
    BOP_MUL,
    BOP_DIV,
    BOP_MOD,
    BOP_WADD,  /* +% */
    BOP_WSUB,  /* -% */
    BOP_WMUL,  /* *% */
    BOP_SADD,  /* +| */
    BOP_SSUB,  /* -| */
    BOP_BAND,
    BOP_BOR,
    BOP_BXOR,
    BOP_SHL,
    BOP_SHR,
    BOP_EQ,
    BOP_NE,
    BOP_LT,
    BOP_LE,
    BOP_GT,
    BOP_GE,
    BOP_AND,
    BOP_OR
} BinOp;

typedef struct {
    StrRef  name;
    int32_t expr;
} StructInitField;

typedef struct {
    uint32_t pat_start;  /* indices into idx_pool (expr ids) */
    uint32_t pat_count;
    uint8_t  is_wild;    /* _ => ... */
    int32_t  body_stmt;  /* statement or block */
    int32_t  body_expr;  /* if arm is a pure expr */
    uint32_t line;
} SwitchArm;

typedef struct {
    ExprKind kind;
    uint32_t line;
    uint32_t col;
    int32_t  ty;
    uint8_t  is_paren;
    uint8_t  bce_static;   /* 1 if static BCE proven on EXPR_INDEX */
    uint8_t  has_const_val;
    int64_t  const_ival;

    /* Payload fields (kept flat & union-light for simplicity and zero UB) */
    uint64_t ival;
    double   fval;
    int16_t  suffix_bits;
    uint8_t  suffix_signed;
    uint8_t  suffix_float;
    uint8_t  bval;
    StrRef   name;
    int32_t  sym_id;       /* resolved local / const / fn / enum_var */
    uint8_t  sym_kind;     /* 0=none, 1=local, 2=global_const, 3=fn, 4=enum_var, 5=builtin */
    int32_t  target_ty;    /* for EXPR_CAST, EXPR_SIZEOF, EXPR_STRUCT_LIT */
    int32_t  op;           /* UnaryOp or BinOp */
    int32_t  lhs;
    int32_t  rhs;
    int32_t  third;        /* ternary else / slice hi / if else_stmt */
    uint32_t list_start;   /* idx_pool / sinit / arms start */
    uint32_t list_count;
    uint32_t aux_start;    /* second list (e.g. chain cmp ops) */
    int32_t  cond_init_stmt; /* for EXPR_IF with init binding */
    uint8_t  branch_hint;  /* 0=none, 1=cold, 2=hot */
} Expr;

/* ---------------- AST Statements ---------------- */

typedef enum {
    STMT_BLOCK = 1,
    STMT_VAR,      /* x := expr or x: T := expr */
    STMT_CONST,    /* const X := expr */
    STMT_ASSIGN,   /* lhs = rhs or lhs += rhs */
    STMT_EXPR,
    STMT_IF,
    STMT_WHILE,
    STMT_FOR,
    STMT_SWITCH,
    STMT_RETURN,
    STMT_STOP,
    STMT_NEXT
} StmtKind;

typedef struct {
    StmtKind kind;
    uint32_t line;
    uint32_t col;
    StrRef   name;         /* var/const name, or loop label, or stop/next label */
    int32_t  decl_ty;      /* -1 if inferred */
    int32_t  resolved_ty;
    int32_t  local_id;     /* resolved local variable slot */
    int32_t  assign_op;    /* 0 for '=', or BinOp for compound assign */
    int32_t  lhs;          /* assign target / for start / if cond */
    int32_t  rhs;          /* init / assign rhs / for end / return expr / switch scrutinee */
    int32_t  body;         /* then_stmt / loop body */
    int32_t  else_body;    /* else_stmt (-1 if none) */
    int32_t  cond_init;    /* STMT_VAR for `if (n := f()) > 0` (-1 if none) */
    int32_t  tail_expr;    /* for STMT_BLOCK: implicit tail expr (-1 if none) */
    uint32_t list_start;   /* STMT_BLOCK stmt list, or STMT_SWITCH arms */
    uint32_t list_count;
    uint8_t  branch_hint;  /* 0=none, 1=cold, 2=hot */
    uint8_t  has_semi;
    uint8_t  has_const_int;
    int64_t  const_ival;
    int32_t  loop_id;      /* assigned for loops / stop / next */
    int32_t  for_var_id;   /* local_id of loop induction var */
} Stmt;

/* ---------------- Symbols & Verification State ---------------- */

typedef struct {
    StrRef   name;
    int32_t  ty;
    uint32_t scope_depth;
    uint8_t  is_const;
    uint8_t  is_param;
    uint8_t  is_mut_param;
    uint8_t  pass_by_ptr; /* 1 for mut non-slice param */
    uint8_t  has_const_int;
    int64_t  const_ival;
    uint32_t c_id;
} LocalVar;

typedef struct {
    int32_t local_id;
    uint8_t has_lo;
    uint8_t has_hi;
    int64_t lo;
    int64_t hi;
    uint32_t scope_depth;
} VarBound;

typedef struct {
    StrRef   label;
    int32_t  loop_id;
    uint8_t  used_break_label;
    uint8_t  used_cont_label;
} LoopCtx;

/* ---------------- Global Zero-Heap Compiler Arena ---------------- */

typedef struct {
    const char *filename;
    char        src[MAX_SRC];
    uint32_t    src_len;

    char        str_pool[MAX_STR_POOL];
    uint32_t    str_pool_len;

    Token       toks[MAX_TOKS];
    uint32_t    tok_count;
    uint32_t    pos;
    uint32_t    paren_depth;
    uint8_t     no_struct_lit;

    Type        types[MAX_TYPES];
    uint32_t    type_count;
    int32_t     ty_void;
    int32_t     ty_bool;
    int32_t     ty_untyped_int;
    int32_t     ty_untyped_float;
    int32_t     ty_f32;
    int32_t     ty_f64;
    int32_t     ty_cstr;
    int32_t     ty_never;
    int32_t     ty_uint[65]; /* 1..64 */
    int32_t     ty_sint[65]; /* 1..64 */
    uint8_t     uses_stdio;

    StructDef   structs[MAX_STRUCTS];
    uint32_t    struct_count;
    FieldDef    fields[MAX_FIELDS];
    uint32_t    field_count;

    EnumDef     enums[MAX_ENUMS];
    uint32_t    enum_count;
    EnumVar     evars[MAX_EVARS];
    uint32_t    evar_count;

    ConstDef    consts[MAX_CONSTS];
    uint32_t    const_count;

    FnDef       fns[MAX_FNS];
    uint32_t    fn_count;
    ParamDef    params[MAX_PARAMS];
    uint32_t    param_count;

    StrRef      cimports[MAX_CIMPORTS];
    uint32_t    cimport_count;

    Expr        exprs[MAX_EXPRS];
    uint32_t    expr_count;
    Stmt        stmts[MAX_STMTS];
    uint32_t    stmt_count;
    uint32_t    idx_pool[MAX_IDX_POOL];
    uint32_t    idx_count;
    SwitchArm   arms[MAX_ARMS];
    uint32_t    arm_count;
    StructInitField sinit[MAX_SINIT];
    uint32_t    sinit_count;

    LocalVar    locals[MAX_LOCALS];
    uint32_t    local_count;
    uint32_t    active_locals;
    uint32_t    scope_depth;
    uint32_t    next_cid;

    VarBound    facts[MAX_FACTS];
    uint32_t    fact_count;

    LoopCtx     loops[MAX_LOOPS];
    uint32_t    loop_depth;
    int32_t     next_loop_id;
    uint8_t     loop_break_used[1024];
    uint8_t     loop_cont_used[1024];

    int32_t     cur_fn;
    uint32_t    tmp_counter;

    char        out_buf[MAX_OUT];
    uint32_t    out_len;
    uint32_t    indent;

    uint32_t    err_count;
    uint8_t     had_fatal;
} Compiler;

static Compiler G;

/* ---------------- String & Error Utilities ---------------- */

static const char *str_ptr(StrRef s) {
    return s.in_pool ? (G.str_pool + s.off) : (G.src + s.off);
}

static bool str_eq(StrRef a, StrRef b) {
    if (a.len != b.len) return false;
    if (a.len == 0) return true;
    return memcmp(str_ptr(a), str_ptr(b), a.len) == 0;
}

static bool str_eq_c(StrRef a, const char *cstr) {
    size_t n = strlen(cstr);
    if (a.len != (uint32_t)n) return false;
    if (n == 0) return true;
    return memcmp(str_ptr(a), cstr, n) == 0;
}

static StrRef pool_push(const char *s, uint32_t len) {
    StrRef r = {0, 0, 1};
    if (G.str_pool_len + len + 1u > MAX_STR_POOL) {
        fprintf(stderr, "zc-native: error[E9001]: string arena exhausted\n");
        G.err_count++;
        G.had_fatal = 1;
        return r;
    }
    r.off = G.str_pool_len;
    r.len = len;
    r.in_pool = 1;
    if (len > 0) {
        memcpy(G.str_pool + r.off, s, len);
    }
    G.str_pool[r.off + len] = '\0';
    G.str_pool_len += len + 1u;
    return r;
}

static StrRef pool_printf(const char *fmt, ...) {
    StrRef r = {0, 0, 1};
    if (G.str_pool_len >= MAX_STR_POOL) {
        fprintf(stderr, "zc-native: error[E9001]: string arena exhausted\n");
        G.err_count++;
        G.had_fatal = 1;
        return r;
    }
    uint32_t avail = MAX_STR_POOL - G.str_pool_len;
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(G.str_pool + G.str_pool_len, avail, fmt, ap);
    va_end(ap);
    if (n < 0) n = 0;
    if ((uint32_t)n >= avail) {
        fprintf(stderr, "zc-native: error[E9001]: string arena exhausted\n");
        G.err_count++;
        G.had_fatal = 1;
        return r;
    }
    r.off = G.str_pool_len;
    r.len = (uint32_t)n;
    r.in_pool = 1;
    G.str_pool_len += (uint32_t)n + 1u;
    return r;
}

/* Overflow-safe int64 arithmetic helpers (zero UB in compiler const-folding) */
static bool safe_i64_neg(int64_t a, int64_t *out) {
    if (a == INT64_MIN) return false;
    *out = -a;
    return true;
}

static bool safe_i64_add(int64_t a, int64_t b, int64_t *out) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) return false;
    *out = a + b;
    return true;
}

static bool safe_i64_sub(int64_t a, int64_t b, int64_t *out) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) return false;
    *out = a - b;
    return true;
}

static bool safe_i64_mul(int64_t a, int64_t b, int64_t *out) {
    if (a == 0 || b == 0) { *out = 0; return true; }
    if (a == INT64_MIN || b == INT64_MIN) {
        if ((a == INT64_MIN && b == 1) || (b == INT64_MIN && a == 1)) { *out = INT64_MIN; return true; }
        return false;
    }
    int64_t aa = (a < 0) ? -a : a;
    int64_t bb = (b < 0) ? -b : b;
    if (aa > INT64_MAX / bb) return false;
    *out = a * b;
    return true;
}

static bool safe_i64_div(int64_t a, int64_t b, int64_t *out) {
    if (b == 0 || (a == INT64_MIN && b == -1)) return false;
    *out = a / b;
    return true;
}

static bool safe_i64_mod(int64_t a, int64_t b, int64_t *out) {
    if (b == 0 || (a == INT64_MIN && b == -1)) return false;
    *out = a % b;
    return true;
}

static void diag_err(const char *code, uint32_t line, uint32_t col,
                     const char *hint, const char *fmt, ...) {
    G.err_count++;
    if (G.err_count > 32u) return;
    fprintf(stderr, "%s:%u:%u: error[%s]: ",
            G.filename ? G.filename : "<input>", line, col, code);
    va_list ap;
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fprintf(stderr, "\n");
    if (hint && hint[0] != '\0') {
        fprintf(stderr, "  hint: %s\n", hint);
    }
}

/* ---------------- Type System Initialization ---------------- */

static int32_t alloc_type(Type t) {
    if (G.type_count >= MAX_TYPES) {
        diag_err("E9002", 0, 0, NULL, "type arena exhausted");
        G.had_fatal = 1;
        return 0;
    }
    int32_t id = (int32_t)G.type_count++;
    G.types[id] = t;
    return id;
}

static void init_builtin_types(void) {
    Type inv = {TY_INVALID, 0, 0, -1, 0, -1};
    (void)alloc_type(inv); /* index 0 = TY_INVALID */

    Type t;
    memset(&t, 0, sizeof(t)); t.elem_ty = -1; t.def_id = -1;
    t.kind = TY_VOID;          G.ty_void = alloc_type(t);
    t.kind = TY_BOOL;          G.ty_bool = alloc_type(t);
    t.kind = TY_UNTYPED_INT;   G.ty_untyped_int = alloc_type(t);
    t.kind = TY_UNTYPED_FLOAT; G.ty_untyped_float = alloc_type(t);
    t.kind = TY_F32;           G.ty_f32 = alloc_type(t);
    t.kind = TY_F64;           G.ty_f64 = alloc_type(t);
    t.kind = TY_CSTR;          G.ty_cstr = alloc_type(t);
    t.kind = TY_NEVER;         G.ty_never = alloc_type(t);

    for (uint16_t w = 1u; w <= 64u; ++w) {
        t.kind = TY_UINT; t.bits = w;
        G.ty_uint[w] = alloc_type(t);
        t.kind = TY_SINT; t.bits = w;
        G.ty_sint[w] = alloc_type(t);
    }
}

static int32_t make_array_type(int32_t elem_ty, uint64_t len) {
    for (uint32_t i = 1u; i < G.type_count; ++i) {
        if (G.types[i].kind == TY_ARRAY &&
            G.types[i].elem_ty == elem_ty &&
            G.types[i].arr_len == len) {
            return (int32_t)i;
        }
    }
    Type t = {TY_ARRAY, 0, 0, elem_ty, len, -1};
    return alloc_type(t);
}

static int32_t make_slice_type(int32_t elem_ty, uint8_t is_const) {
    for (uint32_t i = 1u; i < G.type_count; ++i) {
        if (G.types[i].kind == TY_SLICE &&
            G.types[i].elem_ty == elem_ty &&
            G.types[i].is_const == is_const) {
            return (int32_t)i;
        }
    }
    Type t = {TY_SLICE, 0, is_const, elem_ty, 0, -1};
    return alloc_type(t);
}

static bool ty_is_int(int32_t tid) {
    if (tid <= 0) return false;
    TypeKind k = G.types[tid].kind;
    return k == TY_UINT || k == TY_SINT || k == TY_UNTYPED_INT;
}

static bool ty_is_concrete_int(int32_t tid) {
    if (tid <= 0) return false;
    TypeKind k = G.types[tid].kind;
    return k == TY_UINT || k == TY_SINT;
}

static bool ty_is_float(int32_t tid) {
    if (tid <= 0) return false;
    TypeKind k = G.types[tid].kind;
    return k == TY_F32 || k == TY_F64 || k == TY_UNTYPED_FLOAT;
}

static bool ty_is_numeric(int32_t tid) {
    return ty_is_int(tid) || ty_is_float(tid);
}

static bool ty_is_unsigned(int32_t tid) {
    return tid > 0 && G.types[tid].kind == TY_UINT;
}

static bool ty_is_signed(int32_t tid) {
    return tid > 0 && (G.types[tid].kind == TY_SINT || G.types[tid].kind == TY_UNTYPED_INT);
}

static int32_t ty_concretize(int32_t tid) {
    if (tid == G.ty_untyped_int) return G.ty_sint[64];
    if (tid == G.ty_untyped_float) return G.ty_f64;
    return tid;
}

static uint32_t ty_storage_bits(int32_t tid) {
    if (tid <= 0) return 8u;
    const Type *t = &G.types[tid];
    switch (t->kind) {
    case TY_BOOL: return 1u;
    case TY_UINT:
    case TY_SINT: return t->bits;
    case TY_F32:  return 32u;
    case TY_F64:  return 64u;
    case TY_ENUM: return 32u;
    case TY_STRUCT:
        if (t->def_id >= 0 && G.structs[t->def_id].layout == LAYOUT_PACKED) {
            return G.structs[t->def_id].total_bits;
        }
        return G.structs[t->def_id].byte_size * 8u;
    default: return 64u;
    }
}

static void ty_size_align(int32_t tid, uint32_t *out_size, uint32_t *out_align) {
    if (tid <= 0) { *out_size = 1u; *out_align = 1u; return; }
    const Type *t = &G.types[tid];
    switch (t->kind) {
    case TY_BOOL:
        *out_size = 1u; *out_align = 1u; return;
    case TY_UINT:
    case TY_SINT:
        if (t->bits <= 8u)       { *out_size = 1u; *out_align = 1u; }
        else if (t->bits <= 16u) { *out_size = 2u; *out_align = 2u; }
        else if (t->bits <= 32u) { *out_size = 4u; *out_align = 4u; }
        else                     { *out_size = 8u; *out_align = 8u; }
        return;
    case TY_UNTYPED_INT:
    case TY_UNTYPED_FLOAT:
    case TY_F64:
        *out_size = 8u; *out_align = 8u; return;
    case TY_F32:
    case TY_ENUM:
        *out_size = 4u; *out_align = 4u; return;
    case TY_SLICE:
        *out_size = 16u; *out_align = 8u; return;
    case TY_CSTR:
        *out_size = 8u; *out_align = 8u; return;
    case TY_ARRAY: {
        uint32_t es = 1u, ea = 1u;
        ty_size_align(t->elem_ty, &es, &ea);
        *out_size = (uint32_t)(es * t->arr_len);
        *out_align = ea;
        return;
    }
    case TY_STRUCT:
        if (t->def_id >= 0) {
            *out_size = G.structs[t->def_id].byte_size;
            *out_align = G.structs[t->def_id].byte_align;
            return;
        }
        *out_size = 1u; *out_align = 1u; return;
    default:
        *out_size = 1u; *out_align = 1u; return;
    }
}

/* =========================================================================
 * LEXER
 * ========================================================================= */

static bool is_ident_start(unsigned char c) {
    return isalpha(c) || c == '_';
}

static bool is_ident_cont(unsigned char c) {
    return isalnum(c) || c == '_';
}

static bool parse_int_type_suffix(const char *s, uint32_t len,
                                  uint8_t *out_signed, int16_t *out_bits) {
    if (len < 2u || len > 3u) return false;
    if (s[0] != 'u' && s[0] != 'i') return false;
    if (s[1] < '1' || s[1] > '9') return false;
    uint32_t w = (uint32_t)(s[1] - '0');
    if (len == 3u) {
        if (s[2] < '0' || s[2] > '9') return false;
        w = w * 10u + (uint32_t)(s[2] - '0');
    }
    if (w < 1u || w > 64u) return false;
    *out_signed = (s[0] == 'i') ? 1u : 0u;
    *out_bits = (int16_t)w;
    return true;
}

static TokKind classify_keyword(StrRef s) {
    if (str_eq_c(s, "fn"))      return TOK_KW_FN;
    if (str_eq_c(s, "struct"))  return TOK_KW_STRUCT;
    if (str_eq_c(s, "packed"))  return TOK_KW_PACKED;
    if (str_eq_c(s, "extern"))  return TOK_KW_EXTERN;
    if (str_eq_c(s, "enum"))    return TOK_KW_ENUM;
    if (str_eq_c(s, "const"))   return TOK_KW_CONST;
    if (str_eq_c(s, "mut"))     return TOK_KW_MUT;
    if (str_eq_c(s, "if"))      return TOK_KW_IF;
    if (str_eq_c(s, "cold"))    return TOK_KW_COLD;
    if (str_eq_c(s, "hot"))     return TOK_KW_HOT;
    if (str_eq_c(s, "else"))    return TOK_KW_ELSE;
    if (str_eq_c(s, "while"))   return TOK_KW_WHILE;
    if (str_eq_c(s, "for"))     return TOK_KW_FOR;
    if (str_eq_c(s, "in"))      return TOK_KW_IN;
    if (str_eq_c(s, "switch"))  return TOK_KW_SWITCH;
    if (str_eq_c(s, "stop"))    return TOK_KW_STOP;
    if (str_eq_c(s, "next"))    return TOK_KW_NEXT;
    if (str_eq_c(s, "return"))  return TOK_KW_RETURN;
    if (str_eq_c(s, "and"))     return TOK_KW_AND;
    if (str_eq_c(s, "or"))      return TOK_KW_OR;
    if (str_eq_c(s, "not"))     return TOK_KW_NOT;
    if (str_eq_c(s, "true"))    return TOK_KW_TRUE;
    if (str_eq_c(s, "false"))   return TOK_KW_FALSE;
    if (str_eq_c(s, "pub"))     return TOK_KW_PUB;
    if (str_eq_c(s, "cimport")) return TOK_KW_CIMPORT;
    if (str_eq_c(s, "import"))  return TOK_KW_IMPORT;
    if (str_eq_c(s, "as"))      return TOK_KW_AS;
    if (str_eq_c(s, "bool"))    return TOK_KW_BOOL;
    if (str_eq_c(s, "void"))    return TOK_KW_VOID;
    if (str_eq_c(s, "f32"))     return TOK_KW_F32;
    if (str_eq_c(s, "f64"))     return TOK_KW_F64;
    return TOK_IDENT;
}

static bool push_tok(Token t) {
    if (G.tok_count >= MAX_TOKS) {
        diag_err("E9003", t.line, t.col, NULL, "token arena exhausted");
        G.had_fatal = 1;
        return false;
    }
    G.toks[G.tok_count++] = t;
    return true;
}

static int hex_val(unsigned char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
    return -1;
}

static bool lex_source(void) {
    uint32_t i = 0u;
    uint32_t line = 1u;
    uint32_t col = 1u;
    const uint32_t n = G.src_len;
    const char *s = G.src;

    while (i < n && !G.had_fatal) {
        unsigned char c = (unsigned char)s[i];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\v' || c == '\f') {
            i++; col++;
            continue;
        }
        if (c == '\n') {
            i++; line++; col = 1u;
            continue;
        }
        /* Line comment */
        if (c == '/' && i + 1u < n && s[i + 1u] == '/') {
            i += 2u; col += 2u;
            while (i < n && s[i] != '\n') { i++; col++; }
            continue;
        }
        /* Block comment (supports nesting) */
        if (c == '/' && i + 1u < n && s[i + 1u] == '*') {
            uint32_t sline = line, scol = col;
            uint32_t depth = 1u;
            i += 2u; col += 2u;
            while (i < n && depth > 0u) {
                if (s[i] == '/' && i + 1u < n && s[i + 1u] == '*') {
                    depth++; i += 2u; col += 2u;
                } else if (s[i] == '*' && i + 1u < n && s[i + 1u] == '/') {
                    depth--; i += 2u; col += 2u;
                } else if (s[i] == '\n') {
                    i++; line++; col = 1u;
                } else {
                    i++; col++;
                }
            }
            if (depth > 0u) {
                diag_err("E1001", sline, scol, "close the block comment with `*/`",
                         "unterminated block comment");
                return false;
            }
            continue;
        }

        uint32_t sline = line, scol = col;
        uint32_t start = i;

        /* String literal */
        if (c == '"') {
            i++; col++;
            while (i < n && s[i] != '"') {
                if (s[i] == '\\' && i + 1u < n) {
                    i += 2u; col += 2u;
                } else if (s[i] == '\n') {
                    diag_err("E1002", sline, scol, NULL, "unterminated string literal");
                    return false;
                } else {
                    i++; col++;
                }
            }
            if (i >= n) {
                diag_err("E1002", sline, scol, NULL, "unterminated string literal");
                return false;
            }
            i++; col++;
            Token t;
            memset(&t, 0, sizeof(t));
            t.kind = TOK_STR;
            t.text.off = start + 1u;
            t.text.len = (i - start) - 2u;
            t.line = sline; t.col = scol;
            if (!push_tok(t)) return false;
            continue;
        }

        /* Identifier or keyword */
        if (is_ident_start(c)) {
            while (i < n && is_ident_cont((unsigned char)s[i])) { i++; col++; }
            StrRef ref = {start, i - start, 0};
            Token t;
            memset(&t, 0, sizeof(t));
            t.kind = classify_keyword(ref);
            t.text = ref;
            t.line = sline; t.col = scol;
            if (!push_tok(t)) return false;
            continue;
        }

        /* Number literal */
        if (isdigit(c)) {
            uint64_t val = 0ULL;
            bool is_float = false;
            uint32_t base = 10u;

            if (c == '0' && i + 1u < n &&
                (s[i + 1u] == 'x' || s[i + 1u] == 'X' ||
                 s[i + 1u] == 'b' || s[i + 1u] == 'B' ||
                 s[i + 1u] == 'o' || s[i + 1u] == 'O')) {
                char pfx = s[i + 1u];
                if (pfx == 'x' || pfx == 'X') base = 16u;
                else if (pfx == 'b' || pfx == 'B') base = 2u;
                else base = 8u;
                i += 2u; col += 2u;
                uint32_t digits = 0u;
                while (i < n) {
                    unsigned char d = (unsigned char)s[i];
                    if (d == '_') { i++; col++; continue; }
                    int hv = hex_val(d);
                    if (hv < 0 || (uint32_t)hv >= base) break;
                    val = val * base + (uint64_t)hv;
                    digits++;
                    i++; col++;
                }
                if (digits == 0u) {
                    diag_err("E1003", sline, scol, NULL, "expected digits after radix prefix");
                    return false;
                }
            } else {
                /* Reject C-style leading-zero octal like 010 or 0755 */
                if (c == '0' && i + 1u < n && (isdigit((unsigned char)s[i + 1u]) || s[i + 1u] == '_')) {
                    /* Peek past digits/underscores: if not a float (`.` or `e`/`E`), reject */
                    uint32_t j = i + 1u;
                    while (j < n && (isdigit((unsigned char)s[j]) || s[j] == '_')) j++;
                    bool looks_float = (j < n && ((s[j] == '.' && (j + 1u >= n || s[j + 1u] != '.')) ||
                                                  s[j] == 'e' || s[j] == 'E'));
                    if (!looks_float) {
                        diag_err("E1003", sline, scol,
                                 "use explicit `0o...` for octal literals or remove the leading zero",
                                 "C-style leading-zero octal literal is forbidden in ZC");
                        return false;
                    }
                }
                while (i < n && (isdigit((unsigned char)s[i]) || s[i] == '_')) {
                    if (s[i] != '_') {
                        val = val * 10ULL + (uint64_t)(s[i] - '0');
                    }
                    i++; col++;
                }
                /* Fractional part (make sure not `..` range operator!) */
                if (i < n && s[i] == '.' && !(i + 1u < n && s[i + 1u] == '.')) {
                    is_float = true;
                    i++; col++;
                    while (i < n && (isdigit((unsigned char)s[i]) || s[i] == '_')) { i++; col++; }
                }
                /* Exponent part */
                if (i < n && (s[i] == 'e' || s[i] == 'E')) {
                    is_float = true;
                    i++; col++;
                    if (i < n && (s[i] == '+' || s[i] == '-')) { i++; col++; }
                    while (i < n && (isdigit((unsigned char)s[i]) || s[i] == '_')) { i++; col++; }
                }
            }

            uint32_t num_end = i;
            /* Optional type suffix */
            int16_t suf_bits = 0;
            uint8_t suf_signed = 0;
            uint8_t suf_float = 0;
            if (i < n && is_ident_start((unsigned char)s[i])) {
                uint32_t ss = i;
                while (i < n && is_ident_cont((unsigned char)s[i])) { i++; col++; }
                uint32_t slen = i - ss;
                if (slen == 3u && memcmp(s + ss, "f32", 3) == 0) {
                    is_float = true; suf_float = 1u; suf_bits = 32;
                } else if (slen == 3u && memcmp(s + ss, "f64", 3) == 0) {
                    is_float = true; suf_float = 1u; suf_bits = 64;
                } else if (!is_float && parse_int_type_suffix(s + ss, slen, &suf_signed, &suf_bits)) {
                    /* valid u1..u64 / i1..i64 */
                } else {
                    diag_err("E1003", sline, scol,
                             "valid suffixes are `u1`..`u64`, `i1`..`i64`, `f32`, `f64`",
                             "invalid numeric literal suffix `%.*s`", (int)slen, s + ss);
                    return false;
                }
            }

            Token t;
            memset(&t, 0, sizeof(t));
            t.text.off = start;
            t.text.len = i - start;
            t.line = sline; t.col = scol;
            t.suffix_bits = suf_bits;
            t.suffix_signed = suf_signed;
            t.suffix_float = suf_float;

            if (is_float) {
                char fbuf[128];
                uint32_t fl = 0u;
                for (uint32_t k = start; k < num_end && fl + 1u < sizeof(fbuf); ++k) {
                    if (s[k] != '_') fbuf[fl++] = s[k];
                }
                fbuf[fl] = '\0';
                t.kind = TOK_FLOAT;
                t.fval = strtod(fbuf, NULL);
            } else {
                t.kind = TOK_INT;
                t.ival = val;
            }
            if (!push_tok(t)) return false;
            continue;
        }

        /* 3-char operators */
        TokKind ok = TOK_EOF;
        uint32_t adv = 0u;
        if (i + 2u < n) {
            if (s[i] == '<' && s[i + 1u] == '<' && s[i + 2u] == '=') { ok = TOK_SHL_EQ; adv = 3u; }
            else if (s[i] == '>' && s[i + 1u] == '>' && s[i + 2u] == '=') { ok = TOK_SHR_EQ; adv = 3u; }
        }
        /* 2-char operators */
        if (adv == 0u && i + 1u < n) {
            char c0 = s[i], c1 = s[i + 1u];
            if      (c0 == ':' && c1 == '=') { ok = TOK_COLON_EQ;   adv = 2u; }
            else if (c0 == '=' && c1 == '>') { ok = TOK_FAT_ARROW;  adv = 2u; }
            else if (c0 == '-' && c1 == '>') { ok = TOK_ARROW;      adv = 2u; }
            else if (c0 == '.' && c1 == '.') { ok = TOK_DOT_DOT;    adv = 2u; }
            else if (c0 == '=' && c1 == '=') { ok = TOK_EQ_EQ;      adv = 2u; }
            else if (c0 == '!' && c1 == '=') { ok = TOK_BANG_EQ;    adv = 2u; }
            else if (c0 == '<' && c1 == '=') { ok = TOK_LT_EQ;      adv = 2u; }
            else if (c0 == '>' && c1 == '=') { ok = TOK_GT_EQ;      adv = 2u; }
            else if (c0 == '+' && c1 == '%') { ok = TOK_PLUS_PCT;   adv = 2u; }
            else if (c0 == '-' && c1 == '%') { ok = TOK_MINUS_PCT;  adv = 2u; }
            else if (c0 == '*' && c1 == '%') { ok = TOK_STAR_PCT;   adv = 2u; }
            else if (c0 == '+' && c1 == '|') { ok = TOK_PLUS_PIPE;  adv = 2u; }
            else if (c0 == '-' && c1 == '|') { ok = TOK_MINUS_PIPE; adv = 2u; }
            else if (c0 == '<' && c1 == '<') { ok = TOK_SHL;        adv = 2u; }
            else if (c0 == '>' && c1 == '>') { ok = TOK_SHR;        adv = 2u; }
            else if (c0 == '+' && c1 == '=') { ok = TOK_PLUS_EQ;    adv = 2u; }
            else if (c0 == '-' && c1 == '=') { ok = TOK_MINUS_EQ;   adv = 2u; }
            else if (c0 == '*' && c1 == '=') { ok = TOK_STAR_EQ;    adv = 2u; }
            else if (c0 == '/' && c1 == '=') { ok = TOK_SLASH_EQ;   adv = 2u; }
            else if (c0 == '%' && c1 == '=') { ok = TOK_PCT_EQ;     adv = 2u; }
            else if (c0 == '&' && c1 == '=') { ok = TOK_AMP_EQ;     adv = 2u; }
            else if (c0 == '|' && c1 == '=') { ok = TOK_PIPE_EQ;    adv = 2u; }
            else if (c0 == '^' && c1 == '=') { ok = TOK_CARET_EQ;   adv = 2u; }
            else if (c0 == '&' && c1 == '&') {
                diag_err("E1004", sline, scol, "use keyword `and` instead of `&&`",
                         "unexpected `&&` operator in ZC 1.0");
                return false;
            } else if (c0 == '|' && c1 == '|') {
                diag_err("E1004", sline, scol, "use keyword `or` instead of `||`",
                         "unexpected `||` operator in ZC 1.0");
                return false;
            }
        }
        /* 1-char operators */
        if (adv == 0u) {
            adv = 1u;
            switch (c) {
            case '+': ok = TOK_PLUS;     break;
            case '-': ok = TOK_MINUS;    break;
            case '*': ok = TOK_STAR;     break;
            case '/': ok = TOK_SLASH;    break;
            case '%': ok = TOK_PCT;      break;
            case '&': ok = TOK_AMP;      break;
            case '|': ok = TOK_PIPE;     break;
            case '^': ok = TOK_CARET;    break;
            case '~': ok = TOK_TILDE;    break;
            case '!': ok = TOK_BANG;     break;
            case '?': ok = TOK_QUESTION; break;
            case '=': ok = TOK_EQ;       break;
            case '<': ok = TOK_LT;       break;
            case '>': ok = TOK_GT;       break;
            case '(': ok = TOK_LPAREN;   break;
            case ')': ok = TOK_RPAREN;   break;
            case '{': ok = TOK_LBRACE;   break;
            case '}': ok = TOK_RBRACE;   break;
            case '[': ok = TOK_LBRACKET; break;
            case ']': ok = TOK_RBRACKET; break;
            case ',': ok = TOK_COMMA;    break;
            case ':': ok = TOK_COLON;    break;
            case ';': ok = TOK_SEMI;     break;
            case '.': ok = TOK_DOT;      break;
            default:
                diag_err("E1004", sline, scol, NULL,
                         "unexpected character `%c` (0x%02x)", (char)c, (unsigned)c);
                return false;
            }
        }

        Token t;
        memset(&t, 0, sizeof(t));
        t.kind = ok;
        t.text.off = start;
        t.text.len = adv;
        t.line = sline; t.col = scol;
        i += adv; col += adv;
        if (!push_tok(t)) return false;
    }

    Token eof;
    memset(&eof, 0, sizeof(eof));
    eof.kind = TOK_EOF;
    eof.line = line;
    eof.col = col;
    return push_tok(eof);
}

/* =========================================================================
 * AST ALLOCATORS & PARSER
 * ========================================================================= */

static int32_t alloc_expr(ExprKind kind, uint32_t line, uint32_t col) {
    if (G.expr_count >= MAX_EXPRS) {
        diag_err("E9004", line, col, NULL, "expression arena exhausted");
        G.had_fatal = 1;
        return 0;
    }
    int32_t id = (int32_t)G.expr_count++;
    memset(&G.exprs[id], 0, sizeof(Expr));
    G.exprs[id].kind = kind;
    G.exprs[id].line = line;
    G.exprs[id].col = col;
    G.exprs[id].sym_id = -1;
    G.exprs[id].target_ty = -1;
    G.exprs[id].lhs = -1;
    G.exprs[id].rhs = -1;
    G.exprs[id].third = -1;
    G.exprs[id].cond_init_stmt = -1;
    return id;
}

static int32_t alloc_stmt(StmtKind kind, uint32_t line, uint32_t col) {
    if (G.stmt_count >= MAX_STMTS) {
        diag_err("E9005", line, col, NULL, "statement arena exhausted");
        G.had_fatal = 1;
        return 0;
    }
    int32_t id = (int32_t)G.stmt_count++;
    memset(&G.stmts[id], 0, sizeof(Stmt));
    G.stmts[id].kind = kind;
    G.stmts[id].line = line;
    G.stmts[id].col = col;
    G.stmts[id].decl_ty = -1;
    G.stmts[id].local_id = -1;
    G.stmts[id].lhs = -1;
    G.stmts[id].rhs = -1;
    G.stmts[id].body = -1;
    G.stmts[id].else_body = -1;
    G.stmts[id].cond_init = -1;
    G.stmts[id].tail_expr = -1;
    G.stmts[id].loop_id = -1;
    G.stmts[id].for_var_id = -1;
    return id;
}

static uint32_t push_idx_list(const uint32_t *items, uint32_t count) {
    if (count == 0u) return G.idx_count;
    if (G.idx_count + count > MAX_IDX_POOL) {
        diag_err("E9006", 0, 0, NULL, "index pool arena exhausted");
        G.had_fatal = 1;
        return 0u;
    }
    uint32_t start = G.idx_count;
    memcpy(G.idx_pool + start, items, count * sizeof(uint32_t));
    G.idx_count += count;
    return start;
}

static const Token *cur_tok(void) {
    return &G.toks[G.pos];
}

static const Token *peek_tok(uint32_t off) {
    uint32_t idx = G.pos + off;
    if (idx >= G.tok_count) idx = G.tok_count - 1u;
    return &G.toks[idx];
}

static bool at_tok(TokKind k) {
    return cur_tok()->kind == k;
}

static const Token *advance_tok(void) {
    const Token *t = &G.toks[G.pos];
    if (G.pos + 1u < G.tok_count) G.pos++;
    return t;
}

static bool newline_before_cur(void) {
    if (G.pos == 0u) return false;
    return G.toks[G.pos].line > G.toks[G.pos - 1u].line;
}

static bool expect_tok(TokKind k, const char *what) {
    if (at_tok(k)) {
        advance_tok();
        return true;
    }
    const Token *t = cur_tok();
    diag_err("E1005", t->line, t->col, NULL,
             "expected %s, found `%.*s`", what, (int)t->text.len,
             t->text.len ? str_ptr(t->text) : "EOF");
    return false;
}

static int32_t find_struct_by_name(StrRef name) {
    for (uint32_t i = 0u; i < G.struct_count; ++i) {
        if (str_eq(G.structs[i].name, name)) return (int32_t)i;
    }
    return -1;
}

static int32_t find_enum_by_name(StrRef name) {
    for (uint32_t i = 0u; i < G.enum_count; ++i) {
        if (str_eq(G.enums[i].name, name)) return (int32_t)i;
    }
    return -1;
}

static int32_t find_const_by_name(StrRef name) {
    for (uint32_t i = 0u; i < G.const_count; ++i) {
        if (str_eq(G.consts[i].name, name)) return (int32_t)i;
    }
    return -1;
}

static int32_t find_fn_by_name(StrRef name) {
    for (uint32_t i = 0u; i < G.fn_count; ++i) {
        if (str_eq(G.fns[i].name, name)) return (int32_t)i;
    }
    return -1;
}

static int32_t parse_primitive_type_token(const Token *t) {
    if (t->kind == TOK_KW_BOOL) return G.ty_bool;
    if (t->kind == TOK_KW_VOID) return G.ty_void;
    if (t->kind == TOK_KW_F32)  return G.ty_f32;
    if (t->kind == TOK_KW_F64)  return G.ty_f64;
    if (t->kind == TOK_IDENT) {
        uint8_t is_signed = 0;
        int16_t bits = 0;
        if (parse_int_type_suffix(str_ptr(t->text), t->text.len, &is_signed, &bits)) {
            return is_signed ? G.ty_sint[bits] : G.ty_uint[bits];
        }
        if (str_eq_c(t->text, "usize")) return G.ty_uint[64];
        if (str_eq_c(t->text, "isize")) return G.ty_sint[64];
        if (str_eq_c(t->text, "cstr"))  return G.ty_cstr;
    }
    return -1;
}

static int32_t parse_expr(void);
static int32_t parse_stmt(void);
static int32_t parse_block(void);
static bool eval_const_int_expr(int32_t eid, int64_t *out_val);

static int32_t parse_type(void) {
    uint8_t is_const_prefix = 0u;
    if (at_tok(TOK_KW_CONST)) {
        is_const_prefix = 1u;
        advance_tok();
    }

    const Token *t = cur_tok();
    int32_t base = parse_primitive_type_token(t);
    if (base > 0) {
        advance_tok();
    } else if (t->kind == TOK_IDENT) {
        int32_t sid = find_struct_by_name(t->text);
        int32_t eid = (sid < 0) ? find_enum_by_name(t->text) : -1;
        if (sid >= 0) {
            base = G.structs[sid].ty_id;
            advance_tok();
        } else if (eid >= 0) {
            base = G.enums[eid].ty_id;
            advance_tok();
        } else {
            diag_err("E2001", t->line, t->col, NULL,
                     "unknown type `%.*s`", (int)t->text.len, str_ptr(t->text));
            advance_tok();
            return 0;
        }
    } else {
        diag_err("E1005", t->line, t->col, NULL,
                 "expected type name, found `%.*s`", (int)t->text.len,
                 t->text.len ? str_ptr(t->text) : "EOF");
        return 0;
    }

    /* Postfix `[N]` (fixed array) or `[]` (slice) */
    while (at_tok(TOK_LBRACKET)) {
        uint32_t bline = cur_tok()->line, bcol = cur_tok()->col;
        advance_tok();
        if (at_tok(TOK_RBRACKET)) {
            advance_tok();
            base = make_slice_type(base, is_const_prefix);
            is_const_prefix = 0u;
        } else {
            uint8_t saved_nsl = G.no_struct_lit;
            G.no_struct_lit = 0u;
            int32_t len_e = parse_expr();
            G.no_struct_lit = saved_nsl;
            expect_tok(TOK_RBRACKET, "`]` after array length");
            int64_t arr_n = 0;
            if (!eval_const_int_expr(len_e, &arr_n) || arr_n <= 0) {
                diag_err("E2002", bline, bcol,
                         "array length must be a positive compile-time constant integer",
                         "invalid fixed array length");
                arr_n = 1;
            }
            base = make_array_type(base, (uint64_t)arr_n);
        }
    }
    return base;
}

static bool is_bitwise_bop(int32_t op) {
    return op == BOP_BAND || op == BOP_BOR || op == BOP_BXOR ||
           op == BOP_SHL  || op == BOP_SHR;
}

static bool is_cmp_bop(int32_t op) {
    return op == BOP_EQ || op == BOP_NE || op == BOP_LT ||
           op == BOP_LE || op == BOP_GT || op == BOP_GE;
}

static const char *bop_str(int32_t op) {
    switch (op) {
    case BOP_ADD: return "+";   case BOP_SUB: return "-";
    case BOP_MUL: return "*";   case BOP_DIV: return "/";
    case BOP_MOD: return "%";   case BOP_WADD: return "+%";
    case BOP_WSUB: return "-%"; case BOP_WMUL: return "*%";
    case BOP_SADD: return "+|"; case BOP_SSUB: return "-|";
    case BOP_BAND: return "&";  case BOP_BOR: return "|";
    case BOP_BXOR: return "^";  case BOP_SHL: return "<<";
    case BOP_SHR: return ">>";  case BOP_EQ: return "==";
    case BOP_NE: return "!=";   case BOP_LT: return "<";
    case BOP_LE: return "<=";   case BOP_GT: return ">";
    case BOP_GE: return ">=";   case BOP_AND: return "and";
    case BOP_OR: return "or";
    default: return "?";
    }
}

static void check_bitwise_cmp_mix(int32_t op, int32_t left, int32_t right,
                                  uint32_t line, uint32_t col) {
    if (left < 0 || right < 0) return;
    int32_t sides[2] = {left, right};
    if (is_cmp_bop(op)) {
        for (int s = 0; s < 2; ++s) {
            const Expr *e = &G.exprs[sides[s]];
            if (e->kind == EXPR_BINARY && is_bitwise_bop(e->op) && !e->is_paren) {
                diag_err("E1005", line, col,
                         "parenthesize the bitwise subexpression, e.g. `(a & b) == c`",
                         "ambiguous precedence mixing bitwise `%s` with comparison `%s`; parentheses are required",
                         bop_str(e->op), bop_str(op));
            }
        }
    } else if (is_bitwise_bop(op)) {
        for (int s = 0; s < 2; ++s) {
            const Expr *e = &G.exprs[sides[s]];
            if (e->is_paren) continue;
            if (e->kind == EXPR_BINARY && is_cmp_bop(e->op)) {
                diag_err("E1005", line, col,
                         "parenthesize the bitwise subexpression, e.g. `(a & b) == c`",
                         "ambiguous precedence mixing bitwise `%s` with comparison `%s`; parentheses are required",
                         bop_str(op), bop_str(e->op));
            } else if (e->kind == EXPR_CHAIN_CMP) {
                diag_err("E1005", line, col,
                         "parenthesize the bitwise subexpression, e.g. `(a & b) == c`",
                         "ambiguous precedence mixing bitwise `%s` with comparison; parentheses are required",
                         bop_str(op));
            }
        }
    }
}

/* Parse single inline statement for `if cond => stmt` or `switch` arm */
static int32_t parse_inline_stmt(bool require_same_line, uint32_t arrow_line, bool *out_is_expr) {
    const Token *t = cur_tok();
    *out_is_expr = false;
    if (require_same_line && t->line != arrow_line) {
        diag_err("E1005", t->line, t->col,
                 "place the statement on the same line as `=>`, or use `{ ... }`",
                 "single-line `if ... =>` requires a statement on the same line");
        return -1;
    }
    if (t->kind == TOK_KW_RETURN) {
        advance_tok();
        int32_t st = alloc_stmt(STMT_RETURN, t->line, t->col);
        if (!at_tok(TOK_SEMI) && !at_tok(TOK_RBRACE) && !at_tok(TOK_COMMA) &&
            !at_tok(TOK_EOF) && !newline_before_cur()) {
            G.stmts[st].rhs = parse_expr();
        }
        return st;
    }
    if (t->kind == TOK_KW_STOP) {
        advance_tok();
        int32_t st = alloc_stmt(STMT_STOP, t->line, t->col);
        if (at_tok(TOK_IDENT) && !newline_before_cur()) {
            G.stmts[st].name = advance_tok()->text;
        }
        return st;
    }
    if (t->kind == TOK_KW_NEXT) {
        advance_tok();
        int32_t st = alloc_stmt(STMT_NEXT, t->line, t->col);
        if (at_tok(TOK_IDENT) && !newline_before_cur()) {
            G.stmts[st].name = advance_tok()->text;
        }
        return st;
    }
    int32_t e = parse_expr();
    /* Check assignment operator */
    TokKind k = cur_tok()->kind;
    if (k == TOK_EQ || k == TOK_PLUS_EQ || k == TOK_MINUS_EQ || k == TOK_STAR_EQ ||
        k == TOK_SLASH_EQ || k == TOK_PCT_EQ || k == TOK_AMP_EQ || k == TOK_PIPE_EQ ||
        k == TOK_CARET_EQ || k == TOK_SHL_EQ || k == TOK_SHR_EQ) {
        const Token *op_t = advance_tok();
        int32_t rhs = parse_expr();
        int32_t st = alloc_stmt(STMT_ASSIGN, op_t->line, op_t->col);
        G.stmts[st].lhs = e;
        G.stmts[st].rhs = rhs;
        int32_t aop = 0;
        switch (k) {
        case TOK_PLUS_EQ:  aop = BOP_ADD;  break;
        case TOK_MINUS_EQ: aop = BOP_SUB;  break;
        case TOK_STAR_EQ:  aop = BOP_MUL;  break;
        case TOK_SLASH_EQ: aop = BOP_DIV;  break;
        case TOK_PCT_EQ:   aop = BOP_MOD;  break;
        case TOK_AMP_EQ:   aop = BOP_BAND; break;
        case TOK_PIPE_EQ:  aop = BOP_BOR;  break;
        case TOK_CARET_EQ: aop = BOP_BXOR; break;
        case TOK_SHL_EQ:   aop = BOP_SHL;  break;
        case TOK_SHR_EQ:   aop = BOP_SHR;  break;
        default:           aop = 0;        break;
        }
        G.stmts[st].assign_op = aop;
        return st;
    }
    *out_is_expr = true;
    int32_t st = alloc_stmt(STMT_EXPR, G.exprs[e].line, G.exprs[e].col);
    G.stmts[st].lhs = e;
    return st;
}

static int32_t parse_switch_expr(void) {
    const Token *kw = advance_tok(); /* `switch` */
    uint8_t saved_nsl = G.no_struct_lit;
    G.no_struct_lit = 1u;
    int32_t scrut = parse_expr();
    G.no_struct_lit = saved_nsl;

    expect_tok(TOK_LBRACE, "`{` after `switch` expression");
    SwitchArm local_arms[128];
    uint32_t arm_cnt = 0u;

    while (!at_tok(TOK_RBRACE) && !at_tok(TOK_EOF) && !G.had_fatal) {
        uint32_t aline = cur_tok()->line;
        uint32_t pats[32];
        uint32_t pcnt = 0u;
        uint8_t is_wild = 0u;

        if (at_tok(TOK_IDENT) && str_eq_c(cur_tok()->text, "_")) {
            advance_tok();
            is_wild = 1u;
        } else {
            for (;;) {
                int32_t pe = parse_expr();
                if (pcnt < 32u) {
                    pats[pcnt++] = (uint32_t)pe;
                } else {
                    diag_err("E9007", aline, 1, NULL, "too many patterns in single `switch` arm (max 32)");
                }
                if (at_tok(TOK_COMMA)) { advance_tok(); continue; }
                break;
            }
        }

        expect_tok(TOK_FAT_ARROW, "`=>` in `switch` arm");
        int32_t b_stmt = -1;
        int32_t b_expr = -1;
        if (at_tok(TOK_LBRACE)) {
            b_stmt = parse_block();
        } else {
            bool is_e = false;
            b_stmt = parse_inline_stmt(false, 0u, &is_e);
            if (is_e && b_stmt >= 0) {
                b_expr = G.stmts[b_stmt].lhs;
            }
        }
        if (at_tok(TOK_COMMA) || at_tok(TOK_SEMI)) advance_tok();

        if (arm_cnt >= 128u) {
            diag_err("E9007", aline, 1, NULL, "too many arms in single `switch` (max 128)");
            G.had_fatal = 1;
            break;
        }
        SwitchArm *arm = &local_arms[arm_cnt++];
        arm->pat_start = push_idx_list(pats, pcnt);
        arm->pat_count = pcnt;
        arm->is_wild = is_wild;
        arm->body_stmt = b_stmt;
        arm->body_expr = b_expr;
        arm->line = aline;
    }
    expect_tok(TOK_RBRACE, "`}` to close `switch`");

    if (G.arm_count + arm_cnt > MAX_ARMS) {
        diag_err("E9007", kw->line, kw->col, NULL, "switch arm arena exhausted");
        G.had_fatal = 1;
        arm_cnt = 0u;
    }
    uint32_t arm_start = G.arm_count;
    if (arm_cnt > 0u) {
        memcpy(&G.arms[arm_start], local_arms, arm_cnt * sizeof(SwitchArm));
        G.arm_count += arm_cnt;
    }

    int32_t e = alloc_expr(EXPR_SWITCH, kw->line, kw->col);
    G.exprs[e].lhs = scrut;
    G.exprs[e].list_start = arm_start;
    G.exprs[e].list_count = arm_cnt;
    return e;
}

static int32_t parse_postfix_from(int32_t expr);
static int32_t parse_expr_prec(int32_t lhs_seed, int min_prec);

static void parse_cond_with_init(int32_t *out_init_stmt, int32_t *out_cond) {
    *out_init_stmt = -1;
    uint8_t saved_nsl = G.no_struct_lit;
    G.no_struct_lit = 1u;

    /* Check `(name := expr)` or `(name: Type := expr)` */
    bool is_init = false;
    if (at_tok(TOK_LPAREN) && peek_tok(1u)->kind == TOK_IDENT) {
        TokKind k2 = peek_tok(2u)->kind;
        if (k2 == TOK_COLON_EQ) {
            is_init = true;
        } else if (k2 == TOK_COLON) {
            /* Scan ahead within parens to see if `:=` follows before `)` */
            uint32_t scan = G.pos + 3u;
            uint32_t depth = 1u;
            while (scan < G.tok_count && depth > 0u) {
                TokKind sk = G.toks[scan].kind;
                if (sk == TOK_LPAREN || sk == TOK_LBRACKET) depth++;
                else if (sk == TOK_RPAREN || sk == TOK_RBRACKET) depth--;
                else if (sk == TOK_COLON_EQ && depth == 1u) { is_init = true; break; }
                scan++;
            }
        }
    }

    if (is_init) {
        advance_tok(); /* `(` */
        G.paren_depth++;
        const Token *nt = advance_tok();
        int32_t decl_ty = -1;
        if (at_tok(TOK_COLON)) {
            advance_tok();
            decl_ty = parse_type();
        }
        expect_tok(TOK_COLON_EQ, "`:=` in condition initializer");
        G.no_struct_lit = 0u;
        int32_t init_e = parse_expr();
        G.no_struct_lit = 1u;
        G.paren_depth--;
        expect_tok(TOK_RPAREN, "`)` after condition initializer");

        int32_t vst = alloc_stmt(STMT_VAR, nt->line, nt->col);
        G.stmts[vst].name = nt->text;
        G.stmts[vst].decl_ty = decl_ty;
        G.stmts[vst].rhs = init_e;
        *out_init_stmt = vst;

        int32_t id_e = alloc_expr(EXPR_IDENT, nt->line, nt->col);
        G.exprs[id_e].name = nt->text;
        id_e = parse_postfix_from(id_e);
        *out_cond = parse_expr_prec(id_e, 1);
    } else {
        *out_cond = parse_expr();
    }

    G.no_struct_lit = saved_nsl;

    /* Explicitly catch `if x = 0` C-style assignment-in-condition trap */
    if (at_tok(TOK_EQ)) {
        const Token *et = advance_tok();
        diag_err("E1005", et->line, et->col,
                 "use `==` for equality comparison or `(x := expr)` for init-binding",
                 "assignment `=` is not allowed inside a condition");
        (void)parse_expr();
    }
}

static int32_t parse_if_stmt_or_expr(uint8_t branch_hint, uint32_t sline, uint32_t scol, bool as_expr) {
    advance_tok(); /* `if` */
    int32_t cond_init = -1;
    int32_t cond = -1;
    parse_cond_with_init(&cond_init, &cond);

    int32_t then_blk = -1;
    if (at_tok(TOK_FAT_ARROW)) {
        const Token *arr = advance_tok();
        bool is_e = false;
        int32_t st = parse_inline_stmt(true, arr->line, &is_e);
        then_blk = alloc_stmt(STMT_BLOCK, arr->line, arr->col);
        if (st >= 0) {
            if (is_e && (as_expr || at_tok(TOK_KW_ELSE))) {
                G.stmts[then_blk].tail_expr = G.stmts[st].lhs;
            } else {
                uint32_t one = (uint32_t)st;
                G.stmts[then_blk].list_start = push_idx_list(&one, 1u);
                G.stmts[then_blk].list_count = 1u;
            }
        }
    } else {
        then_blk = parse_block();
    }

    int32_t else_blk = -1;
    if (at_tok(TOK_KW_ELSE)) {
        advance_tok();
        if ((at_tok(TOK_KW_COLD) && peek_tok(1u)->kind == TOK_KW_IF) ||
            (at_tok(TOK_KW_HOT) && peek_tok(1u)->kind == TOK_KW_IF) ||
            at_tok(TOK_KW_IF)) {
            uint8_t ehint = 0u;
            const Token *et = cur_tok();
            if (at_tok(TOK_KW_COLD)) { ehint = 1u; advance_tok(); }
            else if (at_tok(TOK_KW_HOT)) { ehint = 2u; advance_tok(); }
            if (as_expr) {
                int32_t nested_e = parse_if_stmt_or_expr(ehint, et->line, et->col, true);
                else_blk = alloc_stmt(STMT_BLOCK, et->line, et->col);
                G.stmts[else_blk].tail_expr = nested_e;
            } else {
                else_blk = parse_if_stmt_or_expr(ehint, et->line, et->col, false);
            }
        } else if (at_tok(TOK_FAT_ARROW)) {
            const Token *earr = advance_tok();
            bool is_e = false;
            int32_t est = parse_inline_stmt(true, earr->line, &is_e);
            else_blk = alloc_stmt(STMT_BLOCK, earr->line, earr->col);
            if (est >= 0) {
                if (is_e) {
                    G.stmts[else_blk].tail_expr = G.stmts[est].lhs;
                } else {
                    uint32_t one = (uint32_t)est;
                    G.stmts[else_blk].list_start = push_idx_list(&one, 1u);
                    G.stmts[else_blk].list_count = 1u;
                }
            }
        } else {
            else_blk = parse_block();
        }
    }

    if (as_expr) {
        int32_t e = alloc_expr(EXPR_IF, sline, scol);
        G.exprs[e].lhs = cond;
        G.exprs[e].rhs = then_blk;
        G.exprs[e].third = else_blk;
        G.exprs[e].cond_init_stmt = cond_init;
        G.exprs[e].branch_hint = branch_hint;
        return e;
    }
    int32_t st = alloc_stmt(STMT_IF, sline, scol);
    G.stmts[st].lhs = cond;
    G.stmts[st].body = then_blk;
    G.stmts[st].else_body = else_blk;
    G.stmts[st].cond_init = cond_init;
    G.stmts[st].branch_hint = branch_hint;
    return st;
}

static int32_t parse_primary(void) {
    const Token *t = cur_tok();

    if (t->kind == TOK_KW_SWITCH) {
        return parse_switch_expr();
    }
    if (t->kind == TOK_KW_COLD && peek_tok(1u)->kind == TOK_KW_IF) {
        advance_tok();
        return parse_if_stmt_or_expr(1u, t->line, t->col, true);
    }
    if (t->kind == TOK_KW_HOT && peek_tok(1u)->kind == TOK_KW_IF) {
        advance_tok();
        return parse_if_stmt_or_expr(2u, t->line, t->col, true);
    }
    if (t->kind == TOK_KW_IF) {
        return parse_if_stmt_or_expr(0u, t->line, t->col, true);
    }

    if (t->kind == TOK_INT) {
        advance_tok();
        int32_t e = alloc_expr(EXPR_INT, t->line, t->col);
        G.exprs[e].ival = t->ival;
        G.exprs[e].suffix_bits = t->suffix_bits;
        G.exprs[e].suffix_signed = t->suffix_signed;
        return e;
    }
    if (t->kind == TOK_FLOAT) {
        advance_tok();
        int32_t e = alloc_expr(EXPR_FLOAT, t->line, t->col);
        G.exprs[e].fval = t->fval;
        G.exprs[e].suffix_bits = t->suffix_bits;
        G.exprs[e].suffix_float = t->suffix_float;
        return e;
    }
    if (t->kind == TOK_KW_TRUE || t->kind == TOK_KW_FALSE) {
        advance_tok();
        int32_t e = alloc_expr(EXPR_BOOL, t->line, t->col);
        G.exprs[e].bval = (t->kind == TOK_KW_TRUE) ? 1u : 0u;
        return e;
    }
    if (t->kind == TOK_STR) {
        advance_tok();
        int32_t e = alloc_expr(EXPR_STR, t->line, t->col);
        G.exprs[e].name = t->text;
        return e;
    }

    /* Parenthesized expression */
    if (t->kind == TOK_LPAREN) {
        advance_tok();
        G.paren_depth++;
        uint8_t saved_nsl = G.no_struct_lit;
        G.no_struct_lit = 0u;
        int32_t inner = parse_expr();
        if (at_tok(TOK_EQ)) {
            const Token *et = advance_tok();
            diag_err("E1005", et->line, et->col,
                     "use `==` for equality comparison",
                     "assignment `=` is not allowed inside an expression");
            (void)parse_expr();
        }
        G.no_struct_lit = saved_nsl;
        G.paren_depth--;
        expect_tok(TOK_RPAREN, "`)`");
        if (inner >= 0) G.exprs[inner].is_paren = 1u;
        return inner;
    }

    /* Array literal `[a, b, c]` or repeat literal `[val; N]` */
    if (t->kind == TOK_LBRACKET) {
        advance_tok();
        uint8_t saved_nsl = G.no_struct_lit;
        G.no_struct_lit = 0u;
        if (at_tok(TOK_RBRACKET)) {
            advance_tok();
            G.no_struct_lit = saved_nsl;
            diag_err("E1005", t->line, t->col, NULL, "empty array literal is not allowed");
            return alloc_expr(EXPR_ARRAY_LIT, t->line, t->col);
        }
        int32_t first = parse_expr();
        if (at_tok(TOK_SEMI)) {
            advance_tok();
            int32_t cnt_e = parse_expr();
            G.no_struct_lit = saved_nsl;
            expect_tok(TOK_RBRACKET, "`]` after array repeat count");
            int32_t e = alloc_expr(EXPR_ARRAY_REP, t->line, t->col);
            G.exprs[e].lhs = first;
            G.exprs[e].rhs = cnt_e;
            return e;
        }
        uint32_t elems[256];
        uint32_t ecnt = 0u;
        elems[ecnt++] = (uint32_t)first;
        while (at_tok(TOK_COMMA)) {
            advance_tok();
            if (at_tok(TOK_RBRACKET)) break;
            int32_t el = parse_expr();
            if (ecnt < 256u) {
                elems[ecnt++] = (uint32_t)el;
            } else {
                diag_err("E9006", t->line, t->col, NULL, "array literal exceeds max 256 elements");
            }
        }
        G.no_struct_lit = saved_nsl;
        expect_tok(TOK_RBRACKET, "`]` after array literal");
        int32_t e = alloc_expr(EXPR_ARRAY_LIT, t->line, t->col);
        G.exprs[e].list_start = push_idx_list(elems, ecnt);
        G.exprs[e].list_count = ecnt;
        return e;
    }

    /* `sizeof(Type)` */
    if (t->kind == TOK_IDENT && str_eq_c(t->text, "sizeof") && peek_tok(1u)->kind == TOK_LPAREN) {
        advance_tok();
        advance_tok(); /* `(` */
        int32_t ty = parse_type();
        expect_tok(TOK_RPAREN, "`)` after `sizeof` type");
        int32_t e = alloc_expr(EXPR_SIZEOF, t->line, t->col);
        G.exprs[e].target_ty = ty;
        return e;
    }

    /* Functional primitive cast `u8(x)`, `i32(x)`, `u6(x)`, `f32(x)`, `bool(x)` */
    int32_t pty = parse_primitive_type_token(t);
    if (pty > 0 && peek_tok(1u)->kind == TOK_LPAREN) {
        advance_tok();
        advance_tok(); /* `(` */
        uint8_t saved_nsl = G.no_struct_lit;
        G.no_struct_lit = 0u;
        int32_t arg = parse_expr();
        G.no_struct_lit = saved_nsl;
        expect_tok(TOK_RPAREN, "`)` after cast expression");
        int32_t e = alloc_expr(EXPR_CAST, t->line, t->col);
        G.exprs[e].target_ty = pty;
        G.exprs[e].lhs = arg;
        return e;
    }

    /* Identifier or Struct literal `Name { field: val, ... }` */
    if (t->kind == TOK_IDENT) {
        advance_tok();
        if (!G.no_struct_lit && at_tok(TOK_LBRACE)) {
            bool looks_struct = (peek_tok(1u)->kind == TOK_RBRACE) ||
                                (peek_tok(1u)->kind == TOK_IDENT && peek_tok(2u)->kind == TOK_COLON);
            int32_t sid = find_struct_by_name(t->text);
            if (looks_struct && sid >= 0) {
                advance_tok(); /* `{` */
                StructInitField local_sinit[128];
                uint32_t scnt = 0u;
                while (!at_tok(TOK_RBRACE) && !at_tok(TOK_EOF) && !G.had_fatal) {
                    const Token *fn_t = cur_tok();
                    if (!expect_tok(TOK_IDENT, "struct field name")) break;
                    expect_tok(TOK_COLON, "`:` after struct field name");
                    uint8_t saved_nsl = G.no_struct_lit;
                    G.no_struct_lit = 0u;
                    int32_t fv = parse_expr();
                    G.no_struct_lit = saved_nsl;
                    if (scnt >= 128u) {
                        diag_err("E9008", fn_t->line, fn_t->col, NULL, "too many fields in struct literal (max 128)");
                        G.had_fatal = 1;
                        break;
                    }
                    local_sinit[scnt].name = fn_t->text;
                    local_sinit[scnt].expr = fv;
                    scnt++;
                    if (at_tok(TOK_COMMA) || at_tok(TOK_SEMI)) advance_tok();
                }
                expect_tok(TOK_RBRACE, "`}` after struct literal");
                if (G.sinit_count + scnt > MAX_SINIT) {
                    diag_err("E9008", t->line, t->col, NULL, "struct init arena exhausted");
                    G.had_fatal = 1;
                    scnt = 0u;
                }
                uint32_t sstart = G.sinit_count;
                if (scnt > 0u) {
                    memcpy(&G.sinit[sstart], local_sinit, scnt * sizeof(StructInitField));
                    G.sinit_count += scnt;
                }
                int32_t e = alloc_expr(EXPR_STRUCT_LIT, t->line, t->col);
                G.exprs[e].name = t->text;
                G.exprs[e].target_ty = G.structs[sid].ty_id;
                G.exprs[e].list_start = sstart;
                G.exprs[e].list_count = scnt;
                return e;
            }
        }
        int32_t e = alloc_expr(EXPR_IDENT, t->line, t->col);
        G.exprs[e].name = t->text;
        return e;
    }

    diag_err("E1005", t->line, t->col, NULL,
             "unexpected token `%.*s` in expression",
             (int)t->text.len, t->text.len ? str_ptr(t->text) : "EOF");
    if (!at_tok(TOK_EOF)) advance_tok();
    return alloc_expr(EXPR_INT, t->line, t->col);
}

static int32_t parse_postfix_from(int32_t expr) {
    while (!G.had_fatal) {
        if (at_tok(TOK_LPAREN) && (G.paren_depth > 0u || !newline_before_cur())) {
            const Token *lp = advance_tok();
            G.paren_depth++;
            uint8_t saved_nsl = G.no_struct_lit;
            G.no_struct_lit = 0u;
            uint32_t args[64];
            uint32_t acnt = 0u;
            while (!at_tok(TOK_RPAREN) && !at_tok(TOK_EOF) && !G.had_fatal) {
                int32_t ae = parse_expr();
                if (acnt < 64u) args[acnt++] = (uint32_t)ae;
                if (at_tok(TOK_COMMA)) { advance_tok(); continue; }
                break;
            }
            G.no_struct_lit = saved_nsl;
            G.paren_depth--;
            expect_tok(TOK_RPAREN, "`)` after call arguments");

            int32_t call = alloc_expr(EXPR_CALL, lp->line, lp->col);
            G.exprs[call].lhs = expr;
            G.exprs[call].list_start = push_idx_list(args, acnt);
            G.exprs[call].list_count = acnt;
            expr = call;
            continue;
        }
        if (at_tok(TOK_LBRACKET) && (G.paren_depth > 0u || !newline_before_cur())) {
            const Token *lb = advance_tok();
            G.paren_depth++;
            uint8_t saved_nsl = G.no_struct_lit;
            G.no_struct_lit = 0u;
            int32_t idx = parse_expr();
            if (at_tok(TOK_DOT_DOT)) {
                advance_tok();
                int32_t hi = parse_expr();
                G.no_struct_lit = saved_nsl;
                G.paren_depth--;
                expect_tok(TOK_RBRACKET, "`]` after slice range");
                int32_t sl = alloc_expr(EXPR_SLICE, lb->line, lb->col);
                G.exprs[sl].lhs = expr;
                G.exprs[sl].rhs = idx;
                G.exprs[sl].third = hi;
                expr = sl;
            } else {
                G.no_struct_lit = saved_nsl;
                G.paren_depth--;
                expect_tok(TOK_RBRACKET, "`]` after index");
                int32_t ix = alloc_expr(EXPR_INDEX, lb->line, lb->col);
                G.exprs[ix].lhs = expr;
                G.exprs[ix].rhs = idx;
                expr = ix;
            }
            continue;
        }
        if (at_tok(TOK_DOT)) {
            const Token *dt = advance_tok();
            const Token *ft = cur_tok();
            if (!expect_tok(TOK_IDENT, "field or method name after `.`")) break;
            if (at_tok(TOK_LPAREN) && (G.paren_depth > 0u || !newline_before_cur())) {
                advance_tok(); /* `(` */
                G.paren_depth++;
                uint8_t saved_nsl = G.no_struct_lit;
                G.no_struct_lit = 0u;
                uint32_t args[64];
                uint32_t acnt = 0u;
                while (!at_tok(TOK_RPAREN) && !at_tok(TOK_EOF) && !G.had_fatal) {
                    int32_t ae = parse_expr();
                    if (acnt < 64u) args[acnt++] = (uint32_t)ae;
                    if (at_tok(TOK_COMMA)) { advance_tok(); continue; }
                    break;
                }
                G.no_struct_lit = saved_nsl;
                G.paren_depth--;
                expect_tok(TOK_RPAREN, "`)` after method arguments");
                int32_t mc = alloc_expr(EXPR_METHOD_CALL, dt->line, dt->col);
                G.exprs[mc].lhs = expr;
                G.exprs[mc].name = ft->text;
                G.exprs[mc].list_start = push_idx_list(args, acnt);
                G.exprs[mc].list_count = acnt;
                expr = mc;
            } else {
                int32_t fld = alloc_expr(EXPR_FIELD, dt->line, dt->col);
                G.exprs[fld].lhs = expr;
                G.exprs[fld].name = ft->text;
                expr = fld;
            }
            continue;
        }
        if (at_tok(TOK_KW_AS) && (G.paren_depth > 0u || !newline_before_cur())) {
            const Token *at = advance_tok();
            int32_t ty = parse_type();
            int32_t ce = alloc_expr(EXPR_CAST, at->line, at->col);
            G.exprs[ce].target_ty = ty;
            G.exprs[ce].lhs = expr;
            expr = ce;
            continue;
        }
        break;
    }
    return expr;
}

static int32_t parse_unary(void) {
    const Token *t = cur_tok();
    if (t->kind == TOK_MINUS) {
        advance_tok();
        int32_t sub = parse_unary();
        int32_t e = alloc_expr(EXPR_UNARY, t->line, t->col);
        G.exprs[e].op = UOP_NEG;
        G.exprs[e].lhs = sub;
        return e;
    }
    if (t->kind == TOK_KW_NOT) {
        advance_tok();
        int32_t sub = parse_unary();
        int32_t e = alloc_expr(EXPR_UNARY, t->line, t->col);
        G.exprs[e].op = UOP_NOT;
        G.exprs[e].lhs = sub;
        return e;
    }
    if (t->kind == TOK_TILDE) {
        advance_tok();
        int32_t sub = parse_unary();
        int32_t e = alloc_expr(EXPR_UNARY, t->line, t->col);
        G.exprs[e].op = UOP_BITNOT;
        G.exprs[e].lhs = sub;
        return e;
    }
    if (t->kind == TOK_BANG) {
        diag_err("E1004", t->line, t->col, "use keyword `not` for logical negation",
                 "unexpected `!` unary operator in ZC 1.0");
        advance_tok();
        int32_t sub = parse_unary();
        int32_t e = alloc_expr(EXPR_UNARY, t->line, t->col);
        G.exprs[e].op = UOP_NOT;
        G.exprs[e].lhs = sub;
        return e;
    }
    int32_t p = parse_primary();
    return parse_postfix_from(p);
}

/* Precedence climbing for binary + chained comparisons + ternary */
static int tok_bin_prec(TokKind k, int32_t *out_bop) {
    switch (k) {
    case TOK_KW_OR:      *out_bop = BOP_OR;   return 2;
    case TOK_KW_AND:     *out_bop = BOP_AND;  return 3;
    case TOK_PIPE:       *out_bop = BOP_BOR;  return 4;
    case TOK_CARET:      *out_bop = BOP_BXOR; return 5;
    case TOK_AMP:        *out_bop = BOP_BAND; return 6;
    case TOK_EQ_EQ:      *out_bop = BOP_EQ;   return 7;
    case TOK_BANG_EQ:    *out_bop = BOP_NE;   return 7;
    case TOK_LT:         *out_bop = BOP_LT;   return 7;
    case TOK_LT_EQ:      *out_bop = BOP_LE;   return 7;
    case TOK_GT:         *out_bop = BOP_GT;   return 7;
    case TOK_GT_EQ:      *out_bop = BOP_GE;   return 7;
    case TOK_SHL:        *out_bop = BOP_SHL;  return 8;
    case TOK_SHR:        *out_bop = BOP_SHR;  return 8;
    case TOK_PLUS:       *out_bop = BOP_ADD;  return 9;
    case TOK_MINUS:      *out_bop = BOP_SUB;  return 9;
    case TOK_PLUS_PCT:   *out_bop = BOP_WADD; return 9;
    case TOK_MINUS_PCT:  *out_bop = BOP_WSUB; return 9;
    case TOK_PLUS_PIPE:  *out_bop = BOP_SADD; return 9;
    case TOK_MINUS_PIPE: *out_bop = BOP_SSUB; return 9;
    case TOK_STAR:       *out_bop = BOP_MUL;  return 10;
    case TOK_SLASH:      *out_bop = BOP_DIV;  return 10;
    case TOK_PCT:        *out_bop = BOP_MOD;  return 10;
    case TOK_STAR_PCT:   *out_bop = BOP_WMUL; return 10;
    default:             *out_bop = 0;        return 0;
    }
}

static int32_t parse_expr_prec(int32_t lhs, int min_prec) {
    while (!G.had_fatal) {
        /* Stop before unary `-` on a brand new line at top level */
        if (G.paren_depth == 0u && newline_before_cur() && at_tok(TOK_MINUS)) {
            break;
        }
        int32_t bop = 0;
        int prec = tok_bin_prec(cur_tok()->kind, &bop);
        if (prec < min_prec) break;

        /* Handle chained comparisons at prec == 7 */
        if (prec == 7) {
            uint32_t ops[16];
            uint32_t vals[17];
            uint32_t nops = 0u;
            vals[0] = (uint32_t)lhs;
            uint32_t fline = cur_tok()->line, fcol = cur_tok()->col;

            while (nops < 16u) {
                int32_t cop = 0;
                int cp = tok_bin_prec(cur_tok()->kind, &cop);
                if (cp != 7) break;
                const Token *ot = advance_tok();
                int32_t rhs = parse_unary();
                rhs = parse_expr_prec(rhs, 8);
                check_bitwise_cmp_mix(cop, (int32_t)vals[nops], rhs, ot->line, ot->col);
                ops[nops] = (uint32_t)cop;
                vals[nops + 1u] = (uint32_t)rhs;
                nops++;
            }
            if (nops == 1u) {
                int32_t bin = alloc_expr(EXPR_BINARY, fline, fcol);
                G.exprs[bin].op = (int32_t)ops[0];
                G.exprs[bin].lhs = (int32_t)vals[0];
                G.exprs[bin].rhs = (int32_t)vals[1];
                lhs = bin;
            } else {
                int32_t ch = alloc_expr(EXPR_CHAIN_CMP, fline, fcol);
                G.exprs[ch].list_start = push_idx_list(vals, nops + 1u);
                G.exprs[ch].list_count = nops + 1u;
                G.exprs[ch].aux_start = push_idx_list(ops, nops);
                lhs = ch;
            }
            continue;
        }

        const Token *ot = advance_tok();
        int32_t rhs = parse_unary();
        rhs = parse_expr_prec(rhs, prec + 1);
        check_bitwise_cmp_mix(bop, lhs, rhs, ot->line, ot->col);
        int32_t bin = alloc_expr(EXPR_BINARY, ot->line, ot->col);
        G.exprs[bin].op = bop;
        G.exprs[bin].lhs = lhs;
        G.exprs[bin].rhs = rhs;
        lhs = bin;
    }

    /* Ternary `cond ? then_expr : else_expr` at min_prec <= 1 */
    if (min_prec <= 1 && at_tok(TOK_QUESTION) &&
        (G.paren_depth > 0u || !newline_before_cur())) {
        const Token *qt = advance_tok();
        uint8_t saved_nsl = G.no_struct_lit;
        G.no_struct_lit = 0u;
        int32_t t_expr = parse_expr();
        expect_tok(TOK_COLON, "`:` in ternary expression");
        G.no_struct_lit = saved_nsl;
        int32_t f_expr = parse_expr();
        int32_t tern = alloc_expr(EXPR_TERNARY, qt->line, qt->col);
        G.exprs[tern].lhs = lhs;
        G.exprs[tern].rhs = t_expr;
        G.exprs[tern].third = f_expr;
        lhs = tern;
    }
    return lhs;
}

static int32_t parse_expr(void) {
    int32_t u = parse_unary();
    return parse_expr_prec(u, 1);
}

static int32_t parse_while_stmt(StrRef label, uint32_t sline, uint32_t scol) {
    advance_tok(); /* `while` */
    int32_t cinit = -1, cond = -1;
    parse_cond_with_init(&cinit, &cond);
    int32_t body = parse_block();
    int32_t st = alloc_stmt(STMT_WHILE, sline, scol);
    G.stmts[st].name = label;
    G.stmts[st].lhs = cond;
    G.stmts[st].cond_init = cinit;
    G.stmts[st].body = body;
    return st;
}

static int32_t parse_for_stmt(StrRef label, uint32_t sline, uint32_t scol) {
    advance_tok(); /* `for` */
    const Token *vt = cur_tok();
    if (!expect_tok(TOK_IDENT, "loop variable name after `for`")) return -1;
    expect_tok(TOK_KW_IN, "`in` after `for` variable");

    uint8_t saved_nsl = G.no_struct_lit;
    G.no_struct_lit = 1u;
    int32_t start_e = parse_expr();
    expect_tok(TOK_DOT_DOT, "`..` in `for` range");
    int32_t end_e = parse_expr();
    G.no_struct_lit = saved_nsl;

    int32_t body = parse_block();
    int32_t st = alloc_stmt(STMT_FOR, sline, scol);
    G.stmts[st].name = label;
    /* Store induction variable name in a dedicated STMT_VAR node? Store in `cond_init`! */
    int32_t vnode = alloc_stmt(STMT_VAR, vt->line, vt->col);
    G.stmts[vnode].name = vt->text;
    G.stmts[st].cond_init = vnode;
    G.stmts[st].lhs = start_e;
    G.stmts[st].rhs = end_e;
    G.stmts[st].body = body;
    return st;
}

static int32_t parse_stmt(void) {
    const Token *t = cur_tok();

    /* Optional label `outer: for ...` or `outer: while ...` */
    if (t->kind == TOK_IDENT && peek_tok(1u)->kind == TOK_COLON &&
        (peek_tok(2u)->kind == TOK_KW_FOR || peek_tok(2u)->kind == TOK_KW_WHILE)) {
        StrRef lbl = t->text;
        uint32_t ll = t->line, lc = t->col;
        advance_tok(); /* label */
        advance_tok(); /* `:` */
        if (at_tok(TOK_KW_FOR)) return parse_for_stmt(lbl, ll, lc);
        return parse_while_stmt(lbl, ll, lc);
    }

    if (t->kind == TOK_LBRACE) {
        return parse_block();
    }
    if (t->kind == TOK_KW_CONST) {
        advance_tok();
        const Token *nt = cur_tok();
        if (!expect_tok(TOK_IDENT, "constant name after `const`")) return -1;
        int32_t decl_ty = -1;
        if (at_tok(TOK_COLON)) {
            advance_tok();
            decl_ty = parse_type();
        }
        expect_tok(TOK_COLON_EQ, "`:=` in `const` declaration");
        int32_t init_e = parse_expr();
        uint8_t has_semi = 0u;
        if (at_tok(TOK_SEMI)) { advance_tok(); has_semi = 1u; }
        int32_t st = alloc_stmt(STMT_CONST, t->line, t->col);
        G.stmts[st].name = nt->text;
        G.stmts[st].decl_ty = decl_ty;
        G.stmts[st].rhs = init_e;
        G.stmts[st].has_semi = has_semi;
        return st;
    }
    if (t->kind == TOK_KW_COLD && peek_tok(1u)->kind == TOK_KW_IF) {
        advance_tok();
        return parse_if_stmt_or_expr(1u, t->line, t->col, false);
    }
    if (t->kind == TOK_KW_HOT && peek_tok(1u)->kind == TOK_KW_IF) {
        advance_tok();
        return parse_if_stmt_or_expr(2u, t->line, t->col, false);
    }
    if (t->kind == TOK_KW_IF) {
        return parse_if_stmt_or_expr(0u, t->line, t->col, false);
    }
    if (t->kind == TOK_KW_WHILE) {
        StrRef nolbl = {0, 0, 0};
        return parse_while_stmt(nolbl, t->line, t->col);
    }
    if (t->kind == TOK_KW_FOR) {
        StrRef nolbl = {0, 0, 0};
        return parse_for_stmt(nolbl, t->line, t->col);
    }
    if (t->kind == TOK_KW_SWITCH) {
        int32_t sw = parse_switch_expr();
        uint8_t has_semi = 0u;
        if (at_tok(TOK_SEMI)) { advance_tok(); has_semi = 1u; }
        int32_t st = alloc_stmt(STMT_EXPR, t->line, t->col);
        G.stmts[st].lhs = sw;
        G.stmts[st].has_semi = has_semi;
        return st;
    }
    if (t->kind == TOK_KW_RETURN) {
        advance_tok();
        int32_t st = alloc_stmt(STMT_RETURN, t->line, t->col);
        if (!at_tok(TOK_SEMI) && !at_tok(TOK_RBRACE) && !at_tok(TOK_EOF) && !newline_before_cur()) {
            G.stmts[st].rhs = parse_expr();
        }
        if (at_tok(TOK_SEMI)) { advance_tok(); G.stmts[st].has_semi = 1u; }
        return st;
    }
    if (t->kind == TOK_KW_STOP) {
        advance_tok();
        int32_t st = alloc_stmt(STMT_STOP, t->line, t->col);
        if (at_tok(TOK_IDENT) && !newline_before_cur()) {
            G.stmts[st].name = advance_tok()->text;
        }
        if (at_tok(TOK_SEMI)) { advance_tok(); G.stmts[st].has_semi = 1u; }
        return st;
    }
    if (t->kind == TOK_KW_NEXT) {
        advance_tok();
        int32_t st = alloc_stmt(STMT_NEXT, t->line, t->col);
        if (at_tok(TOK_IDENT) && !newline_before_cur()) {
            G.stmts[st].name = advance_tok()->text;
        }
        if (at_tok(TOK_SEMI)) { advance_tok(); G.stmts[st].has_semi = 1u; }
        return st;
    }

    /* Variable declaration `x := expr` or `x: T := expr` */
    if (t->kind == TOK_IDENT && (peek_tok(1u)->kind == TOK_COLON_EQ || peek_tok(1u)->kind == TOK_COLON)) {
        advance_tok();
        int32_t decl_ty = -1;
        if (at_tok(TOK_COLON)) {
            advance_tok();
            decl_ty = parse_type();
        }
        expect_tok(TOK_COLON_EQ, "`:=` in variable declaration");
        int32_t init_e = parse_expr();
        uint8_t has_semi = 0u;
        if (at_tok(TOK_SEMI)) { advance_tok(); has_semi = 1u; }
        int32_t st = alloc_stmt(STMT_VAR, t->line, t->col);
        G.stmts[st].name = t->text;
        G.stmts[st].decl_ty = decl_ty;
        G.stmts[st].rhs = init_e;
        G.stmts[st].has_semi = has_semi;
        return st;
    }

    /* Expression statement or assignment */
    int32_t e = parse_expr();
    TokKind k = cur_tok()->kind;
    if (k == TOK_EQ || k == TOK_PLUS_EQ || k == TOK_MINUS_EQ || k == TOK_STAR_EQ ||
        k == TOK_SLASH_EQ || k == TOK_PCT_EQ || k == TOK_AMP_EQ || k == TOK_PIPE_EQ ||
        k == TOK_CARET_EQ || k == TOK_SHL_EQ || k == TOK_SHR_EQ) {
        const Token *op_t = advance_tok();
        int32_t rhs = parse_expr();
        uint8_t has_semi = 0u;
        if (at_tok(TOK_SEMI)) { advance_tok(); has_semi = 1u; }
        int32_t st = alloc_stmt(STMT_ASSIGN, op_t->line, op_t->col);
        G.stmts[st].lhs = e;
        G.stmts[st].rhs = rhs;
        G.stmts[st].has_semi = has_semi;
        int32_t aop = 0;
        switch (k) {
        case TOK_PLUS_EQ:  aop = BOP_ADD;  break;
        case TOK_MINUS_EQ: aop = BOP_SUB;  break;
        case TOK_STAR_EQ:  aop = BOP_MUL;  break;
        case TOK_SLASH_EQ: aop = BOP_DIV;  break;
        case TOK_PCT_EQ:   aop = BOP_MOD;  break;
        case TOK_AMP_EQ:   aop = BOP_BAND; break;
        case TOK_PIPE_EQ:  aop = BOP_BOR;  break;
        case TOK_CARET_EQ: aop = BOP_BXOR; break;
        case TOK_SHL_EQ:   aop = BOP_SHL;  break;
        case TOK_SHR_EQ:   aop = BOP_SHR;  break;
        default:           aop = 0;        break;
        }
        G.stmts[st].assign_op = aop;
        return st;
    }

    uint8_t has_semi = 0u;
    if (at_tok(TOK_SEMI)) { advance_tok(); has_semi = 1u; }
    int32_t st = alloc_stmt(STMT_EXPR, G.exprs[e].line, G.exprs[e].col);
    G.stmts[st].lhs = e;
    G.stmts[st].has_semi = has_semi;
    return st;
}

static int32_t convert_if_stmt_to_expr(int32_t st_id) {
    const Stmt *st = &G.stmts[st_id];
    int32_t else_b = st->else_body;
    if (else_b >= 0 && G.stmts[else_b].kind == STMT_IF) {
        int32_t nested_e = convert_if_stmt_to_expr(else_b);
        int32_t wrap = alloc_stmt(STMT_BLOCK, G.stmts[else_b].line, G.stmts[else_b].col);
        G.stmts[wrap].tail_expr = nested_e;
        else_b = wrap;
    }
    int32_t e = alloc_expr(EXPR_IF, st->line, st->col);
    G.exprs[e].lhs = st->lhs;
    G.exprs[e].rhs = st->body;
    G.exprs[e].third = else_b;
    G.exprs[e].cond_init_stmt = st->cond_init;
    G.exprs[e].branch_hint = st->branch_hint;
    return e;
}

static int32_t parse_block(void) {
    const Token *lb = cur_tok();
    if (!expect_tok(TOK_LBRACE, "`{`")) return -1;
    uint32_t items[1024];
    uint32_t cnt = 0u;
    while (!at_tok(TOK_RBRACE) && !at_tok(TOK_EOF) && !G.had_fatal) {
        if (at_tok(TOK_SEMI)) { advance_tok(); continue; }
        int32_t st = parse_stmt();
        if (st >= 0) {
            if (cnt < 1024u) {
                items[cnt++] = (uint32_t)st;
            } else {
                diag_err("E9005", lb->line, lb->col, NULL, "block exceeds max 1024 statements");
                G.had_fatal = 1;
                break;
            }
        }
    }
    expect_tok(TOK_RBRACE, "`}`");

    int32_t tail = -1;
    if (cnt > 0u) {
        Stmt *last = &G.stmts[items[cnt - 1u]];
        if (last->kind == STMT_EXPR && !last->has_semi) {
            tail = last->lhs;
            cnt--;
        } else if (last->kind == STMT_IF && last->else_body >= 0 && !last->has_semi) {
            tail = convert_if_stmt_to_expr((int32_t)items[cnt - 1u]);
            cnt--;
        }
    }
    int32_t blk = alloc_stmt(STMT_BLOCK, lb->line, lb->col);
    G.stmts[blk].list_start = push_idx_list(items, cnt);
    G.stmts[blk].list_count = cnt;
    G.stmts[blk].tail_expr = tail;
    return blk;
}

/* Simple constant-expression evaluator usable during parse (for array lengths) and sema */
static bool eval_const_int_expr(int32_t eid, int64_t *out_val) {
    if (eid < 0) return false;
    const Expr *e = &G.exprs[eid];
    switch (e->kind) {
    case EXPR_INT:
        if (e->ival > (uint64_t)INT64_MAX) return false;
        *out_val = (int64_t)e->ival;
        return true;
    case EXPR_IDENT: {
        int32_t cid = find_const_by_name(e->name);
        if (cid >= 0 && G.consts[cid].has_const_int) {
            *out_val = G.consts[cid].ival;
            return true;
        }
        return false;
    }
    case EXPR_UNARY: {
        if (e->op == UOP_NEG && G.exprs[e->lhs].kind == EXPR_INT &&
            G.exprs[e->lhs].ival == 9223372036854775808ULL) {
            *out_val = INT64_MIN;
            return true;
        }
        int64_t v = 0;
        if (!eval_const_int_expr(e->lhs, &v)) return false;
        if (e->op == UOP_NEG) return safe_i64_neg(v, out_val);
        if (e->op == UOP_BITNOT) { *out_val = ~v; return true; }
        return false;
    }
    case EXPR_BINARY: {
        int64_t a = 0, b = 0;
        if (!eval_const_int_expr(e->lhs, &a) || !eval_const_int_expr(e->rhs, &b)) return false;
        switch (e->op) {
        case BOP_ADD:  return safe_i64_add(a, b, out_val);
        case BOP_SUB:  return safe_i64_sub(a, b, out_val);
        case BOP_MUL:  return safe_i64_mul(a, b, out_val);
        case BOP_DIV:  return safe_i64_div(a, b, out_val);
        case BOP_MOD:  return safe_i64_mod(a, b, out_val);
        case BOP_BAND: *out_val = a & b; return true;
        case BOP_BOR:  *out_val = a | b; return true;
        case BOP_BXOR: *out_val = a ^ b; return true;
        case BOP_SHL:  if (b < 0 || b >= 63) return false; *out_val = (int64_t)((uint64_t)a << (uint64_t)b); return true;
        case BOP_SHR:  if (b < 0 || b >= 63) return false; *out_val = a >> b; return true;
        default: return false;
        }
    }
    case EXPR_CAST: {
        int64_t v = 0;
        if (!eval_const_int_expr(e->lhs, &v)) return false;
        if (ty_is_concrete_int(e->target_ty)) {
            *out_val = v;
            return true;
        }
        return false;
    }
    default:
        return false;
    }
}

/* Compute struct layout: auto-reorder by descending alignment, extern exact order, packed bit-packed */
static void compute_struct_layout(uint32_t sid) {
    StructDef *sd = &G.structs[sid];
    uint32_t fc = sd->field_count;
    FieldDef *fs = &G.fields[sd->field_start];

    if (sd->layout == LAYOUT_PACKED) {
        uint32_t bit_off = 0u;
        for (uint32_t i = 0u; i < fc; ++i) {
            uint32_t bw = ty_storage_bits(fs[i].ty);
            fs[i].bit_offset = bit_off;
            fs[i].bit_width = bw;
            fs[i].emit_order = i;
            bit_off += bw;
        }
        sd->total_bits = bit_off;
        sd->byte_size = (bit_off == 0u) ? 1u : ((bit_off + 7u) / 8u);
        sd->byte_align = 1u;
        return;
    }

    uint32_t order[128];
    uint32_t fsz[128];
    uint32_t fal[128];
    if (fc > 128u) fc = 128u;
    for (uint32_t i = 0u; i < fc; ++i) {
        order[i] = i;
        ty_size_align(fs[i].ty, &fsz[i], &fal[i]);
    }

    if (sd->layout == LAYOUT_AUTO) {
        /* Stable insertion sort by descending alignment (then descending size) */
        for (uint32_t i = 1u; i < fc; ++i) {
            uint32_t key = order[i];
            uint32_t j = i;
            while (j > 0u) {
                uint32_t prev = order[j - 1u];
                bool swap = (fal[key] > fal[prev]) ||
                            (fal[key] == fal[prev] && fsz[key] > fsz[prev]);
                if (!swap) break;
                order[j] = prev;
                j--;
            }
            order[j] = key;
        }
    }

    uint32_t off = 0u;
    uint32_t max_align = 1u;
    for (uint32_t pos = 0u; pos < fc; ++pos) {
        uint32_t fi = order[pos];
        fs[fi].emit_order = pos;
        uint32_t al = fal[fi];
        if (al > max_align) max_align = al;
        if (al > 1u) {
            uint32_t rem = off % al;
            if (rem != 0u) off += (al - rem);
        }
        off += fsz[fi];
    }
    if (off == 0u) off = 1u;
    if (max_align > 1u) {
        uint32_t rem = off % max_align;
        if (rem != 0u) off += (max_align - rem);
    }
    sd->byte_size = off;
    sd->byte_align = max_align;
}

static bool parse_program(void) {
    /* Pass 0 (pre-scan): register struct and enum names so structs can reference each other */
    uint32_t saved_pos = G.pos;
    while (!at_tok(TOK_EOF) && !G.had_fatal) {
        if (at_tok(TOK_KW_PUB)) { advance_tok(); continue; }
        if ((at_tok(TOK_KW_EXTERN) || at_tok(TOK_KW_PACKED)) && peek_tok(1u)->kind == TOK_KW_STRUCT) {
            StructLayout lay = at_tok(TOK_KW_PACKED) ? LAYOUT_PACKED : LAYOUT_EXTERN;
            advance_tok(); advance_tok();
            if (at_tok(TOK_IDENT) && G.struct_count < MAX_STRUCTS) {
                const Token *nt = advance_tok();
                if (find_struct_by_name(nt->text) < 0) {
                    uint32_t sid = G.struct_count++;
                    memset(&G.structs[sid], 0, sizeof(StructDef));
                    G.structs[sid].name = nt->text;
                    G.structs[sid].layout = lay;
                    G.structs[sid].line = nt->line;
                    Type st = {TY_STRUCT, 0, 0, -1, 0, (int32_t)sid};
                    G.structs[sid].ty_id = alloc_type(st);
                }
            }
            continue;
        }
        if (at_tok(TOK_KW_STRUCT)) {
            advance_tok();
            if (at_tok(TOK_IDENT) && G.struct_count < MAX_STRUCTS) {
                const Token *nt = advance_tok();
                if (find_struct_by_name(nt->text) < 0) {
                    uint32_t sid = G.struct_count++;
                    memset(&G.structs[sid], 0, sizeof(StructDef));
                    G.structs[sid].name = nt->text;
                    G.structs[sid].layout = LAYOUT_AUTO;
                    G.structs[sid].line = nt->line;
                    Type st = {TY_STRUCT, 0, 0, -1, 0, (int32_t)sid};
                    G.structs[sid].ty_id = alloc_type(st);
                }
            }
            continue;
        }
        if (at_tok(TOK_KW_ENUM)) {
            advance_tok();
            if (at_tok(TOK_IDENT) && G.enum_count < MAX_ENUMS) {
                const Token *nt = advance_tok();
                if (find_enum_by_name(nt->text) < 0) {
                    uint32_t eid = G.enum_count++;
                    memset(&G.enums[eid], 0, sizeof(EnumDef));
                    G.enums[eid].name = nt->text;
                    G.enums[eid].line = nt->line;
                    Type et = {TY_ENUM, 32, 0, -1, 0, (int32_t)eid};
                    G.enums[eid].ty_id = alloc_type(et);
                }
            }
            continue;
        }
        advance_tok();
    }
    G.pos = saved_pos;

    /* Main top-level parse */
    while (!at_tok(TOK_EOF) && !G.had_fatal) {
        if (at_tok(TOK_SEMI)) { advance_tok(); continue; }
        uint8_t is_pub = 0u;
        if (at_tok(TOK_KW_PUB)) { is_pub = 1u; advance_tok(); }

        if (at_tok(TOK_KW_CIMPORT)) {
            advance_tok();
            if (at_tok(TOK_STR)) {
                const Token *st = advance_tok();
                if (G.cimport_count < MAX_CIMPORTS) {
                    G.cimports[G.cimport_count++] = st->text;
                }
            } else {
                diag_err("E1005", cur_tok()->line, cur_tok()->col, NULL,
                         "expected header string after `cimport`");
                advance_tok();
            }
            if (at_tok(TOK_SEMI)) advance_tok();
            continue;
        }

        if (at_tok(TOK_KW_IMPORT)) {
            advance_tok();
            if (at_tok(TOK_STR)) {
                const Token *st = advance_tok();
                if (!str_eq_c(st->text, "std/io")) {
                    diag_err("E1005", st->line, st->col, NULL,
                             "zc-native only supports built-in `import \"std/io\"` (got `%.*s`)",
                             (int)st->text.len, str_ptr(st->text));
                }
            } else {
                diag_err("E1005", cur_tok()->line, cur_tok()->col, NULL,
                         "expected module path string after `import`");
                advance_tok();
            }
            if (at_tok(TOK_SEMI)) advance_tok();
            continue;
        }

        if (at_tok(TOK_KW_CONST)) {
            const Token *kw = advance_tok();
            const Token *nt = cur_tok();
            if (!expect_tok(TOK_IDENT, "constant name")) break;
            int32_t decl_ty = -1;
            if (at_tok(TOK_COLON)) { advance_tok(); decl_ty = parse_type(); }
            expect_tok(TOK_COLON_EQ, "`:=` in top-level `const`");
            int32_t init_e = parse_expr();
            if (at_tok(TOK_SEMI)) advance_tok();
            if (find_const_by_name(nt->text) >= 0) {
                diag_err("E2015", nt->line, nt->col, NULL,
                         "duplicate constant definition `%.*s`", (int)nt->text.len, str_ptr(nt->text));
            }
            if (G.const_count < MAX_CONSTS) {
                ConstDef *cd = &G.consts[G.const_count++];
                memset(cd, 0, sizeof(ConstDef));
                cd->name = nt->text;
                cd->decl_ty = decl_ty;
                cd->init_expr = init_e;
                cd->is_pub = is_pub;
                cd->line = kw->line;
                int64_t cv = 0;
                if (eval_const_int_expr(init_e, &cv)) {
                    cd->has_const_int = 1u;
                    cd->ival = cv;
                    cd->uval = (uint64_t)cv;
                }
            }
            continue;
        }

        if (at_tok(TOK_KW_STRUCT) ||
            ((at_tok(TOK_KW_PACKED) || at_tok(TOK_KW_EXTERN)) && peek_tok(1u)->kind == TOK_KW_STRUCT)) {
            StructLayout lay = LAYOUT_AUTO;
            if (at_tok(TOK_KW_PACKED)) { lay = LAYOUT_PACKED; advance_tok(); }
            else if (at_tok(TOK_KW_EXTERN)) { lay = LAYOUT_EXTERN; advance_tok(); }
            advance_tok(); /* `struct` */
            const Token *nt = cur_tok();
            if (!expect_tok(TOK_IDENT, "struct name")) break;
            int32_t sid = find_struct_by_name(nt->text);
            if (sid < 0) break;
            if (G.structs[sid].defined) {
                diag_err("E2015", nt->line, nt->col, NULL,
                         "duplicate struct definition `%.*s`", (int)nt->text.len, str_ptr(nt->text));
            }
            G.structs[sid].defined = 1u;
            G.structs[sid].layout = lay;
            G.structs[sid].is_pub = is_pub;
            expect_tok(TOK_LBRACE, "`{` in struct definition");
            uint32_t fstart = G.field_count;
            uint32_t fcnt = 0u;
            while (!at_tok(TOK_RBRACE) && !at_tok(TOK_EOF) && !G.had_fatal) {
                const Token *ft = cur_tok();
                if (!expect_tok(TOK_IDENT, "field name")) break;
                expect_tok(TOK_COLON, "`:` after field name");
                int32_t fty = parse_type();
                if (at_tok(TOK_COMMA) || at_tok(TOK_SEMI)) advance_tok();
                if (G.field_count < MAX_FIELDS) {
                    for (uint32_t df = 0u; df < fcnt; ++df) {
                        if (str_eq(G.fields[fstart + df].name, ft->text)) {
                            diag_err("E2015", ft->line, ft->col, NULL,
                                     "duplicate field `%.*s` in struct `%.*s`",
                                     (int)ft->text.len, str_ptr(ft->text),
                                     (int)nt->text.len, str_ptr(nt->text));
                            break;
                        }
                    }
                    FieldDef *fd = &G.fields[G.field_count++];
                    fd->name = ft->text;
                    fd->ty = fty;
                    fd->decl_order = fcnt;
                    fd->emit_order = fcnt;
                    fd->bit_offset = 0u;
                    fd->bit_width = 0u;
                    fd->line = ft->line;
                    fcnt++;
                }
            }
            expect_tok(TOK_RBRACE, "`}` after struct fields");
            G.structs[sid].field_start = fstart;
            G.structs[sid].field_count = fcnt;
            compute_struct_layout((uint32_t)sid);
            continue;
        }

        if (at_tok(TOK_KW_ENUM)) {
            advance_tok();
            const Token *nt = cur_tok();
            if (!expect_tok(TOK_IDENT, "enum name")) break;
            int32_t eid = find_enum_by_name(nt->text);
            if (eid < 0) break;
            if (G.enums[eid].defined) {
                diag_err("E2015", nt->line, nt->col, NULL,
                         "duplicate enum definition `%.*s`", (int)nt->text.len, str_ptr(nt->text));
            }
            G.enums[eid].defined = 1u;
            G.enums[eid].is_pub = is_pub;
            expect_tok(TOK_LBRACE, "`{` in enum definition");
            uint32_t vstart = G.evar_count;
            uint32_t vcnt = 0u;
            int64_t next_v = 0;
            while (!at_tok(TOK_RBRACE) && !at_tok(TOK_EOF) && !G.had_fatal) {
                const Token *vt = cur_tok();
                if (!expect_tok(TOK_IDENT, "enum variant name")) break;
                if (at_tok(TOK_EQ)) {
                    advance_tok();
                    int32_t ve = parse_expr();
                    (void)eval_const_int_expr(ve, &next_v);
                }
                if (G.evar_count < MAX_EVARS) {
                    for (uint32_t dv = 0u; dv < vcnt; ++dv) {
                        if (str_eq(G.evars[vstart + dv].name, vt->text)) {
                            diag_err("E2015", vt->line, vt->col, NULL,
                                     "duplicate enum variant `%.*s` in enum `%.*s`",
                                     (int)vt->text.len, str_ptr(vt->text),
                                     (int)nt->text.len, str_ptr(nt->text));
                            break;
                        }
                    }
                    G.evars[G.evar_count].name = vt->text;
                    G.evars[G.evar_count].val = next_v++;
                    G.evar_count++;
                    vcnt++;
                }
                if (at_tok(TOK_COMMA) || at_tok(TOK_SEMI)) advance_tok();
            }
            expect_tok(TOK_RBRACE, "`}` after enum variants");
            G.enums[eid].var_start = vstart;
            G.enums[eid].var_count = vcnt;
            continue;
        }

        if (at_tok(TOK_KW_FN)) {
            const Token *kw = advance_tok();
            const Token *nt = cur_tok();
            if (!expect_tok(TOK_IDENT, "function name")) break;
            expect_tok(TOK_LPAREN, "`(` after function name");
            uint32_t pstart = G.param_count;
            uint32_t pcnt = 0u;
            while (!at_tok(TOK_RPAREN) && !at_tok(TOK_EOF) && !G.had_fatal) {
                uint8_t pmut = 0u;
                if (at_tok(TOK_KW_MUT)) { pmut = 1u; advance_tok(); }
                else if (at_tok(TOK_KW_CONST)) { advance_tok(); }
                const Token *pt = cur_tok();
                if (!expect_tok(TOK_IDENT, "parameter name")) break;
                expect_tok(TOK_COLON, "`:` after parameter name");
                int32_t pty = parse_type();
                if (G.param_count < MAX_PARAMS) {
                    ParamDef *pd = &G.params[G.param_count++];
                    pd->name = pt->text;
                    pd->ty = pty;
                    pd->is_mut = pmut;
                    pd->line = pt->line;
                    pcnt++;
                }
                if (at_tok(TOK_COMMA)) { advance_tok(); continue; }
                break;
            }
            expect_tok(TOK_RPAREN, "`)` after parameters");
            int32_t ret_ty = G.ty_void;
            if (at_tok(TOK_ARROW)) {
                advance_tok();
                ret_ty = parse_type();
            }
            int32_t body = parse_block();
            if (find_fn_by_name(nt->text) >= 0) {
                diag_err("E2015", nt->line, nt->col, NULL,
                         "duplicate function definition `%.*s`", (int)nt->text.len, str_ptr(nt->text));
            }
            if (G.fn_count < MAX_FNS) {
                FnDef *fd = &G.fns[G.fn_count++];
                fd->name = nt->text;
                fd->is_pub = is_pub;
                fd->param_start = pstart;
                fd->param_count = pcnt;
                fd->ret_ty = ret_ty;
                fd->body_stmt = body;
                fd->line = kw->line;
            }
            continue;
        }

        diag_err("E1005", cur_tok()->line, cur_tok()->col, NULL,
                 "unexpected top-level token `%.*s`",
                 (int)cur_tok()->text.len,
                 cur_tok()->text.len ? str_ptr(cur_tok()->text) : "EOF");
        advance_tok();
    }
    return G.err_count == 0u;
}

/* =========================================================================
 * SEMANTIC ANALYSIS: TYPECHECK + UFCS + STATIC BCE + AARA LOOP-BOUND CHECK
 * ========================================================================= */

static bool types_equal(int32_t a, int32_t b) {
    if (a == b) return true;
    if (a <= 0 || b <= 0) return false;
    const Type *ta = &G.types[a];
    const Type *tb = &G.types[b];
    if (ta->kind != tb->kind) return false;
    switch (ta->kind) {
    case TY_UINT:
    case TY_SINT:   return ta->bits == tb->bits;
    case TY_ARRAY:  return ta->arr_len == tb->arr_len && types_equal(ta->elem_ty, tb->elem_ty);
    case TY_SLICE:  return ta->is_const == tb->is_const && types_equal(ta->elem_ty, tb->elem_ty);
    case TY_STRUCT:
    case TY_ENUM:   return ta->def_id == tb->def_id;
    default:        return true;
    }
}

static bool can_coerce(int32_t from, int32_t to) {
    if (from <= 0 || to <= 0) return true; /* error recovery */
    if (types_equal(from, to)) return true;
    if (from == G.ty_never) return true;
    if (from == G.ty_untyped_int && ty_is_concrete_int(to)) return true;
    if (from == G.ty_untyped_float && (to == G.ty_f32 || to == G.ty_f64)) return true;
    /* T[N] -> const T[] or T[] */
    if (G.types[from].kind == TY_ARRAY && G.types[to].kind == TY_SLICE &&
        types_equal(G.types[from].elem_ty, G.types[to].elem_ty)) {
        return true;
    }
    /* T[] -> const T[] */
    if (G.types[from].kind == TY_SLICE && G.types[to].kind == TY_SLICE &&
        G.types[from].is_const == 0u && G.types[to].is_const == 1u &&
        types_equal(G.types[from].elem_ty, G.types[to].elem_ty)) {
        return true;
    }
    return false;
}

static int32_t unify_types(int32_t a, int32_t b) {
    if (a <= 0) return b;
    if (b <= 0) return a;
    if (a == G.ty_never) return b;
    if (b == G.ty_never) return a;
    if (types_equal(a, b)) return a;
    if (a == G.ty_untyped_int && ty_is_concrete_int(b)) return b;
    if (b == G.ty_untyped_int && ty_is_concrete_int(a)) return a;
    if (a == G.ty_untyped_float && (b == G.ty_f32 || b == G.ty_f64)) return b;
    if (b == G.ty_untyped_float && (a == G.ty_f32 || a == G.ty_f64)) return a;
    return 0;
}

static int32_t S_PARAM_LIDS[MAX_PARAMS];

static int32_t push_local(StrRef name, int32_t ty, uint8_t is_const,
                          uint8_t is_param, uint8_t is_mut_param) {
    if (G.local_count >= MAX_LOCALS) {
        diag_err("E9009", 0, 0, NULL, "local symbol arena exhausted");
        G.had_fatal = 1;
        return -1;
    }
    /* Keep active stack compact? No: keep all locals in G.locals[0..local_count)
     * and track active ones via scope_depth! Wait: if we pop active_locals when
     * leaving a scope, codegen still needs LocalVar metadata by local_id!
     * Solution: store permanent LocalVar entries in G.locals[0..local_count),
     * and use a tiny scope stack array `scope_stack[]` for active lookup! */
    int32_t id = (int32_t)G.local_count++;
    LocalVar *lv = &G.locals[id];
    memset(lv, 0, sizeof(LocalVar));
    lv->name = name;
    lv->ty = ty;
    lv->scope_depth = G.scope_depth;
    lv->is_const = is_const;
    lv->is_param = is_param;
    lv->is_mut_param = is_mut_param;
    lv->pass_by_ptr = (is_mut_param && ty > 0 && G.types[ty].kind != TY_SLICE) ? 1u : 0u;
    lv->c_id = ++G.next_cid;
    return id;
}

/* Separate lexical scope stack so LocalVar records persist for codegen */
static int32_t  S_SCOPE_IDS[MAX_LOCALS];
static uint32_t S_SCOPE_LEN = 0u;

static int32_t scope_lookup(StrRef name) {
    for (int32_t i = (int32_t)S_SCOPE_LEN - 1; i >= 0; --i) {
        int32_t lid = S_SCOPE_IDS[i];
        if (str_eq(G.locals[lid].name, name)) return lid;
    }
    return -1;
}

static int32_t scope_add(StrRef name, int32_t ty, uint8_t is_const,
                         uint8_t is_param, uint8_t is_mut_param) {
    int32_t lid = push_local(name, ty, is_const, is_param, is_mut_param);
    if (lid >= 0 && S_SCOPE_LEN < MAX_LOCALS) {
        S_SCOPE_IDS[S_SCOPE_LEN++] = lid;
    }
    return lid;
}

static void scope_pop_to(uint32_t saved_len, uint32_t saved_facts) {
    S_SCOPE_LEN = saved_len;
    G.fact_count = saved_facts;
}

/* ---------------- Path-sensitive VarBound Facts (AARA + BCE) ---------------- */

static void add_fact(int32_t local_id, bool has_lo, int64_t lo, bool has_hi, int64_t hi) {
    if (local_id < 0 || G.fact_count >= MAX_FACTS) return;
    VarBound *f = &G.facts[G.fact_count++];
    f->local_id = local_id;
    f->has_lo = has_lo ? 1u : 0u;
    f->has_hi = has_hi ? 1u : 0u;
    f->lo = lo;
    f->hi = hi;
    f->scope_depth = G.scope_depth;
}

static void invalidate_facts_for(int32_t local_id) {
    for (uint32_t i = 0u; i < G.fact_count; ++i) {
        if (G.facts[i].local_id == local_id) {
            G.facts[i].local_id = -1;
        }
    }
}

static void query_local_bounds(int32_t lid, bool *has_lo, int64_t *lo,
                               bool *has_hi, int64_t *hi) {
    *has_lo = false; *has_hi = false; *lo = 0; *hi = 0;
    if (lid < 0) return;
    const LocalVar *lv = &G.locals[lid];
    if (lv->is_const && lv->has_const_int) {
        *has_lo = true; *lo = lv->const_ival;
        *has_hi = true; *hi = lv->const_ival;
        return;
    }
    if (lv->ty > 0 && G.types[lv->ty].kind == TY_UINT) {
        *has_lo = true;
        *lo = 0;
        if (G.types[lv->ty].bits <= 8u) {
            *has_hi = true;
            *hi = (int64_t)((1ULL << G.types[lv->ty].bits) - 1ULL);
        }
    }
    for (uint32_t i = 0u; i < G.fact_count; ++i) {
        if (G.facts[i].local_id != lid) continue;
        if (G.facts[i].has_lo) {
            if (!*has_lo || G.facts[i].lo > *lo) { *has_lo = true; *lo = G.facts[i].lo; }
        }
        if (G.facts[i].has_hi) {
            if (!*has_hi || G.facts[i].hi < *hi) { *has_hi = true; *hi = G.facts[i].hi; }
        }
    }
}

static bool eval_sema_const_int(int32_t eid, int64_t *out_val) {
    if (eid < 0) return false;
    const Expr *e = &G.exprs[eid];
    if (e->has_const_val) { *out_val = e->const_ival; return true; }
    switch (e->kind) {
    case EXPR_INT:
        if (e->ival > (uint64_t)INT64_MAX) return false;
        *out_val = (int64_t)e->ival;
        return true;
    case EXPR_IDENT:
        if (e->sym_kind == 1u && e->sym_id >= 0 &&
            G.locals[e->sym_id].is_const && G.locals[e->sym_id].has_const_int) {
            *out_val = G.locals[e->sym_id].const_ival;
            return true;
        }
        if (e->sym_kind == 2u && e->sym_id >= 0 && G.consts[e->sym_id].has_const_int) {
            *out_val = G.consts[e->sym_id].ival;
            return true;
        }
        return false;
    case EXPR_UNARY: {
        if (e->op == UOP_NEG && G.exprs[e->lhs].kind == EXPR_INT &&
            G.exprs[e->lhs].ival == 9223372036854775808ULL) {
            *out_val = INT64_MIN;
            return true;
        }
        int64_t v = 0;
        if (!eval_sema_const_int(e->lhs, &v)) return false;
        if (e->op == UOP_NEG) return safe_i64_neg(v, out_val);
        if (e->op == UOP_BITNOT) { *out_val = ~v; return true; }
        return false;
    }
    case EXPR_BINARY: {
        int64_t a = 0, b = 0;
        if (!eval_sema_const_int(e->lhs, &a) || !eval_sema_const_int(e->rhs, &b)) return false;
        switch (e->op) {
        case BOP_ADD: return safe_i64_add(a, b, out_val);
        case BOP_SUB: return safe_i64_sub(a, b, out_val);
        case BOP_MUL: return safe_i64_mul(a, b, out_val);
        case BOP_DIV: return safe_i64_div(a, b, out_val);
        case BOP_MOD: return safe_i64_mod(a, b, out_val);
        default: return false;
        }
    }
    case EXPR_CAST: {
        int64_t v = 0;
        if (!eval_sema_const_int(e->lhs, &v)) return false;
        if (ty_is_concrete_int(e->target_ty)) { *out_val = v; return true; }
        return false;
    }
    default:
        return false;
    }
}

static void expr_bounds(int32_t eid, bool *has_lo, int64_t *lo,
                        bool *has_hi, int64_t *hi) {
    *has_lo = false; *has_hi = false; *lo = 0; *hi = 0;
    if (eid < 0) return;
    int64_t cv = 0;
    if (eval_sema_const_int(eid, &cv)) {
        *has_lo = true; *lo = cv;
        *has_hi = true; *hi = cv;
        return;
    }
    const Expr *e = &G.exprs[eid];
    if (e->kind == EXPR_IDENT && e->sym_kind == 1u && e->sym_id >= 0) {
        query_local_bounds(e->sym_id, has_lo, lo, has_hi, hi);
        return;
    }
    if (e->kind == EXPR_CALL && e->sym_kind == 5u) {
        const Expr *cal = &G.exprs[e->lhs];
        if (str_eq_c(cal->name, "min") && e->list_count == 2u) {
            bool alo, ahi, blo, bhi;
            int64_t al, ah, bl, bh;
            expr_bounds((int32_t)G.idx_pool[e->list_start], &alo, &al, &ahi, &ah);
            expr_bounds((int32_t)G.idx_pool[e->list_start + 1u], &blo, &bl, &bhi, &bh);
            if (alo && blo) { *has_lo = true; *lo = (al < bl) ? al : bl; }
            if (ahi && bhi) { *has_hi = true; *hi = (ah < bh) ? ah : bh; }
            else if (ahi)   { *has_hi = true; *hi = ah; }
            else if (bhi)   { *has_hi = true; *hi = bh; }
            return;
        }
        if (str_eq_c(cal->name, "max") && e->list_count == 2u) {
            bool alo, ahi, blo, bhi;
            int64_t al, ah, bl, bh;
            expr_bounds((int32_t)G.idx_pool[e->list_start], &alo, &al, &ahi, &ah);
            expr_bounds((int32_t)G.idx_pool[e->list_start + 1u], &blo, &bl, &bhi, &bh);
            if (alo && blo) { *has_lo = true; *lo = (al > bl) ? al : bl; }
            else if (alo)   { *has_lo = true; *lo = al; }
            else if (blo)   { *has_lo = true; *lo = bl; }
            if (ahi && bhi) { *has_hi = true; *hi = (ah > bh) ? ah : bh; }
            return;
        }
        if (str_eq_c(cal->name, "clamp") && e->list_count == 3u) {
            bool llo, lhi, hlo, hhi;
            int64_t ll, lh, hl, hh;
            expr_bounds((int32_t)G.idx_pool[e->list_start + 1u], &llo, &ll, &lhi, &lh);
            expr_bounds((int32_t)G.idx_pool[e->list_start + 2u], &hlo, &hl, &hhi, &hh);
            if (llo) { *has_lo = true; *lo = ll; }
            if (hhi) { *has_hi = true; *hi = hh; }
            return;
        }
    }
    if (e->kind == EXPR_BINARY) {
        bool alo, ahi, blo, bhi;
        int64_t al, ah, bl, bh;
        expr_bounds(e->lhs, &alo, &al, &ahi, &ah);
        expr_bounds(e->rhs, &blo, &bl, &bhi, &bh);
        if (e->op == BOP_ADD) {
            if (alo && blo) { *has_lo = true; *lo = al + bl; }
            if (ahi && bhi) { *has_hi = true; *hi = ah + bh; }
        } else if (e->op == BOP_SUB) {
            if (alo && bhi) { *has_lo = true; *lo = al - bh; }
            if (ahi && blo) { *has_hi = true; *hi = ah - bl; }
        }
        return;
    }
    if (e->kind == EXPR_CAST && e->target_ty > 0 && G.types[e->target_ty].kind == TY_UINT) {
        *has_lo = true; *lo = 0;
        if (G.types[e->target_ty].bits <= 8u) {
            *has_hi = true; *hi = (int64_t)((1ULL << G.types[e->target_ty].bits) - 1ULL);
        }
        return;
    }
    /* Unsigned expressions always have lo >= 0 */
    if (e->ty > 0 && G.types[e->ty].kind == TY_UINT) {
        *has_lo = true; *lo = 0;
    }
}

static void record_cmp_fact(int32_t lhs, int32_t op, int32_t rhs, bool negated) {
    if (negated) {
        switch (op) {
        case BOP_LT: op = BOP_GE; break;
        case BOP_LE: op = BOP_GT; break;
        case BOP_GT: op = BOP_LE; break;
        case BOP_GE: op = BOP_LT; break;
        case BOP_EQ: op = BOP_NE; break;
        case BOP_NE: op = BOP_EQ; break;
        default: return;
        }
    }
    const Expr *le = &G.exprs[lhs];
    const Expr *re = &G.exprs[rhs];
    int64_t kv = 0;
    /* var op const */
    if (le->kind == EXPR_IDENT && le->sym_kind == 1u && eval_sema_const_int(rhs, &kv)) {
        if (op == BOP_LE) add_fact(le->sym_id, false, 0, true, kv);
        else if (op == BOP_LT) add_fact(le->sym_id, false, 0, true, kv - 1);
        else if (op == BOP_GE) add_fact(le->sym_id, true, kv, false, 0);
        else if (op == BOP_GT) add_fact(le->sym_id, true, kv + 1, false, 0);
        else if (op == BOP_EQ) add_fact(le->sym_id, true, kv, true, kv);
    }
    /* const op var */
    if (re->kind == EXPR_IDENT && re->sym_kind == 1u && eval_sema_const_int(lhs, &kv)) {
        if (op == BOP_LE) add_fact(re->sym_id, true, kv, false, 0);
        else if (op == BOP_LT) add_fact(re->sym_id, true, kv + 1, false, 0);
        else if (op == BOP_GE) add_fact(re->sym_id, false, 0, true, kv);
        else if (op == BOP_GT) add_fact(re->sym_id, false, 0, true, kv - 1);
        else if (op == BOP_EQ) add_fact(re->sym_id, true, kv, true, kv);
    }
}

static void extract_cond_facts(int32_t cond_eid, bool negated) {
    if (cond_eid < 0) return;
    const Expr *e = &G.exprs[cond_eid];
    if (e->kind == EXPR_UNARY && e->op == UOP_NOT) {
        extract_cond_facts(e->lhs, !negated);
        return;
    }
    if (e->kind == EXPR_BINARY) {
        if (!negated && e->op == BOP_AND) {
            extract_cond_facts(e->lhs, false);
            extract_cond_facts(e->rhs, false);
            return;
        }
        if (negated && e->op == BOP_OR) {
            extract_cond_facts(e->lhs, true);
            extract_cond_facts(e->rhs, true);
            return;
        }
        if (is_cmp_bop(e->op)) {
            record_cmp_fact(e->lhs, e->op, e->rhs, negated);
            return;
        }
    }
    if (e->kind == EXPR_CHAIN_CMP && !negated) {
        for (uint32_t i = 0u; i + 1u < e->list_count; ++i) {
            int32_t a = (int32_t)G.idx_pool[e->list_start + i];
            int32_t b = (int32_t)G.idx_pool[e->list_start + i + 1u];
            int32_t op = (int32_t)G.idx_pool[e->aux_start + i];
            record_cmp_fact(a, op, b, false);
        }
    }
}

static bool stmt_always_exits(int32_t st_id);

static bool expr_always_exits(int32_t eid) {
    if (eid < 0) return false;
    const Expr *e = &G.exprs[eid];
    if (e->kind == EXPR_IF) {
        return e->third >= 0 && stmt_always_exits(e->rhs) && stmt_always_exits(e->third);
    }
    if (e->kind == EXPR_SWITCH) {
        if (e->list_count == 0u) return false;
        bool has_wild = false;
        for (uint32_t i = 0u; i < e->list_count; ++i) {
            const SwitchArm *arm = &G.arms[e->list_start + i];
            if (arm->is_wild) has_wild = true;
            if (arm->body_expr >= 0) {
                if (!expr_always_exits(arm->body_expr)) return false;
            } else if (!stmt_always_exits(arm->body_stmt)) {
                return false;
            }
        }
        return has_wild;
    }
    return false;
}

static bool stmt_always_exits(int32_t st_id) {
    if (st_id < 0) return false;
    const Stmt *st = &G.stmts[st_id];
    switch (st->kind) {
    case STMT_RETURN:
    case STMT_STOP:
    case STMT_NEXT:
        return true;
    case STMT_BLOCK:
        for (uint32_t i = 0u; i < st->list_count; ++i) {
            if (stmt_always_exits((int32_t)G.idx_pool[st->list_start + i])) return true;
        }
        if (st->tail_expr >= 0 && expr_always_exits(st->tail_expr)) return true;
        return false;
    case STMT_EXPR:
        return expr_always_exits(st->lhs);
    case STMT_IF:
        return st->else_body >= 0 && stmt_always_exits(st->body) && stmt_always_exits(st->else_body);
    default:
        return false;
    }
}

static int32_t check_expr(int32_t eid, int32_t expected_ty);
static int32_t check_stmt(int32_t st_id, int32_t expected_blk_ty);

static int32_t find_struct_field(int32_t struct_id, StrRef name) {
    const StructDef *sd = &G.structs[struct_id];
    for (uint32_t i = 0u; i < sd->field_count; ++i) {
        if (str_eq(G.fields[sd->field_start + i].name, name)) {
            return (int32_t)(sd->field_start + i);
        }
    }
    return -1;
}

static int32_t lvalue_root_local(int32_t eid) {
    while (eid >= 0) {
        const Expr *e = &G.exprs[eid];
        if (e->kind == EXPR_IDENT) {
            return (e->sym_kind == 1u) ? e->sym_id : -1;
        }
        if (e->kind == EXPR_FIELD || e->kind == EXPR_INDEX) {
            eid = e->lhs;
            continue;
        }
        break;
    }
    return -1;
}

static bool is_addressable_lvalue(int32_t eid) {
    if (eid < 0) return false;
    const Expr *e = &G.exprs[eid];
    if (e->kind == EXPR_IDENT) return (e->sym_kind == 1u && e->sym_id >= 0);
    if (e->kind == EXPR_INDEX) return true;
    if (e->kind == EXPR_FIELD) {
        int32_t rty = G.exprs[e->lhs].ty;
        if (rty > 0 && G.types[rty].kind == TY_STRUCT &&
            G.structs[G.types[rty].def_id].layout == LAYOUT_PACKED) {
            return false;
        }
        return is_addressable_lvalue(e->lhs);
    }
    return false;
}

static void check_int_lit_range(uint64_t mag, bool is_neg, int32_t target_ty,
                                uint32_t line, uint32_t col) {
    if (target_ty <= 0 || !ty_is_concrete_int(target_ty)) return;
    const Type *t = &G.types[target_ty];
    uint16_t w = t->bits;
    if (t->kind == TY_UINT) {
        if (is_neg && mag > 0ULL) {
            diag_err("E2001", line, col, NULL,
                     "negative integer literal `-%llu` is out of range for `u%u`",
                     (unsigned long long)mag, (unsigned)w);
            return;
        }
        uint64_t max_u = (w >= 64u) ? UINT64_MAX : ((1ULL << w) - 1ULL);
        if (mag > max_u) {
            diag_err("E2001", line, col, NULL,
                     "integer literal `%llu` is out of range for `u%u` (0..=%llu)",
                     (unsigned long long)mag, (unsigned)w, (unsigned long long)max_u);
        }
    } else if (t->kind == TY_SINT) {
        if (is_neg) {
            uint64_t max_neg = (w >= 64u) ? (1ULL << 63u) : (1ULL << (w - 1u));
            if (mag > max_neg) {
                diag_err("E2001", line, col, NULL,
                         "integer literal `-%llu` is out of range for `i%u`",
                         (unsigned long long)mag, (unsigned)w);
            }
        } else {
            uint64_t max_pos = (w >= 64u) ? (uint64_t)INT64_MAX : ((1ULL << (w - 1u)) - 1ULL);
            if (mag > max_pos) {
                diag_err("E2001", line, col, NULL,
                         "integer literal `%llu` is out of range for `i%u`",
                         (unsigned long long)mag, (unsigned)w);
            }
        }
    }
}

/* Pre-scan a `while` loop body to invalidate pre-loop AARA bounds of any local mutated inside */
static void invalidate_mutated_in_expr_ast(int32_t eid);
static void invalidate_mutated_in_stmt_ast(int32_t st_id);

static void invalidate_mutated_root_name(int32_t eid) {
    while (eid >= 0) {
        const Expr *e = &G.exprs[eid];
        if (e->kind == EXPR_IDENT) {
            int32_t lid = scope_lookup(e->name);
            if (lid >= 0) invalidate_facts_for(lid);
            return;
        }
        if (e->kind == EXPR_FIELD || e->kind == EXPR_INDEX) {
            eid = e->lhs;
            continue;
        }
        return;
    }
}

static void invalidate_mutated_in_expr_ast(int32_t eid) {
    if (eid < 0) return;
    const Expr *e = &G.exprs[eid];
    switch (e->kind) {
    case EXPR_UNARY:
    case EXPR_CAST:
        invalidate_mutated_in_expr_ast(e->lhs);
        break;
    case EXPR_BINARY:
    case EXPR_INDEX:
    case EXPR_ARRAY_REP:
        invalidate_mutated_in_expr_ast(e->lhs);
        invalidate_mutated_in_expr_ast(e->rhs);
        break;
    case EXPR_TERNARY:
    case EXPR_SLICE:
        invalidate_mutated_in_expr_ast(e->lhs);
        invalidate_mutated_in_expr_ast(e->rhs);
        invalidate_mutated_in_expr_ast(e->third);
        break;
    case EXPR_FIELD:
        invalidate_mutated_in_expr_ast(e->lhs);
        break;
    case EXPR_CHAIN_CMP:
    case EXPR_ARRAY_LIT:
        for (uint32_t i = 0u; i < e->list_count; ++i) {
            invalidate_mutated_in_expr_ast((int32_t)G.idx_pool[e->list_start + i]);
        }
        break;
    case EXPR_STRUCT_LIT:
        for (uint32_t i = 0u; i < e->list_count; ++i) {
            invalidate_mutated_in_expr_ast(G.sinit[e->list_start + i].expr);
        }
        break;
    case EXPR_CALL:
    case EXPR_METHOD_CALL: {
        int32_t fid = -1;
        if (e->kind == EXPR_CALL && e->lhs >= 0 && G.exprs[e->lhs].kind == EXPR_IDENT) {
            fid = find_fn_by_name(G.exprs[e->lhs].name);
        } else if (e->kind == EXPR_METHOD_CALL) {
            fid = find_fn_by_name(e->name);
            if (fid >= 0 && G.fns[fid].param_count > 0u &&
                G.params[G.fns[fid].param_start].is_mut) {
                invalidate_mutated_root_name(e->lhs);
            }
            invalidate_mutated_in_expr_ast(e->lhs);
        }
        uint32_t p_off = (e->kind == EXPR_METHOD_CALL) ? 1u : 0u;
        for (uint32_t i = 0u; i < e->list_count; ++i) {
            int32_t ae = (int32_t)G.idx_pool[e->list_start + i];
            if (fid >= 0 && (i + p_off) < G.fns[fid].param_count &&
                G.params[G.fns[fid].param_start + i + p_off].is_mut) {
                invalidate_mutated_root_name(ae);
            }
            invalidate_mutated_in_expr_ast(ae);
        }
        break;
    }
    case EXPR_SWITCH:
        invalidate_mutated_in_expr_ast(e->lhs);
        for (uint32_t i = 0u; i < e->list_count; ++i) {
            const SwitchArm *arm = &G.arms[e->list_start + i];
            if (arm->body_expr >= 0) invalidate_mutated_in_expr_ast(arm->body_expr);
            if (arm->body_stmt >= 0) invalidate_mutated_in_stmt_ast(arm->body_stmt);
        }
        break;
    case EXPR_IF:
        invalidate_mutated_in_stmt_ast(e->cond_init_stmt);
        invalidate_mutated_in_expr_ast(e->lhs);
        invalidate_mutated_in_stmt_ast(e->rhs);
        invalidate_mutated_in_stmt_ast(e->third);
        break;
    default:
        break;
    }
}

static void invalidate_mutated_in_stmt_ast(int32_t st_id) {
    if (st_id < 0) return;
    const Stmt *st = &G.stmts[st_id];
    switch (st->kind) {
    case STMT_BLOCK:
        for (uint32_t i = 0u; i < st->list_count; ++i) {
            invalidate_mutated_in_stmt_ast((int32_t)G.idx_pool[st->list_start + i]);
        }
        invalidate_mutated_in_expr_ast(st->tail_expr);
        break;
    case STMT_ASSIGN:
        invalidate_mutated_root_name(st->lhs);
        invalidate_mutated_in_expr_ast(st->lhs);
        invalidate_mutated_in_expr_ast(st->rhs);
        break;
    case STMT_VAR:
    case STMT_CONST:
    case STMT_RETURN:
        invalidate_mutated_in_expr_ast(st->rhs);
        break;
    case STMT_EXPR:
        invalidate_mutated_in_expr_ast(st->lhs);
        break;
    case STMT_IF:
        invalidate_mutated_in_stmt_ast(st->cond_init);
        invalidate_mutated_in_expr_ast(st->lhs);
        invalidate_mutated_in_stmt_ast(st->body);
        invalidate_mutated_in_stmt_ast(st->else_body);
        break;
    case STMT_WHILE:
        invalidate_mutated_in_stmt_ast(st->cond_init);
        invalidate_mutated_in_expr_ast(st->lhs);
        invalidate_mutated_in_stmt_ast(st->body);
        break;
    case STMT_FOR:
        invalidate_mutated_in_expr_ast(st->lhs);
        invalidate_mutated_in_expr_ast(st->rhs);
        invalidate_mutated_in_stmt_ast(st->body);
        break;
    default:
        break;
    }
}

static bool is_mutable_lvalue(int32_t eid) {
    if (eid < 0) return false;
    const Expr *e = &G.exprs[eid];
    if (e->kind == EXPR_IDENT) {
        if (e->sym_kind == 1u && e->sym_id >= 0) {
            const LocalVar *lv = &G.locals[e->sym_id];
            if (lv->is_const) return false;
            if (lv->is_param && !lv->is_mut_param) {
                /* Mutable slice parameter elements are mutable, but the binding itself is not */
                return false;
            }
            return true;
        }
        return false;
    }
    if (e->kind == EXPR_FIELD) {
        return is_mutable_lvalue(e->lhs);
    }
    if (e->kind == EXPR_INDEX) {
        int32_t lty = G.exprs[e->lhs].ty;
        if (lty > 0 && G.types[lty].kind == TY_SLICE) {
            return G.types[lty].is_const == 0u;
        }
        return is_mutable_lvalue(e->lhs);
    }
    return false;
}

static int32_t check_call_args(int32_t fn_id, uint32_t arg_start, uint32_t arg_count,
                               int32_t ufcs_recv, uint32_t line, uint32_t col) {
    const FnDef *fd = &G.fns[fn_id];
    uint32_t total = arg_count + (ufcs_recv >= 0 ? 1u : 0u);
    if (total != fd->param_count) {
        diag_err("E2003", line, col, NULL,
                 "function `%.*s` expects %u argument(s), got %u",
                 (int)fd->name.len, str_ptr(fd->name), fd->param_count, total);
        return fd->ret_ty;
    }
    for (uint32_t i = 0u; i < fd->param_count; ++i) {
        const ParamDef *pd = &G.params[fd->param_start + i];
        int32_t ae = (ufcs_recv >= 0)
                         ? ((i == 0u) ? ufcs_recv : (int32_t)G.idx_pool[arg_start + i - 1u])
                         : (int32_t)G.idx_pool[arg_start + i];
        int32_t aty = (ufcs_recv >= 0 && i == 0u) ? G.exprs[ae].ty : check_expr(ae, pd->ty);
        if (!can_coerce(aty, pd->ty)) {
            diag_err("E2004", G.exprs[ae].line, G.exprs[ae].col, NULL,
                     "argument %u of `%.*s` has incompatible type",
                     i + 1u, (int)fd->name.len, str_ptr(fd->name));
        }
        if (pd->is_mut && G.types[pd->ty].kind != TY_SLICE) {
            if (!is_mutable_lvalue(ae)) {
                diag_err("E2005", G.exprs[ae].line, G.exprs[ae].col,
                         "pass a mutable local variable or `mut` parameter",
                         "cannot pass immutable value to `mut` parameter `%.*s`",
                         (int)pd->name.len, str_ptr(pd->name));
            } else if (!is_addressable_lvalue(ae)) {
                diag_err("E2005", G.exprs[ae].line, G.exprs[ae].col,
                         "copy the bit-packed field into a local variable, pass it, then assign back",
                         "cannot pass bit-packed struct field to `mut` parameter `%.*s`",
                         (int)pd->name.len, str_ptr(pd->name));
            }
            int32_t root_lid = lvalue_root_local(ae);
            if (root_lid >= 0) invalidate_facts_for(root_lid);
        }
        if (G.types[pd->ty].kind == TY_SLICE && G.types[pd->ty].is_const == 0u) {
            if (aty > 0 && G.types[aty].kind == TY_SLICE && G.types[aty].is_const == 1u) {
                diag_err("E2005", G.exprs[ae].line, G.exprs[ae].col, NULL,
                         "cannot pass `const T[]` slice to mutable `T[]` parameter");
            }
        }
    }
    return fd->ret_ty;
}

static int32_t check_expr(int32_t eid, int32_t expected_ty) {
    if (eid < 0) return 0;
    Expr *e = &G.exprs[eid];

    switch (e->kind) {
    case EXPR_INT: {
        if (e->suffix_bits > 0) {
            e->ty = e->suffix_signed ? G.ty_sint[e->suffix_bits] : G.ty_uint[e->suffix_bits];
        } else if (expected_ty > 0 && ty_is_concrete_int(expected_ty)) {
            e->ty = expected_ty;
        } else {
            e->ty = G.ty_untyped_int;
        }
        if (ty_is_concrete_int(e->ty)) {
            check_int_lit_range(e->ival, false, e->ty, e->line, e->col);
        }
        if (e->ival <= (uint64_t)INT64_MAX) {
            e->has_const_val = 1u;
            e->const_ival = (int64_t)e->ival;
        }
        return e->ty;
    }
    case EXPR_FLOAT: {
        if (e->suffix_float) {
            e->ty = (e->suffix_bits == 32) ? G.ty_f32 : G.ty_f64;
        } else if (expected_ty == G.ty_f32 || expected_ty == G.ty_f64) {
            e->ty = expected_ty;
        } else {
            e->ty = G.ty_untyped_float;
        }
        return e->ty;
    }
    case EXPR_BOOL:
        e->ty = G.ty_bool;
        return e->ty;
    case EXPR_STR:
        e->ty = G.ty_cstr;
        return e->ty;

    case EXPR_IDENT: {
        int32_t lid = scope_lookup(e->name);
        if (lid >= 0) {
            e->sym_kind = 1u;
            e->sym_id = lid;
            e->ty = G.locals[lid].ty;
            if (G.locals[lid].is_const && G.locals[lid].has_const_int) {
                e->has_const_val = 1u;
                e->const_ival = G.locals[lid].const_ival;
            }
            return e->ty;
        }
        int32_t cid = find_const_by_name(e->name);
        if (cid >= 0) {
            e->sym_kind = 2u;
            e->sym_id = cid;
            e->ty = G.consts[cid].ty;
            if (G.consts[cid].has_const_int) {
                e->has_const_val = 1u;
                e->const_ival = G.consts[cid].ival;
            }
            return e->ty;
        }
        int32_t fid = find_fn_by_name(e->name);
        if (fid >= 0) {
            e->sym_kind = 3u;
            e->sym_id = fid;
            e->ty = G.fns[fid].ret_ty;
            return e->ty;
        }
        if (str_eq_c(e->name, "select") || str_eq_c(e->name, "min") ||
            str_eq_c(e->name, "max")    || str_eq_c(e->name, "clamp") ||
            str_eq_c(e->name, "abs")    || str_eq_c(e->name, "print_i64") ||
            str_eq_c(e->name, "print_f64") || str_eq_c(e->name, "print_str") ||
            str_eq_c(e->name, "printf")) {
            e->sym_kind = 5u;
            e->ty = G.ty_void;
            return e->ty;
        }
        /* Could be an Enum name used in `Enum.Variant` (handled by EXPR_FIELD) */
        int32_t enid = find_enum_by_name(e->name);
        if (enid >= 0) {
            e->sym_kind = 4u;
            e->sym_id = enid;
            e->ty = G.enums[enid].ty_id;
            return e->ty;
        }
        diag_err("E2006", e->line, e->col, NULL,
                 "undefined identifier `%.*s`", (int)e->name.len, str_ptr(e->name));
        e->ty = 0;
        return 0;
    }

    case EXPR_UNARY: {
        if (e->op == UOP_NEG && e->lhs >= 0 && G.exprs[e->lhs].kind == EXPR_INT) {
            Expr *sub = &G.exprs[e->lhs];
            int32_t t = 0;
            if (sub->suffix_bits > 0) {
                t = sub->suffix_signed ? G.ty_sint[sub->suffix_bits] : G.ty_uint[sub->suffix_bits];
            } else if (expected_ty > 0 && ty_is_concrete_int(expected_ty)) {
                t = expected_ty;
            } else {
                t = G.ty_untyped_int;
            }
            sub->ty = t;
            if (ty_is_concrete_int(t)) {
                check_int_lit_range(sub->ival, true, t, e->line, e->col);
            }
            e->ty = t;
            if (sub->ival == 9223372036854775808ULL) {
                e->has_const_val = 1u;
                e->const_ival = INT64_MIN;
            } else if (sub->ival <= (uint64_t)INT64_MAX) {
                e->has_const_val = 1u;
                e->const_ival = -(int64_t)sub->ival;
            }
            return e->ty;
        }
        int32_t sub_ty = check_expr(e->lhs, expected_ty);
        if (e->op == UOP_NOT) {
            if (sub_ty > 0 && sub_ty != G.ty_bool) {
                diag_err("E2007", e->line, e->col, NULL, "`not` requires a `bool` operand");
            }
            e->ty = G.ty_bool;
            return e->ty;
        }
        if (e->op == UOP_NEG) {
            if (sub_ty > 0 && !ty_is_numeric(sub_ty)) {
                diag_err("E2007", e->line, e->col, NULL, "unary `-` requires a numeric operand");
            } else if (sub_ty > 0 && ty_is_unsigned(sub_ty)) {
                diag_err("E2007", e->line, e->col, "cast to a signed type or use `0u -% x` for modular negation",
                         "unary `-` cannot be applied to unsigned integer");
            }
            e->ty = sub_ty;
            if (G.exprs[e->lhs].has_const_val) {
                int64_t nv = 0;
                if (safe_i64_neg(G.exprs[e->lhs].const_ival, &nv)) {
                    e->has_const_val = 1u;
                    e->const_ival = nv;
                }
            }
            return e->ty;
        }
        /* UOP_BITNOT */
        if (sub_ty > 0 && !ty_is_int(sub_ty)) {
            diag_err("E2007", e->line, e->col, NULL, "`~` requires an integer operand");
        }
        e->ty = sub_ty;
        return e->ty;
    }

    case EXPR_BINARY: {
        int32_t op = e->op;
        if (op == BOP_AND || op == BOP_OR) {
            int32_t lt = check_expr(e->lhs, G.ty_bool);
            int32_t rt = check_expr(e->rhs, G.ty_bool);
            if (lt > 0 && lt != G.ty_bool) diag_err("E2007", e->line, e->col, NULL, "`%s` requires `bool` operands", bop_str(op));
            if (rt > 0 && rt != G.ty_bool) diag_err("E2007", e->line, e->col, NULL, "`%s` requires `bool` operands", bop_str(op));
            e->ty = G.ty_bool;
            return e->ty;
        }
        if (is_cmp_bop(op)) {
            int32_t lt = check_expr(e->lhs, 0);
            int32_t rt = check_expr(e->rhs, (lt > 0 && ty_is_concrete_int(lt)) ? lt : 0);
            if (lt == G.ty_untyped_int && ty_is_concrete_int(rt)) {
                G.exprs[e->lhs].ty = rt; lt = rt;
            }
            if (lt > 0 && rt > 0) {
                bool ok = (ty_is_numeric(lt) && ty_is_numeric(rt)) ||
                          (lt == G.ty_bool && rt == G.ty_bool && (op == BOP_EQ || op == BOP_NE)) ||
                          (G.types[lt].kind == TY_ENUM && types_equal(lt, rt) && (op == BOP_EQ || op == BOP_NE));
                if (!ok) {
                    diag_err("E2007", e->line, e->col, NULL,
                             "incompatible operand types for comparison `%s`", bop_str(op));
                }
            }
            e->ty = G.ty_bool;
            return e->ty;
        }
        if (op == BOP_SHL || op == BOP_SHR) {
            int32_t lt = check_expr(e->lhs, expected_ty);
            int32_t rt = check_expr(e->rhs, 0);
            if (lt > 0 && !ty_is_int(lt)) diag_err("E2007", e->line, e->col, NULL, "shift requires integer operands");
            if (rt > 0 && !ty_is_int(rt)) diag_err("E2007", e->line, e->col, NULL, "shift count must be an integer");
            e->ty = lt;
            return e->ty;
        }
        int32_t lt = check_expr(e->lhs, expected_ty);
        int32_t rt = check_expr(e->rhs, (lt > 0 && lt != G.ty_untyped_int && lt != G.ty_untyped_float) ? lt : expected_ty);
        int32_t u = unify_types(lt, rt);
        if (u == 0 && lt > 0 && rt > 0) {
            diag_err("E2007", e->line, e->col, "use an explicit cast like `i64(x)` or `u32(x)`",
                     "mismatched operand types for `%s`", bop_str(op));
            u = lt;
        }
        if (op == BOP_WADD || op == BOP_WSUB || op == BOP_WMUL ||
            op == BOP_SADD || op == BOP_SSUB || op == BOP_BAND ||
            op == BOP_BOR  || op == BOP_BXOR || op == BOP_MOD) {
            if (u > 0 && !ty_is_int(u)) {
                diag_err("E2007", e->line, e->col, NULL, "`%s` requires integer operands", bop_str(op));
            }
        } else {
            if (u > 0 && !ty_is_numeric(u)) {
                diag_err("E2007", e->line, e->col, NULL, "`%s` requires numeric operands", bop_str(op));
            }
        }
        e->ty = u;
        if (G.exprs[e->lhs].has_const_val && G.exprs[e->rhs].has_const_val) {
            int64_t a = G.exprs[e->lhs].const_ival, b = G.exprs[e->rhs].const_ival;
            bool ok = false;
            int64_t r = 0;
            switch (op) {
            case BOP_ADD: ok = safe_i64_add(a, b, &r); break;
            case BOP_SUB: ok = safe_i64_sub(a, b, &r); break;
            case BOP_MUL: ok = safe_i64_mul(a, b, &r); break;
            case BOP_DIV: ok = safe_i64_div(a, b, &r); break;
            case BOP_MOD: ok = safe_i64_mod(a, b, &r); break;
            default: ok = false; break;
            }
            if (ok) { e->has_const_val = 1u; e->const_ival = r; }
        }
        return e->ty;
    }

    case EXPR_CHAIN_CMP: {
        for (uint32_t i = 0u; i < e->list_count; ++i) {
            int32_t oe = (int32_t)G.idx_pool[e->list_start + i];
            int32_t ot = check_expr(oe, 0);
            if (ot > 0 && !ty_is_numeric(ot)) {
                diag_err("E2007", G.exprs[oe].line, G.exprs[oe].col, NULL,
                         "chained comparison requires numeric operands");
            }
        }
        e->ty = G.ty_bool;
        return e->ty;
    }

    case EXPR_TERNARY: {
        int32_t ct = check_expr(e->lhs, G.ty_bool);
        if (ct > 0 && ct != G.ty_bool) {
            diag_err("E2007", e->line, e->col, NULL, "ternary condition must be `bool`");
        }
        int32_t tt = check_expr(e->rhs, expected_ty);
        int32_t ft = check_expr(e->third, (tt > 0 && tt != G.ty_untyped_int) ? tt : expected_ty);
        int32_t u = unify_types(tt, ft);
        if (u == 0 && tt > 0 && ft > 0) {
            diag_err("E2007", e->line, e->col, NULL, "ternary branches have incompatible types");
            u = tt;
        }
        e->ty = u;
        return e->ty;
    }

    case EXPR_CAST: {
        int32_t st = check_expr(e->lhs, 0);
        if (st > 0 && !ty_is_numeric(st) && st != G.ty_bool && G.types[st].kind != TY_ENUM) {
            diag_err("E2008", e->line, e->col, NULL, "invalid cast operand type");
        }
        e->ty = e->target_ty;
        if (G.exprs[e->lhs].has_const_val && ty_is_concrete_int(e->target_ty)) {
            e->has_const_val = 1u;
            e->const_ival = G.exprs[e->lhs].const_ival;
        }
        return e->ty;
    }

    case EXPR_SIZEOF:
        e->ty = G.ty_uint[64];
        return e->ty;

    case EXPR_CALL: {
        int32_t cal = e->lhs;
        (void)check_expr(cal, 0);
        if (G.exprs[cal].kind == EXPR_IDENT && G.exprs[cal].sym_kind == 5u) {
            e->sym_kind = 5u;
            StrRef bn = G.exprs[cal].name;
            if (str_eq_c(bn, "select")) {
                if (e->list_count != 3u) {
                    diag_err("E2003", e->line, e->col, NULL, "`select` expects 3 arguments");
                    e->ty = 0; return 0;
                }
                int32_t c0 = check_expr((int32_t)G.idx_pool[e->list_start], G.ty_bool);
                if (c0 > 0 && c0 != G.ty_bool) diag_err("E2007", e->line, e->col, NULL, "`select` first argument must be `bool`");
                int32_t a1 = check_expr((int32_t)G.idx_pool[e->list_start + 1u], expected_ty);
                int32_t a2 = check_expr((int32_t)G.idx_pool[e->list_start + 2u], (a1 > 0 && a1 != G.ty_untyped_int) ? a1 : expected_ty);
                e->ty = unify_types(a1, a2);
                if (e->ty == 0) e->ty = a1;
                return e->ty;
            }
            if (str_eq_c(bn, "min") || str_eq_c(bn, "max")) {
                if (e->list_count != 2u) {
                    diag_err("E2003", e->line, e->col, NULL, "`%.*s` expects 2 arguments", (int)bn.len, str_ptr(bn));
                    e->ty = 0; return 0;
                }
                int32_t a0 = check_expr((int32_t)G.idx_pool[e->list_start], expected_ty);
                int32_t a1 = check_expr((int32_t)G.idx_pool[e->list_start + 1u], (a0 > 0 && a0 != G.ty_untyped_int) ? a0 : expected_ty);
                e->ty = unify_types(a0, a1);
                if (e->ty == 0) e->ty = a0;
                return e->ty;
            }
            if (str_eq_c(bn, "clamp")) {
                if (e->list_count != 3u) {
                    diag_err("E2003", e->line, e->col, NULL, "`clamp` expects 3 arguments");
                    e->ty = 0; return 0;
                }
                int32_t a0 = check_expr((int32_t)G.idx_pool[e->list_start], expected_ty);
                int32_t hint = (a0 > 0 && a0 != G.ty_untyped_int) ? a0 : expected_ty;
                int32_t a1 = check_expr((int32_t)G.idx_pool[e->list_start + 1u], hint);
                int32_t a2 = check_expr((int32_t)G.idx_pool[e->list_start + 2u], hint);
                int32_t u = unify_types(a0, a1);
                u = unify_types(u, a2);
                e->ty = (u != 0) ? u : a0;
                return e->ty;
            }
            if (str_eq_c(bn, "abs")) {
                if (e->list_count != 1u) {
                    diag_err("E2003", e->line, e->col, NULL, "`abs` expects 1 argument");
                    e->ty = 0; return 0;
                }
                int32_t a0 = check_expr((int32_t)G.idx_pool[e->list_start], expected_ty);
                e->ty = ty_concretize(a0);
                return e->ty;
            }
            if (str_eq_c(bn, "print_i64")) {
                if (e->list_count != 1u && e->list_count != 2u) {
                    diag_err("E2003", e->line, e->col, NULL, "`print_i64` expects 1 or 2 arguments");
                    e->ty = 0; return 0;
                }
                G.uses_stdio = 1u;
                if (e->list_count == 2u) {
                    int32_t a0 = check_expr((int32_t)G.idx_pool[e->list_start], G.ty_cstr);
                    if (a0 > 0 && a0 != G.ty_cstr) {
                        diag_err("E2007", e->line, e->col, NULL, "`print_i64` label must be `cstr`");
                    }
                    int32_t a1 = check_expr((int32_t)G.idx_pool[e->list_start + 1u], G.ty_sint[64]);
                    if (a1 > 0 && !ty_is_int(a1)) {
                        diag_err("E2007", e->line, e->col, NULL, "`print_i64` value must be integer");
                    }
                } else {
                    int32_t a0 = check_expr((int32_t)G.idx_pool[e->list_start], G.ty_sint[64]);
                    if (a0 > 0 && !ty_is_int(a0)) {
                        diag_err("E2007", e->line, e->col, NULL, "`print_i64` value must be integer");
                    }
                }
                e->ty = G.ty_void;
                return e->ty;
            }
            if (str_eq_c(bn, "print_f64")) {
                if (e->list_count != 1u && e->list_count != 2u) {
                    diag_err("E2003", e->line, e->col, NULL, "`print_f64` expects 1 or 2 arguments");
                    e->ty = 0; return 0;
                }
                G.uses_stdio = 1u;
                if (e->list_count == 2u) {
                    int32_t a0 = check_expr((int32_t)G.idx_pool[e->list_start], G.ty_cstr);
                    if (a0 > 0 && a0 != G.ty_cstr) {
                        diag_err("E2007", e->line, e->col, NULL, "`print_f64` label must be `cstr`");
                    }
                    int32_t a1 = check_expr((int32_t)G.idx_pool[e->list_start + 1u], G.ty_f64);
                    if (a1 > 0 && !ty_is_float(a1)) {
                        diag_err("E2007", e->line, e->col, NULL, "`print_f64` value must be float");
                    }
                } else {
                    int32_t a0 = check_expr((int32_t)G.idx_pool[e->list_start], G.ty_f64);
                    if (a0 > 0 && !ty_is_float(a0)) {
                        diag_err("E2007", e->line, e->col, NULL, "`print_f64` value must be float");
                    }
                }
                e->ty = G.ty_void;
                return e->ty;
            }
            if (str_eq_c(bn, "print_str")) {
                if (e->list_count != 1u) {
                    diag_err("E2003", e->line, e->col, NULL, "`print_str` expects 1 argument");
                    e->ty = 0; return 0;
                }
                G.uses_stdio = 1u;
                int32_t a0 = check_expr((int32_t)G.idx_pool[e->list_start], G.ty_cstr);
                if (a0 > 0 && a0 != G.ty_cstr) {
                    diag_err("E2007", e->line, e->col, NULL, "`print_str` argument must be `cstr`");
                }
                e->ty = G.ty_void;
                return e->ty;
            }
            if (str_eq_c(bn, "printf")) {
                if (e->list_count < 1u) {
                    diag_err("E2003", e->line, e->col, NULL, "`printf` expects at least 1 argument");
                    e->ty = 0; return 0;
                }
                G.uses_stdio = 1u;
                int32_t a0 = check_expr((int32_t)G.idx_pool[e->list_start], G.ty_cstr);
                if (a0 > 0 && a0 != G.ty_cstr) {
                    diag_err("E2007", e->line, e->col, NULL, "`printf` format must be `cstr`");
                }
                for (uint32_t k = 1u; k < e->list_count; ++k) {
                    (void)check_expr((int32_t)G.idx_pool[e->list_start + k], 0);
                }
                e->ty = G.ty_sint[32];
                return e->ty;
            }
        }
        if (G.exprs[cal].kind == EXPR_IDENT && G.exprs[cal].sym_kind == 3u) {
            int32_t fid = G.exprs[cal].sym_id;
            e->sym_kind = 3u;
            e->sym_id = fid;
            e->ty = check_call_args(fid, e->list_start, e->list_count, -1, e->line, e->col);
            return e->ty;
        }
        diag_err("E2003", e->line, e->col, NULL, "expression is not callable");
        e->ty = 0;
        return 0;
    }

    case EXPR_METHOD_CALL: {
        /* UFCS: recv.method(args) -> method(recv, args) */
        (void)check_expr(e->lhs, 0);
        int32_t fid = find_fn_by_name(e->name);
        if (fid < 0) {
            diag_err("E2006", e->line, e->col, NULL,
                     "unknown UFCS method/function `%.*s`", (int)e->name.len, str_ptr(e->name));
            e->ty = 0;
            return 0;
        }
        e->sym_kind = 3u;
        e->sym_id = fid;
        e->ty = check_call_args(fid, e->list_start, e->list_count, e->lhs, e->line, e->col);
        return e->ty;
    }

    case EXPR_FIELD: {
        int32_t rty = check_expr(e->lhs, 0);
        if (rty <= 0) { e->ty = 0; return 0; }
        /* Enum.Variant */
        if (G.exprs[e->lhs].kind == EXPR_IDENT && G.exprs[e->lhs].sym_kind == 4u) {
            int32_t enid = G.exprs[e->lhs].sym_id;
            const EnumDef *ed = &G.enums[enid];
            for (uint32_t i = 0u; i < ed->var_count; ++i) {
                if (str_eq(G.evars[ed->var_start + i].name, e->name)) {
                    e->sym_kind = 4u;
                    e->sym_id = (int32_t)(ed->var_start + i);
                    e->ty = ed->ty_id;
                    e->has_const_val = 1u;
                    e->const_ival = G.evars[ed->var_start + i].val;
                    return e->ty;
                }
            }
            diag_err("E2006", e->line, e->col, NULL,
                     "enum `%.*s` has no variant `%.*s`",
                     (int)ed->name.len, str_ptr(ed->name),
                     (int)e->name.len, str_ptr(e->name));
            e->ty = 0;
            return 0;
        }
        /* Slice / FixedArray `.len` */
        if ((G.types[rty].kind == TY_SLICE || G.types[rty].kind == TY_ARRAY) &&
            str_eq_c(e->name, "len")) {
            e->ty = G.ty_sint[64];
            if (G.types[rty].kind == TY_ARRAY) {
                e->has_const_val = 1u;
                e->const_ival = (int64_t)G.types[rty].arr_len;
            }
            return e->ty;
        }
        if (G.types[rty].kind == TY_STRUCT) {
            int32_t sid = G.types[rty].def_id;
            int32_t fi = find_struct_field(sid, e->name);
            if (fi < 0) {
                diag_err("E2006", e->line, e->col, NULL,
                         "struct `%.*s` has no field `%.*s`",
                         (int)G.structs[sid].name.len, str_ptr(G.structs[sid].name),
                         (int)e->name.len, str_ptr(e->name));
                e->ty = 0;
                return 0;
            }
            e->sym_id = fi;
            e->ty = G.fields[fi].ty;
            return e->ty;
        }
        diag_err("E2007", e->line, e->col, NULL,
                 "cannot access field `%.*s` on this type", (int)e->name.len, str_ptr(e->name));
        e->ty = 0;
        return 0;
    }

    case EXPR_INDEX: {
        int32_t rty = check_expr(e->lhs, 0);
        int32_t ity = check_expr(e->rhs, 0);
        if (ity > 0 && !ty_is_int(ity)) {
            diag_err("E2007", G.exprs[e->rhs].line, G.exprs[e->rhs].col, NULL,
                     "array/slice index must be an integer");
        }
        if (rty <= 0) { e->ty = 0; return 0; }
        if (G.types[rty].kind == TY_ARRAY) {
            uint64_t arr_n = G.types[rty].arr_len;
            e->ty = G.types[rty].elem_ty;
            /* Static BCE check 1: arbitrary-width unsigned uW with 2^W <= N */
            if (ity > 0 && G.types[ity].kind == TY_UINT && G.types[ity].bits <= 63u) {
                uint64_t max_cards = 1ULL << G.types[ity].bits;
                if (max_cards <= arr_n) {
                    e->bce_static = 1u;
                    return e->ty;
                }
            }
            /* Static BCE check 2: compile-time constant index */
            int64_t ci = 0;
            if (eval_sema_const_int(e->rhs, &ci)) {
                if (ci < 0 || (uint64_t)ci >= arr_n) {
                    diag_err("E2010", e->line, e->col, NULL,
                             "constant index %lld is out of bounds for array of length %llu",
                             (long long)ci, (unsigned long long)arr_n);
                } else {
                    e->bce_static = 1u;
                }
                return e->ty;
            }
            /* Static BCE check 3: path-sensitive/loop-bound proven range [0, N-1] */
            bool blo, bhi;
            int64_t lo, hi;
            expr_bounds(e->rhs, &blo, &lo, &bhi, &hi);
            if (blo && bhi && lo >= 0 && (uint64_t)hi < arr_n) {
                e->bce_static = 1u;
            }
            return e->ty;
        }
        if (G.types[rty].kind == TY_SLICE) {
            e->ty = G.types[rty].elem_ty;
            e->bce_static = 0u; /* runtime checked against .len */
            return e->ty;
        }
        diag_err("E2007", e->line, e->col, NULL, "indexing requires an array or slice");
        e->ty = 0;
        return 0;
    }

    case EXPR_SLICE: {
        int32_t rty = check_expr(e->lhs, 0);
        int32_t lot = check_expr(e->rhs, G.ty_sint[64]);
        int32_t hit = check_expr(e->third, G.ty_sint[64]);
        if (lot > 0 && !ty_is_int(lot)) diag_err("E2007", e->line, e->col, NULL, "slice start must be integer");
        if (hit > 0 && !ty_is_int(hit)) diag_err("E2007", e->line, e->col, NULL, "slice end must be integer");
        if (rty > 0 && G.types[rty].kind == TY_ARRAY) {
            uint8_t is_c = is_mutable_lvalue(e->lhs) ? 0u : 1u;
            e->ty = make_slice_type(G.types[rty].elem_ty, is_c);
            return e->ty;
        }
        if (rty > 0 && G.types[rty].kind == TY_SLICE) {
            e->ty = rty;
            return e->ty;
        }
        diag_err("E2007", e->line, e->col, NULL, "slicing requires an array or slice");
        e->ty = 0;
        return 0;
    }

    case EXPR_STRUCT_LIT: {
        int32_t sty = e->target_ty;
        if (sty <= 0 || G.types[sty].kind != TY_STRUCT) { e->ty = 0; return 0; }
        int32_t sid = G.types[sty].def_id;
        const StructDef *sd = &G.structs[sid];
        uint8_t seen[128];
        memset(seen, 0, sizeof(seen));
        for (uint32_t i = 0u; i < e->list_count; ++i) {
            StructInitField *sf = &G.sinit[e->list_start + i];
            int32_t fi = find_struct_field(sid, sf->name);
            if (fi < 0) {
                diag_err("E2006", e->line, e->col, NULL,
                         "struct `%.*s` has no field `%.*s`",
                         (int)sd->name.len, str_ptr(sd->name),
                         (int)sf->name.len, str_ptr(sf->name));
                continue;
            }
            uint32_t rel = (uint32_t)fi - sd->field_start;
            if (rel < 128u) seen[rel] = 1u;
            int32_t vt = check_expr(sf->expr, G.fields[fi].ty);
            if (!can_coerce(vt, G.fields[fi].ty)) {
                diag_err("E2004", G.exprs[sf->expr].line, G.exprs[sf->expr].col, NULL,
                         "field `%.*s` initializer has incompatible type",
                         (int)sf->name.len, str_ptr(sf->name));
            }
        }
        for (uint32_t i = 0u; i < sd->field_count && i < 128u; ++i) {
            if (!seen[i]) {
                diag_err("E2009", e->line, e->col, NULL,
                         "missing field `%.*s` in `%.*s` literal",
                         (int)G.fields[sd->field_start + i].name.len,
                         str_ptr(G.fields[sd->field_start + i].name),
                         (int)sd->name.len, str_ptr(sd->name));
            }
        }
        e->ty = sty;
        return e->ty;
    }

    case EXPR_ARRAY_LIT: {
        int32_t elem_hint = 0;
        if (expected_ty > 0 && (G.types[expected_ty].kind == TY_ARRAY || G.types[expected_ty].kind == TY_SLICE)) {
            elem_hint = G.types[expected_ty].elem_ty;
        }
        int32_t elem_ty = elem_hint;
        for (uint32_t i = 0u; i < e->list_count; ++i) {
            int32_t el = (int32_t)G.idx_pool[e->list_start + i];
            int32_t t = check_expr(el, elem_ty);
            if (elem_ty == 0 || elem_ty == G.ty_untyped_int || elem_ty == G.ty_untyped_float) {
                elem_ty = t;
            } else {
                int32_t u = unify_types(elem_ty, t);
                if (u == 0 && t > 0) {
                    diag_err("E2004", G.exprs[el].line, G.exprs[el].col, NULL,
                             "array literal element has mismatched type");
                } else if (u != 0) {
                    elem_ty = u;
                }
            }
        }
        elem_ty = ty_concretize(elem_ty);
        if (elem_ty <= 0) elem_ty = G.ty_sint[64];
        e->ty = make_array_type(elem_ty, e->list_count);
        return e->ty;
    }

    case EXPR_ARRAY_REP: {
        int32_t elem_hint = 0;
        if (expected_ty > 0 && G.types[expected_ty].kind == TY_ARRAY) {
            elem_hint = G.types[expected_ty].elem_ty;
        }
        int32_t val_ty = ty_concretize(check_expr(e->lhs, elem_hint));
        (void)check_expr(e->rhs, G.ty_sint[64]);
        int64_t cnt = 0;
        if (!eval_sema_const_int(e->rhs, &cnt) || cnt <= 0) {
            diag_err("E2002", e->line, e->col, NULL,
                     "array repeat count must be a positive compile-time constant");
            cnt = 1;
        }
        if (val_ty <= 0) val_ty = G.ty_sint[64];
        e->ty = make_array_type(val_ty, (uint64_t)cnt);
        return e->ty;
    }

    case EXPR_SWITCH: {
        int32_t scrut_ty = ty_concretize(check_expr(e->lhs, 0));
        if (scrut_ty > 0 && !ty_is_int(scrut_ty) && scrut_ty != G.ty_bool && G.types[scrut_ty].kind != TY_ENUM) {
            diag_err("E2007", e->line, e->col, NULL, "`switch` scrutinee must be an integer, `bool`, or `enum`");
        }
        int32_t res_ty = G.ty_never;
        bool has_wild = false;
        for (uint32_t i = 0u; i < e->list_count; ++i) {
            SwitchArm *arm = &G.arms[e->list_start + i];
            if (arm->is_wild) {
                has_wild = true;
            } else {
                for (uint32_t p = 0u; p < arm->pat_count; ++p) {
                    int32_t pe = (int32_t)G.idx_pool[arm->pat_start + p];
                    int32_t pt = check_expr(pe, scrut_ty);
                    if (!can_coerce(pt, scrut_ty) && !can_coerce(scrut_ty, pt)) {
                        diag_err("E2004", G.exprs[pe].line, G.exprs[pe].col, NULL,
                                 "`switch` pattern type does not match scrutinee");
                    }
                }
            }
            int32_t aty = G.ty_void;
            if (arm->body_expr >= 0) {
                aty = check_expr(arm->body_expr, expected_ty);
            } else if (arm->body_stmt >= 0) {
                aty = check_stmt(arm->body_stmt, expected_ty);
                if (stmt_always_exits(arm->body_stmt)) aty = G.ty_never;
            }
            if (res_ty == G.ty_never) {
                res_ty = aty;
            } else if (aty != G.ty_never) {
                int32_t u = unify_types(res_ty, aty);
                if (u != 0) res_ty = u;
                else if (expected_ty > 0 && expected_ty != G.ty_void) {
                    diag_err("E2004", arm->line, 1, NULL, "`switch` arms have incompatible types");
                }
            }
        }
        bool produces_val = (expected_ty > 0 && expected_ty != G.ty_void) ||
                            (res_ty > 0 && res_ty != G.ty_void && res_ty != G.ty_never);
        if (produces_val && !has_wild) {
            if (scrut_ty > 0 && G.types[scrut_ty].kind == TY_ENUM) {
                const EnumDef *ed = &G.enums[G.types[scrut_ty].def_id];
                uint8_t covered[256];
                memset(covered, 0, sizeof(covered));
                for (uint32_t i = 0u; i < e->list_count; ++i) {
                    const SwitchArm *arm = &G.arms[e->list_start + i];
                    for (uint32_t p = 0u; p < arm->pat_count; ++p) {
                        const Expr *pe = &G.exprs[G.idx_pool[arm->pat_start + p]];
                        if (pe->kind == EXPR_FIELD && pe->sym_kind == 4u && pe->sym_id >= 0) {
                            uint32_t rel = (uint32_t)pe->sym_id - ed->var_start;
                            if (rel < ed->var_count && rel < 256u) covered[rel] = 1u;
                        }
                    }
                }
                for (uint32_t v = 0u; v < ed->var_count && v < 256u; ++v) {
                    if (!covered[v]) {
                        diag_err("E2011", e->line, e->col,
                                 "handle all enum variants or add a wildcard `_ => ...` arm",
                                 "non-exhaustive `switch` on enum `%.*s`: missing variant `%.*s`",
                                 (int)ed->name.len, str_ptr(ed->name),
                                 (int)G.evars[ed->var_start + v].name.len,
                                 str_ptr(G.evars[ed->var_start + v].name));
                        break;
                    }
                }
            } else {
                diag_err("E2011", e->line, e->col, "add a wildcard `_ => ...` arm",
                         "`switch` expression must have a wildcard `_` arm");
            }
        }
        e->ty = (res_ty == G.ty_never) ? (has_wild ? G.ty_never : G.ty_void) : res_ty;
        return e->ty;
    }

    case EXPR_IF: {
        uint32_t saved_sc = S_SCOPE_LEN;
        uint32_t saved_fc = G.fact_count;
        G.scope_depth++;
        if (e->cond_init_stmt >= 0) {
            (void)check_stmt(e->cond_init_stmt, 0);
        }
        int32_t ct = check_expr(e->lhs, G.ty_bool);
        if (ct > 0 && ct != G.ty_bool) {
            diag_err("E2007", e->line, e->col, NULL, "`if` condition must be `bool`");
        }
        uint32_t after_cond_fc = G.fact_count;
        extract_cond_facts(e->lhs, false);
        int32_t tt = check_stmt(e->rhs, expected_ty);
        if (stmt_always_exits(e->rhs)) tt = G.ty_never;
        G.fact_count = after_cond_fc;
        int32_t ft = G.ty_void;
        if (e->third >= 0) {
            extract_cond_facts(e->lhs, true);
            ft = check_stmt(e->third, (tt > 0 && tt != G.ty_never) ? tt : expected_ty);
            if (stmt_always_exits(e->third)) ft = G.ty_never;
        }
        G.scope_depth--;
        scope_pop_to(saved_sc, saved_fc);

        if (e->third < 0) {
            e->ty = G.ty_void;
        } else {
            int32_t u = unify_types(tt, ft);
            e->ty = (u != 0) ? u : tt;
        }
        return e->ty;
    }
    }
    return 0;
}

static int32_t check_stmt(int32_t st_id, int32_t expected_blk_ty) {
    if (st_id < 0) return G.ty_void;
    Stmt *st = &G.stmts[st_id];

    switch (st->kind) {
    case STMT_BLOCK: {
        uint32_t saved_sc = S_SCOPE_LEN;
        uint32_t saved_fc = G.fact_count;
        G.scope_depth++;
        for (uint32_t i = 0u; i < st->list_count; ++i) {
            (void)check_stmt((int32_t)G.idx_pool[st->list_start + i], 0);
        }
        int32_t tty = G.ty_void;
        if (st->tail_expr >= 0) {
            tty = check_expr(st->tail_expr, expected_blk_ty);
        }
        G.scope_depth--;
        scope_pop_to(saved_sc, saved_fc);
        return tty;
    }

    case STMT_VAR:
    case STMT_CONST: {
        int32_t init_ty = check_expr(st->rhs, st->decl_ty > 0 ? st->decl_ty : 0);
        int32_t final_ty = (st->decl_ty > 0) ? st->decl_ty : ty_concretize(init_ty);
        if (st->decl_ty > 0 && !can_coerce(init_ty, st->decl_ty)) {
            diag_err("E2004", st->line, st->col, NULL,
                     "initializer for `%.*s` has incompatible type",
                     (int)st->name.len, str_ptr(st->name));
        }
        if (final_ty <= 0) final_ty = G.ty_sint[64];
        st->resolved_ty = final_ty;
        int32_t lid = scope_add(st->name, final_ty, (st->kind == STMT_CONST) ? 1u : 0u, 0u, 0u);
        st->local_id = lid;
        if (st->kind == STMT_CONST && lid >= 0) {
            int64_t cv = 0;
            if (eval_sema_const_int(st->rhs, &cv)) {
                G.locals[lid].has_const_int = 1u;
                G.locals[lid].const_ival = cv;
                st->has_const_int = 1u;
                st->const_ival = cv;
            }
        } else if (st->kind == STMT_VAR && lid >= 0) {
            bool rlo = false, rhi = false;
            int64_t rl = 0, rh = 0;
            expr_bounds(st->rhs, &rlo, &rl, &rhi, &rh);
            if (rlo || rhi) {
                add_fact(lid, rlo, rl, rhi, rh);
            }
        }
        return G.ty_void;
    }

    case STMT_ASSIGN: {
        int32_t lt = check_expr(st->lhs, 0);
        int32_t rt = check_expr(st->rhs, lt);
        if (!is_mutable_lvalue(st->lhs)) {
            diag_err("E2005", st->line, st->col, NULL,
                     "cannot assign to immutable target");
        } else {
            const Expr *le = &G.exprs[st->lhs];
            if (le->kind == EXPR_FIELD && G.exprs[le->lhs].ty > 0 &&
                G.types[G.exprs[le->lhs].ty].kind == TY_STRUCT &&
                G.structs[G.types[G.exprs[le->lhs].ty].def_id].layout == LAYOUT_PACKED &&
                !is_addressable_lvalue(le->lhs)) {
                diag_err("E2005", st->line, st->col,
                         "copy the nested packed struct into a local variable, modify its field, then assign it back",
                         "cannot directly mutate field of a nested bit-packed struct");
            }
        }
        if (st->assign_op == 0) {
            if (!can_coerce(rt, lt)) {
                diag_err("E2004", st->line, st->col, NULL,
                         "assignment right-hand side has incompatible type");
            }
        } else if (st->assign_op == BOP_SHL || st->assign_op == BOP_SHR) {
            if (lt > 0 && !ty_is_int(lt)) diag_err("E2007", st->line, st->col, NULL, "shift assign requires integer");
            if (rt > 0 && !ty_is_int(rt)) diag_err("E2007", st->line, st->col, NULL, "shift count must be integer");
        } else {
            if (!can_coerce(rt, lt)) {
                diag_err("E2004", st->line, st->col, NULL,
                         "compound assignment right-hand side has incompatible type");
            }
        }
        /* Invalidate path-sensitive bounds if reassigning a local variable */
        if (G.exprs[st->lhs].kind == EXPR_IDENT && G.exprs[st->lhs].sym_kind == 1u) {
            invalidate_facts_for(G.exprs[st->lhs].sym_id);
        }
        return G.ty_void;
    }

    case STMT_EXPR:
        (void)check_expr(st->lhs, 0);
        return G.ty_void;

    case STMT_IF: {
        uint32_t saved_sc = S_SCOPE_LEN;
        uint32_t saved_fc = G.fact_count;
        G.scope_depth++;
        if (st->cond_init >= 0) {
            (void)check_stmt(st->cond_init, 0);
        }
        int32_t ct = check_expr(st->lhs, G.ty_bool);
        if (ct > 0 && ct != G.ty_bool) {
            diag_err("E2007", st->line, st->col, NULL, "`if` condition must be `bool`");
        }
        uint32_t after_cond_fc = G.fact_count;
        extract_cond_facts(st->lhs, false);
        (void)check_stmt(st->body, 0);
        bool then_exits = stmt_always_exits(st->body);
        G.fact_count = after_cond_fc;
        if (st->else_body >= 0) {
            extract_cond_facts(st->lhs, true);
            (void)check_stmt(st->else_body, 0);
        }
        G.scope_depth--;
        scope_pop_to(saved_sc, saved_fc);

        /* Early-exit guard propagation: e.g. `cold if n > 64 => return -1` proves `n <= 64` below! */
        if (then_exits && st->else_body < 0 && st->cond_init < 0) {
            extract_cond_facts(st->lhs, true);
        }
        return G.ty_void;
    }

    case STMT_WHILE: {
        uint32_t saved_sc = S_SCOPE_LEN;
        uint32_t saved_fc = G.fact_count;
        G.scope_depth++;
        /* Invalidate pre-loop AARA facts for any local variable mutated inside the `while` body */
        invalidate_mutated_in_stmt_ast(st->body);
        if (st->cond_init >= 0) {
            (void)check_stmt(st->cond_init, 0);
        }
        int32_t ct = check_expr(st->lhs, G.ty_bool);
        if (ct > 0 && ct != G.ty_bool) {
            diag_err("E2007", st->line, st->col, NULL, "`while` condition must be `bool`");
        }
        int32_t lid = ++G.next_loop_id;
        st->loop_id = lid;
        if (G.loop_depth < MAX_LOOPS) {
            G.loops[G.loop_depth].label = st->name;
            G.loops[G.loop_depth].loop_id = lid;
            G.loop_depth++;
        }
        invalidate_mutated_in_stmt_ast(st->body);
        (void)check_stmt(st->body, 0);
        if (G.loop_depth > 0u) G.loop_depth--;
        G.scope_depth--;
        scope_pop_to(saved_sc, saved_fc);
        return G.ty_void;
    }

    case STMT_FOR: {
        int32_t st_ty = check_expr(st->lhs, 0);
        int32_t en_ty = check_expr(st->rhs, (st_ty > 0 && st_ty != G.ty_untyped_int) ? st_ty : 0);
        if (st_ty > 0 && !ty_is_int(st_ty)) {
            diag_err("E2007", G.exprs[st->lhs].line, G.exprs[st->lhs].col, NULL,
                     "`for` range start must be an integer");
        }
        if (en_ty > 0 && !ty_is_int(en_ty)) {
            diag_err("E2007", G.exprs[st->rhs].line, G.exprs[st->rhs].col, NULL,
                     "`for` range end must be an integer");
        }
        int32_t iv_ty = unify_types(st_ty, en_ty);
        iv_ty = ty_concretize(iv_ty);
        if (iv_ty <= 0) iv_ty = G.ty_sint[64];

        /* Exact integer loop-bound AARA verification! */
        bool slo, shi, elo, ehi;
        int64_t sl, sh, el, eh;
        expr_bounds(st->lhs, &slo, &sl, &shi, &sh);
        expr_bounds(st->rhs, &elo, &el, &ehi, &eh);
        if (!slo || !ehi) {
            diag_err("E3001", st->line, st->col,
                     "bound the loop using a `const`, `min(n, CAP)`, `clamp(n, 0, CAP)`, or a dominating guard (`if n <= CAP { ... }` / `cold if n > CAP => return ...`)",
                     "AARA loop-bound check failed: `for` loop trip count is not statically bounded");
        }

        uint32_t saved_sc = S_SCOPE_LEN;
        uint32_t saved_fc = G.fact_count;
        G.scope_depth++;
        StrRef vname = G.stmts[st->cond_init].name;
        int32_t var_id = scope_add(vname, iv_ty, 1u, 0u, 0u);
        st->for_var_id = var_id;
        st->resolved_ty = iv_ty;
        if (slo || ehi) {
            add_fact(var_id, slo, sl, ehi, eh - 1);
        }

        int32_t lid = ++G.next_loop_id;
        st->loop_id = lid;
        if (G.loop_depth < MAX_LOOPS) {
            G.loops[G.loop_depth].label = st->name;
            G.loops[G.loop_depth].loop_id = lid;
            G.loop_depth++;
        }
        invalidate_mutated_in_stmt_ast(st->body);
        (void)check_stmt(st->body, 0);
        if (G.loop_depth > 0u) G.loop_depth--;
        G.scope_depth--;
        scope_pop_to(saved_sc, saved_fc);
        return G.ty_void;
    }

    case STMT_RETURN: {
        int32_t ret_ty = G.fns[G.cur_fn].ret_ty;
        if (st->rhs < 0) {
            if (ret_ty != G.ty_void) {
                diag_err("E2004", st->line, st->col, NULL,
                         "missing return value in non-`void` function");
            }
        } else {
            int32_t vt = check_expr(st->rhs, ret_ty);
            if (!can_coerce(vt, ret_ty)) {
                diag_err("E2004", st->line, st->col, NULL,
                         "return value type does not match function return type");
            }
        }
        return G.ty_never;
    }

    case STMT_STOP:
    case STMT_NEXT: {
        if (G.loop_depth == 0u) {
            diag_err("E2012", st->line, st->col, NULL,
                     "`%s` used outside of a loop",
                     (st->kind == STMT_STOP) ? "stop" : "next");
            return G.ty_never;
        }
        if (st->name.len == 0u) {
            st->loop_id = -1; /* innermost loop -> plain break/continue */
        } else {
            int32_t found = -1;
            for (int32_t d = (int32_t)G.loop_depth - 1; d >= 0; --d) {
                if (str_eq(G.loops[d].label, st->name)) {
                    found = G.loops[d].loop_id;
                    break;
                }
            }
            if (found < 0) {
                diag_err("E2012", st->line, st->col, NULL,
                         "unknown loop label `%.*s`", (int)st->name.len, str_ptr(st->name));
            } else {
                st->loop_id = found;
                if (found < 1024) {
                    if (st->kind == STMT_STOP) G.loop_break_used[found] = 1u;
                    else G.loop_cont_used[found] = 1u;
                }
            }
        }
        return G.ty_never;
    }

    default:
        return G.ty_void;
    }
}

static uint8_t S_STRUCT_VISIT[MAX_STRUCTS];

static bool check_struct_cycle_dfs(uint32_t sid) {
    if (S_STRUCT_VISIT[sid] == 2u) return false;
    if (S_STRUCT_VISIT[sid] == 1u) return true;
    S_STRUCT_VISIT[sid] = 1u;
    const StructDef *sd = &G.structs[sid];
    for (uint32_t i = 0u; i < sd->field_count; ++i) {
        int32_t fty = G.fields[sd->field_start + i].ty;
        while (fty > 0 && G.types[fty].kind == TY_ARRAY) {
            fty = G.types[fty].elem_ty;
        }
        if (fty > 0 && G.types[fty].kind == TY_STRUCT) {
            int32_t child = G.types[fty].def_id;
            if (child >= 0 && check_struct_cycle_dfs((uint32_t)child)) {
                return true;
            }
        }
    }
    S_STRUCT_VISIT[sid] = 2u;
    return false;
}

static bool sema_program(void) {
    /* 0. Validate struct definitions: detect recursive cycles and invalid packed fields */
    for (uint32_t i = 0u; i < G.struct_count; ++i) {
        memset(S_STRUCT_VISIT, 0, sizeof(S_STRUCT_VISIT));
        if (check_struct_cycle_dfs(i)) {
            diag_err("E2013", G.structs[i].line, 1, NULL,
                     "recursive struct `%.*s` has infinite size",
                     (int)G.structs[i].name.len, str_ptr(G.structs[i].name));
        }
        if (G.structs[i].layout == LAYOUT_PACKED) {
            const StructDef *sd = &G.structs[i];
            for (uint32_t f = 0u; f < sd->field_count; ++f) {
                const FieldDef *fd = &G.fields[sd->field_start + f];
                if (fd->ty <= 0) continue;
                const Type *ft = &G.types[fd->ty];
                bool ok = (ft->kind == TY_UINT || ft->kind == TY_SINT ||
                           ft->kind == TY_BOOL || ft->kind == TY_F32 ||
                           ft->kind == TY_F64  || ft->kind == TY_ENUM ||
                           (ft->kind == TY_STRUCT && ft->def_id >= 0 &&
                            G.structs[ft->def_id].layout == LAYOUT_PACKED));
                if (!ok) {
                    diag_err("E2013", fd->line, 1,
                             "packed struct fields must be integers, floats, bool, enum, or nested `packed struct`",
                             "unsupported field type for `%.*s` inside `packed struct %.*s`",
                             (int)fd->name.len, str_ptr(fd->name),
                             (int)sd->name.len, str_ptr(sd->name));
                }
            }
        }
    }

    /* 1. Check top-level constants */
    for (uint32_t i = 0u; i < G.const_count; ++i) {
        ConstDef *cd = &G.consts[i];
        int32_t it = check_expr(cd->init_expr, cd->decl_ty > 0 ? cd->decl_ty : 0);
        int32_t ft = (cd->decl_ty > 0) ? cd->decl_ty : ty_concretize(it);
        if (cd->decl_ty > 0 && !can_coerce(it, cd->decl_ty)) {
            diag_err("E2004", cd->line, 1, NULL,
                     "constant `%.*s` initializer has incompatible type",
                     (int)cd->name.len, str_ptr(cd->name));
        }
        if (ft <= 0) ft = G.ty_sint[64];
        cd->ty = ft;
        int64_t cv = 0;
        if (G.exprs[cd->init_expr].kind == EXPR_INT && ty_is_unsigned(ft)) {
            cd->has_const_int = 1u;
            cd->uval = G.exprs[cd->init_expr].ival;
            cd->ival = (cd->uval <= (uint64_t)INT64_MAX) ? (int64_t)cd->uval : 0;
            cd->is_unsigned_const = 1u;
        } else if (eval_sema_const_int(cd->init_expr, &cv)) {
            cd->has_const_int = 1u;
            cd->ival = cv;
            cd->uval = (uint64_t)cv;
            cd->is_unsigned_const = ty_is_unsigned(ft) ? 1u : 0u;
        } else if (!ty_is_float(ft) && ft != G.ty_bool && G.types[ft].kind != TY_ENUM &&
                   G.types[ft].kind != TY_ARRAY) {
            diag_err("E2002", cd->line, 1,
                     "top-level `const` initializers must be compile-time scalar or constant array expressions",
                     "unsupported top-level `const` initializer for `%.*s`",
                     (int)cd->name.len, str_ptr(cd->name));
        }
        cd->evaluated = 1u;
    }

    /* 2. Recompute struct layouts to fixed point (handles arbitrary nesting depth & order) */
    if (G.err_count == 0u) {
        uint32_t max_passes = G.struct_count + 2u;
        if (max_passes > MAX_STRUCTS) max_passes = MAX_STRUCTS;
        for (uint32_t pass = 0u; pass < max_passes; ++pass) {
            bool changed = false;
            for (uint32_t i = 0u; i < G.struct_count; ++i) {
                uint32_t old_sz = G.structs[i].byte_size;
                uint32_t old_al = G.structs[i].byte_align;
                uint32_t old_tb = G.structs[i].total_bits;
                compute_struct_layout(i);
                if (G.structs[i].byte_size != old_sz ||
                    G.structs[i].byte_align != old_al ||
                    G.structs[i].total_bits != old_tb) {
                    changed = true;
                }
            }
            if (!changed) break;
        }
    }

    /* 3. Typecheck + AARA-verify each function */
    for (uint32_t i = 0u; i < G.fn_count; ++i) {
        FnDef *fd = &G.fns[i];
        G.cur_fn = (int32_t)i;
        S_SCOPE_LEN = 0u;
        G.fact_count = 0u;
        G.scope_depth = 1u;
        G.loop_depth = 0u;

        for (uint32_t p = 0u; p < fd->param_count; ++p) {
            const ParamDef *pd = &G.params[fd->param_start + p];
            S_PARAM_LIDS[fd->param_start + p] = scope_add(pd->name, pd->ty, 0u, 1u, pd->is_mut);
        }
        int32_t body_ty = check_stmt(fd->body_stmt, fd->ret_ty);
        if (fd->ret_ty != G.ty_void) {
            if (G.stmts[fd->body_stmt].tail_expr >= 0) {
                if (!can_coerce(body_ty, fd->ret_ty)) {
                    diag_err("E2004", fd->line, 1, NULL,
                             "tail return expression of `%.*s` has incompatible type",
                             (int)fd->name.len, str_ptr(fd->name));
                }
            } else if (!stmt_always_exits(fd->body_stmt)) {
                diag_err("E2014", fd->line, 1, NULL,
                         "non-void function `%.*s` may reach end without returning a value",
                         (int)fd->name.len, str_ptr(fd->name));
            }
        }
    }
    return G.err_count == 0u;
}

/* =========================================================================
 * STANDALONE ISO C11 CODE GENERATOR (ZERO EXTERNAL HEADERS, ZERO GNU EXTS)
 * ========================================================================= */

static uint8_t S_TYPE_EMITTED[MAX_TYPES];

static void out_raw(const char *s, uint32_t len) {
    if (len == 0u) return;
    if (G.out_len + len + 1u > MAX_OUT) {
        diag_err("E9010", 0, 0, NULL, "C11 output buffer exhausted");
        G.had_fatal = 1;
        return;
    }
    memcpy(G.out_buf + G.out_len, s, len);
    G.out_len += len;
    G.out_buf[G.out_len] = '\0';
}

static void out_str(const char *s) {
    out_raw(s, (uint32_t)strlen(s));
}

static void out_fmt(const char *fmt, ...) {
    if (G.out_len >= MAX_OUT) {
        diag_err("E9010", 0, 0, NULL, "C11 output buffer exhausted");
        G.had_fatal = 1;
        return;
    }
    uint32_t avail = MAX_OUT - G.out_len;
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(G.out_buf + G.out_len, avail, fmt, ap);
    va_end(ap);
    if (n < 0) return;
    if ((uint32_t)n >= avail) {
        diag_err("E9010", 0, 0, NULL, "C11 output buffer exhausted");
        G.had_fatal = 1;
        G.out_buf[G.out_len] = '\0';
        return;
    }
    G.out_len += (uint32_t)n;
}

static void out_indent(void) {
    for (uint32_t i = 0u; i < G.indent; ++i) out_raw("    ", 4u);
}

static StrRef c_type_name(int32_t tid) {
    tid = ty_concretize(tid);
    if (tid <= 0) return pool_push("int64_t", 7u);
    const Type *t = &G.types[tid];
    switch (t->kind) {
    case TY_VOID:  return pool_push("void", 4u);
    case TY_BOOL:  return pool_push("bool", 4u);
    case TY_F32:   return pool_push("float", 5u);
    case TY_F64:   return pool_push("double", 6u);
    case TY_UINT:
        if (t->bits <= 8u)  return pool_push("uint8_t", 7u);
        if (t->bits <= 16u) return pool_push("uint16_t", 8u);
        if (t->bits <= 32u) return pool_push("uint32_t", 8u);
        return pool_push("uint64_t", 8u);
    case TY_SINT:
        if (t->bits <= 8u)  return pool_push("int8_t", 6u);
        if (t->bits <= 16u) return pool_push("int16_t", 7u);
        if (t->bits <= 32u) return pool_push("int32_t", 7u);
        return pool_push("int64_t", 7u);
    case TY_ARRAY:
        return pool_printf("ZcArr_%d", tid);
    case TY_SLICE:
        return pool_printf("ZcSlice_%d", tid);
    case TY_STRUCT: {
        StrRef sn = G.structs[t->def_id].name;
        return pool_printf("ZcStruct_%.*s", (int)sn.len, str_ptr(sn));
    }
    case TY_ENUM: {
        StrRef en = G.enums[t->def_id].name;
        return pool_printf("ZcEnum_%.*s", (int)en.len, str_ptr(en));
    }
    case TY_CSTR:
        return pool_push("const char *", 12u);
    default:
        return pool_push("int64_t", 7u);
    }
}

static StrRef local_c_name(int32_t lid) {
    const LocalVar *lv = &G.locals[lid];
    return pool_printf("v_%.*s_%u", (int)lv->name.len, str_ptr(lv->name), lv->c_id);
}

static StrRef new_tmp(void) {
    return pool_printf("_zt%u", ++G.tmp_counter);
}

static void emit_runtime_preamble_for_body(const char *body) {
    bool need_bits   = (strstr(body, "zc_bits_") != NULL);
    bool need_shift  = (strstr(body, "zc_shl_") != NULL || strstr(body, "zc_shr_") != NULL);
    bool need_div    = (strstr(body, "zc_div_") != NULL || strstr(body, "zc_mod_") != NULL);
    bool need_wrap   = (strstr(body, "zc_wrap_") != NULL);
    bool need_sat    = (strstr(body, "zc_sat_") != NULL);
    bool need_cmp    = (strstr(body, "zc_lt_") != NULL || strstr(body, "zc_le_") != NULL ||
                        strstr(body, "zc_gt_") != NULL || strstr(body, "zc_ge_") != NULL ||
                        strstr(body, "zc_eq_") != NULL || strstr(body, "zc_ne_") != NULL);
    bool need_idx    = (strstr(body, "zc_chk_idx_") != NULL);
    bool need_minmax = (strstr(body, "zc_min_") != NULL || strstr(body, "zc_max_") != NULL ||
                        strstr(body, "zc_clamp_") != NULL || strstr(body, "zc_abs_") != NULL);
    bool need_mask   = (need_shift || need_div || need_wrap || need_sat ||
                        strstr(body, "zc_mask_u") != NULL || strstr(body, "zc_sext_i64") != NULL);
    bool need_trap   = (need_div || need_idx || strstr(body, "ZC_TRAP") != NULL);
    bool need_string = (G.cimport_count > 0u || strstr(body, "memcpy") != NULL || strstr(body, "memset") != NULL);

    out_str("/* Generated by zc-native (ZC-Core 1.0 standalone ISO C11) */\n");
    out_str("#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n");
    if (need_trap || G.cimport_count > 0u) out_str("#include <stdlib.h>\n");
    if (need_string) out_str("#include <string.h>\n");
    if (G.uses_stdio) {
        out_str("#include <stdio.h>\n#include <inttypes.h>\n");
    }
    out_str("\n");
    for (uint32_t i = 0u; i < G.cimport_count; ++i) {
        out_fmt("#include \"%.*s\"\n", (int)G.cimports[i].len, str_ptr(G.cimports[i]));
    }
    if (G.cimport_count > 0u) out_str("\n");

    out_str(
        "#if defined(__GNUC__) || defined(__clang__)\n"
        "#define ZC_LIKELY(x)   __builtin_expect(!!(x), 1)\n"
        "#define ZC_UNLIKELY(x) __builtin_expect(!!(x), 0)\n"
        "#define ZC_TRAP()      __builtin_trap()\n"
        "#define ZC_UNUSED      __attribute__((unused))\n"
        "#else\n"
        "#define ZC_LIKELY(x)   (!!(x))\n"
        "#define ZC_UNLIKELY(x) (!!(x))\n"
        "#define ZC_TRAP()      abort()\n"
        "#define ZC_UNUSED\n"
        "#endif\n\n"
    );

    if (need_mask) {
        out_str(
            "static inline ZC_UNUSED uint64_t zc_mask_u(unsigned w) {\n"
            "    return (w >= 64u) ? UINT64_MAX : ((1ULL << w) - 1ULL);\n"
            "}\n"
            "static inline ZC_UNUSED int64_t zc_sext_i64(uint64_t raw, unsigned w) {\n"
            "    if (w >= 64u) return (int64_t)raw;\n"
            "    uint64_t m = zc_mask_u(w);\n"
            "    uint64_t v = raw & m;\n"
            "    uint64_t sign = 1ULL << (w - 1u);\n"
            "    if (v & sign) v |= ~m;\n"
            "    return (int64_t)v;\n"
            "}\n"
        );
    }
    if (need_bits) {
        out_str(
            "static inline ZC_UNUSED uint64_t zc_bits_get_u64(const uint8_t *b, uint32_t off, uint32_t w) {\n"
            "    uint64_t acc = 0ULL;\n"
            "    for (uint32_t i = 0u; i < w; ++i) {\n"
            "        uint32_t p = off + i;\n"
            "        acc |= ((uint64_t)((b[p >> 3u] >> (p & 7u)) & 1u)) << i;\n"
            "    }\n"
            "    return acc;\n"
            "}\n"
            "static inline ZC_UNUSED void zc_bits_set_u64(uint8_t *b, uint32_t off, uint32_t w, uint64_t v) {\n"
            "    for (uint32_t i = 0u; i < w; ++i) {\n"
            "        uint32_t p = off + i;\n"
            "        uint32_t bi = p >> 3u;\n"
            "        uint8_t m = (uint8_t)(1u << (p & 7u));\n"
            "        if ((v >> i) & 1ULL) b[bi] = (uint8_t)(b[bi] | m);\n"
            "        else b[bi] = (uint8_t)(b[bi] & (uint8_t)(~m));\n"
            "    }\n"
            "}\n"
            "static inline ZC_UNUSED void zc_bits_copy(uint8_t *dst, uint32_t doff, const uint8_t *src, uint32_t soff, uint32_t w) {\n"
            "    for (uint32_t i = 0u; i < w; ++i) {\n"
            "        uint32_t sp = soff + i, dp = doff + i;\n"
            "        uint8_t bit = (uint8_t)((src[sp >> 3u] >> (sp & 7u)) & 1u);\n"
            "        uint8_t m = (uint8_t)(1u << (dp & 7u));\n"
            "        if (bit) dst[dp >> 3u] = (uint8_t)(dst[dp >> 3u] | m);\n"
            "        else dst[dp >> 3u] = (uint8_t)(dst[dp >> 3u] & (uint8_t)(~m));\n"
            "    }\n"
            "}\n"
        );
    }
    if (need_shift) {
        out_str(
            "static inline ZC_UNUSED uint64_t zc_shl_u(uint64_t a, uint64_t s, unsigned w) {\n"
            "    return (s >= (uint64_t)w) ? 0ULL : ((a << s) & zc_mask_u(w));\n"
            "}\n"
            "static inline ZC_UNUSED uint64_t zc_shr_u(uint64_t a, uint64_t s, unsigned w) {\n"
            "    return (s >= (uint64_t)w) ? 0ULL : ((a & zc_mask_u(w)) >> s);\n"
            "}\n"
            "static inline ZC_UNUSED int64_t zc_shl_s(int64_t a, uint64_t s, unsigned w) {\n"
            "    return (s >= (uint64_t)w) ? 0LL : zc_sext_i64(((uint64_t)a) << s, w);\n"
            "}\n"
            "static inline ZC_UNUSED int64_t zc_shr_s(int64_t a, uint64_t s, unsigned w) {\n"
            "    if (s >= (uint64_t)w) return (a < 0) ? -1LL : 0LL;\n"
            "    if (a >= 0) return (int64_t)(((uint64_t)a) >> s);\n"
            "    return (int64_t)(~((~((uint64_t)a)) >> s));\n"
            "}\n"
        );
    }
    if (need_div) {
        out_str(
            "static inline ZC_UNUSED uint64_t zc_div_u(uint64_t a, uint64_t b) {\n"
            "    if (ZC_UNLIKELY(b == 0ULL)) { ZC_TRAP(); }\n"
            "    return a / b;\n"
            "}\n"
            "static inline ZC_UNUSED uint64_t zc_mod_u(uint64_t a, uint64_t b) {\n"
            "    if (ZC_UNLIKELY(b == 0ULL)) { ZC_TRAP(); }\n"
            "    return a % b;\n"
            "}\n"
            "static inline ZC_UNUSED int64_t zc_div_s(int64_t a, int64_t b, unsigned w) {\n"
            "    if (ZC_UNLIKELY(b == 0LL)) { ZC_TRAP(); }\n"
            "    int64_t lo = (w >= 64u) ? INT64_MIN : (-(int64_t)((1ULL << (w - 1u)) - 1ULL) - 1LL);\n"
            "    if (ZC_UNLIKELY(a == lo && b == -1LL)) return lo;\n"
            "    return zc_sext_i64((uint64_t)(a / b), w);\n"
            "}\n"
            "static inline ZC_UNUSED int64_t zc_mod_s(int64_t a, int64_t b, unsigned w) {\n"
            "    if (ZC_UNLIKELY(b == 0LL)) { ZC_TRAP(); }\n"
            "    int64_t lo = (w >= 64u) ? INT64_MIN : (-(int64_t)((1ULL << (w - 1u)) - 1ULL) - 1LL);\n"
            "    if (ZC_UNLIKELY(a == lo && b == -1LL)) return 0LL;\n"
            "    return zc_sext_i64((uint64_t)(a % b), w);\n"
            "}\n\n"
        );
    }
    if (need_wrap) {
        out_str(
            "static inline ZC_UNUSED uint64_t zc_wrap_add_u(uint64_t a, uint64_t b, unsigned w) { return (a + b) & zc_mask_u(w); }\n"
            "static inline ZC_UNUSED uint64_t zc_wrap_sub_u(uint64_t a, uint64_t b, unsigned w) { return (a - b) & zc_mask_u(w); }\n"
            "static inline ZC_UNUSED uint64_t zc_wrap_mul_u(uint64_t a, uint64_t b, unsigned w) { return (a * b) & zc_mask_u(w); }\n"
            "static inline ZC_UNUSED int64_t zc_wrap_add_s(int64_t a, int64_t b, unsigned w) { return zc_sext_i64((uint64_t)a + (uint64_t)b, w); }\n"
            "static inline ZC_UNUSED int64_t zc_wrap_sub_s(int64_t a, int64_t b, unsigned w) { return zc_sext_i64((uint64_t)a - (uint64_t)b, w); }\n"
            "static inline ZC_UNUSED int64_t zc_wrap_mul_s(int64_t a, int64_t b, unsigned w) { return zc_sext_i64((uint64_t)a * (uint64_t)b, w); }\n"
        );
    }
    if (need_sat) {
        out_str(
            "static inline ZC_UNUSED uint64_t zc_sat_add_u(uint64_t a, uint64_t b, unsigned w) {\n"
            "    uint64_t hi = zc_mask_u(w);\n"
            "    a &= hi; b &= hi;\n"
            "    return (a > hi - b) ? hi : (a + b);\n"
            "}\n"
            "static inline ZC_UNUSED uint64_t zc_sat_sub_u(uint64_t a, uint64_t b, unsigned w) {\n"
            "    uint64_t hi = zc_mask_u(w);\n"
            "    a &= hi; b &= hi;\n"
            "    return (a < b) ? 0ULL : (a - b);\n"
            "}\n"
            "static inline ZC_UNUSED int64_t zc_sat_add_s(int64_t a, int64_t b, unsigned w) {\n"
            "    int64_t hi = (w >= 64u) ? INT64_MAX : (int64_t)((1ULL << (w - 1u)) - 1ULL);\n"
            "    int64_t lo = (w >= 64u) ? INT64_MIN : (-hi - 1LL);\n"
            "    if (b > 0 && a > hi - b) return hi;\n"
            "    if (b < 0 && a < lo - b) return lo;\n"
            "    int64_t r = (int64_t)((uint64_t)a + (uint64_t)b);\n"
            "    return (r > hi) ? hi : ((r < lo) ? lo : r);\n"
            "}\n"
            "static inline ZC_UNUSED int64_t zc_sat_sub_s(int64_t a, int64_t b, unsigned w) {\n"
            "    int64_t hi = (w >= 64u) ? INT64_MAX : (int64_t)((1ULL << (w - 1u)) - 1ULL);\n"
            "    int64_t lo = (w >= 64u) ? INT64_MIN : (-hi - 1LL);\n"
            "    if (b < 0 && a > hi + b) return hi;\n"
            "    if (b > 0 && a < lo + b) return lo;\n"
            "    int64_t r = (int64_t)((uint64_t)a - (uint64_t)b);\n"
            "    return (r > hi) ? hi : ((r < lo) ? lo : r);\n"
            "}\n\n"
        );
    }
    if (need_cmp) {
        out_str(
            "static inline ZC_UNUSED bool zc_lt_su(int64_t a, uint64_t b) { return a < 0 || (uint64_t)a < b; }\n"
            "static inline ZC_UNUSED bool zc_le_su(int64_t a, uint64_t b) { return a < 0 || (uint64_t)a <= b; }\n"
            "static inline ZC_UNUSED bool zc_gt_su(int64_t a, uint64_t b) { return a >= 0 && (uint64_t)a > b; }\n"
            "static inline ZC_UNUSED bool zc_ge_su(int64_t a, uint64_t b) { return a >= 0 && (uint64_t)a >= b; }\n"
            "static inline ZC_UNUSED bool zc_eq_su(int64_t a, uint64_t b) { return a >= 0 && (uint64_t)a == b; }\n"
            "static inline ZC_UNUSED bool zc_ne_su(int64_t a, uint64_t b) { return a < 0 || (uint64_t)a != b; }\n"
            "static inline ZC_UNUSED bool zc_lt_us(uint64_t a, int64_t b) { return b > 0 && a < (uint64_t)b; }\n"
            "static inline ZC_UNUSED bool zc_le_us(uint64_t a, int64_t b) { return b >= 0 && a <= (uint64_t)b; }\n"
            "static inline ZC_UNUSED bool zc_gt_us(uint64_t a, int64_t b) { return b < 0 || a > (uint64_t)b; }\n"
            "static inline ZC_UNUSED bool zc_ge_us(uint64_t a, int64_t b) { return b <= 0 || a >= (uint64_t)b; }\n"
            "static inline ZC_UNUSED bool zc_eq_us(uint64_t a, int64_t b) { return b >= 0 && a == (uint64_t)b; }\n"
            "static inline ZC_UNUSED bool zc_ne_us(uint64_t a, int64_t b) { return b < 0 || a != (uint64_t)b; }\n\n"
        );
    }
    if (need_idx) {
        out_str(
            "static inline ZC_UNUSED size_t zc_chk_idx_s(int64_t idx, int64_t len) {\n"
            "    if (ZC_UNLIKELY(idx < 0 || idx >= len)) { ZC_TRAP(); }\n"
            "    return (size_t)idx;\n"
            "}\n"
            "static inline ZC_UNUSED size_t zc_chk_idx_u(uint64_t idx, int64_t len) {\n"
            "    if (ZC_UNLIKELY(len < 0 || idx >= (uint64_t)len)) { ZC_TRAP(); }\n"
            "    return (size_t)idx;\n"
            "}\n"
        );
    }
    if (need_minmax) {
        out_str(
            "static inline ZC_UNUSED int64_t zc_min_i64(int64_t a, int64_t b) { return (a < b) ? a : b; }\n"
            "static inline ZC_UNUSED int64_t zc_max_i64(int64_t a, int64_t b) { return (a > b) ? a : b; }\n"
            "static inline ZC_UNUSED int64_t zc_clamp_i64(int64_t x, int64_t lo, int64_t hi) { return (x < lo) ? lo : ((x > hi) ? hi : x); }\n"
            "static inline ZC_UNUSED int64_t zc_abs_i64(int64_t x) { return (x < 0) ? (int64_t)(0ULL - (uint64_t)x) : x; }\n"
            "static inline ZC_UNUSED uint64_t zc_min_u64(uint64_t a, uint64_t b) { return (a < b) ? a : b; }\n"
            "static inline ZC_UNUSED uint64_t zc_max_u64(uint64_t a, uint64_t b) { return (a > b) ? a : b; }\n"
            "static inline ZC_UNUSED uint64_t zc_clamp_u64(uint64_t x, uint64_t lo, uint64_t hi) { return (x < lo) ? lo : ((x > hi) ? hi : x); }\n"
            "static inline ZC_UNUSED double zc_min_f64(double a, double b) { return (a < b) ? a : b; }\n"
            "static inline ZC_UNUSED double zc_max_f64(double a, double b) { return (a > b) ? a : b; }\n"
            "static inline ZC_UNUSED double zc_clamp_f64(double x, double lo, double hi) { return (x < lo) ? lo : ((x > hi) ? hi : x); }\n"
            "static inline ZC_UNUSED double zc_abs_f64(double x) { return (x < 0.0) ? -x : x; }\n\n"
        );
    }
}

static void emit_type_def_rec(int32_t tid) {
    if (tid <= 0 || S_TYPE_EMITTED[tid]) return;
    S_TYPE_EMITTED[tid] = 1u;
    const Type *t = &G.types[tid];
    if (t->kind == TY_ARRAY) {
        emit_type_def_rec(t->elem_ty);
        StrRef ec = c_type_name(t->elem_ty);
        out_fmt("typedef struct { %.*s data[%llu]; } ZcArr_%d;\n",
                (int)ec.len, str_ptr(ec), (unsigned long long)t->arr_len, tid);
        out_fmt("static inline ZC_UNUSED ZcArr_%d zc_fill_%d(%.*s v) {\n"
                "    ZcArr_%d a;\n"
                "    for (size_t i = 0u; i < %lluULL; ++i) a.data[i] = v;\n"
                "    return a;\n"
                "}\n",
                tid, tid, (int)ec.len, str_ptr(ec), tid, (unsigned long long)t->arr_len);
    } else if (t->kind == TY_STRUCT) {
        const StructDef *sd = &G.structs[t->def_id];
        for (uint32_t i = 0u; i < sd->field_count; ++i) {
            emit_type_def_rec(G.fields[sd->field_start + i].ty);
        }
        StrRef sn = sd->name;
        if (sd->layout == LAYOUT_PACKED) {
            out_fmt("struct ZcStruct_%.*s { uint8_t bytes[%u]; };\n",
                    (int)sn.len, str_ptr(sn), sd->byte_size);
            /* Bit-packed getters, setters, and constructor helper */
            for (uint32_t i = 0u; i < sd->field_count; ++i) {
                const FieldDef *fd = &G.fields[sd->field_start + i];
                StrRef fc = c_type_name(fd->ty);
                bool is_nested_packed = (fd->ty > 0 && G.types[fd->ty].kind == TY_STRUCT &&
                                         G.structs[G.types[fd->ty].def_id].layout == LAYOUT_PACKED);
                out_fmt("static inline ZC_UNUSED %.*s zc_pget_%.*s_%.*s(const ZcStruct_%.*s *p) {\n",
                        (int)fc.len, str_ptr(fc),
                        (int)sn.len, str_ptr(sn), (int)fd->name.len, str_ptr(fd->name),
                        (int)sn.len, str_ptr(sn));
                if (is_nested_packed) {
                    out_fmt("    %.*s r; memset(&r, 0, sizeof(r));\n", (int)fc.len, str_ptr(fc));
                    out_fmt("    zc_bits_copy(r.bytes, 0u, p->bytes, %uu, %uu);\n",
                            fd->bit_offset, fd->bit_width);
                    out_str("    return r;\n}\n");
                } else {
                    out_fmt("    uint64_t raw = zc_bits_get_u64(p->bytes, %uu, %uu);\n",
                            fd->bit_offset, fd->bit_width);
                    if (fd->ty == G.ty_bool) {
                        out_str("    return raw != 0ULL;\n}\n");
                    } else if (fd->ty == G.ty_f32) {
                        out_str("    uint32_t u = (uint32_t)raw; float f; memcpy(&f, &u, sizeof(f)); return f;\n}\n");
                    } else if (fd->ty == G.ty_f64) {
                        out_str("    double d; memcpy(&d, &raw, sizeof(d)); return d;\n}\n");
                    } else if (ty_is_signed(fd->ty)) {
                        out_fmt("    return (%.*s)zc_sext_i64(raw, %uu);\n}\n",
                                (int)fc.len, str_ptr(fc), fd->bit_width);
                    } else {
                        out_fmt("    return (%.*s)raw;\n}\n", (int)fc.len, str_ptr(fc));
                    }
                }

                out_fmt("static inline ZC_UNUSED void zc_pset_%.*s_%.*s(ZcStruct_%.*s *p, %.*s v) {\n",
                        (int)sn.len, str_ptr(sn), (int)fd->name.len, str_ptr(fd->name),
                        (int)sn.len, str_ptr(sn), (int)fc.len, str_ptr(fc));
                if (is_nested_packed) {
                    out_fmt("    zc_bits_copy(p->bytes, %uu, v.bytes, 0u, %uu);\n}\n",
                            fd->bit_offset, fd->bit_width);
                } else if (fd->ty == G.ty_bool) {
                    out_fmt("    zc_bits_set_u64(p->bytes, %uu, %uu, v ? 1ULL : 0ULL);\n}\n",
                            fd->bit_offset, fd->bit_width);
                } else if (fd->ty == G.ty_f32) {
                    out_fmt("    uint32_t u = 0u; memcpy(&u, &v, sizeof(u)); zc_bits_set_u64(p->bytes, %uu, %uu, (uint64_t)u);\n}\n",
                            fd->bit_offset, fd->bit_width);
                } else if (fd->ty == G.ty_f64) {
                    out_fmt("    uint64_t u = 0ULL; memcpy(&u, &v, sizeof(u)); zc_bits_set_u64(p->bytes, %uu, %uu, u);\n}\n",
                            fd->bit_offset, fd->bit_width);
                } else if (ty_is_signed(fd->ty)) {
                    out_fmt("    zc_bits_set_u64(p->bytes, %uu, %uu, (uint64_t)(int64_t)v);\n}\n",
                            fd->bit_offset, fd->bit_width);
                } else {
                    out_fmt("    zc_bits_set_u64(p->bytes, %uu, %uu, (uint64_t)v);\n}\n",
                            fd->bit_offset, fd->bit_width);
                }
            }
            /* Constructor helper zc_make_<Struct> */
            out_fmt("static inline ZC_UNUSED ZcStruct_%.*s zc_make_%.*s(",
                    (int)sn.len, str_ptr(sn), (int)sn.len, str_ptr(sn));
            if (sd->field_count == 0u) {
                out_str("void");
            } else {
                for (uint32_t i = 0u; i < sd->field_count; ++i) {
                    const FieldDef *fd = &G.fields[sd->field_start + i];
                    StrRef fc = c_type_name(fd->ty);
                    if (i > 0u) out_str(", ");
                    out_fmt("%.*s a_%.*s", (int)fc.len, str_ptr(fc),
                            (int)fd->name.len, str_ptr(fd->name));
                }
            }
            out_str(") {\n");
            out_fmt("    ZcStruct_%.*s s; memset(&s, 0, sizeof(s));\n", (int)sn.len, str_ptr(sn));
            for (uint32_t i = 0u; i < sd->field_count; ++i) {
                const FieldDef *fd = &G.fields[sd->field_start + i];
                out_fmt("    zc_pset_%.*s_%.*s(&s, a_%.*s);\n",
                        (int)sn.len, str_ptr(sn), (int)fd->name.len, str_ptr(fd->name),
                        (int)fd->name.len, str_ptr(fd->name));
            }
            out_str("    return s;\n}\n");
        } else {
            out_fmt("struct ZcStruct_%.*s {\n", (int)sn.len, str_ptr(sn));
            if (sd->field_count == 0u) {
                out_str("    uint8_t _dummy;\n");
            } else {
                for (uint32_t ord = 0u; ord < sd->field_count; ++ord) {
                    for (uint32_t i = 0u; i < sd->field_count; ++i) {
                        const FieldDef *fd = &G.fields[sd->field_start + i];
                        if (fd->emit_order != ord) continue;
                        StrRef fc = c_type_name(fd->ty);
                        out_fmt("    %.*s f_%.*s;\n",
                                (int)fc.len, str_ptr(fc), (int)fd->name.len, str_ptr(fd->name));
                    }
                }
            }
            out_str("};\n");
        }
    }
}

static void emit_all_types(void) {
    memset(S_TYPE_EMITTED, 0, sizeof(S_TYPE_EMITTED));
    /* 1. Enums */
    for (uint32_t i = 0u; i < G.enum_count; ++i) {
        const EnumDef *ed = &G.enums[i];
        out_fmt("typedef int32_t ZcEnum_%.*s;\n", (int)ed->name.len, str_ptr(ed->name));
    }
    /* 2. Forward-declare all structs */
    for (uint32_t i = 0u; i < G.struct_count; ++i) {
        StrRef sn = G.structs[i].name;
        out_fmt("typedef struct ZcStruct_%.*s ZcStruct_%.*s;\n",
                (int)sn.len, str_ptr(sn), (int)sn.len, str_ptr(sn));
    }
    /* 3. All slices (pointer-only, safe with forward decls) */
    for (uint32_t tid = 1u; tid < G.type_count; ++tid) {
        if (G.types[tid].kind == TY_SLICE) {
            StrRef ec = c_type_name(G.types[tid].elem_ty);
            out_fmt("typedef struct { %s%.*s *data; int64_t len; } ZcSlice_%u;\n",
                    G.types[tid].is_const ? "const " : "",
                    (int)ec.len, str_ptr(ec), tid);
            S_TYPE_EMITTED[tid] = 1u;
        }
    }
    /* 4. All structs & fixed arrays in dependency order */
    for (uint32_t tid = 1u; tid < G.type_count; ++tid) {
        if (G.types[tid].kind == TY_ARRAY || G.types[tid].kind == TY_STRUCT) {
            emit_type_def_rec((int32_t)tid);
        }
    }
    out_str("\n");
}

static StrRef emit_expr(int32_t eid, int32_t coerce_to);
static void emit_stmt(int32_t st_id);

static StrRef emit_cmp_pair(int32_t op, StrRef lv, int32_t lt, StrRef rv, int32_t rt) {
    lt = ty_concretize(lt);
    rt = ty_concretize(rt);
    bool ls = (lt > 0 && G.types[lt].kind == TY_SINT);
    bool lu = (lt > 0 && G.types[lt].kind == TY_UINT);
    bool rs = (rt > 0 && G.types[rt].kind == TY_SINT);
    bool ru = (rt > 0 && G.types[rt].kind == TY_UINT);

    if (ls && ru) {
        const char *fn = (op == BOP_LT) ? "zc_lt_su" : (op == BOP_LE) ? "zc_le_su" :
                         (op == BOP_GT) ? "zc_gt_su" : (op == BOP_GE) ? "zc_ge_su" :
                         (op == BOP_EQ) ? "zc_eq_su" : "zc_ne_su";
        return pool_printf("%s((int64_t)(%.*s), (uint64_t)(%.*s))",
                           fn, (int)lv.len, str_ptr(lv), (int)rv.len, str_ptr(rv));
    }
    if (lu && rs) {
        const char *fn = (op == BOP_LT) ? "zc_lt_us" : (op == BOP_LE) ? "zc_le_us" :
                         (op == BOP_GT) ? "zc_gt_us" : (op == BOP_GE) ? "zc_ge_us" :
                         (op == BOP_EQ) ? "zc_eq_us" : "zc_ne_us";
        return pool_printf("%s((uint64_t)(%.*s), (int64_t)(%.*s))",
                           fn, (int)lv.len, str_ptr(lv), (int)rv.len, str_ptr(rv));
    }
    const char *ops = bop_str(op);
    if (ls && rs) {
        return pool_printf("((int64_t)(%.*s) %s (int64_t)(%.*s))",
                           (int)lv.len, str_ptr(lv), ops, (int)rv.len, str_ptr(rv));
    }
    if (lu && ru) {
        return pool_printf("((uint64_t)(%.*s) %s (uint64_t)(%.*s))",
                           (int)lv.len, str_ptr(lv), ops, (int)rv.len, str_ptr(rv));
    }
    return pool_printf("((%.*s) %s (%.*s))",
                       (int)lv.len, str_ptr(lv), ops, (int)rv.len, str_ptr(rv));
}

static bool ty_is_narrow_int(int32_t tid) {
    if (tid <= 0) return false;
    const Type *t = &G.types[tid];
    if (t->kind != TY_UINT && t->kind != TY_SINT) return false;
    return (t->bits != 8u && t->bits != 16u && t->bits != 32u && t->bits != 64u);
}

static StrRef wrap_narrow_c_expr(StrRef val, int32_t tid) {
    if (!ty_is_narrow_int(tid)) return val;
    const Type *t = &G.types[tid];
    StrRef tc = c_type_name(tid);
    if (t->kind == TY_UINT) {
        return pool_printf("((%.*s)(((uint64_t)(%.*s)) & zc_mask_u(%uu)))",
                           (int)tc.len, str_ptr(tc), (int)val.len, str_ptr(val), (unsigned)t->bits);
    }
    return pool_printf("((%.*s)zc_sext_i64((uint64_t)(int64_t)(%.*s), %uu))",
                       (int)tc.len, str_ptr(tc), (int)val.len, str_ptr(val), (unsigned)t->bits);
}

static StrRef coerce_val(StrRef val, int32_t from_ty, int32_t to_ty, bool is_lval) {
    if (to_ty <= 0 || from_ty <= 0) return val;
    if (types_equal(from_ty, to_ty)) return val;
    const Type *ft = &G.types[from_ty];
    const Type *tt = &G.types[to_ty];
    if (ft->kind == TY_ARRAY && tt->kind == TY_SLICE) {
        StrRef stn = c_type_name(to_ty);
        if (!is_lval) {
            StrRef tmp = new_tmp();
            StrRef atn = c_type_name(from_ty);
            out_indent();
            out_fmt("%.*s %.*s = %.*s;\n",
                    (int)atn.len, str_ptr(atn),
                    (int)tmp.len, str_ptr(tmp),
                    (int)val.len, str_ptr(val));
            val = tmp;
        }
        return pool_printf("((%.*s){ (%.*s).data, (int64_t)%lluLL })",
                           (int)stn.len, str_ptr(stn),
                           (int)val.len, str_ptr(val),
                           (unsigned long long)ft->arr_len);
    }
    if (ft->kind == TY_SLICE && tt->kind == TY_SLICE && ft->is_const == 0u && tt->is_const == 1u) {
        StrRef stn = c_type_name(to_ty);
        StrRef tmp = new_tmp();
        StrRef ftn = c_type_name(from_ty);
        out_indent();
        out_fmt("%.*s %.*s = %.*s;\n",
                (int)ftn.len, str_ptr(ftn), (int)tmp.len, str_ptr(tmp), (int)val.len, str_ptr(val));
        return pool_printf("((%.*s){ %.*s.data, %.*s.len })",
                           (int)stn.len, str_ptr(stn),
                           (int)tmp.len, str_ptr(tmp), (int)tmp.len, str_ptr(tmp));
    }
    if (ty_is_concrete_int(to_ty) && (from_ty == G.ty_untyped_int || ty_is_concrete_int(from_ty))) {
        if (ty_is_narrow_int(to_ty)) return wrap_narrow_c_expr(val, to_ty);
        StrRef tc = c_type_name(to_ty);
        return pool_printf("((%.*s)(%.*s))", (int)tc.len, str_ptr(tc), (int)val.len, str_ptr(val));
    }
    if ((to_ty == G.ty_f32 || to_ty == G.ty_f64) && ty_is_float(from_ty)) {
        StrRef tc = c_type_name(to_ty);
        return pool_printf("((%.*s)(%.*s))", (int)tc.len, str_ptr(tc), (int)val.len, str_ptr(val));
    }
    return val;
}

static bool expr_is_c_lvalue(int32_t eid) {
    if (eid < 0) return false;
    const Expr *e = &G.exprs[eid];
    if (e->kind == EXPR_IDENT && e->sym_kind == 1u) return true;
    if (e->kind == EXPR_INDEX) return true;
    if (e->kind == EXPR_FIELD) {
        int32_t rty = G.exprs[e->lhs].ty;
        if (rty > 0 && G.types[rty].kind == TY_STRUCT &&
            G.structs[G.types[rty].def_id].layout != LAYOUT_PACKED) {
            return expr_is_c_lvalue(e->lhs);
        }
    }
    return false;
}

/* Emit address of an lvalue expression (or hoist into a temp if rvalue) */
static StrRef emit_addr_of(int32_t eid) {
    const Expr *e = &G.exprs[eid];
    if (e->kind == EXPR_IDENT && e->sym_kind == 1u && G.locals[e->sym_id].pass_by_ptr) {
        return local_c_name(e->sym_id);
    }
    StrRef v = emit_expr(eid, 0);
    if (expr_is_c_lvalue(eid)) {
        return pool_printf("(&(%.*s))", (int)v.len, str_ptr(v));
    }
    StrRef tmp = new_tmp();
    StrRef tn = c_type_name(e->ty);
    out_indent();
    out_fmt("%.*s %.*s = %.*s;\n",
            (int)tn.len, str_ptr(tn), (int)tmp.len, str_ptr(tmp), (int)v.len, str_ptr(v));
    return pool_printf("(&%.*s)", (int)tmp.len, str_ptr(tmp));
}

static StrRef pool_join_call(const char *prefix, StrRef name,
                             const StrRef *args, uint32_t arg_cnt) {
    StrRef r = {0, 0, 1};
    uint32_t total = (uint32_t)strlen(prefix) + name.len + 2u; /* `(` + `)` */
    for (uint32_t i = 0u; i < arg_cnt; ++i) {
        if (i > 0u) total += 2u;
        total += args[i].len;
    }
    if (G.str_pool_len + total + 1u > MAX_STR_POOL) {
        fprintf(stderr, "zc-native: error[E9001]: string arena exhausted\n");
        G.err_count++;
        G.had_fatal = 1;
        return r;
    }
    uint32_t start = G.str_pool_len;
    uint32_t p = start;
    uint32_t plen = (uint32_t)strlen(prefix);
    memcpy(G.str_pool + p, prefix, plen); p += plen;
    memcpy(G.str_pool + p, str_ptr(name), name.len); p += name.len;
    G.str_pool[p++] = '(';
    for (uint32_t i = 0u; i < arg_cnt; ++i) {
        if (i > 0u) { G.str_pool[p++] = ','; G.str_pool[p++] = ' '; }
        if (args[i].len > 0u) {
            memcpy(G.str_pool + p, str_ptr(args[i]), args[i].len);
            p += args[i].len;
        }
    }
    G.str_pool[p++] = ')';
    G.str_pool[p] = '\0';
    G.str_pool_len = p + 1u;
    r.off = start;
    r.len = p - start;
    r.in_pool = 1;
    return r;
}

static StrRef emit_call_core(int32_t fn_id, uint32_t arg_start, uint32_t arg_count, int32_t ufcs_recv) {
    (void)arg_count;
    const FnDef *fd = &G.fns[fn_id];
    StrRef eval_args[64];
    uint32_t n = (fd->param_count < 64u) ? fd->param_count : 64u;
    for (uint32_t i = 0u; i < n; ++i) {
        const ParamDef *pd = &G.params[fd->param_start + i];
        int32_t ae = (ufcs_recv >= 0)
                         ? ((i == 0u) ? ufcs_recv : (int32_t)G.idx_pool[arg_start + i - 1u])
                         : (int32_t)G.idx_pool[arg_start + i];
        if (pd->is_mut && G.types[pd->ty].kind != TY_SLICE) {
            eval_args[i] = emit_addr_of(ae);
        } else {
            eval_args[i] = emit_expr(ae, pd->ty);
        }
    }
    return pool_join_call("zc_fn_", fd->name, eval_args, n);
}

static StrRef emit_expr(int32_t eid, int32_t coerce_to) {
    if (eid < 0) return pool_push("0", 1u);
    const Expr *e = &G.exprs[eid];
    StrRef res = {0, 0, 1};

    switch (e->kind) {
    case EXPR_INT: {
        int32_t t = ty_concretize((coerce_to > 0 && ty_is_concrete_int(coerce_to) && e->ty == G.ty_untyped_int) ? coerce_to : e->ty);
        StrRef tn = c_type_name(t);
        if (ty_is_unsigned(t)) {
            res = pool_printf("((%.*s)%lluULL)", (int)tn.len, str_ptr(tn), (unsigned long long)e->ival);
        } else {
            res = pool_printf("((%.*s)%lldLL)", (int)tn.len, str_ptr(tn), (long long)e->ival);
        }
        return res;
    }
    case EXPR_FLOAT: {
        int32_t t = ty_concretize((coerce_to == G.ty_f32 || coerce_to == G.ty_f64) && e->ty == G.ty_untyped_float ? coerce_to : e->ty);
        if (t == G.ty_f32) res = pool_printf("((float)%.17g)", e->fval);
        else               res = pool_printf("((double)%.17g)", e->fval);
        return res;
    }
    case EXPR_BOOL:
        return pool_push(e->bval ? "true" : "false", e->bval ? 4u : 5u);
    case EXPR_STR:
        return pool_printf("\"%.*s\"", (int)e->name.len, str_ptr(e->name));

    case EXPR_IDENT:
        if (e->sym_kind == 1u && e->sym_id >= 0) {
            StrRef ln = local_c_name(e->sym_id);
            res = G.locals[e->sym_id].pass_by_ptr
                      ? pool_printf("(*%.*s)", (int)ln.len, str_ptr(ln))
                      : ln;
        } else if (e->sym_kind == 2u && e->sym_id >= 0) {
            StrRef cn = G.consts[e->sym_id].name;
            res = pool_printf("zc_c_%.*s", (int)cn.len, str_ptr(cn));
        } else {
            res = pool_push("0", 1u);
        }
        return coerce_val(res, e->ty, coerce_to, expr_is_c_lvalue(eid));

    case EXPR_UNARY: {
        if (e->op == UOP_NEG && G.exprs[e->lhs].kind == EXPR_INT) {
            int32_t t = ty_concretize((coerce_to > 0 && ty_is_concrete_int(coerce_to) && e->ty == G.ty_untyped_int) ? coerce_to : e->ty);
            StrRef tn = c_type_name(t);
            uint64_t uv = G.exprs[e->lhs].ival;
            if (uv == 9223372036854775808ULL) {
                return pool_printf("((%.*s)(-9223372036854775807LL - 1LL))", (int)tn.len, str_ptr(tn));
            }
            return pool_printf("((%.*s)(-(%lldLL)))", (int)tn.len, str_ptr(tn), (long long)uv);
        }
        StrRef sub = emit_expr(e->lhs, 0);
        int32_t et = ty_concretize(e->ty);
        if (e->op == UOP_NOT)    res = pool_printf("(!(%.*s))", (int)sub.len, str_ptr(sub));
        else if (e->op == UOP_NEG) {
            StrRef tn = c_type_name(et);
            if (ty_is_narrow_int(et)) {
                res = wrap_narrow_c_expr(pool_printf("(-(int64_t)(%.*s))", (int)sub.len, str_ptr(sub)), et);
            } else {
                res = pool_printf("((%.*s)(-(%.*s)))", (int)tn.len, str_ptr(tn), (int)sub.len, str_ptr(sub));
            }
        } else {
            StrRef tn = c_type_name(et);
            if (ty_is_narrow_int(et)) {
                res = wrap_narrow_c_expr(pool_printf("(~((uint64_t)(%.*s)))", (int)sub.len, str_ptr(sub)), et);
            } else {
                res = pool_printf("((%.*s)(~(%.*s)))", (int)tn.len, str_ptr(tn), (int)sub.len, str_ptr(sub));
            }
        }
        return coerce_val(res, et, coerce_to, false);
    }

    case EXPR_BINARY: {
        int32_t op = e->op;
        if (op == BOP_AND || op == BOP_OR) {
            StrRef tmp = new_tmp();
            StrRef lv = emit_expr(e->lhs, G.ty_bool);
            out_indent();
            out_fmt("bool %.*s = %.*s;\n", (int)tmp.len, str_ptr(tmp), (int)lv.len, str_ptr(lv));
            out_indent();
            out_fmt("if (%s%.*s) {\n", (op == BOP_OR) ? "!" : "", (int)tmp.len, str_ptr(tmp));
            G.indent++;
            StrRef rv = emit_expr(e->rhs, G.ty_bool);
            out_indent();
            out_fmt("%.*s = %.*s;\n", (int)tmp.len, str_ptr(tmp), (int)rv.len, str_ptr(rv));
            G.indent--;
            out_indent();
            out_str("}\n");
            return tmp;
        }
        if (is_cmp_bop(op)) {
            StrRef lv = emit_expr(e->lhs, 0);
            StrRef rv = emit_expr(e->rhs, 0);
            return emit_cmp_pair(op, lv, G.exprs[e->lhs].ty, rv, G.exprs[e->rhs].ty);
        }

        int32_t rt = ty_concretize(e->ty);
        StrRef tn = c_type_name(rt);
        unsigned bw = (rt > 0 && (G.types[rt].kind == TY_UINT || G.types[rt].kind == TY_SINT))
                          ? G.types[rt].bits : 64u;
        StrRef lv = emit_expr(e->lhs, (op == BOP_SHL || op == BOP_SHR) ? rt : rt);
        StrRef rv = emit_expr(e->rhs, (op == BOP_SHL || op == BOP_SHR) ? 0 : rt);

        if (op == BOP_WADD || op == BOP_WSUB || op == BOP_WMUL) {
            bool is_u = ty_is_unsigned(rt);
            const char *fn = (op == BOP_WADD) ? (is_u ? "zc_wrap_add_u" : "zc_wrap_add_s")
                           : (op == BOP_WSUB) ? (is_u ? "zc_wrap_sub_u" : "zc_wrap_sub_s")
                                              : (is_u ? "zc_wrap_mul_u" : "zc_wrap_mul_s");
            const char *cast = is_u ? "uint64_t" : "int64_t";
            res = pool_printf("((%.*s)%s((%s)(%.*s), (%s)(%.*s), %uu))",
                              (int)tn.len, str_ptr(tn), fn,
                              cast, (int)lv.len, str_ptr(lv),
                              cast, (int)rv.len, str_ptr(rv), bw);
            return coerce_val(res, rt, coerce_to, false);
        }
        if (op == BOP_SADD || op == BOP_SSUB) {
            bool is_u = ty_is_unsigned(rt);
            const char *fn = (op == BOP_SADD) ? (is_u ? "zc_sat_add_u" : "zc_sat_add_s")
                                              : (is_u ? "zc_sat_sub_u" : "zc_sat_sub_s");
            const char *cast = is_u ? "uint64_t" : "int64_t";
            res = pool_printf("((%.*s)%s((%s)(%.*s), (%s)(%.*s), %uu))",
                              (int)tn.len, str_ptr(tn), fn,
                              cast, (int)lv.len, str_ptr(lv),
                              cast, (int)rv.len, str_ptr(rv), bw);
            return coerce_val(res, rt, coerce_to, false);
        }
        if (op == BOP_SHL || op == BOP_SHR) {
            bool is_u = ty_is_unsigned(rt);
            const char *fn = (op == BOP_SHL) ? (is_u ? "zc_shl_u" : "zc_shl_s")
                                             : (is_u ? "zc_shr_u" : "zc_shr_s");
            const char *cast = is_u ? "uint64_t" : "int64_t";
            res = pool_printf("((%.*s)%s((%s)(%.*s), (uint64_t)(%.*s), %uu))",
                              (int)tn.len, str_ptr(tn), fn,
                              cast, (int)lv.len, str_ptr(lv),
                              (int)rv.len, str_ptr(rv), bw);
            return coerce_val(res, rt, coerce_to, false);
        }
        if ((op == BOP_DIV || op == BOP_MOD) && ty_is_concrete_int(rt)) {
            if (ty_is_unsigned(rt)) {
                const char *fn = (op == BOP_DIV) ? "zc_div_u" : "zc_mod_u";
                res = pool_printf("((%.*s)%s((uint64_t)(%.*s), (uint64_t)(%.*s)))",
                                  (int)tn.len, str_ptr(tn), fn,
                                  (int)lv.len, str_ptr(lv), (int)rv.len, str_ptr(rv));
            } else {
                const char *fn = (op == BOP_DIV) ? "zc_div_s" : "zc_mod_s";
                res = pool_printf("((%.*s)%s((int64_t)(%.*s), (int64_t)(%.*s), %uu))",
                                  (int)tn.len, str_ptr(tn), fn,
                                  (int)lv.len, str_ptr(lv), (int)rv.len, str_ptr(rv), bw);
            }
            return coerce_val(res, rt, coerce_to, false);
        }
        if (ty_is_narrow_int(rt)) {
            if (ty_is_unsigned(rt)) {
                res = pool_printf("((%.*s)((((uint64_t)(%.*s)) %s ((uint64_t)(%.*s))) & zc_mask_u(%uu)))",
                                  (int)tn.len, str_ptr(tn),
                                  (int)lv.len, str_ptr(lv), bop_str(op),
                                  (int)rv.len, str_ptr(rv), bw);
            } else {
                res = pool_printf("((%.*s)zc_sext_i64((uint64_t)(((int64_t)(%.*s)) %s ((int64_t)(%.*s))), %uu))",
                                  (int)tn.len, str_ptr(tn),
                                  (int)lv.len, str_ptr(lv), bop_str(op),
                                  (int)rv.len, str_ptr(rv), bw);
            }
        } else {
            res = pool_printf("((%.*s)((%.*s)(%.*s) %s (%.*s)(%.*s)))",
                              (int)tn.len, str_ptr(tn),
                              (int)tn.len, str_ptr(tn), (int)lv.len, str_ptr(lv),
                              bop_str(op),
                              (int)tn.len, str_ptr(tn), (int)rv.len, str_ptr(rv));
        }
        if (G.indent > 0u && res.len > 160u) {
            StrRef tmp = new_tmp();
            out_indent();
            out_fmt("%.*s %.*s = %.*s;\n",
                    (int)tn.len, str_ptr(tn), (int)tmp.len, str_ptr(tmp),
                    (int)res.len, str_ptr(res));
            res = tmp;
        }
        return coerce_val(res, rt, coerce_to, false);
    }

    case EXPR_CHAIN_CMP: {
        StrRef btmp = new_tmp();
        int32_t e0 = (int32_t)G.idx_pool[e->list_start];
        int32_t t0 = ty_concretize(G.exprs[e0].ty);
        StrRef tn0 = c_type_name(t0);
        StrRef v0 = emit_expr(e0, 0);
        StrRef prev = new_tmp();
        out_indent();
        out_fmt("%.*s %.*s = %.*s;\n", (int)tn0.len, str_ptr(tn0),
                (int)prev.len, str_ptr(prev), (int)v0.len, str_ptr(v0));
        out_indent();
        out_fmt("bool %.*s = true;\n", (int)btmp.len, str_ptr(btmp));
        int32_t prev_ty = t0;

        for (uint32_t i = 1u; i < e->list_count; ++i) {
            int32_t ei = (int32_t)G.idx_pool[e->list_start + i];
            int32_t ti = ty_concretize(G.exprs[ei].ty);
            int32_t op = (int32_t)G.idx_pool[e->aux_start + i - 1u];
            StrRef tni = c_type_name(ti);
            StrRef cur = new_tmp();
            out_indent();
            out_fmt("%.*s %.*s = (%.*s)0;\n", (int)tni.len, str_ptr(tni),
                    (int)cur.len, str_ptr(cur), (int)tni.len, str_ptr(tni));
            out_indent();
            out_fmt("if (%.*s) {\n", (int)btmp.len, str_ptr(btmp));
            G.indent++;
            StrRef vi = emit_expr(ei, 0);
            out_indent();
            out_fmt("%.*s = %.*s;\n", (int)cur.len, str_ptr(cur), (int)vi.len, str_ptr(vi));
            StrRef cmp = emit_cmp_pair(op, prev, prev_ty, cur, ti);
            out_indent();
            out_fmt("%.*s = %.*s;\n", (int)btmp.len, str_ptr(btmp), (int)cmp.len, str_ptr(cmp));
            G.indent--;
            out_indent();
            out_str("}\n");
            prev = cur;
            prev_ty = ti;
        }
        return btmp;
    }

    case EXPR_TERNARY: {
        int32_t rt = ty_concretize((coerce_to > 0) ? coerce_to : e->ty);
        StrRef tn = c_type_name(rt);
        StrRef tmp = new_tmp();
        StrRef cv = emit_expr(e->lhs, G.ty_bool);
        out_indent();
        out_fmt("%.*s %.*s;\n", (int)tn.len, str_ptr(tn), (int)tmp.len, str_ptr(tmp));
        out_indent();
        out_fmt("if (%.*s) {\n", (int)cv.len, str_ptr(cv));
        G.indent++;
        StrRef tv = emit_expr(e->rhs, rt);
        out_indent();
        out_fmt("%.*s = %.*s;\n", (int)tmp.len, str_ptr(tmp), (int)tv.len, str_ptr(tv));
        G.indent--;
        out_indent();
        out_str("} else {\n");
        G.indent++;
        StrRef fv = emit_expr(e->third, rt);
        out_indent();
        out_fmt("%.*s = %.*s;\n", (int)tmp.len, str_ptr(tmp), (int)fv.len, str_ptr(fv));
        G.indent--;
        out_indent();
        out_str("}\n");
        return tmp;
    }

    case EXPR_CAST: {
        StrRef sv = emit_expr(e->lhs, 0);
        int32_t dst = e->target_ty;
        StrRef dn = c_type_name(dst);
        if (dst == G.ty_bool) {
            return pool_printf("((%.*s) != 0)", (int)sv.len, str_ptr(sv));
        }
        if (dst == G.ty_f32 || dst == G.ty_f64) {
            return pool_printf("((%.*s)(%.*s))", (int)dn.len, str_ptr(dn), (int)sv.len, str_ptr(sv));
        }
        const char *inner = (G.exprs[e->lhs].ty == G.ty_bool) ? "(uint64_t)((%.*s) ? 1ULL : 0ULL)" : "(uint64_t)(%.*s)";
        if (G.types[dst].kind == TY_UINT) {
            unsigned bw = G.types[dst].bits;
            if (bw < 64u) {
                char fmt[128];
                snprintf(fmt, sizeof(fmt), "((%%.*s)(%s & zc_mask_u(%uu)))", inner, bw);
                return pool_printf(fmt, (int)dn.len, str_ptr(dn), (int)sv.len, str_ptr(sv));
            }
            return pool_printf("((%.*s)(%.*s))", (int)dn.len, str_ptr(dn), (int)sv.len, str_ptr(sv));
        }
        if (G.types[dst].kind == TY_SINT) {
            unsigned bw = G.types[dst].bits;
            if (bw < 64u && (bw != 8u && bw != 16u && bw != 32u)) {
                char fmt[128];
                snprintf(fmt, sizeof(fmt), "((%%.*s)zc_sext_i64(%s, %uu))", inner, bw);
                return pool_printf(fmt, (int)dn.len, str_ptr(dn), (int)sv.len, str_ptr(sv));
            }
            return pool_printf("((%.*s)(%.*s))", (int)dn.len, str_ptr(dn), (int)sv.len, str_ptr(sv));
        }
        return pool_printf("((%.*s)(%.*s))", (int)dn.len, str_ptr(dn), (int)sv.len, str_ptr(sv));
    }

    case EXPR_SIZEOF: {
        StrRef tn = c_type_name(e->target_ty);
        return pool_printf("((uint64_t)sizeof(%.*s))", (int)tn.len, str_ptr(tn));
    }

    case EXPR_CALL: {
        if (e->sym_kind == 5u) {
            StrRef bn = G.exprs[e->lhs].name;
            int32_t rt = ty_concretize((coerce_to > 0) ? coerce_to : e->ty);
            StrRef tn = c_type_name(rt);
            if (str_eq_c(bn, "select")) {
                StrRef c0 = emit_expr((int32_t)G.idx_pool[e->list_start], G.ty_bool);
                StrRef a1 = emit_expr((int32_t)G.idx_pool[e->list_start + 1u], rt);
                StrRef a2 = emit_expr((int32_t)G.idx_pool[e->list_start + 2u], rt);
                return pool_printf("((%.*s) ? (%.*s) : (%.*s))",
                                   (int)c0.len, str_ptr(c0),
                                   (int)a1.len, str_ptr(a1),
                                   (int)a2.len, str_ptr(a2));
            }
            if (str_eq_c(bn, "min") || str_eq_c(bn, "max")) {
                bool is_min = str_eq_c(bn, "min");
                StrRef a0 = emit_expr((int32_t)G.idx_pool[e->list_start], rt);
                StrRef a1 = emit_expr((int32_t)G.idx_pool[e->list_start + 1u], rt);
                const char *fn = ty_is_float(rt) ? (is_min ? "zc_min_f64" : "zc_max_f64")
                               : ty_is_unsigned(rt) ? (is_min ? "zc_min_u64" : "zc_max_u64")
                               : (is_min ? "zc_min_i64" : "zc_max_i64");
                const char *ac = ty_is_float(rt) ? "double" : ty_is_unsigned(rt) ? "uint64_t" : "int64_t";
                return pool_printf("((%.*s)%s((%s)(%.*s), (%s)(%.*s)))",
                                   (int)tn.len, str_ptr(tn), fn,
                                   ac, (int)a0.len, str_ptr(a0),
                                   ac, (int)a1.len, str_ptr(a1));
            }
            if (str_eq_c(bn, "clamp")) {
                StrRef a0 = emit_expr((int32_t)G.idx_pool[e->list_start], rt);
                StrRef a1 = emit_expr((int32_t)G.idx_pool[e->list_start + 1u], rt);
                StrRef a2 = emit_expr((int32_t)G.idx_pool[e->list_start + 2u], rt);
                const char *fn = ty_is_float(rt) ? "zc_clamp_f64"
                               : ty_is_unsigned(rt) ? "zc_clamp_u64" : "zc_clamp_i64";
                const char *ac = ty_is_float(rt) ? "double" : ty_is_unsigned(rt) ? "uint64_t" : "int64_t";
                return pool_printf("((%.*s)%s((%s)(%.*s), (%s)(%.*s), (%s)(%.*s)))",
                                   (int)tn.len, str_ptr(tn), fn,
                                   ac, (int)a0.len, str_ptr(a0),
                                   ac, (int)a1.len, str_ptr(a1),
                                   ac, (int)a2.len, str_ptr(a2));
            }
            if (str_eq_c(bn, "abs")) {
                StrRef a0 = emit_expr((int32_t)G.idx_pool[e->list_start], rt);
                const char *fn = ty_is_float(rt) ? "zc_abs_f64" : "zc_abs_i64";
                const char *ac = ty_is_float(rt) ? "double" : "int64_t";
                return pool_printf("((%.*s)%s((%s)(%.*s)))",
                                   (int)tn.len, str_ptr(tn), fn,
                                   ac, (int)a0.len, str_ptr(a0));
            }
            if (str_eq_c(bn, "print_i64")) {
                if (e->list_count == 2u) {
                    StrRef a0 = emit_expr((int32_t)G.idx_pool[e->list_start], G.ty_cstr);
                    StrRef a1 = emit_expr((int32_t)G.idx_pool[e->list_start + 1u], G.ty_sint[64]);
                    return pool_printf("((void)printf(\"%%s: %%\" PRId64 \"\\n\", (const char *)(%.*s), (int64_t)(%.*s)))",
                                       (int)a0.len, str_ptr(a0), (int)a1.len, str_ptr(a1));
                }
                StrRef a0 = emit_expr((int32_t)G.idx_pool[e->list_start], G.ty_sint[64]);
                return pool_printf("((void)printf(\"%%\" PRId64 \"\\n\", (int64_t)(%.*s)))",
                                   (int)a0.len, str_ptr(a0));
            }
            if (str_eq_c(bn, "print_f64")) {
                if (e->list_count == 2u) {
                    StrRef a0 = emit_expr((int32_t)G.idx_pool[e->list_start], G.ty_cstr);
                    StrRef a1 = emit_expr((int32_t)G.idx_pool[e->list_start + 1u], G.ty_f64);
                    return pool_printf("((void)printf(\"%%s: %%.6f\\n\", (const char *)(%.*s), (double)(%.*s)))",
                                       (int)a0.len, str_ptr(a0), (int)a1.len, str_ptr(a1));
                }
                StrRef a0 = emit_expr((int32_t)G.idx_pool[e->list_start], G.ty_f64);
                return pool_printf("((void)printf(\"%%.6f\\n\", (double)(%.*s)))",
                                   (int)a0.len, str_ptr(a0));
            }
            if (str_eq_c(bn, "print_str")) {
                StrRef a0 = emit_expr((int32_t)G.idx_pool[e->list_start], G.ty_cstr);
                return pool_printf("((void)fputs((const char *)(%.*s), stdout))",
                                   (int)a0.len, str_ptr(a0));
            }
            if (str_eq_c(bn, "printf")) {
                StrRef args_buf[64];
                uint32_t n = (e->list_count <= 64u) ? e->list_count : 64u;
                for (uint32_t k = 0u; k < n; ++k) {
                    int32_t ae = (int32_t)G.idx_pool[e->list_start + k];
                    int32_t at = ty_concretize(G.exprs[ae].ty);
                    args_buf[k] = emit_expr(ae, at);
                }
                StrRef prefix = pool_push("printf(", 7u);
                char tmp_call[4096];
                size_t pos = 0u;
                int w0 = snprintf(tmp_call, sizeof(tmp_call), "%.*s", (int)prefix.len, str_ptr(prefix));
                if (w0 > 0) pos = (size_t)w0;
                for (uint32_t k = 0u; k < n && pos + 8u < sizeof(tmp_call); ++k) {
                    if (k > 0u) {
                        tmp_call[pos++] = ',';
                        tmp_call[pos++] = ' ';
                    }
                    int w = snprintf(tmp_call + pos, sizeof(tmp_call) - pos, "%.*s",
                                     (int)args_buf[k].len, str_ptr(args_buf[k]));
                    if (w > 0 && pos + (size_t)w < sizeof(tmp_call)) pos += (size_t)w;
                }
                if (pos + 2u < sizeof(tmp_call)) {
                    tmp_call[pos++] = ')';
                    tmp_call[pos] = '\0';
                }
                return pool_push(tmp_call, (uint32_t)pos);
            }
        }
        res = emit_call_core(e->sym_id, e->list_start, e->list_count, -1);
        return coerce_val(res, e->ty, coerce_to, false);
    }

    case EXPR_METHOD_CALL:
        res = emit_call_core(e->sym_id, e->list_start, e->list_count, e->lhs);
        return coerce_val(res, e->ty, coerce_to, false);

    case EXPR_FIELD: {
        if (e->sym_kind == 4u && e->sym_id >= 0) {
            StrRef tn = c_type_name(e->ty);
            return pool_printf("((%.*s)%lldLL)", (int)tn.len, str_ptr(tn),
                               (long long)G.evars[e->sym_id].val);
        }
        int32_t rty = G.exprs[e->lhs].ty;
        if (G.types[rty].kind == TY_ARRAY && str_eq_c(e->name, "len")) {
            return pool_printf("((int64_t)%lluLL)", (unsigned long long)G.types[rty].arr_len);
        }
        if (G.types[rty].kind == TY_SLICE && str_eq_c(e->name, "len")) {
            StrRef rv = emit_expr(e->lhs, 0);
            return pool_printf("((%.*s).len)", (int)rv.len, str_ptr(rv));
        }
        int32_t sid = G.types[rty].def_id;
        const StructDef *sd = &G.structs[sid];
        if (sd->layout == LAYOUT_PACKED) {
            StrRef ptr = emit_addr_of(e->lhs);
            res = pool_printf("zc_pget_%.*s_%.*s(%.*s)",
                              (int)sd->name.len, str_ptr(sd->name),
                              (int)e->name.len, str_ptr(e->name),
                              (int)ptr.len, str_ptr(ptr));
            return coerce_val(res, e->ty, coerce_to, false);
        }
        if (G.exprs[e->lhs].kind == EXPR_IDENT && G.exprs[e->lhs].sym_kind == 1u &&
            G.locals[G.exprs[e->lhs].sym_id].pass_by_ptr) {
            StrRef ln = local_c_name(G.exprs[e->lhs].sym_id);
            res = pool_printf("(%.*s->f_%.*s)", (int)ln.len, str_ptr(ln),
                              (int)e->name.len, str_ptr(e->name));
        } else {
            StrRef rv = emit_expr(e->lhs, 0);
            res = pool_printf("((%.*s).f_%.*s)", (int)rv.len, str_ptr(rv),
                              (int)e->name.len, str_ptr(e->name));
        }
        return coerce_val(res, e->ty, coerce_to, expr_is_c_lvalue(eid));
    }

    case EXPR_INDEX: {
        int32_t rty = G.exprs[e->lhs].ty;
        StrRef rv = emit_expr(e->lhs, 0);
        StrRef iv = emit_expr(e->rhs, 0);
        int32_t ity = ty_concretize(G.exprs[e->rhs].ty);
        if (G.types[rty].kind == TY_ARRAY) {
            if (e->bce_static) {
                res = pool_printf("((%.*s).data[(size_t)(%.*s)] /*BCE*/)",
                                  (int)rv.len, str_ptr(rv), (int)iv.len, str_ptr(iv));
            } else if (ty_is_unsigned(ity)) {
                res = pool_printf("((%.*s).data[zc_chk_idx_u((uint64_t)(%.*s), (int64_t)%lluLL)])",
                                  (int)rv.len, str_ptr(rv), (int)iv.len, str_ptr(iv),
                                  (unsigned long long)G.types[rty].arr_len);
            } else {
                res = pool_printf("((%.*s).data[zc_chk_idx_s((int64_t)(%.*s), (int64_t)%lluLL)])",
                                  (int)rv.len, str_ptr(rv), (int)iv.len, str_ptr(iv),
                                  (unsigned long long)G.types[rty].arr_len);
            }
            return coerce_val(res, e->ty, coerce_to, true);
        }
        /* Slice indexing (always bounds checked against .len) */
        if (!expr_is_c_lvalue(e->lhs)) {
            StrRef stmp = new_tmp();
            StrRef stn = c_type_name(rty);
            out_indent();
            out_fmt("%.*s %.*s = %.*s;\n", (int)stn.len, str_ptr(stn),
                    (int)stmp.len, str_ptr(stmp), (int)rv.len, str_ptr(rv));
            rv = stmp;
        }
        if (ty_is_unsigned(ity)) {
            res = pool_printf("((%.*s).data[zc_chk_idx_u((uint64_t)(%.*s), (%.*s).len)])",
                              (int)rv.len, str_ptr(rv), (int)iv.len, str_ptr(iv),
                              (int)rv.len, str_ptr(rv));
        } else {
            res = pool_printf("((%.*s).data[zc_chk_idx_s((int64_t)(%.*s), (%.*s).len)])",
                              (int)rv.len, str_ptr(rv), (int)iv.len, str_ptr(iv),
                              (int)rv.len, str_ptr(rv));
        }
        return coerce_val(res, e->ty, coerce_to, true);
    }

    case EXPR_SLICE: {
        int32_t rty = G.exprs[e->lhs].ty;
        StrRef rv = emit_expr(e->lhs, 0);
        if (!expr_is_c_lvalue(e->lhs)) {
            StrRef rtmp = new_tmp();
            StrRef rtn = c_type_name(rty);
            out_indent();
            out_fmt("%.*s %.*s = %.*s;\n", (int)rtn.len, str_ptr(rtn),
                    (int)rtmp.len, str_ptr(rtmp), (int)rv.len, str_ptr(rv));
            rv = rtmp;
        }
        StrRef lov = emit_expr(e->rhs, G.ty_sint[64]);
        StrRef hiv = emit_expr(e->third, G.ty_sint[64]);
        StrRef lo_t = new_tmp(), hi_t = new_tmp(), len_t = new_tmp();
        out_indent();
        out_fmt("int64_t %.*s = (int64_t)(%.*s), %.*s = (int64_t)(%.*s);\n",
                (int)lo_t.len, str_ptr(lo_t), (int)lov.len, str_ptr(lov),
                (int)hi_t.len, str_ptr(hi_t), (int)hiv.len, str_ptr(hiv));
        out_indent();
        if (G.types[rty].kind == TY_ARRAY) {
            out_fmt("int64_t %.*s = (int64_t)%lluLL;\n",
                    (int)len_t.len, str_ptr(len_t), (unsigned long long)G.types[rty].arr_len);
        } else {
            out_fmt("int64_t %.*s = (%.*s).len;\n",
                    (int)len_t.len, str_ptr(len_t), (int)rv.len, str_ptr(rv));
        }
        out_indent();
        out_fmt("if (ZC_UNLIKELY(%.*s < 0 || %.*s < %.*s || %.*s > %.*s)) { ZC_TRAP(); }\n",
                (int)lo_t.len, str_ptr(lo_t), (int)hi_t.len, str_ptr(hi_t),
                (int)lo_t.len, str_ptr(lo_t), (int)hi_t.len, str_ptr(hi_t),
                (int)len_t.len, str_ptr(len_t));
        StrRef stn = c_type_name(e->ty);
        res = pool_printf("((%.*s){ (%.*s).data + (size_t)%.*s, %.*s - %.*s })",
                          (int)stn.len, str_ptr(stn),
                          (int)rv.len, str_ptr(rv), (int)lo_t.len, str_ptr(lo_t),
                          (int)hi_t.len, str_ptr(hi_t), (int)lo_t.len, str_ptr(lo_t));
        return coerce_val(res, e->ty, coerce_to, false);
    }

    case EXPR_STRUCT_LIT: {
        int32_t sid = G.types[e->target_ty].def_id;
        const StructDef *sd = &G.structs[sid];
        StrRef vals[128];
        for (uint32_t i = 0u; i < sd->field_count && i < 128u; ++i) {
            const FieldDef *fd = &G.fields[sd->field_start + i];
            int32_t fe = -1;
            for (uint32_t k = 0u; k < e->list_count; ++k) {
                if (str_eq(G.sinit[e->list_start + k].name, fd->name)) {
                    fe = G.sinit[e->list_start + k].expr;
                    break;
                }
            }
            vals[i] = emit_expr(fe, fd->ty);
        }
        if (sd->layout == LAYOUT_PACKED) {
            uint32_t n = (sd->field_count < 128u) ? sd->field_count : 128u;
            return pool_join_call("zc_make_", sd->name, vals, n);
        }
        StrRef tmp = new_tmp();
        out_indent();
        out_fmt("ZcStruct_%.*s %.*s; memset(&%.*s, 0, sizeof(%.*s));\n",
                (int)sd->name.len, str_ptr(sd->name),
                (int)tmp.len, str_ptr(tmp), (int)tmp.len, str_ptr(tmp), (int)tmp.len, str_ptr(tmp));
        for (uint32_t i = 0u; i < sd->field_count && i < 128u; ++i) {
            const FieldDef *fd = &G.fields[sd->field_start + i];
            out_indent();
            out_fmt("%.*s.f_%.*s = %.*s;\n",
                    (int)tmp.len, str_ptr(tmp),
                    (int)fd->name.len, str_ptr(fd->name),
                    (int)vals[i].len, str_ptr(vals[i]));
        }
        return tmp;
    }

    case EXPR_ARRAY_LIT: {
        int32_t aty = e->ty;
        int32_t ety = G.types[aty].elem_ty;
        StrRef tmp = new_tmp();
        StrRef atn = c_type_name(aty);
        out_indent();
        out_fmt("%.*s %.*s;\n", (int)atn.len, str_ptr(atn), (int)tmp.len, str_ptr(tmp));
        for (uint32_t i = 0u; i < e->list_count; ++i) {
            StrRef ev = emit_expr((int32_t)G.idx_pool[e->list_start + i], ety);
            out_indent();
            out_fmt("%.*s.data[%u] = %.*s;\n", (int)tmp.len, str_ptr(tmp), i, (int)ev.len, str_ptr(ev));
        }
        return coerce_val(tmp, aty, coerce_to, true);
    }

    case EXPR_ARRAY_REP: {
        int32_t aty = e->ty;
        int32_t ety = G.types[aty].elem_ty;
        StrRef vv = emit_expr(e->lhs, ety);
        res = pool_printf("zc_fill_%d(%.*s)", aty, (int)vv.len, str_ptr(vv));
        return coerce_val(res, aty, coerce_to, false);
    }

    case EXPR_SWITCH: {
        int32_t rt = ty_concretize((coerce_to > 0) ? coerce_to : e->ty);
        bool has_val = (rt > 0 && rt != G.ty_void && rt != G.ty_never);
        StrRef res_tmp = {0, 0, 1};
        if (has_val) {
            res_tmp = new_tmp();
            StrRef rtn = c_type_name(rt);
            out_indent();
            out_fmt("%.*s %.*s; memset(&%.*s, 0, sizeof(%.*s));\n",
                    (int)rtn.len, str_ptr(rtn), (int)res_tmp.len, str_ptr(res_tmp),
                    (int)res_tmp.len, str_ptr(res_tmp), (int)res_tmp.len, str_ptr(res_tmp));
        }
        int32_t st = ty_concretize(G.exprs[e->lhs].ty);
        StrRef sv = emit_expr(e->lhs, st);
        StrRef sc_tmp = new_tmp();
        StrRef stn = c_type_name(st);
        out_indent();
        out_fmt("%.*s %.*s = %.*s;\n", (int)stn.len, str_ptr(stn),
                (int)sc_tmp.len, str_ptr(sc_tmp), (int)sv.len, str_ptr(sv));

        StrRef sw_done = new_tmp();
        out_indent();
        out_fmt("bool %.*s = false;\n", (int)sw_done.len, str_ptr(sw_done));
        for (uint32_t i = 0u; i < e->list_count; ++i) {
            const SwitchArm *arm = &G.arms[e->list_start + i];
            out_indent();
            out_fmt("if (!%.*s) {\n", (int)sw_done.len, str_ptr(sw_done));
            G.indent++;
            StrRef arm_m = new_tmp();
            if (arm->is_wild) {
                out_indent();
                out_fmt("bool %.*s = true;\n", (int)arm_m.len, str_ptr(arm_m));
            } else {
                out_indent();
                out_fmt("bool %.*s = false;\n", (int)arm_m.len, str_ptr(arm_m));
                for (uint32_t p = 0u; p < arm->pat_count; ++p) {
                    out_indent();
                    out_fmt("if (!%.*s) {\n", (int)arm_m.len, str_ptr(arm_m));
                    G.indent++;
                    int32_t pe = (int32_t)G.idx_pool[arm->pat_start + p];
                    StrRef pv = emit_expr(pe, st);
                    StrRef eq = emit_cmp_pair(BOP_EQ, sc_tmp, st, pv, st);
                    out_indent();
                    out_fmt("%.*s = %.*s;\n", (int)arm_m.len, str_ptr(arm_m),
                            (int)eq.len, str_ptr(eq));
                    G.indent--;
                    out_indent();
                    out_str("}\n");
                }
            }
            out_indent();
            out_fmt("if (%.*s) {\n", (int)arm_m.len, str_ptr(arm_m));
            G.indent++;
            out_indent();
            out_fmt("%.*s = true;\n", (int)sw_done.len, str_ptr(sw_done));
            if (arm->body_expr >= 0) {
                StrRef av = emit_expr(arm->body_expr, has_val ? rt : 0);
                if (has_val) {
                    out_indent();
                    out_fmt("%.*s = %.*s;\n", (int)res_tmp.len, str_ptr(res_tmp),
                            (int)av.len, str_ptr(av));
                } else {
                    out_indent();
                    out_fmt("(void)(%.*s);\n", (int)av.len, str_ptr(av));
                }
            } else if (arm->body_stmt >= 0) {
                const Stmt *bs = &G.stmts[arm->body_stmt];
                if (bs->kind == STMT_BLOCK) {
                    for (uint32_t s = 0u; s < bs->list_count; ++s) {
                        emit_stmt((int32_t)G.idx_pool[bs->list_start + s]);
                    }
                    if (bs->tail_expr >= 0) {
                        StrRef av = emit_expr(bs->tail_expr, has_val ? rt : 0);
                        if (has_val) {
                            out_indent();
                            out_fmt("%.*s = %.*s;\n", (int)res_tmp.len, str_ptr(res_tmp),
                                    (int)av.len, str_ptr(av));
                        } else {
                            out_indent();
                            out_fmt("(void)(%.*s);\n", (int)av.len, str_ptr(av));
                        }
                    }
                } else {
                    emit_stmt(arm->body_stmt);
                }
            }
            G.indent--;
            out_indent();
            out_str("}\n");
            G.indent--;
            out_indent();
            out_str("}\n");
        }
        return has_val ? res_tmp : pool_push("0", 1u);
    }

    case EXPR_IF: {
        int32_t rt = ty_concretize((coerce_to > 0) ? coerce_to : e->ty);
        bool has_val = (rt > 0 && rt != G.ty_void && rt != G.ty_never);
        StrRef res_tmp = {0, 0, 1};
        if (has_val) {
            res_tmp = new_tmp();
            StrRef rtn = c_type_name(rt);
            out_indent();
            out_fmt("%.*s %.*s; memset(&%.*s, 0, sizeof(%.*s));\n",
                    (int)rtn.len, str_ptr(rtn), (int)res_tmp.len, str_ptr(res_tmp),
                    (int)res_tmp.len, str_ptr(res_tmp), (int)res_tmp.len, str_ptr(res_tmp));
        }
        out_indent();
        out_str("{\n");
        G.indent++;
        if (e->cond_init_stmt >= 0) emit_stmt(e->cond_init_stmt);
        StrRef cv = emit_expr(e->lhs, G.ty_bool);
        out_indent();
        if (e->branch_hint == 1u) out_fmt("if (ZC_UNLIKELY(%.*s)) {\n", (int)cv.len, str_ptr(cv));
        else if (e->branch_hint == 2u) out_fmt("if (ZC_LIKELY(%.*s)) {\n", (int)cv.len, str_ptr(cv));
        else out_fmt("if (%.*s) {\n", (int)cv.len, str_ptr(cv));
        G.indent++;
        const Stmt *tb = &G.stmts[e->rhs];
        for (uint32_t s = 0u; s < tb->list_count; ++s) emit_stmt((int32_t)G.idx_pool[tb->list_start + s]);
        if (tb->tail_expr >= 0) {
            StrRef av = emit_expr(tb->tail_expr, has_val ? rt : 0);
            if (has_val) {
                out_indent();
                out_fmt("%.*s = %.*s;\n", (int)res_tmp.len, str_ptr(res_tmp), (int)av.len, str_ptr(av));
            }
        }
        G.indent--;
        out_indent();
        if (e->third >= 0) {
            out_str("} else {\n");
            G.indent++;
            const Stmt *eb = &G.stmts[e->third];
            if (eb->kind == STMT_BLOCK) {
                for (uint32_t s = 0u; s < eb->list_count; ++s) emit_stmt((int32_t)G.idx_pool[eb->list_start + s]);
                if (eb->tail_expr >= 0) {
                    StrRef av = emit_expr(eb->tail_expr, has_val ? rt : 0);
                    if (has_val) {
                        out_indent();
                        out_fmt("%.*s = %.*s;\n", (int)res_tmp.len, str_ptr(res_tmp), (int)av.len, str_ptr(av));
                    }
                }
            } else {
                emit_stmt(e->third);
            }
            G.indent--;
            out_indent();
        }
        out_str("}\n");
        G.indent--;
        out_indent();
        out_str("}\n");
        return has_val ? res_tmp : pool_push("0", 1u);
    }
    }
    return pool_push("0", 1u);
}

static void emit_stmt(int32_t st_id) {
    if (st_id < 0) return;
    const Stmt *st = &G.stmts[st_id];

    switch (st->kind) {
    case STMT_BLOCK:
        out_indent();
        out_str("{\n");
        G.indent++;
        for (uint32_t i = 0u; i < st->list_count; ++i) {
            emit_stmt((int32_t)G.idx_pool[st->list_start + i]);
        }
        if (st->tail_expr >= 0) {
            const Expr *te = &G.exprs[st->tail_expr];
            if (te->kind == EXPR_SWITCH || te->kind == EXPR_IF) {
                (void)emit_expr(st->tail_expr, G.ty_void);
            } else {
                StrRef tv = emit_expr(st->tail_expr, 0);
                out_indent();
                if (te->ty == G.ty_void) out_fmt("%.*s;\n", (int)tv.len, str_ptr(tv));
                else out_fmt("(void)(%.*s);\n", (int)tv.len, str_ptr(tv));
            }
        }
        G.indent--;
        out_indent();
        out_str("}\n");
        break;

    case STMT_VAR:
    case STMT_CONST: {
        StrRef tn = c_type_name(st->resolved_ty);
        StrRef vn = local_c_name(st->local_id);
        StrRef iv = emit_expr(st->rhs, st->resolved_ty);
        out_indent();
        out_fmt("%s%.*s %.*s = %.*s; (void)%.*s;\n",
                (st->kind == STMT_CONST) ? "const " : "",
                (int)tn.len, str_ptr(tn),
                (int)vn.len, str_ptr(vn),
                (int)iv.len, str_ptr(iv),
                (int)vn.len, str_ptr(vn));
        break;
    }

    case STMT_ASSIGN: {
        const Expr *le = &G.exprs[st->lhs];
        int32_t lt = ty_concretize(le->ty);
        StrRef ltn = c_type_name(lt);
        /* Special case: packed struct field assignment (including compound `+=`, etc.) */
        if (le->kind == EXPR_FIELD && G.exprs[le->lhs].ty > 0 &&
            G.types[G.exprs[le->lhs].ty].kind == TY_STRUCT &&
            G.structs[G.types[G.exprs[le->lhs].ty].def_id].layout == LAYOUT_PACKED) {
            const StructDef *sd = &G.structs[G.types[G.exprs[le->lhs].ty].def_id];
            StrRef ptr = emit_addr_of(le->lhs);
            StrRef ptmp = new_tmp();
            out_indent();
            out_fmt("ZcStruct_%.*s *%.*s = %.*s;\n",
                    (int)sd->name.len, str_ptr(sd->name),
                    (int)ptmp.len, str_ptr(ptmp), (int)ptr.len, str_ptr(ptr));
            StrRef rv = emit_expr(st->rhs, (st->assign_op == BOP_SHL || st->assign_op == BOP_SHR) ? 0 : lt);
            if (st->assign_op == 0) {
                out_indent();
                out_fmt("zc_pset_%.*s_%.*s(%.*s, %.*s);\n",
                        (int)sd->name.len, str_ptr(sd->name),
                        (int)le->name.len, str_ptr(le->name),
                        (int)ptmp.len, str_ptr(ptmp), (int)rv.len, str_ptr(rv));
            } else {
                StrRef old_v = new_tmp();
                out_indent();
                out_fmt("%.*s %.*s = zc_pget_%.*s_%.*s(%.*s);\n",
                        (int)ltn.len, str_ptr(ltn), (int)old_v.len, str_ptr(old_v),
                        (int)sd->name.len, str_ptr(sd->name),
                        (int)le->name.len, str_ptr(le->name), (int)ptmp.len, str_ptr(ptmp));
                out_indent();
                unsigned bw = (lt > 0 && (G.types[lt].kind == TY_UINT || G.types[lt].kind == TY_SINT))
                                  ? G.types[lt].bits : 64u;
                StrRef rhs_res = {0, 0, 1};
                if (st->assign_op == BOP_SHL || st->assign_op == BOP_SHR) {
                    bool is_u = ty_is_unsigned(lt);
                    const char *fn = (st->assign_op == BOP_SHL) ? (is_u ? "zc_shl_u" : "zc_shl_s")
                                                                : (is_u ? "zc_shr_u" : "zc_shr_s");
                    const char *cast = is_u ? "uint64_t" : "int64_t";
                    rhs_res = pool_printf("(%.*s)%s((%s)(%.*s), (uint64_t)(%.*s), %uu)",
                                          (int)ltn.len, str_ptr(ltn), fn, cast,
                                          (int)old_v.len, str_ptr(old_v), (int)rv.len, str_ptr(rv), bw);
                } else if ((st->assign_op == BOP_DIV || st->assign_op == BOP_MOD) && ty_is_concrete_int(lt)) {
                    if (ty_is_unsigned(lt)) {
                        const char *fn = (st->assign_op == BOP_DIV) ? "zc_div_u" : "zc_mod_u";
                        rhs_res = pool_printf("(%.*s)%s((uint64_t)(%.*s), (uint64_t)(%.*s))",
                                              (int)ltn.len, str_ptr(ltn), fn,
                                              (int)old_v.len, str_ptr(old_v), (int)rv.len, str_ptr(rv));
                    } else {
                        const char *fn = (st->assign_op == BOP_DIV) ? "zc_div_s" : "zc_mod_s";
                        rhs_res = pool_printf("(%.*s)%s((int64_t)(%.*s), (int64_t)(%.*s), %uu)",
                                              (int)ltn.len, str_ptr(ltn), fn,
                                              (int)old_v.len, str_ptr(old_v), (int)rv.len, str_ptr(rv), bw);
                    }
                } else if (ty_is_narrow_int(lt)) {
                    if (ty_is_unsigned(lt)) {
                        rhs_res = pool_printf("(%.*s)((((uint64_t)(%.*s)) %s ((uint64_t)(%.*s))) & zc_mask_u(%uu))",
                                              (int)ltn.len, str_ptr(ltn), (int)old_v.len, str_ptr(old_v),
                                              bop_str(st->assign_op), (int)rv.len, str_ptr(rv), bw);
                    } else {
                        rhs_res = pool_printf("(%.*s)zc_sext_i64((uint64_t)(((int64_t)(%.*s)) %s ((int64_t)(%.*s))), %uu)",
                                              (int)ltn.len, str_ptr(ltn), (int)old_v.len, str_ptr(old_v),
                                              bop_str(st->assign_op), (int)rv.len, str_ptr(rv), bw);
                    }
                } else {
                    rhs_res = pool_printf("(%.*s)(%.*s %s (%.*s)(%.*s))",
                                          (int)ltn.len, str_ptr(ltn), (int)old_v.len, str_ptr(old_v),
                                          bop_str(st->assign_op), (int)ltn.len, str_ptr(ltn),
                                          (int)rv.len, str_ptr(rv));
                }
                out_fmt("zc_pset_%.*s_%.*s(%.*s, %.*s);\n",
                        (int)sd->name.len, str_ptr(sd->name),
                        (int)le->name.len, str_ptr(le->name), (int)ptmp.len, str_ptr(ptmp),
                        (int)rhs_res.len, str_ptr(rhs_res));
            }
            break;
        }
        /* General lvalue assignment (single-eval LHS via pointer for compound ops) */
        StrRef lv = emit_expr(st->lhs, 0);
        if (st->assign_op == 0) {
            StrRef rv = emit_expr(st->rhs, lt);
            out_indent();
            out_fmt("%.*s = %.*s;\n", (int)lv.len, str_ptr(lv), (int)rv.len, str_ptr(rv));
        } else {
            StrRef lp = new_tmp();
            out_indent();
            out_fmt("%.*s *%.*s = &(%.*s);\n",
                    (int)ltn.len, str_ptr(ltn), (int)lp.len, str_ptr(lp),
                    (int)lv.len, str_ptr(lv));
            StrRef rv = emit_expr(st->rhs, (st->assign_op == BOP_SHL || st->assign_op == BOP_SHR) ? 0 : lt);
            unsigned bw = (lt > 0 && (G.types[lt].kind == TY_UINT || G.types[lt].kind == TY_SINT))
                              ? G.types[lt].bits : 64u;
            out_indent();
            if (st->assign_op == BOP_SHL || st->assign_op == BOP_SHR) {
                bool is_u = ty_is_unsigned(lt);
                const char *fn = (st->assign_op == BOP_SHL) ? (is_u ? "zc_shl_u" : "zc_shl_s")
                                                            : (is_u ? "zc_shr_u" : "zc_shr_s");
                const char *cast = is_u ? "uint64_t" : "int64_t";
                out_fmt("*%.*s = (%.*s)%s((%s)(*%.*s), (uint64_t)(%.*s), %uu);\n",
                        (int)lp.len, str_ptr(lp), (int)ltn.len, str_ptr(ltn), fn, cast,
                        (int)lp.len, str_ptr(lp), (int)rv.len, str_ptr(rv), bw);
            } else if ((st->assign_op == BOP_DIV || st->assign_op == BOP_MOD) && ty_is_concrete_int(lt)) {
                if (ty_is_unsigned(lt)) {
                    const char *fn = (st->assign_op == BOP_DIV) ? "zc_div_u" : "zc_mod_u";
                    out_fmt("*%.*s = (%.*s)%s((uint64_t)(*%.*s), (uint64_t)(%.*s));\n",
                            (int)lp.len, str_ptr(lp), (int)ltn.len, str_ptr(ltn), fn,
                            (int)lp.len, str_ptr(lp), (int)rv.len, str_ptr(rv));
                } else {
                    const char *fn = (st->assign_op == BOP_DIV) ? "zc_div_s" : "zc_mod_s";
                    out_fmt("*%.*s = (%.*s)%s((int64_t)(*%.*s), (int64_t)(%.*s), %uu);\n",
                            (int)lp.len, str_ptr(lp), (int)ltn.len, str_ptr(ltn), fn,
                            (int)lp.len, str_ptr(lp), (int)rv.len, str_ptr(rv), bw);
                }
            } else if (ty_is_narrow_int(lt)) {
                if (ty_is_unsigned(lt)) {
                    out_fmt("*%.*s = (%.*s)((((uint64_t)(*%.*s)) %s ((uint64_t)(%.*s))) & zc_mask_u(%uu));\n",
                            (int)lp.len, str_ptr(lp), (int)ltn.len, str_ptr(ltn),
                            (int)lp.len, str_ptr(lp), bop_str(st->assign_op), (int)rv.len, str_ptr(rv), bw);
                } else {
                    out_fmt("*%.*s = (%.*s)zc_sext_i64((uint64_t)(((int64_t)(*%.*s)) %s ((int64_t)(%.*s))), %uu);\n",
                            (int)lp.len, str_ptr(lp), (int)ltn.len, str_ptr(ltn),
                            (int)lp.len, str_ptr(lp), bop_str(st->assign_op), (int)rv.len, str_ptr(rv), bw);
                }
            } else {
                out_fmt("*%.*s = (%.*s)((*%.*s) %s (%.*s)(%.*s));\n",
                        (int)lp.len, str_ptr(lp), (int)ltn.len, str_ptr(ltn),
                        (int)lp.len, str_ptr(lp), bop_str(st->assign_op),
                        (int)ltn.len, str_ptr(ltn), (int)rv.len, str_ptr(rv));
            }
        }
        break;
    }

    case STMT_EXPR: {
        const Expr *e = &G.exprs[st->lhs];
        if (e->kind == EXPR_SWITCH || e->kind == EXPR_IF) {
            (void)emit_expr(st->lhs, G.ty_void);
        } else {
            StrRef v = emit_expr(st->lhs, 0);
            out_indent();
            if (e->ty == G.ty_void) out_fmt("%.*s;\n", (int)v.len, str_ptr(v));
            else out_fmt("(void)(%.*s);\n", (int)v.len, str_ptr(v));
        }
        break;
    }

    case STMT_IF: {
        if (st->cond_init >= 0) {
            out_indent();
            out_str("{\n");
            G.indent++;
            emit_stmt(st->cond_init);
        }
        StrRef cv = emit_expr(st->lhs, G.ty_bool);
        out_indent();
        if (st->branch_hint == 1u) out_fmt("if (ZC_UNLIKELY(%.*s)) {\n", (int)cv.len, str_ptr(cv));
        else if (st->branch_hint == 2u) out_fmt("if (ZC_LIKELY(%.*s)) {\n", (int)cv.len, str_ptr(cv));
        else out_fmt("if (%.*s) {\n", (int)cv.len, str_ptr(cv));
        G.indent++;
        emit_stmt(st->body);
        G.indent--;
        out_indent();
        if (st->else_body >= 0) {
            out_str("} else {\n");
            G.indent++;
            emit_stmt(st->else_body);
            G.indent--;
            out_indent();
        }
        out_str("}\n");
        if (st->cond_init >= 0) {
            G.indent--;
            out_indent();
            out_str("}\n");
        }
        break;
    }

    case STMT_WHILE: {
        out_indent();
        out_str("for (;;) {\n");
        G.indent++;
        if (st->loop_id >= 0 && st->loop_id < 1024 && G.loop_cont_used[st->loop_id]) {
            out_indent();
            out_fmt("zc_cont_%d: ;\n", st->loop_id);
        }
        if (st->cond_init >= 0) emit_stmt(st->cond_init);
        StrRef cv = emit_expr(st->lhs, G.ty_bool);
        out_indent();
        out_fmt("if (!(%.*s)) break;\n", (int)cv.len, str_ptr(cv));
        emit_stmt(st->body);
        G.indent--;
        out_indent();
        out_str("}\n");
        if (st->loop_id >= 0 && st->loop_id < 1024 && G.loop_break_used[st->loop_id]) {
            out_indent();
            out_fmt("zc_break_%d: ;\n", st->loop_id);
        }
        break;
    }

    case STMT_FOR: {
        int32_t iv_ty = st->resolved_ty;
        StrRef tn = c_type_name(iv_ty);
        StrRef vn = local_c_name(st->for_var_id);
        StrRef sv = emit_expr(st->lhs, iv_ty);
        StrRef ev = emit_expr(st->rhs, iv_ty);
        StrRef end_t = new_tmp();
        out_indent();
        out_str("{\n");
        G.indent++;
        out_indent();
        out_fmt("const %.*s %.*s = %.*s;\n", (int)tn.len, str_ptr(tn),
                (int)end_t.len, str_ptr(end_t), (int)ev.len, str_ptr(ev));
        out_indent();
        out_fmt("for (%.*s %.*s = %.*s; %.*s < %.*s; ++%.*s) {\n",
                (int)tn.len, str_ptr(tn), (int)vn.len, str_ptr(vn), (int)sv.len, str_ptr(sv),
                (int)vn.len, str_ptr(vn), (int)end_t.len, str_ptr(end_t),
                (int)vn.len, str_ptr(vn));
        G.indent++;
        out_indent();
        out_fmt("(void)%.*s;\n", (int)vn.len, str_ptr(vn));
        emit_stmt(st->body);
        if (st->loop_id >= 0 && st->loop_id < 1024 && G.loop_cont_used[st->loop_id]) {
            out_indent();
            out_fmt("zc_cont_%d: ;\n", st->loop_id);
        }
        G.indent--;
        out_indent();
        out_str("}\n");
        if (st->loop_id >= 0 && st->loop_id < 1024 && G.loop_break_used[st->loop_id]) {
            out_indent();
            out_fmt("zc_break_%d: ;\n", st->loop_id);
        }
        G.indent--;
        out_indent();
        out_str("}\n");
        break;
    }

    case STMT_RETURN: {
        int32_t rty = G.fns[G.cur_fn].ret_ty;
        if (st->rhs < 0 || rty == G.ty_void) {
            out_indent();
            out_str("return;\n");
        } else {
            StrRef rv = emit_expr(st->rhs, rty);
            out_indent();
            out_fmt("return %.*s;\n", (int)rv.len, str_ptr(rv));
        }
        break;
    }

    case STMT_STOP:
        out_indent();
        if (st->loop_id >= 0) out_fmt("goto zc_break_%d;\n", st->loop_id);
        else out_str("break;\n");
        break;

    case STMT_NEXT:
        out_indent();
        if (st->loop_id >= 0) out_fmt("goto zc_cont_%d;\n", st->loop_id);
        else out_str("continue;\n");
        break;

    default:
        break;
    }
}

static void emit_fn_sig(const FnDef *fd) {
    StrRef rtn = c_type_name(fd->ret_ty);
    out_fmt("static inline ZC_UNUSED %.*s zc_fn_%.*s(", (int)rtn.len, str_ptr(rtn),
            (int)fd->name.len, str_ptr(fd->name));
    if (fd->param_count == 0u) {
        out_str("void");
    } else {
        for (uint32_t p = 0u; p < fd->param_count; ++p) {
            if (p > 0u) out_str(", ");
            const ParamDef *pd = &G.params[fd->param_start + p];
            StrRef ptn = c_type_name(pd->ty);
            int32_t lid = S_PARAM_LIDS[fd->param_start + p];
            StrRef pn = local_c_name(lid);
            if (G.locals[lid].pass_by_ptr) {
                out_fmt("%.*s *%.*s", (int)ptn.len, str_ptr(ptn), (int)pn.len, str_ptr(pn));
            } else {
                out_fmt("%.*s %.*s", (int)ptn.len, str_ptr(ptn), (int)pn.len, str_ptr(pn));
            }
        }
    }
    out_str(")");
}

static bool codegen_program(void) {
    G.out_len = 0u;
    G.out_buf[0] = '\0';
    G.indent = 0u;

    /* Emit body first, then prepend only the runtime preamble helpers referenced by it */
    emit_all_types();

    /* Top-level constants */
    for (uint32_t i = 0u; i < G.const_count; ++i) {
        const ConstDef *cd = &G.consts[i];
        StrRef tn = c_type_name(cd->ty);
        if (cd->has_const_int) {
            if (ty_is_unsigned(cd->ty)) {
                out_fmt("static const ZC_UNUSED %.*s zc_c_%.*s = (%.*s)%lluULL;\n",
                        (int)tn.len, str_ptr(tn), (int)cd->name.len, str_ptr(cd->name),
                        (int)tn.len, str_ptr(tn), (unsigned long long)cd->uval);
            } else if (cd->ival == INT64_MIN) {
                out_fmt("static const ZC_UNUSED %.*s zc_c_%.*s = (%.*s)(-9223372036854775807LL - 1LL);\n",
                        (int)tn.len, str_ptr(tn), (int)cd->name.len, str_ptr(cd->name),
                        (int)tn.len, str_ptr(tn));
            } else {
                out_fmt("static const ZC_UNUSED %.*s zc_c_%.*s = (%.*s)%lldLL;\n",
                        (int)tn.len, str_ptr(tn), (int)cd->name.len, str_ptr(cd->name),
                        (int)tn.len, str_ptr(tn), (long long)cd->ival);
            }
        } else if (cd->ty > 0 && G.types[cd->ty].kind == TY_ARRAY &&
                   G.exprs[cd->init_expr].kind == EXPR_ARRAY_LIT) {
            const Expr *ae = &G.exprs[cd->init_expr];
            int32_t ety = G.types[cd->ty].elem_ty;
            out_fmt("static const ZC_UNUSED %.*s zc_c_%.*s = { { ",
                    (int)tn.len, str_ptr(tn), (int)cd->name.len, str_ptr(cd->name));
            for (uint32_t k = 0u; k < ae->list_count; ++k) {
                if (k > 0u) out_str(", ");
                StrRef ev = emit_expr((int32_t)G.idx_pool[ae->list_start + k], ety);
                out_raw(str_ptr(ev), ev.len);
            }
            out_str(" } };\n");
        } else if (cd->ty > 0 && G.types[cd->ty].kind == TY_ARRAY &&
                   G.exprs[cd->init_expr].kind == EXPR_ARRAY_REP) {
            const Expr *ae = &G.exprs[cd->init_expr];
            int32_t ety = G.types[cd->ty].elem_ty;
            uint64_t alen = G.types[cd->ty].arr_len;
            StrRef ev = emit_expr(ae->lhs, ety);
            out_fmt("static const ZC_UNUSED %.*s zc_c_%.*s = { { ",
                    (int)tn.len, str_ptr(tn), (int)cd->name.len, str_ptr(cd->name));
            for (uint64_t k = 0u; k < alen; ++k) {
                if (k > 0u) out_str(", ");
                out_raw(str_ptr(ev), ev.len);
            }
            out_str(" } };\n");
        } else {
            StrRef iv = emit_expr(cd->init_expr, cd->ty);
            out_fmt("static const ZC_UNUSED %.*s zc_c_%.*s = %.*s;\n",
                    (int)tn.len, str_ptr(tn), (int)cd->name.len, str_ptr(cd->name),
                    (int)iv.len, str_ptr(iv));
        }
    }
    if (G.const_count > 0u) out_str("\n");

    /* Forward declarations */
    for (uint32_t i = 0u; i < G.fn_count; ++i) {
        emit_fn_sig(&G.fns[i]);
        out_str(";\n");
    }
    out_str("\n");

    /* Function bodies */
    int32_t main_fn = -1;
    for (uint32_t i = 0u; i < G.fn_count; ++i) {
        const FnDef *fd = &G.fns[i];
        if (str_eq_c(fd->name, "main")) main_fn = (int32_t)i;
        G.cur_fn = (int32_t)i;
        emit_fn_sig(fd);
        out_str(" {\n");
        G.indent = 1u;
        for (uint32_t p = 0u; p < fd->param_count; ++p) {
            StrRef pn = local_c_name(S_PARAM_LIDS[fd->param_start + p]);
            out_indent();
            out_fmt("(void)%.*s;\n", (int)pn.len, str_ptr(pn));
        }
        const Stmt *body = &G.stmts[fd->body_stmt];
        for (uint32_t s = 0u; s < body->list_count; ++s) {
            emit_stmt((int32_t)G.idx_pool[body->list_start + s]);
        }
        if (body->tail_expr >= 0) {
            if (fd->ret_ty == G.ty_void) {
                const Expr *te = &G.exprs[body->tail_expr];
                if (te->kind == EXPR_SWITCH || te->kind == EXPR_IF) {
                    (void)emit_expr(body->tail_expr, G.ty_void);
                } else {
                    StrRef tv = emit_expr(body->tail_expr, 0);
                    out_indent();
                    if (te->ty == G.ty_void) out_fmt("%.*s;\n", (int)tv.len, str_ptr(tv));
                    else out_fmt("(void)(%.*s);\n", (int)tv.len, str_ptr(tv));
                }
            } else {
                StrRef rv = emit_expr(body->tail_expr, fd->ret_ty);
                out_indent();
                out_fmt("return %.*s;\n", (int)rv.len, str_ptr(rv));
            }
        }
        G.indent = 0u;
        out_str("}\n\n");
    }

    if (main_fn >= 0) {
        if (G.fns[main_fn].ret_ty == G.ty_void) {
            out_str("int main(void) {\n    zc_fn_main();\n    return 0;\n}\n");
        } else {
            out_str("int main(void) {\n    return (int)zc_fn_main();\n}\n");
        }
    }
    if (G.err_count != 0u) return false;

    /* Prepend minimal preamble tailored to helpers actually used by the body */
    uint32_t body_len = G.out_len;
    const uint32_t pre_reserve = 16384u;
    if (body_len + pre_reserve + 1u > MAX_OUT) {
        diag_err("E9010", 0, 0, NULL, "C11 output buffer exhausted");
        G.had_fatal = 1;
        return false;
    }
    memmove(G.out_buf + pre_reserve, G.out_buf, body_len + 1u);
    G.out_len = 0u;
    G.out_buf[0] = '\0';
    emit_runtime_preamble_for_body(G.out_buf + pre_reserve);
    uint32_t pre_len = G.out_len;
    if (pre_len > pre_reserve) {
        diag_err("E9010", 0, 0, NULL, "preamble overflow");
        G.had_fatal = 1;
        return false;
    }
    memmove(G.out_buf + pre_len, G.out_buf + pre_reserve, body_len + 1u);
    G.out_len = pre_len + body_len;
    return G.err_count == 0u;
}

/* =========================================================================
 * FILE I/O, PROCESS EXECUTION & CLI DRIVER
 * ========================================================================= */

static bool read_file_into_arena(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        fprintf(stderr, "zc-native: error[E0002]: cannot open `%s`: %s\n", path, strerror(errno));
        return false;
    }
    size_t nread = fread(G.src, 1u, MAX_SRC - 1u, fp);
    bool overflow = (!feof(fp) && fgetc(fp) != EOF);
    fclose(fp);
    if (overflow) {
        fprintf(stderr, "zc-native: error[E0002]: source file `%s` exceeds %u-byte arena\n",
                path, MAX_SRC - 1u);
        return false;
    }
    G.src[nread] = '\0';
    G.src_len = (uint32_t)nread;
    G.filename = path;
    return true;
}

static bool write_output_file(const char *path) {
    FILE *fp = fopen(path, "wb");
    if (!fp) {
        fprintf(stderr, "zc-native: error[E0003]: cannot write `%s`: %s\n", path, strerror(errno));
        return false;
    }
    size_t nw = fwrite(G.out_buf, 1u, G.out_len, fp);
    fclose(fp);
    if (nw != G.out_len) {
        fprintf(stderr, "zc-native: error[E0003]: short write to `%s`\n", path);
        return false;
    }
    return true;
}

static int run_process(const char *const argv[]) {
#if ZC_HAVE_POSIX
    pid_t pid = fork();
    if (pid < 0) {
        fprintf(stderr, "zc-native: error[E6001]: fork failed: %s\n", strerror(errno));
        return 1;
    }
    if (pid == 0) {
        /* execvp takes char *const *; cast is safe as POSIX execvp does not modify strings */
        char *args[32];
        size_t i = 0u;
        while (argv[i] != NULL && i < 31u) {
            args[i] = (char *)(uintptr_t)argv[i];
            i++;
        }
        args[i] = NULL;
        execvp(args[0], args);
        _exit(127);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) return 1;
    }
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    if (WIFSIGNALED(status)) return 128 + WTERMSIG(status);
    return 1;
#else
    char cmd[2048];
    size_t pos = 0u;
    for (size_t i = 0u; argv[i] != NULL; ++i) {
        int w = snprintf(cmd + pos, sizeof(cmd) - pos, "%s\"%s\"", (i > 0u) ? " " : "", argv[i]);
        if (w <= 0 || pos + (size_t)w >= sizeof(cmd)) return 1;
        pos += (size_t)w;
    }
    return system(cmd);
#endif
}

static int invoke_cc(const char *c_path, const char *out_bin, const char *opt_flag) {
    const char *cc = getenv("ZC_CC");
    if (!cc || cc[0] == '\0') cc = "gcc";
    const char *argv[16];
    size_t n = 0u;
    argv[n++] = cc;
    argv[n++] = "-std=c11";
    argv[n++] = (opt_flag && opt_flag[0] != '\0') ? opt_flag : "-O2";
    argv[n++] = "-Wall";
    argv[n++] = "-Wextra";
    argv[n++] = "-Werror";
    argv[n++] = "-Wpedantic";
    argv[n++] = "-o";
    argv[n++] = out_bin;
    argv[n++] = c_path;
    if (G.cimport_count > 0u) {
        argv[n++] = "-lm";
    }
    argv[n] = NULL;
    int rc = run_process(argv);
    if (rc == 127 && strcmp(cc, "gcc") == 0) {
        argv[0] = "cc";
        rc = run_process(argv);
    }
    if (rc == 127 && strcmp(cc, "gcc") == 0) {
        argv[0] = "clang";
        rc = run_process(argv);
    }
    return rc;
}

static void print_usage(void) {
    fprintf(stderr,
            "Usage:\n"
            "  zc-native <input.zc> -o <out_bin>          Compile ZC-Core 1.0 to native binary\n"
            "  zc-native --emit-c <out.c> <input.zc>      Emit standalone ISO C11\n"
            "  zc-native --check-only <input.zc>          Lex + parse + typecheck + AARA check\n"
            "  zc-native run <input.zc>                   Compile, execute, forward exit code\n");
}

int main(int argc, char **argv) {
    if (argc < 2) {
        print_usage();
        return 1;
    }

    const char *input_path = NULL;
    const char *out_bin = NULL;
    const char *emit_c_path = NULL;
    const char *opt_flag = "-O2";
    bool check_only = false;
    bool run_mode = false;

    for (int i = 1; i < argc; ++i) {
        const char *a = argv[i];
        if (strcmp(a, "-h") == 0 || strcmp(a, "--help") == 0) {
            print_usage();
            return 0;
        } else if (strcmp(a, "run") == 0 && i == 1) {
            run_mode = true;
        } else if (strcmp(a, "--run") == 0) {
            run_mode = true;
        } else if (strcmp(a, "--check-only") == 0) {
            check_only = true;
        } else if (strcmp(a, "-O0") == 0 || strcmp(a, "-O1") == 0 ||
                   strcmp(a, "-O2") == 0 || strcmp(a, "-O3") == 0) {
            opt_flag = a;
        } else if (strcmp(a, "-o") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "zc-native: error[E0001]: missing output path after `-o`\n");
                return 1;
            }
            out_bin = argv[++i];
        } else if (strcmp(a, "--emit-c") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "zc-native: error[E0001]: missing output `.c` path after `--emit-c`\n");
                return 1;
            }
            emit_c_path = argv[++i];
        } else if (a[0] == '-') {
            fprintf(stderr, "zc-native: error[E0001]: unknown option `%s`\n", a);
            return 1;
        } else {
            input_path = a;
        }
    }

    if (!input_path) {
        fprintf(stderr, "zc-native: error[E0001]: missing input `.zc` file\n");
        return 1;
    }

    /* Static BSS G is guaranteed zero-initialized by ISO C11; skip 12 MB memset page faults! */
    init_builtin_types();

    if (!read_file_into_arena(input_path)) return 2;
    if (!lex_source()) return 1;
    if (!parse_program()) return 1;
    if (!sema_program()) return 1;

    if (check_only) return 0;

    if (!codegen_program()) return 1;

    if (emit_c_path) {
        return write_output_file(emit_c_path) ? 0 : 2;
    }

    unsigned long pid_tag =
#if ZC_HAVE_POSIX
        (unsigned long)getpid();
#else
        0UL;
#endif

    char tmp_c[512];
    char tmp_exe[512];
    snprintf(tmp_c, sizeof(tmp_c), "/tmp/zc_native_%lu.c", pid_tag);
    snprintf(tmp_exe, sizeof(tmp_exe), "/tmp/zc_native_%lu.out", pid_tag);

    if (!write_output_file(tmp_c)) return 2;

    const char *target_bin = run_mode ? tmp_exe : (out_bin ? out_bin : "a.out");
    int cc_rc = invoke_cc(tmp_c, target_bin, opt_flag);
    remove(tmp_c);
    if (cc_rc != 0) {
        if (run_mode) remove(tmp_exe);
        return cc_rc;
    }

    if (run_mode) {
        const char *run_argv[] = { tmp_exe, NULL };
        int rc = run_process(run_argv);
        remove(tmp_exe);
        return rc;
    }

    return 0;
}
