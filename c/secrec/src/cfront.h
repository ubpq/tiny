#ifndef SECREC_CFRONT_H
#define SECREC_CFRONT_H
#include "util.h"

#define KEYWORDS(X) \
  X(auto) X(break) X(case) X(char) X(const) X(continue) X(default) X(do) X(double) X(else) X(enum) \
  X(extern) X(float) X(for) X(goto) X(if) X(inline) X(int) X(long) X(register) X(restrict) \
  X(return) X(short) X(signed) X(sizeof) X(static) X(struct) X(switch) X(typedef) X(union) \
  X(unsigned) X(void) X(volatile) X(while) X(_Alignas) X(_Alignof) X(_Atomic) X(_Bool) X(_Complex) \
  X(_Generic) X(_Imaginary) X(_Noreturn) X(_Static_assert) X(_Thread_local) X(asm) X(__asm) \
  X(__asm__) X(typeof) X(__typeof) X(__typeof__) X(__attribute) X(__attribute__) X(__extension__) \
  X(__inline) X(__inline__) X(__const) X(__const__) X(__volatile) X(__volatile__) X(__restrict) \
  X(__restrict__) X(__signed) X(__signed__) X(__alignof) X(__alignof__) X(__thread) X(__int128) \
  X(__int128_t) X(__uint128_t) X(_Float16) X(_Float32) X(_Float64) X(_Float128) X(_Float32x) \
  X(_Float64x) X(__float128) X(__fp16) X(__bf16) X(__complex__) X(__real__) X(__imag__) \
  X(__label__) X(__auto_type) X(__func__) X(__FUNCTION__) X(__PRETTY_FUNCTION__) X(_Nullable) \
  X(_Nonnull) X(_Null_unspecified) X(__unsafe_unretained) X(__builtin_va_list) X(__builtin_va_arg) \
  X(__builtin_offsetof) X(__builtin_types_compatible_p) X(__builtin_choose_expr) \
  X(__builtin_convertvector) X(__builtin_bit_cast) X(__declspec) X(_BitInt) \
  X(__KW_END) \
  X(define) X(undef) X(include) X(include_next) X(import) X(ifdef) X(ifndef) X(elif) X(elifdef) \
  X(elifndef) X(endif) X(error) X(warning) X(pragma) X(line) X(defined) X(once) X(ident) \
  X(_Pragma) X(__LINE__) X(__FILE__) X(__COUNTER__) X(__DATE__) \
  X(__TIME__) X(__TIMESTAMP__) X(__INCLUDE_LEVEL__) X(__BASE_FILE__) X(__has_include) \
  X(__has_include_next) X(__has_attribute) X(__has_builtin) X(__has_feature) X(__has_extension) \
  X(__has_c_attribute) X(__has_cpp_attribute) X(__has_declspec_attribute) X(__has_warning) \
  X(__has_constexpr_builtin) X(__is_identifier) X(__is_target_arch) X(__is_target_vendor) \
  X(__is_target_os) X(__is_target_environment) X(__is_target_variant_os) \
  X(__is_target_variant_environment) X(__building_module) X(__has_embed) X(main) X(alloca) \
  X(memcpy) X(memset) X(memmove) X(memcmp) X(strlen) X(assert) X(NULL) \
  X(__secrec_max__) X(__secrec_sealed__) X(__secrec_none__)
#define PUNCTS(X) \
  X(LP, "(") X(RP, ")") X(LB, "[") X(RB, "]") X(LC, "{") X(RC, "}") X(DOT, ".") X(ARROW, "->") \
  X(INC, "++") X(DEC, "--") X(AMP, "&") X(STAR, "*") X(PLUS, "+") X(MINUS, "-") X(TILDE, "~") \
  X(NOT, "!") X(DIV, "/") X(MOD, "%") X(SHL, "<<") X(SHR, ">>") X(LT, "<") X(GT, ">") X(LE, "<=") \
  X(GE, ">=") X(EQ, "==") X(NE, "!=") X(XOR, "^") X(OR, "|") X(LAND, "&&") X(LOR, "||") \
  X(Q, "?") X(COLON, ":") X(SEMI, ";") X(ELLIPSIS, "...") X(ASSIGN, "=") X(MULA, "*=") \
  X(DIVA, "/=") X(MODA, "%=") X(ADDA, "+=") X(SUBA, "-=") X(SHLA, "<<=") X(SHRA, ">>=") \
  X(ANDA, "&=") X(XORA, "^=") X(ORA, "|=") X(COMMA, ",") X(HASH, "#") X(PASTE, "##") \
  X(DCOLON, "::") X(D_LB, "<:") X(D_RB, ":>") X(D_LC, "<%") X(D_RC, "%>") X(D_HASH, "%:") \
  X(D_PASTE, "%:%:") X(BACKSLASH, "\\") X(AT, "@") \
  X(VA_ARGS, "__VA" "_ARGS__") X(VA_OPT, "__VA" "_OPT__")
enum {
  S_EMPTY,
#define X(n) K_##n,
  KEYWORDS(X)
#undef X
#define X(n, s) P_##n,
  PUNCTS(X)
#undef X
  S_FIXED
};
typedef struct {
  const char *s;
  u32 n, h;
} Str;
extern Str *cf_str[1 << 12];
static inline const char *istr(u32 i) { return cf_str[i >> 14][i & 16383].s; }
static inline u32 ilen(u32 i) { return cf_str[i >> 14][i & 16383].n; }
u32 cf_intern(const char *s, u32 n);
u32 cf_interns(const char *s);
static inline bool is_kw(u32 s) { return s && s < K___KW_END; }

enum { TK_EOF, TK_ID, TK_NUM, TK_CHR, TK_STR, TK_PUNCT, TK_OTHER, TK_DIR, TK_NL, TK_HDR, TK_PRAGMA };
enum { F_SPACE = 1, F_BOL = 2, F_NOEXP = 4, F_LOC = 8, F_STRZ = 16, F_PASTE = 32, F_SYS = 64, F_ARG = 128 };
typedef struct {
  u32 s, line;
  u32 off, end;
  u8 k, f;
} Tok;
typedef struct {
  Tok *p;
  u32 n, cap;
} Unit;

typedef struct {
  u32 s, src, mac, line;
  u16 file;
  u8 k, f;
} XTok;

typedef struct {
  u8 char_signed, wchar_signed, big_endian, strict, c23, gnu_inline;
  u8 sz_short, sz_int, sz_long, sz_llong, sz_ptr, sz_wchar, sz_ldouble, al_ldouble, al_llong, al_double;
} Abi;

enum TypeKind {
  TY_UNKNOWN, TY_VOID, TY_BOOL, TY_CHAR, TY_SCHAR, TY_UCHAR, TY_SHORT, TY_USHORT, TY_INT, TY_UINT,
  TY_LONG, TY_ULONG, TY_LLONG, TY_ULLONG, TY_INT128, TY_UINT128, TY_FLOAT16, TY_FLOAT, TY_DOUBLE,
  TY_LDOUBLE, TY_COMPLEX, TY_ENUM, TY_PTR, TY_ARRAY, TY_FUNC, TY_STRUCT, TY_UNION, TY_VECTOR
};
enum { Q_CONST = 1, Q_VOLATILE = 2, Q_RESTRICT = 4, Q_ATOMIC = 8 };
typedef struct {
  u8 k, q;
  u8 variadic;
  u8 oldstyle;
  u8 complete;
  u32 base;
  u32 align;
  u64 size;
  u64 n;
  u32 sym;
  u32 par, npar;
  u32 vla;
} Type;

enum { SY_VAR, SY_PARAM, SY_FUNC, SY_TYPEDEF, SY_ENUMCONST, SY_TAG, SY_MEMBER, SY_LABEL };
enum { LK_NONE, LK_INTERNAL, LK_EXTERNAL };
enum { MARK_MAX = 1, MARK_SEALED = 2, MARK_NONE = 4 };
static inline u8 cf_mark(u32 s) {
  return s == K___secrec_max__ ? MARK_MAX : s == K___secrec_sealed__ ? MARK_SEALED : s == K___secrec_none__ ? MARK_NONE : 0;
}
typedef struct {
  u32 name;
  u8 kind, link;
  u8 storage, mark;
  u16 flags;
  u32 type;
  u32 tok;
  u32 scope;
  u32 owner;
  u32 node;
  u32 bits;
  u64 off;
} CSym;
enum { SF_STATIC = 1, SF_EXTERN = 2, SF_REGISTER = 4, SF_INLINE = 8, SF_THREAD = 16, SF_DEFINED = 32,
       SF_PIN = 64,
       SF_ADDR = 128, SF_CLEANUP = 256, SF_NORETURN = 512, SF_NOINLINE = 1024, SF_INLINED = 2048,
       SF_WEAK = 4096, SF_EXTDEF = 8192 };
typedef struct {
  u32 parent, tb, te;
  u8 kind;
} CScope;
enum { SC_FILE, SC_PROTO, SC_FUNC, SC_BLOCK, SC_REC };

enum NodeOp {
  N_NONE,
  E_NUM,
  E_STR,
  E_ID,
  E_PAREN,
  E_CALL,
  E_INDEX,
  E_DOT,
  E_ARROW,
  E_POSTINC, E_POSTDEC, E_PREINC, E_PREDEC, E_ADDR, E_DEREF, E_PLUS, E_NEG, E_COMPL, E_NOT,
  E_SIZEOF,
  E_ALIGNOF,
  E_CAST,
  E_COMPOUND,
  E_MUL, E_DIV, E_MOD, E_ADD, E_SUB, E_SHL, E_SHR, E_LT, E_GT, E_LE, E_GE, E_EQ, E_NE, E_AND, E_XOR,
  E_OR, E_LAND, E_LOR,
  E_COND,
  E_ASSIGN, E_MULA, E_DIVA, E_MODA, E_ADDA, E_SUBA, E_SHLA, E_SHRA, E_ANDA, E_XORA, E_ORA,
  E_COMMA,
  E_INIT,
  E_DESIG,
  E_STMT,
  E_GENERIC,
  E_ASSOC,
  E_VAARG,
  E_OFFSETOF,
  E_LABELADDR,
  E_OPAQUE,
  S_NULL, S_EXPR , S_BLOCK , S_IF , S_WHILE ,
  S_DO , S_FOR ,
  S_SWITCH , S_CASE , S_DEFAULT ,
  S_LABEL , S_GOTO , S_BREAK, S_CONTINUE, S_RETURN ,
  S_DECL , S_ASM, S_OPAQUE,
  N_VAR,
  N_FUNC,
  N_PARAM,
  N_FUNCDECL, N_TYPEDEF,
  N_TAGDECL,
  N_TYPE,
  N_DECL,
  N_SASSERT, N_ASMDECL, N_OPAQUE
};
typedef struct {
  u8 op, flags;
  u32 type;
  u32 tb, te;
  u32 a, b, c, d;
  u32 next;
  u32 sym;
  u64 v;
} Node;

typedef struct {
  const XTok *x;
  u32 nx;
  const Abi *abi;
  Vec(Node) nd;
  Vec(Type) ty;
  Vec(CSym) sy;
  Vec(CScope) sc;
  VecU list;
  u32 *bind;
  u32 root;
  VecU bad;
  void *priv;
} Ast;


typedef struct {
  char *path;
  u64 dev, ino;
  u32 name, id;
  Unit u;
  u32 *link;
  u32 guard;
  bool ok, system;
} File;

typedef struct {
  char **arg;
  u32 narg;
  char *dir;
  File *predef, *forced;
  Vec(char *) quote, sys, frame, own;
  Vec(File *) file;
  u64 has_def;
  VecU ask, ans;
  Abi abi;
} Env;

typedef struct {
  XTok *x;
  u32 n, forced;
  u32 errors;
  char *error;
  VecU macro;
  Vec(char *) pre;
} Exp;

void cf_init(void);
Env *cf_env(const char *cc, char **arg, u32 narg, const char *dir);
File *cf_open(Env *e, const char *path);
Exp *cf_preprocess(Env *e, File *main);
File *cf_text(Env *e, const char *name, const char *text);
Ast *cf_parse(const XTok *x, u32 n, const Abi *abi);
void cf_free(Env *e, Exp *x, Ast *a);
void cf_lex(const char *s, size_t n, Unit *u);
bool cf_space(u32 kind_a, u32 a, u32 kind_b, u32 b);
bool cf_read(const char *path, Buf *out);
int cf_run(char *const *argv, const Buf *in, Buf *out, bool errors);

u32 ty_make(Ast *a, Type t);
u32 ty_ptr(Ast *a, u32 t);
u32 ty_qual(Ast *a, u32 t, u32 q);
u32 ty_unq(Ast *a, u32 t);
u32 ty_decay(Ast *a, u32 t);
u32 ty_promote(const Ast *a, u32 t);
u32 ty_usual(Ast *a, u32 t, u32 u);
bool ty_int(const Ast *a, u32 t);
bool ty_signed(const Ast *a, u32 t);
bool cf_const(Ast *a, u32 node, i64 *v);
u32 cf_val(Ast *a, u32 node);
bool cf_same(Ast *a, u32 t, u32 u);
u32 cf_strip(const Ast *a, u32 node);
bool cf_effect(const Ast *a, u32 node);
#endif
