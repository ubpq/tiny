#include <setjmp.h>
#include <unistd.h>
#include "cfront.h"
#include "front.h"
#include "guard.h"

typedef struct {
  u32 sym, tu, variant;
  const char *name;
  u8 sys, used, macro, keep, mark, fixed, loose, weak;
} Name;
typedef struct { u64 h; const char *name; u32 next; bool printed; } Variant;
typedef struct { u32 tu, node, tb, te; u64 text, h, next; VecU ref, sym; bool shown; } Def;

typedef struct { u32 var, tb, te, off, sym, size; } Fill;
typedef struct {
  u32 id;
  File *file;
  Exp *exp;
  Ast *a;
  const XTok *x;
  bool libc;
  VecU sym, ct, block;
  Vec(const char *) name, tname;
  Vec(u8) flag;
  VecU fns, top, pure, decl, hoist, def, label;
  Vec(Fill) fill;
} Tu;
enum { CF_USED = 1, CF_SKIP = 2, CF_SEEN = 4, CF_HOIST = 8 };

typedef struct { u32 tu, node, sym; const char *why; bool marked; } Stay;
typedef struct {
  Module *m;
  Env *env;
  Vec(Tu *) tu;
  Vec(Stay) stay;
  Vec(Name) nm;
  Vec(Variant) var;
  Vec(Def) def;
  VecU strs;
  u32 libc;
  Rng rng;
  bool program, fma;
} Front;

static Name *name_at(Front *fr, u32 id) {
  if (id >= fr->nm.n) {
    u32 n = fr->nm.n, want = id + 1024;
    vgrow(fr->nm, want - n);
    memset(fr->nm.p + n, 0, (want - n) * sizeof *fr->nm.p), fr->nm.n = want;
  }
  return fr->nm.p + id;
}
static void zero_to(VecU *v, u32 n) {
  if (v->n >= n) return;
  u32 k = v->n;
  vgrow(*v, n - k + 64);
  memset(v->p + k, 0, (v->cap - k) * sizeof *v->p), v->n = v->cap;
}

#define TY(t) (g->a->ty.p[t])
#define ND(n) (g->a->nd.p[n])
#define SY(s) (g->a->sy.p[s])

static bool rec(u8 k) { return k == TY_STRUCT || k == TY_UNION; }
static bool from_user(const Front *fr, const Tu *u, u32 tok) {
  return tok < u->exp->n && !fr->env->file.p[u->x[tok].file]->system;
}

static bool shared(const CSym *y) {
  return y->link == LK_EXTERNAL && (y->flags & (SF_INLINE | SF_DEFINED | SF_EXTDEF)) != (SF_INLINE | SF_DEFINED);
}

static u8 ty_of(const Ast *a, u32 t) {
  const Type *y = a->ty.p + t;
  switch (y->k) {
  case TY_VOID: return T_VOID;
  case TY_BOOL: case TY_CHAR: case TY_SCHAR: case TY_UCHAR: return T_I8;
  case TY_SHORT: case TY_USHORT: return T_I16;
  case TY_INT: case TY_UINT: return T_I32;
  case TY_LONG: case TY_ULONG: return a->abi->sz_long == 8 ? T_I64 : T_I32;
  case TY_LLONG: case TY_ULLONG: return T_I64;
  case TY_INT128: case TY_UINT128: return T_I128;
  case TY_FLOAT: return T_F32;
  case TY_DOUBLE: return T_F64;
  case TY_LDOUBLE: return a->abi->sz_ldouble == 8 ? T_F64 : T_NAT;
  case TY_ENUM: return y->base ? ty_of(a, y->base) : T_I32;
  case TY_PTR: case TY_ARRAY: case TY_FUNC: case TY_STRUCT: case TY_UNION: return T_PTR;
  }
  return T_NAT;
}
static bool is_agg(const Ast *a, u32 t) { return rec(a->ty.p[t].k); }
static bool is_flt(u8 y) { return y == T_F32 || y == T_F64; }
static bool is_int(u8 y) { return y >= T_I8 && y <= T_I128; }
static u32 int_size(u8 y) { return (const u8[]){0, 1, 2, 4, 8, 16, 4, 8, 8, 0}[y]; }

static const char *csym_name(Front *fr, Tu *u, u32 c) {
  if (c < u->name.n && u->name.p[c]) return u->name.p[c];
  u32 id = u->a->sy.p[c].name;
  name_at(fr, id)->used = 1;
  return istr(id);
}
static void set_name(Tu *u, u32 c, const char *s) {
  while (u->name.n <= c) vpush(u->name, NULL);
  u->name.p[c] = s;
}
static u8 *flag_at(Tu *u, u32 c) {
  while (u->flag.n <= c) vpush(u->flag, 0);
  return u->flag.p + c;
}

static const char *prim_name(const Ast *a, u32 t) {
  static const char *const s[] = {
    [TY_VOID] = "void", [TY_BOOL] = "_Bool", [TY_CHAR] = "char", [TY_SCHAR] = "signed char",
    [TY_UCHAR] = "unsigned char", [TY_SHORT] = "short", [TY_USHORT] = "unsigned short", [TY_INT] = "int",
    [TY_UINT] = "unsigned", [TY_LONG] = "long", [TY_ULONG] = "unsigned long", [TY_LLONG] = "long long",
    [TY_ULLONG] = "unsigned long long", [TY_INT128] = "__int128", [TY_UINT128] = "unsigned __int128",
    [TY_FLOAT16] = "_Float16", [TY_FLOAT] = "float", [TY_DOUBLE] = "double", [TY_LDOUBLE] = "long double"};
  const Type *y = a->ty.p + t;
  if (y->k == TY_ENUM) return y->base ? prim_name(a, y->base) : "int";
  if (y->k == TY_PTR || y->k == TY_ARRAY || y->k == TY_FUNC) return "void *";
  if (y->k < LEN(s) && s[y->k]) return s[y->k];
  if (y->k == TY_COMPLEX) return xfmt("%s _Complex", prim_name(a, y->base));
  if (y->k != TY_UNKNOWN || !t) return NULL;
  if (y->n == K___builtin_va_list) return "__builtin_va_list";
  u32 wide = (u32)y->n - S_FIXED;
  if (y->n > S_FIXED) return xfmt("%s_BitInt(%u)", wide & 1 ? "unsigned " : "", wide / 2);
  return y->n < S_FIXED ? istr((u32)y->n) : NULL;
}

static const char *type_name(Front *fr, Tu *u, u32 t) {
  Ast *a = u->a;
  t = ty_unq(a, t);
  while (u->tname.n <= t) vpush(u->tname, NULL);
  if (u->tname.p[t]) return u->tname.p[t];
  const char *s = prim_name(a, t);
  const Type y = a->ty.p[t];
  if (!s && rec(y.k)) {
    const CSym *q = a->sy.p + y.sym;
    bool hoisted = y.sym < u->flag.n && u->flag.p[y.sym] & CF_HOIST;
    if (hoisted || (q->name && !q->scope))
      s = xfmt("%s %s", y.k == TY_STRUCT ? "struct" : "union", csym_name(fr, u, y.sym));
  }
  for (u32 pass = 0; pass < 2 && !s; pass++)
    for (u32 c = 0; c < a->sy.n && !s; c++) {
      const CSym *q = a->sy.p + c;
      if (q->scope || q->kind != (pass ? SY_VAR : SY_TYPEDEF) || ty_unq(a, q->type) != t) continue;
      s = pass ? xfmt("__typeof__(%s)", csym_name(fr, u, c)) : csym_name(fr, u, c);
    }
  if (!s && y.k == TY_VECTOR)
    s = xfmt("%s __attribute__((__vector_size__(%llu)))", prim_name(a, y.base), (unsigned long long)y.size);
  return u->tname.p[t] = s;
}

static u32 ctype(Front *fr, Tu *u, u32 t) {
  Module *m = fr->m;
  t = ty_unq(u->a, t);
  zero_to(&u->ct, t + 1);
  if (u->ct.p[t]) return u->ct.p[t] - 1;
  const char *s = type_name(fr, u, t);
  if (!s) return NONE;
  u32 i = 0;
  while (i < m->ct.n && strcmp(m->ct.p[i].name, s)) i++;
  const Type *y = u->a->ty.p + t;
  bool ptr = ty_of(u->a, t) == T_PTR && !rec(y->k);
  if (i == m->ct.n) vpush(m->ct, ((Ctype){s, ptr ? 8 : (u32)y->size, ptr ? 8 : MAX(y->align, 1)}));
  u->ct.p[t] = i + 1;
  return i;
}

static Slot slot_of(Front *fr, Tu *u, u32 t) {
  Slot s;
  memset(&s, 0, sizeof s);
  s.ty = ty_of(u->a, t), s.agg = is_agg(u->a, t);
  if (s.ty != T_VOID || s.agg) s.ct = ctype(fr, u, t);
  return s;
}
static Slot *slots_new(u32 n) {
  Slot *s = xalloc(NULL, (n + 1) * sizeof *s);
  return memset(s, 0, (n + 1) * sizeof *s);
}
static u32 sig_add(Module *m, Sig s) {
  for (u32 i = 0; i < m->sig.n; i++) {
    const Sig *q = m->sig.p + i;
    if (q->narg != s.narg || q->variadic != s.variadic || memcmp(&q->ret, &s.ret, sizeof s.ret)) continue;
    if (!s.narg || !memcmp(q->arg, s.arg, s.narg * sizeof *s.arg)) return free(s.arg), i;
  }
  vpush(m->sig, s);
  return m->sig.n - 1;
}
static bool sig_ok(const Sig *s) {
  bool ok = s->ret.ct != NONE;
  for (u32 i = 0; i < s->narg; i++) ok = ok && s->arg[i].ct != NONE;
  return ok;
}
static u32 sig_type(Front *fr, Tu *u, u32 t) {
  const Type y = u->a->ty.p[t];
  Sig s = {.narg = y.npar, .variadic = y.variadic, .arg = slots_new(y.npar)};
  s.ret = slot_of(fr, u, y.base);
  for (u32 i = 0; i < y.npar; i++) s.arg[i] = slot_of(fr, u, u->a->list.p[y.par + i]);
  return sig_ok(&s) ? sig_add(fr->m, s) : NONE;
}

static u32 sym_of(Front *fr, Tu *u, u32 c) {
  Module *m = fr->m;
  const CSym *y = u->a->sy.p + c;
  Name *n = shared(y) ? name_at(fr, y->name) : NULL;
  zero_to(&u->sym, c + 1);
  if (n ? n->sym : u->sym.p[c]) return (n ? n->sym : u->sym.p[c]) - 1;
  Sym s = {.kind = y->kind == SY_FUNC ? SYM_FUNC : y->flags & SF_THREAD ? SYM_TLS : SYM_DATA, .fn = NONE};
  s.name = csym_name(fr, u, c);
  if (u->libc && y->kind == SY_FUNC && ilen(y->name) > 7) s.std = istr(y->name) + 7;
  if (y->kind == SY_FUNC) s.sig = sig_type(fr, u, y->type);
  else {
    const Type *t = u->a->ty.p + y->type;
    s.size = t->complete ? (u32)t->size : 0, s.align = t->align;
    if (t->q & Q_CONST) s.flags |= SYM_CONST;
  }
  vpush(m->sym, s);
  if (n) name_at(fr, u->a->sy.p[c].name)->sym = m->sym.n;
  else u->sym.p[c] = m->sym.n;
  return m->sym.n - 1;
}
static u32 str_sym(Front *fr, u32 id, u32 size, u32 elem) {
  Module *m = fr->m;
  for (u32 i = 0; i < fr->strs.n; i++) {
    const Sym *s = m->sym.p + fr->strs.p[i];
    if (s->size == size && s->elem == elem && s->bytes == (const u8 *)istr(id)) return fr->strs.p[i];
  }
  Sym s = {.kind = SYM_STR, .fn = NONE, .bytes = (const u8 *)istr(id), .size = size, .elem = elem, .align = elem};
  vpush(m->sym, s);
  vpush(fr->strs, m->sym.n - 1);
  return m->sym.n - 1;
}

typedef struct { Buf b; u32 k, s, fill; bool in, bare; } Out;
static bool mark_attr(const Tu *u, u32 i, u32 *end) {
  const XTok *x = u->x + i;
  if ((x->s != K___attribute__ && x->s != K___attribute) || i + 5 >= u->exp->n) return false;
  if (x[1].s != P_LP || x[2].s != P_LP || !cf_mark(x[3].s) || x[4].s != P_RP || x[5].s != P_RP) return false;
  return *end = i + 5, true;
}
static void put_text(Out *o, const char *s, u32 kind) {
  u32 id = cf_interns(s);
  if (o->k && cf_space(o->k, o->s, kind, id)) bputs(&o->b, " ");
  bputs(&o->b, s), o->k = kind, o->s = id;
}
static void put_tok(Front *fr, Tu *u, Out *o, u32 i) {
  const XTok *x = u->x + i;
  if (o->bare && (x->s == K_const || x->s == K___const || x->s == K___const__)) return;
  if (x->k == TK_PRAGMA) {
    bprintf(&o->b, "\n%s\n", istr(x->s)), o->k = 0;
    return;
  }
  u32 c = x->k == TK_ID ? u->a->bind[i] : NONE;
  if (o->in && c == NONE && x->k == TK_ID && (!strcmp(istr(x->s), "weak") || !strcmp(istr(x->s), "__weak__"))) return;
  const char *s = c != NONE && c < u->name.n ? u->name.p[c] : NULL;
  if (!s && x->k == TK_ID) name_at(fr, x->s)->used = 1;
  put_text(o, s ? s : istr(x->s), x->k);
}
static bool put_blank(Tu *u, Out *o, u32 *i) {
  for (u32 k = o->fill; k && k <= u->fill.n && u->fill.p[k - 1].var == u->fill.p[o->fill - 1].var; k++) {
    if (u->fill.p[k - 1].tb != *i) continue;
    put_text(o, u->fill.p[k - 1].size ? "{0}" : "0", u->fill.p[k - 1].size ? TK_PUNCT : TK_NUM), *i = u->fill.p[k - 1].te - 1;
    return true;
  }
  return false;
}
static u32 fill_of(const Tu *u, u32 c) {
  for (u32 k = 0; k < u->fill.n; k++) if (u->fill.p[k].var == c) return k + 1;
  return 0;
}
static u32 top_of(const Tu *u, const char *name) {
  u32 id = cf_interns(name);
  return id < u->top.n && u->top.p[id] ? u->top.p[id] - 1 : NONE;
}
static void fill_from(Front *fr, const Tu *u, Out *o, u32 c) {
  const CSym *y = u->a->sy.p + c;
  u32 at = shared(y) ? name_at(fr, y->name)->tu : 0, k = at ? top_of(fr->tu.p[at - 1], istr(y->name)) : NONE;
  o->fill = fill_of(u, c), o->bare = o->fill || (k != NONE && fill_of(fr->tu.p[at - 1], k));
}
static void put_range(Front *fr, Tu *u, Out *o, u32 tb, u32 te) {
  for (u32 i = tb, e; i < te; i++)
    if (put_blank(u, o, &i)) continue;
    else if (mark_attr(u, i, &e)) i = e;
    else put_tok(fr, u, o, i);
}

static void kids(const Ast *a, u32 n, VecU *out) {
  const Node *q = a->nd.p + n;
#define KID(k) do { if (k) vpush(*out, k); } while (0)
#define KIDS(k) for (u32 z = (k); z; z = a->nd.p[z].next) vpush(*out, z)
  switch (q->op) {
  case E_STR: case E_NUM: case E_ID: case E_LABELADDR: case E_OFFSETOF: case E_SIZEOF: case E_ALIGNOF: case S_NULL:
  case S_BREAK: case S_CONTINUE: case S_OPAQUE: case N_TYPE: case N_TAGDECL: case N_TYPEDEF: case N_FUNCDECL:
  case N_SASSERT: case N_ASMDECL: case N_OPAQUE: case N_PARAM: return;
  case S_BLOCK: case S_DECL: case S_ASM: case E_INIT: case N_DECL: KIDS(q->a); return;
  case E_CALL: KID(q->a); KIDS(q->b); return;
  case E_DESIG: KIDS(q->a); KID(q->b); return;
  case E_COMPOUND: case E_CAST: case E_STMT: case E_VAARG: case N_VAR: case N_FUNC: KID(q->a); return;
  case E_GENERIC: KID(q->c); return;
  case S_FOR: KID(q->a); KID(q->b); KID(q->c); KID(q->d); return;
  default: KID(q->a); KID(q->b); KID(q->c);
  }
#undef KID
#undef KIDS
}

typedef struct { u32 v, t; } Val;
typedef struct { u32 a, t, al, bit, w; } Lval;
typedef struct { u64 lo, hi; u32 to; } Range;
typedef struct Switch { struct Switch *up; u32 node, dflt, t; Vec(u64) val; VecU to; Vec(Range) wide; } Switch;

typedef struct {
  Front *fr;
  Module *m;
  Tu *u;
  Ast *a;
  Fn *f;
  u32 cs, bb, line, brk, cont, ret, want;
  VecU loc, hoist, labels, bound;
  Switch *sw;
  u32 heap, va;
  jmp_buf out;
  const char *why;
} Gen;

_Noreturn static void fail(Gen *g, u32 node, const char *what) {
  const XTok *x = g->u->x + (node ? ND(node).tb : 0);
  g->why = node ? xfmt("%s:%u: %s", g->fr->env->file.p[x->file]->path, x->line, what) : xfmt("%s", what);
  longjmp(g->out, 1);
}

static u32 emit(Gen *g, Ins i) {
  i.line = g->line;
  return ir_add(g->f, g->bb, i);
}
static u32 block(Gen *g) {
  vpush(g->f->blk, ((Block){.loop = NONE}));
  return g->f->blk.n - 1;
}
static void end(Gen *g, Ins i) { emit(g, i), g->bb = block(g); }
static void jump(Gen *g, u32 to) { end(g, (Ins){.op = OP_JMP, .t = {to}}); }
static void branch(Gen *g, u32 v, u32 yes, u32 no, u32 flags) {
  end(g, (Ins){.op = OP_BR, .a = v, .t = {yes, no}, .flags = (u16)flags});
}
static u32 slot(Gen *g, u64 size, u32 align) {
  Ins i = {.op = OP_SLOT, .ty = T_PTR, .imm = size, .align = MAX(align, 1), .line = g->line};
  return ir_add(g->f, 0, i);
}
static u64 low(u8 ty, u64 v) { return int_size(ty) < 8 ? v & ((1ull << 8 * int_size(ty)) - 1) : v; }
static u32 con(Gen *g, u8 ty, u64 v) { return emit(g, (Ins){.op = OP_CONST, .ty = ty, .imm = low(ty, v)}); }
static bool is_con(const Gen *g, u32 v, u64 *x) {
  const Ins *i = g->f->ins.p + v;
  if (i->op != OP_CONST || !is_int(i->ty) || i->ty == T_I128) return false;
  return *x = i->imm, true;
}
static u32 un(Gen *g, u8 op, u8 ty, u32 a) { return emit(g, (Ins){.op = op, .ty = ty, .a = a}); }
static u32 bin(Gen *g, u8 op, u8 ty, u32 a, u32 b) {
  u64 x, y;
  if (is_int(ty) && ty != T_I128 && is_con(g, b, &y)) {
    if (!y && (op == OP_ADD || op == OP_SUB || op == OP_OR || op == OP_XOR || op == OP_SHL || op == OP_LSHR)) return a;
    if (y == 1 && op == OP_MUL) return a;
    if (is_con(g, a, &x) && (op == OP_ADD || op == OP_SUB || op == OP_MUL))
      return con(g, ty, op == OP_ADD ? x + y : op == OP_SUB ? x - y : x * y);
  }
  return emit(g, (Ins){.op = op, .ty = ty, .a = a, .b = b});
}
static u32 padd(Gen *g, u32 p, u32 off) {
  u64 x;
  if (is_con(g, off, &x) && !x) return p;
  return emit(g, (Ins){.op = OP_PADD, .ty = T_PTR, .a = p, .b = off});
}
static u32 pconst(Gen *g, u32 p, u64 off) { return off ? padd(g, p, con(g, T_I64, off)) : p; }

static void need_hoist(Gen *g, u32 tb, u32 te);
static void hoist_type(Gen *g, u32 t) {
  const Type y = TY(ty_unq(g->a, t));
  if (!rec(y.k)) return;
  const CSym q = SY(y.sym);
  if (!q.scope || *flag_at(g->u, y.sym) & CF_HOIST) return;
  *flag_at(g->u, y.sym) |= CF_HOIST;
  set_name(g->u, y.sym, hard_ident(g->m));
  if (y.npar) {
    const CScope *s = g->a->sc.p + SY(g->a->list.p[y.par]).scope;
    need_hoist(g, s->tb, s->te);
  }
  for (u32 i = 0; i < y.npar; i++) {
    u32 b = SY(g->a->list.p[y.par + i]).type;
    while (TY(b).k == TY_ARRAY || TY(b).k == TY_PTR) b = TY(b).base;
    hoist_type(g, b);
  }
  vpush(g->hoist, y.sym);
}
static u32 need_ct(Gen *g, u32 node, u32 t) {
  u32 c = ctype(g->fr, g->u, t);
  if (c == NONE) hoist_type(g, t), c = ctype(g->fr, g->u, t);
  if (c == NONE) fail(g, node, "this type has no name that can be used outside the function");
  return c;
}
static const char *spell(Gen *g, u32 node, u32 t) { return g->m->ct.p[need_ct(g, node, t)].name; }

typedef struct { Buf b; u32 list[10], n; u16 flags; } Nat;

static u32 many(const Ast *a, u32 t, u32 *n, u32 *mem) {
  const Type *y = a->ty.p + t;
  if (y->k != TY_STRUCT || y->npar != 1) return 0;
  u32 s = a->list.p[y->par];
  const Type *z = a->ty.p + a->sy.p[s].type;
  if (z->k != TY_ARRAY || z->n > 4 || a->ty.p[z->base].k != TY_VECTOR) return 0;
  return *n = (u32)z->n, *mem = s, z->base;
}
static u32 nat_load(Gen *g, u32 addr, u32 t, u32 al, u32 node) {
  u32 n, mem, e = many(g->a, t, &n, &mem), ct = need_ct(g, node, t);
  if (!e) return emit(g, (Ins){.op = OP_LOAD, .ty = T_NAT, .ct = ct, .a = addr, .align = al});
  u32 ec = need_ct(g, node, e), v[4];
  Buf b = {0};
  bprintf(&b, "(%s){{", g->m->ct.p[ct].name);
  for (u32 i = 0; i < n; i++) {
    u32 p = pconst(g, addr, i * TY(e).size);
    v[i] = emit(g, (Ins){.op = OP_LOAD, .ty = T_NAT, .ct = ec, .a = p, .align = MIN(al, TY(e).align)});
    bprintf(&b, "%s$%u", i ? ", " : "", i);
  }
  bputs(&b, "}}"), vpush(b, 0);
  return emit(g, (Ins){.op = OP_NATIVE, .ty = T_NAT, .ct = ct, .flags = IF_PURE, .list = ir_list(g->f, v, n),
                       .nlist = n, .text = b.p});
}
static void nat_store(Gen *g, u32 addr, u32 v, u32 t, u32 al, u32 node) {
  u32 n, mem, e = many(g->a, t, &n, &mem);
  if (!e) {
    emit(g, (Ins){.op = OP_STORE, .a = addr, .b = v, .align = al});
    return;
  }
  u32 ec = need_ct(g, node, e);
  for (u32 i = 0; i < n; i++) {
    u32 x = emit(g, (Ins){.op = OP_NATIVE, .ty = T_NAT, .ct = ec, .flags = IF_PURE, .list = ir_list(g->f, &v, 1),
                          .nlist = 1, .text = xfmt("$0.%s[%u]", istr(SY(mem).name), i)});
    emit(g, (Ins){.op = OP_STORE, .a = pconst(g, addr, i * TY(e).size), .b = x, .align = MIN(al, TY(e).align)});
  }
}

static u32 nat_ref(Gen *g, Nat *n, u32 v, u32 node) {
  for (u32 i = 0; i < n->n; i++) if (n->list[i] == v) return i;
  if (n->n == 10) fail(g, node, "too many operands in one native expression");
  n->list[n->n] = v;
  return n->n++;
}
static void nat_arg(Gen *g, Nat *n, Val x, u32 node) {
  u8 ty = ty_of(g->a, x.t);
  u64 k;
  if (is_agg(g->a, x.t)) x.v = nat_load(g, x.v, x.t, TY(x.t).align, node), ty = T_NAT;
  if (is_int(ty) && is_con(g, x.v, &k)) {
    if (ty == T_I32 && ty_signed(g->a, x.t) && (i32)k != INT32_MIN) bprintf(&n->b, "(%d)", (i32)k);
    else bprintf(&n->b, "((%s)%lluull)", spell(g, node, x.t), (unsigned long long)k);
    return;
  }
  u32 i = nat_ref(g, n, x.v, node);
  if (ty == T_NAT || is_flt(ty)) bprintf(&n->b, "$%u", i);
  else bprintf(&n->b, "((%s)$%u)", spell(g, node, x.t), i);
}
static Val nat_end(Gen *g, Nat *n, u32 t, u32 node) {
  u8 ty = ty_of(g->a, t);
  bool agg = is_agg(g->a, t);
  vpush(n->b, 0);
  Ins i = {.op = OP_NATIVE, .ty = agg ? T_NAT : ty, .flags = n->flags, .text = n->b.p};
  if (i.ty == T_NAT) i.ct = need_ct(g, node, t);
  i.list = ir_list(g->f, n->list, n->n), i.nlist = n->n;
  u32 v = emit(g, i);
  if (!agg) return (Val){ty == T_VOID ? 0 : v, t};
  u32 s = slot(g, TY(t).size, TY(t).align);
  nat_store(g, s, v, t, MAX(TY(t).align, 1), node);
  return (Val){s, t};
}
static Val nat_fill(Gen *g, u32 t, u32 node, u16 flags, const char *text, const Val *x, u32 nx) {
  Nat n = {.flags = flags};
  for (const char *s = text; *s; s++)
    if (*s == '%' && s[1] >= '0' && s[1] <= '9' && (u32)(s[1] - '0') < nx) nat_arg(g, &n, x[*++s - '0'], node);
    else vpush(n.b, *s);
  return nat_end(g, &n, t, node);
}
static Val nat_pure(Gen *g, u32 t, u32 node, const char *text, const Val *x, u32 nx) {
  return nat_fill(g, t, node, IF_PURE, text, x, nx);
}

static u32 fcon(Gen *g, u8 ty, double d) {
  u64 b = 0;
  float f = (float)d;
  if (ty == T_F32) memcpy(&b, &f, 4);
  else memcpy(&b, &d, 8);
  return emit(g, (Ins){.op = OP_CONST, .ty = ty, .imm = b});
}

static Val truth(Gen *g, Val x, u32 node) {
  u8 ty = ty_of(g->a, x.t);
  if (ty == T_NAT) return nat_pure(g, TY_INT, node, "%0 != 0", &x, 1);
  if (ty == T_VOID || is_agg(g->a, x.t)) fail(g, node, "this value cannot be tested");
  u8 op = g->f->ins.p[x.v].op;
  if (ty == T_I32 && ((op >= OP_EQ && op <= OP_SLE) || (op >= OP_FEQ && op <= OP_FLE))) return (Val){x.v, TY_INT};
  u32 z = is_flt(ty) ? fcon(g, ty, 0) : con(g, ty, 0);
  return (Val){emit(g, (Ins){.op = is_flt(ty) ? OP_FNE : OP_NE, .ty = T_I32, .a = x.v, .b = z}), TY_INT};
}

static Val cv(Gen *g, Val x, u32 t, u32 node) {
  Ast *a = g->a;
  t = ty_unq(a, t);
  if (x.t == t) return x;
  u8 to = ty_of(a, t), from = ty_of(a, x.t);
  u64 k;
  if (to == T_VOID) return (Val){0, t};
  if (from == T_VOID) fail(g, node, "a void value is used");
  if (is_agg(a, t) != is_agg(a, x.t)) fail(g, node, "conversion between a structure and a number");
  if (is_agg(a, t)) return (Val){x.v, t};
  if (TY(t).k == TY_BOOL && TY(x.t).k != TY_BOOL) return (Val){un(g, OP_TRUNC, T_I8, truth(g, x, node).v), t};
  if (to == T_NAT || from == T_NAT) {
    if (to == from && ctype(g->fr, g->u, t) == ctype(g->fr, g->u, x.t)) return (Val){x.v, t};
    if (TY(t).k == TY_VECTOR && ty_of(a, x.t) != T_NAT && TY(t).size != TY(x.t).size) {
      x = cv(g, x, TY(t).base, node);
      return nat_pure(g, t, node, xfmt("(%%0 - (%s){0})", spell(g, node, t)), &x, 1);
    }
    return nat_pure(g, t, node, xfmt("(%s)%%0", spell(g, node, t)), &x, 1);
  }
  if (to == T_PTR || from == T_PTR) {
    if (to == from) return (Val){x.v, t};
    if (is_flt(to) || is_flt(from)) fail(g, node, "conversion between a pointer and a floating point number");
    if (from == T_PTR) return (Val){un(g, OP_P2I, to, x.v), t};
    x = cv(g, x, ty_signed(a, x.t) ? TY_LONG : TY_ULONG, node);
    if (is_con(g, x.v, &k)) return (Val){emit(g, (Ins){.op = OP_CONST, .ty = T_PTR, .imm = k}), t};
    return (Val){un(g, OP_I2P, T_PTR, x.v), t};
  }
  bool sg = ty_signed(a, x.t);
  if (is_int(to) && is_int(from)) {
    u32 sz = int_size(to), sf = int_size(from);
    if (sz == sf) return (Val){x.v, t};
    if (is_con(g, x.v, &k)) {
      if (sg && sf < 8) k = (u64)((i64)(k << (64 - 8 * sf)) >> (64 - 8 * sf));
      if (to != T_I128) return (Val){con(g, to, k), t};
      return (Val){emit(g, (Ins){.op = OP_CONST, .ty = to, .imm = k, .hi = sg && (i64)k < 0 ? ~0ull : 0}), t};
    }
    return (Val){un(g, sz < sf ? OP_TRUNC : sg ? OP_SEXT : OP_ZEXT, to, x.v), t};
  }
  if (is_int(from)) return (Val){un(g, sg ? OP_S2F : OP_U2F, to, x.v), t};
  if (is_int(to)) return (Val){un(g, ty_signed(a, t) ? OP_F2S : OP_F2U, to, x.v), t};
  return (Val){to == from ? x.v : un(g, OP_F2F, to, x.v), t};
}

static Val arith(Gen *g, int op, Val x, Val y, u32 t, u32 node) {
  static const u8 fop[] = {OP_FMUL, OP_FDIV, 0, OP_FADD, OP_FSUB};
  static const u8 uop[] = {OP_MUL, OP_UDIV, OP_UREM, OP_ADD, OP_SUB, OP_SHL, OP_LSHR};
  static const u8 sop[] = {OP_MUL, OP_SDIV, OP_SREM, OP_ADD, OP_SUB, OP_SHL, OP_ASHR};
  static const char *const text[] = {"*", "/", "%", "+", "-", "<<", ">>"};
  Ast *a = g->a;
  t = ty_unq(a, t);
  u8 ty = ty_of(a, t);
  bool shift = op == E_SHL || op == E_SHR;
  if (!t) fail(g, node, "operands of this type are not supported");
  if (TY(t).k == TY_VECTOR) {
    if (TY(x.t).k != TY_VECTOR) x = cv(g, x, TY(t).base, node);
    if (TY(y.t).k != TY_VECTOR) y = cv(g, y, TY(t).base, node);
  } else x = cv(g, x, t, node), y = shift && ty == T_NAT ? y : cv(g, y, t, node);
  if (ty == T_NAT) {
    const char *o = op == E_AND ? "&" : op == E_OR ? "|" : op == E_XOR ? "^" : text[op - E_MUL];
    return nat_pure(g, t, node, xfmt("%%0 %s %%1", o), (Val[]){x, y}, 2);
  }
  if (is_flt(ty)) {
    if (op > E_SUB || !fop[op - E_MUL]) fail(g, node, "integer operation on a floating point number");
    return (Val){emit(g, (Ins){.op = fop[op - E_MUL], .ty = ty, .a = x.v, .b = y.v}), t};
  }
  if (!is_int(ty)) fail(g, node, "this operation needs numbers");
  u8 o = op == E_AND ? OP_AND : op == E_OR ? OP_OR : op == E_XOR ? OP_XOR : (ty_signed(a, t) ? sop : uop)[op - E_MUL];
  return (Val){bin(g, o, ty, x.v, y.v), t};
}
static Val compare(Gen *g, int op, Val x, Val y, u32 node) {
  static const char *const text[] = {"<", ">", "<=", ">=", "==", "!="};
  Ast *a = g->a;
  bool vec = TY(x.t).k == TY_VECTOR || TY(y.t).k == TY_VECTOR;
  if (vec) {
    u32 e = TY(TY(x.t).k == TY_VECTOR ? x.t : y.t).base;
    if (TY(x.t).k != TY_VECTOR) x = cv(g, x, e, node);
    if (TY(y.t).k != TY_VECTOR) y = cv(g, y, e, node);
  } else if (TY(x.t).k == TY_PTR || TY(y.t).k == TY_PTR) {
    u32 p = ty_ptr(a, TY_VOID);
    x = cv(g, x, p, node), y = cv(g, y, p, node);
  } else {
    u32 t = ty_usual(a, x.t, y.t);
    if (!t) fail(g, node, "operands of this type are not supported");
    x = cv(g, x, t, node), y = cv(g, y, t, node);
  }
  u8 ty = ty_of(a, x.t);
  if (vec || ty == T_NAT)
    return nat_pure(g, vec ? ND(node).type : TY_INT, node, xfmt("%%0 %s %%1", text[op - E_LT]), (Val[]){x, y}, 2);
  bool swap = op == E_GT || op == E_GE, eq = op == E_LE || op == E_GE, fl = is_flt(ty);
  bool sg = !fl && ty != T_PTR && ty_signed(a, x.t);
  u8 o = op == E_EQ ? fl ? OP_FEQ : OP_EQ : op == E_NE ? fl ? OP_FNE : OP_NE
         : fl ? eq ? OP_FLE : OP_FLT : sg ? eq ? OP_SLE : OP_SLT : eq ? OP_ULE : OP_ULT;
  return (Val){emit(g, (Ins){.op = o, .ty = T_I32, .a = swap ? y.v : x.v, .b = swap ? x.v : y.v}), TY_INT};
}

static u16 qflags(const Gen *g, u32 t) {
  const Type *y = &TY(t);
  u16 f = y->q & Q_VOLATILE ? IF_VOLATILE : 0;
  if (y->k == TY_PTR && y->q & Q_RESTRICT) f |= IF_RESTRICT;
  if (y->k == TY_PTR && TY(y->base).q & Q_CONST) f |= IF_CONST;
  return f;
}
static u8 piece(u32 left, u32 *size) {
  u32 k = 8;
  while (k > left) k /= 2;
  return *size = k, k == 8 ? T_I64 : k == 4 ? T_I32 : k == 2 ? T_I16 : T_I8;
}
static u32 bits_load(Gen *g, Lval l, u8 *type) {
  u32 first = l.bit / 8, n = (l.bit + l.w + 7) / 8 - first, acc = 0;
  u8 ty = *type = n > 8 ? T_I128 : T_I64;
  for (u32 at = 0, k; at < n; at += k) {
    u8 pt = piece(n - at, &k);
    u32 v = emit(g, (Ins){.op = OP_LOAD, .ty = pt, .a = pconst(g, l.a, first + at), .align = 1,
                          .flags = qflags(g, l.t) & IF_VOLATILE});
    if (pt != ty) v = un(g, OP_ZEXT, ty, v);
    if (at) v = bin(g, OP_SHL, ty, v, con(g, ty, 8 * at));
    acc = acc ? bin(g, OP_OR, ty, acc, v) : v;
  }
  return acc;
}
static Val bits_value(Gen *g, u32 acc, u8 ty, u32 at, u32 w, u32 t) {
  u32 full = 8 * int_size(ty);
  if (ty_signed(g->a, t)) {
    if (full > at + w) acc = bin(g, OP_SHL, ty, acc, con(g, ty, full - at - w));
    if (full > w) acc = bin(g, OP_ASHR, ty, acc, con(g, ty, full - w));
  } else {
    if (at) acc = bin(g, OP_LSHR, ty, acc, con(g, ty, at));
    if (full > w) acc = bin(g, OP_AND, ty, acc, con(g, ty, w == 64 ? ~0ull : (1ull << w) - 1));
  }
  u8 to = ty_of(g->a, t);
  return (Val){to == ty ? acc : un(g, OP_TRUNC, to, acc), t};
}
static Val bits_store(Gen *g, Lval l, Val x, u32 t) {
  u8 ty;
  u32 acc = bits_load(g, l, &ty), at = l.bit % 8, first = l.bit / 8, n = (l.bit + l.w + 7) / 8 - first;
  u64 field = l.w == 64 ? ~0ull : (1ull << l.w) - 1;
  u128 mask = ~((u128)field << at);
  u32 v = ty_of(g->a, t) == ty ? x.v : un(g, OP_ZEXT, ty, x.v), raw = v;
  u32 keep = emit(g, (Ins){.op = OP_CONST, .ty = ty, .imm = (u64)mask, .hi = ty == T_I128 ? (u64)(mask >> 64) : 0});
  v = bin(g, OP_SHL, ty, bin(g, OP_AND, ty, v, con(g, ty, field)), con(g, ty, at));
  v = bin(g, OP_OR, ty, bin(g, OP_AND, ty, acc, keep), v);
  for (u32 b = 0, k; b < n; b += k) {
    u8 pt = piece(n - b, &k);
    u32 p = b ? bin(g, OP_LSHR, ty, v, con(g, ty, 8 * b)) : v;
    if (pt != ty) p = un(g, OP_TRUNC, pt, p);
    emit(g, (Ins){.op = OP_STORE, .a = pconst(g, l.a, first + b), .b = p, .align = 1,
                  .flags = qflags(g, l.t) & IF_VOLATILE});
  }
  return bits_value(g, raw, ty, 0, l.w, t);
}

static Val load(Gen *g, Lval l, u32 node) {
  Ast *a = g->a;
  Type y = TY(l.t);
  if (y.k == TY_ARRAY || y.k == TY_FUNC) return (Val){l.a, ty_decay(a, l.t)};
  u32 t = ty_unq(a, l.t);
  u8 ty = ty_of(a, t);
  if (ty == T_VOID) return (Val){0, t};
  if (!t || (y.k == TY_UNKNOWN && !y.size) || (rec(y.k) && !y.complete))
    fail(g, node, "the type of this expression is not known");
  if (y.q & Q_ATOMIC) {
    Nat n = {0};
    const char *s = spell(g, node, t);
    u32 p = nat_ref(g, &n, l.a, node);
    if (rec(y.k)) bprintf(&n.b, "({ %s q; __atomic_load((%s *)$%u, &q, 5); q; })", s, s, p);
    else bprintf(&n.b, "__atomic_load_n((%s *)$%u, 5)", s, p);
    return nat_end(g, &n, t, node);
  }
  if (l.w) {
    u8 acc;
    u32 v = bits_load(g, l, &acc);
    return bits_value(g, v, acc, l.bit % 8, l.w, t);
  }
  if (rec(y.k)) {
    if (!(y.q & Q_VOLATILE)) return (Val){l.a, t};
    u32 s = slot(g, y.size, y.align);
    emit(g, (Ins){.op = OP_MCOPY, .a = s, .b = l.a, .imm = y.size, .align = l.al, .flags = IF_VOLATILE});
    return (Val){s, t};
  }
  Ins i = {.op = OP_LOAD, .ty = ty, .a = l.a, .align = l.al, .flags = qflags(g, l.t)};
  if (ty == T_NAT) i.ct = need_ct(g, node, t);
  return (Val){emit(g, i), t};
}
static void copy(Gen *g, u32 to, u32 from, u64 size, u32 al, u16 flags) {
  if (size) emit(g, (Ins){.op = OP_MCOPY, .a = to, .b = from, .imm = size, .align = MAX(al, 1), .flags = flags});
}
static Val store(Gen *g, Lval l, Val x, u32 node) {
  Ast *a = g->a;
  Type y = TY(l.t);
  u32 t = ty_unq(a, l.t);
  x = cv(g, x, t, node);
  if (y.q & Q_ATOMIC) {
    Nat n = {0};
    const char *s = spell(g, node, t);
    u32 p = nat_ref(g, &n, l.a, node);
    if (rec(y.k)) bprintf(&n.b, "__atomic_store((%s *)$%u, (%s *)$%u, 5)", s, p, s, nat_ref(g, &n, x.v, node));
    else bprintf(&n.b, "__atomic_store_n((%s *)$%u, ", s, p), nat_arg(g, &n, x, node), bputs(&n.b, ", 5)");
    nat_end(g, &n, TY_VOID, node);
    return x;
  }
  u16 fl = y.q & Q_VOLATILE ? IF_VOLATILE : 0;
  if (rec(y.k)) return copy(g, l.a, x.v, y.size, MIN(l.al, MAX(y.align, 1)), fl), (Val){x.v, t};
  if (l.w) return bits_store(g, l, x, t);
  emit(g, (Ins){.op = OP_STORE, .a = l.a, .b = x.v, .align = l.al, .flags = fl});
  return x;
}

static bool member_at(const Ast *a, u32 t, u32 s, u64 *off) {
  const Type *y = a->ty.p + t;
  for (u32 i = 0; rec(y->k) && i < y->npar; i++) {
    u32 k = a->list.p[y->par + i];
    const CSym *q = a->sy.p + k;
    if (k == s) return *off += q->off, true;
    u64 o = *off + q->off;
    if (!q->name && !q->bits && member_at(a, q->type, s, &o)) return *off = o, true;
  }
  return false;
}
static u32 low_bit(u64 x) { return x ? (u32)(x & -x) : 1u << 30; }

static Val ev(Gen *g, u32 n);
static Lval lv(Gen *g, u32 n);
static void cond(Gen *g, u32 n, u32 yes, u32 no, u32 flags);
static void stmt(Gen *g, u32 n);
static Val call(Gen *g, u32 n);
static void init(Gen *g, Lval l, u32 n);

static Val evc(Gen *g, u32 n, u32 t) {
  u32 want = g->want;
  g->want = t;
  Val x = ev(g, n);
  g->want = want;
  if (TY(t).k != TY_UNION || is_agg(g->a, x.t)) return cv(g, x, t, n);
  const Type y = TY(t);
  u32 s = slot(g, y.size, y.align), pick = NONE;
  for (u32 i = 0; i < y.npar; i++) {
    u32 e = ty_unq(g->a, SY(g->a->list.p[y.par + i]).type);
    if (pick == NONE ? ty_of(g->a, e) == ty_of(g->a, x.t) : cf_same(g->a, e, x.t)) pick = e;
  }
  if (pick == NONE) fail(g, n, "conversion between a union and a number");
  store(g, (Lval){s, pick, y.align, 0, 0}, cv(g, x, pick, n), n);
  return (Val){s, ty_unq(g->a, t)};
}
static void discard(Gen *g, u32 n) {
  u32 want = g->want;
  g->want = TY_VOID, ev(g, n), g->want = want;
}
static Lval member(Gen *g, Lval b, u32 st, u32 s, u32 t, u32 node) {
  u64 off = 0;
  if (s == NONE || !member_at(g->a, st, s, &off)) fail(g, node, "unknown member");
  const CSym *q = &SY(s);
  if (q->bits) return (Lval){b.a, t, 1, (u32)off, q->bits - 1};
  return (Lval){pconst(g, b.a, off / 8), t, MIN(MAX(b.al, 1), low_bit(off / 8)), 0, 0};
}
static u32 align_of(const Gen *g, u32 t) { return MAX(TY(t).align, 1); }
static Lval var(Gen *g, u32 c, u32 node) {
  const CSym y = SY(c);
  if (c < g->loc.n && g->loc.p[c]) return (Lval){g->loc.p[c], y.type, align_of(g, y.type), 0, 0};
  if (y.link == LK_NONE) {
    if (!(y.flags & SF_STATIC) && y.storage != K_static) fail(g, node, "a variable is used outside its scope");
    if (!(*flag_at(g->u, c) & CF_HOIST)) {
      *flag_at(g->u, c) |= CF_HOIST;
      set_name(g->u, c, hard_ident(g->m)), vpush(g->hoist, c);
    }
  }
  u32 s = sym_of(g->fr, g->u, c);
  u32 al = y.kind == SY_FUNC ? 1 : align_of(g, y.type);
  return (Lval){emit(g, (Ins){.op = OP_ADDR, .ty = T_PTR, .sym = s}), y.type, al, 0, 0};
}
static u32 extent(Gen *g, u32 t, u32 node) {
  const Type y = TY(t);
  if (y.k == TY_VOID || y.k == TY_FUNC) return con(g, T_I64, 1);
  if (y.complete || y.size) return con(g, T_I64, y.size);
  if (y.k != TY_ARRAY || (!y.vla && !~y.n)) fail(g, node, "arithmetic on a pointer to a type of unknown size");
  u32 n;
  if (y.vla) {
    u32 at = y.vla < g->bound.n ? g->bound.p[y.vla] : 0;
    n = at ? emit(g, (Ins){.op = OP_LOAD, .ty = T_I64, .a = at, .align = 8}) : evc(g, y.vla, TY_ULONG).v;
  } else n = con(g, T_I64, y.n);
  return bin(g, OP_MUL, T_I64, n, extent(g, y.base, node));
}
static void bounds(Gen *g, u32 t) {
  for (; TY(t).k == TY_PTR || TY(t).k == TY_ARRAY; t = TY(t).base) {
    u32 e = TY(t).k == TY_ARRAY ? TY(t).vla : 0;
    if (!e || (e < g->bound.n && g->bound.p[e])) continue;
    u32 at = slot(g, 8, 8), v = evc(g, e, TY_ULONG).v;
    emit(g, (Ins){.op = OP_STORE, .a = at, .b = v, .align = 8});
    zero_to(&g->bound, e + 1), g->bound.p[e] = at;
  }
}
static u32 scaled(Gen *g, u32 i, u32 size) {
  Val x = ev(g, i);
  if (!ty_int(g->a, x.t)) fail(g, i, "this index is not an integer");
  x = cv(g, x, cf_val(g->a, i), i);
  x = cv(g, x, ty_signed(g->a, x.t) ? TY_LONG : TY_ULONG, i);
  return bin(g, OP_MUL, T_I64, x.v, size);
}
static u32 step_of(Gen *g, u32 t, u32 node) { return extent(g, TY(t).base, node); }
static Lval spill(Gen *g, Val x, u32 node) {
  if (is_agg(g->a, x.t)) return (Lval){x.v, x.t, align_of(g, x.t), 0, 0};
  if (ty_of(g->a, x.t) == T_VOID) fail(g, node, "a void value is used");
  Lval l = {slot(g, TY(x.t).size, TY(x.t).align), x.t, align_of(g, x.t), 0, 0};
  store(g, l, x, node);
  return l;
}
static Lval lv(Gen *g, u32 n) {
  Ast *a = g->a;
  Node q = ND(n);
  g->line = g->u->x[q.tb].line;
  switch (q.op) {
  case E_PAREN: return lv(g, q.a);
  case E_GENERIC:
    if (!q.c) fail(g, n, "_Generic selects nothing");
    return lv(g, q.c);
  case E_ID:
    if (q.sym != NONE) return var(g, q.sym, n);
    if (TY(q.type).k == TY_ARRAY) {
      u32 id = SY(g->cs).name, s = str_sym(g->fr, id, ilen(id) + 1, 1);
      return (Lval){emit(g, (Ins){.op = OP_ADDR, .ty = T_PTR, .sym = s}), q.type, 1, 0, 0};
    }
    fail(g, n, xfmt("unknown name %s", istr(g->u->x[q.tb].s)));
  case E_STR: {
    u32 e = (u32)TY(TY(q.type).base).size, s = str_sym(g->fr, q.a, (u32)q.v, e);
    return (Lval){emit(g, (Ins){.op = OP_ADDR, .ty = T_PTR, .sym = s}), q.type, e, 0, 0};
  }
  case E_DEREF: {
    Val p = ev(g, q.a);
    if (ty_of(a, p.t) != T_PTR || is_agg(a, p.t)) fail(g, n, "this is not a pointer");
    return (Lval){p.v, q.type, align_of(g, q.type), 0, 0};
  }
  case E_INDEX: {
    u32 b = q.a, i = q.b, size = (u32)TY(q.type).size;
    if (TY(ND(b).type).k == TY_VECTOR) {
      Lval l = lv(g, b);
      return (Lval){padd(g, l.a, scaled(g, i, con(g, T_I64, size))), q.type, size, 0, 0};
    }
    u32 bt = ty_decay(a, ND(b).type);
    if (TY(bt).k != TY_PTR) b = q.b, i = q.a, bt = ty_decay(a, ND(b).type);
    if (TY(bt).k != TY_PTR) fail(g, n, "this is not an array");
    u32 al = align_of(g, q.type), p;
    if (TY(ND(b).type).k == TY_ARRAY) {
      Lval l = lv(g, b);
      p = l.a, al = size ? MIN(MAX(l.al, 1), low_bit(size)) : al;
    } else p = ev(g, b).v;
    return (Lval){padd(g, p, scaled(g, i, step_of(g, bt, n))), q.type, al, 0, 0};
  }
  case E_DOT: {
    if (TY(ND(q.a).type).k == TY_VECTOR) fail(g, n, "named vector components are not supported");
    return member(g, lv(g, q.a), ND(q.a).type, q.sym, q.type, n);
  }
  case E_ARROW: {
    Val p = ev(g, q.a);
    u32 st = TY(p.t).k == TY_PTR ? TY(p.t).base : 0;
    return member(g, (Lval){p.v, st, align_of(g, st), 0, 0}, st, q.sym, q.type, n);
  }
  case E_COMPOUND: {
    if (!TY(q.type).complete) fail(g, n, "the type of this expression is not known");
    Lval l = {slot(g, TY(q.type).size, TY(q.type).align), q.type, align_of(g, q.type), 0, 0};
    init(g, l, q.a);
    return l;
  }
  case E_OPAQUE: {
    u32 w = g->u->x[q.tb].s;
    if (!q.a || (w != K___real__ && w != K___imag__) || TY(ND(q.a).type).k != TY_COMPLEX) break;
    Lval l = lv(g, q.a);
    return (Lval){pconst(g, l.a, w == K___imag__ ? TY(q.type).size : 0), q.type, align_of(g, q.type), 0, 0};
  }
  }
  return spill(g, ev(g, n), n);
}

static bool starts(const char *s, const char *p) { return !strncmp(s, p, strlen(p)); }
static bool target_builtin(const char *s) {
  static const char *const p[] = {"neon_", "ia32_", "aarch64_", "arm_", "sve_"};
  if (!starts(s, "__builtin_")) return false;
  for (u32 i = 0; i < LEN(p); i++) if (starts(s + 10, p[i])) return true;
  return false;
}
static const char *callee(const Ast *a, u32 n) {
  const Node *q = a->nd.p + n;
  if (q->op != E_CALL) return NULL;
  u32 k = cf_strip(a, q->a);
  return a->nd.p[k].op == E_ID ? istr(a->x[a->nd.p[k].tb].s) : NULL;
}
static bool target_find(const Ast *a, u32 n, VecU *out) {
  const char *s = callee(a, n);
  if (s && target_builtin(s)) vpush(*out, n);
  VecU k = {0};
  kids(a, n, &k);
  for (u32 i = 0; i < k.n; i++) target_find(a, k.p[i], out);
  free(k.p);
  return out->n;
}
static u16 target_flags(const char *s) {
  static const char *const rd[] = {"_vld", "_ld1", "_ld2", "_ld3", "_ld4", "load", "gather", "lddqu"};
  static const char *const no[] = {"_vst", "_st1", "_st2", "_st3", "_st4", "dmb", "dsb", "isb", "wfe", "wfi", "sev",
    "yield", "nop", "prefetch", "pause", "fence", "rdtsc", "rdrand", "rdseed", "emms", "clflush", "monitor", "mwait",
    "ldrex", "strex", "ldaex", "stlex", "clrex", "wsr", "rsr", "mxcsr", "xsave", "xrstor", "store", "maskmov",
    "scatter", "movnt", "rdpmc", "fsbase", "gsbase", "cldemote", "xbegin", "xend", "xabort", "xtest", "vzero"};
  for (u32 i = 0; i < LEN(rd); i++) if (strstr(s, rd[i])) return IF_READS;
  for (u32 i = 0; i < LEN(no); i++) if (strstr(s, no[i])) return 0;
  return IF_PURE;
}
static u16 flags_min(u16 a, u16 b) { return !a || !b ? 0 : a == IF_READS || b == IF_READS ? IF_READS : IF_PURE; }

typedef struct { u32 node; bool place; } Operand;
typedef Vec(Operand) Operands;
static void operands(const Gen *g, u32 n, bool place, bool all, Operands *out) {
  const XTok *x = g->u->x;
  VecU k = {0};
  kids(g->a, n, &k);
  u8 op = ND(n).op;
  for (u32 i = 0; i < k.n; i++) {
    const Node *q = &ND(k.p[i]);
    bool expr = q->op >= E_NUM && q->op <= E_OPAQUE && q->op != E_INIT && q->op != E_DESIG;
    bool at = op == E_ADDR || op == E_PREINC || op == E_PREDEC || op == E_POSTINC || op == E_POSTDEC ||
              (op >= E_ASSIGN && op <= E_ORA && !i) || (place && op == E_PAREN);
    if (op == E_CALL && !i && all) continue;
    if (expr && (all || (!(x[q->tb].f & F_SYS) && !(x[q->te - 1].f & F_SYS)))) vpush(*out, ((Operand){k.p[i], at}));
    else operands(g, k.p[i], at, false, out);
  }
  free(k.p);
}
static Val render(Gen *g, u32 n, u16 flags, bool all) {
  Nat t = {.flags = flags};
  Operands v = {0};
  Out o = {0};
  Node q = ND(n);
  operands(g, n, false, all, &v);
  for (u32 i = 0; i < v.n; i++)
    for (u32 j = i; j && ND(v.p[j].node).tb < ND(v.p[j - 1].node).tb; j--) {
      Operand s = v.p[j];
      v.p[j] = v.p[j - 1], v.p[j - 1] = s;
    }
  char **text = xalloc(NULL, (v.n + 1) * sizeof *text);
  for (u32 i = 0; i < v.n; i++) {
    u32 k = v.p[i].node;
    if (v.p[i].place) {
      Lval l = lv(g, k);
      bprintf(&t.b, "(*(%s *)$%u)", spell(g, k, l.t), nat_ref(g, &t, l.a, k));
    } else {
      Val x = ev(g, k);
      if (TY(x.t).k == TY_PTR && ty_unq(g->a, TY(x.t).base) && !rec(TY(TY(x.t).base).k) && TY(TY(x.t).base).k != TY_FUNC &&
          TY(TY(x.t).base).k != TY_ARRAY && TY(TY(x.t).base).k != TY_PTR)
        bprintf(&t.b, "((%s *)$%u)", spell(g, k, TY(x.t).base), nat_ref(g, &t, x.v, k));
      else nat_arg(g, &t, x, k);
    }
    vpush(t.b, 0), text[i] = t.b.p, t.b = (Buf){0};
  }
  for (u32 i = q.tb, k = 0; i < q.te; i++) {
    while (k < v.n && ND(v.p[k].node).tb < i) k++;
    if (k < v.n && ND(v.p[k].node).tb == i) {
      if (o.k == TK_ID) bputs(&o.b, " ");
      bputs(&o.b, text[k]), i = ND(v.p[k].node).te - 1, o.k = TK_PUNCT, o.s = P_RP, k++;
      continue;
    }
    u32 c = g->u->x[i].k == TK_ID ? g->a->bind[i] : NONE;
    if (c != NONE && c < g->loc.n && g->loc.p[c]) fail(g, n, "a system macro uses a local variable");
    put_tok(g->fr, g->u, &o, i);
  }
  for (u32 i = 0; i < v.n; i++) free(text[i]);
  t.b = o.b, free(v.p), free(text);
  u32 r = q.type ? q.type : g->want;
  if (!r) fail(g, n, "the result type of this builtin is not known");
  return nat_end(g, &t, r, n);
}
static bool vector_access(Gen *g, u32 n, const char *s, Val *r) {
  Operands v = {0};
  bool ld = starts(s, "__builtin_neon_vld1q_v") || starts(s, "__builtin_neon_vld1_v");
  bool st = starts(s, "__builtin_neon_vst1q_v") || starts(s, "__builtin_neon_vst1_v");
  if (!ld && !st) return false;
  operands(g, n, false, false, &v);
  u32 p = v.n ? v.p[0].node : 0, x = v.n > 1 ? v.p[1].node : 0, pt = p ? ty_decay(g->a, ND(p).type) : 0;
  u32 vt = ty_unq(g->a, ld ? ND(n).type : x ? ND(x).type : 0);
  bool ok = v.n == (ld ? 1 : 2) && TY(pt).k == TY_PTR && TY(vt).k == TY_VECTOR && TY(TY(vt).base).size == TY(TY(pt).base).size;
  free(v.p);
  if (!ok) return false;
  Val a = ev(g, p);
  Lval l = {a.v, vt, (u32)TY(TY(vt).base).size, 0, 0};
  *r = (Val){0, TY_VOID};
  if (ld) *r = load(g, l, n);
  else store(g, l, ev(g, x), n);
  return true;
}
static bool special(Gen *g, u32 n, Val *r) {
  Node q = ND(n);
  const char *s = callee(g->a, n);
  bool sys = q.tb < g->u->exp->n && g->u->x[q.tb].f & F_SYS && (q.op == E_STMT || q.op == E_CALL || q.op == E_PAREN || q.op == E_CAST);
  if (s && target_builtin(s) && !sys) return *r = render(g, n, target_flags(s), true), true;
  if (!sys) return false;
  VecU t = {0};
  if (!target_find(g->a, n, &t)) return free(t.p), false;
  u16 fl = IF_PURE;
  for (u32 i = 0; i < t.n; i++) fl = flags_min(fl, target_flags(callee(g->a, t.p[i])));
  bool one = t.n == 1 && vector_access(g, n, callee(g->a, t.p[0]), r);
  if (!one) *r = render(g, n, fl, false);
  return free(t.p), true;
}

static bool float_like(const Ast *a, u32 t) {
  const Type *y = a->ty.p + t;
  if (y->k == TY_VECTOR) return float_like(a, y->base);
  return y->k == TY_FLOAT || y->k == TY_DOUBLE || y->k == TY_LDOUBLE || y->k == TY_FLOAT16;
}
static bool contracts(Gen *g, u32 n, u32 t, u32 *mul, bool *neg) {
  n = cf_strip(g->a, n), *neg = false;
  if (ND(n).op == E_NEG) *neg = true, n = cf_strip(g->a, ND(n).a);
  *mul = n;
  return ND(n).op == E_MUL && ty_unq(g->a, ND(n).type) == t;
}
static void side(Gen *g, u32 n, u32 t, bool mul, bool neg, Val *v, u32 *nv, Buf *s) {
  if (mul) {
    v[*nv] = evc(g, ND(n).a, t), v[*nv + 1] = evc(g, ND(n).b, t);
    bprintf(s, neg ? "-(%%%u * %%%u)" : "%%%u * %%%u", *nv, *nv + 1), *nv += 2;
  } else v[*nv] = evc(g, n, t), bprintf(s, "%%%u", *nv), *nv += 1;
}
static bool fused(Gen *g, int op, u32 l, const Lval *lhs, u32 r, u32 t, u32 node, Val *out) {
  u32 ml = l, mr = r, n = lhs ? 1 : 0;
  bool nl = false, nr = false, a, b;
  t = ty_unq(g->a, t);
  if (!g->fr->fma || !float_like(g->a, t)) return false;
  a = !lhs && contracts(g, l, t, &ml, &nl), b = contracts(g, r, t, &mr, &nr);
  if (!a && !b) return false;
  Val v[4];
  Buf s = {0}, w = {0};
  if (!lhs) side(g, a ? ml : l, t, a, nl, v, &n, &s);
  else bputs(&s, "%0");
  side(g, b ? mr : r, t, b, nr, v, &n, &w);
  if (lhs) v[0] = load(g, *lhs, node);
  bprintf(&s, " %c %.*s", op == E_ADD ? '+' : '-', (int)w.n, w.p);
  vpush(s, 0);
  *out = nat_pure(g, t, node, s.p, v, n);
  free(s.p), free(w.p);
  return true;
}

static u32 against_zero(Gen *g, u32 n);
static bool same_text(Gen *g, u32 n, Val *r);
static Val binary(Gen *g, u32 n) {
  Ast *a = g->a;
  Node q = ND(n);
  u32 lt = ty_decay(a, ND(q.a).type), rt = ty_decay(a, ND(q.b).type);
  bool lp = TY(lt).k == TY_PTR, rp = TY(rt).k == TY_PTR;
  Val x, y;
  if (q.op == E_ADD && (lp || rp)) {
    if (lp) x = ev(g, q.a), y.v = scaled(g, q.b, step_of(g, lt, n));
    else y.v = scaled(g, q.a, step_of(g, rt, n)), x = ev(g, q.b);
    return (Val){padd(g, x.v, y.v), ty_unq(a, lp ? lt : rt)};
  }
  if (q.op == E_SUB && lp) {
    x = ev(g, q.a);
    u32 step = step_of(g, lt, n);
    u64 size = 3, k;
    if (!rp) {
      u32 d = scaled(g, q.b, step);
      d = is_con(g, d, &k) ? con(g, T_I64, 0 - k) : un(g, OP_NEG, T_I64, d);
      return (Val){padd(g, x.v, d), ty_unq(a, lt)};
    }
    y = ev(g, q.b);
    u32 d = bin(g, OP_SUB, T_I64, un(g, OP_P2I, T_I64, x.v), un(g, OP_P2I, T_I64, y.v));
    if (!is_con(g, step, &size) || size & (size - 1)) d = bin(g, OP_SDIV, T_I64, d, step);
    else if (size > 1) d = bin(g, OP_ASHR, T_I64, d, con(g, T_I64, (u64)__builtin_ctzll(size)));
    return (Val){d, TY_LONG};
  }
  if ((q.op == E_ADD || q.op == E_SUB) && fused(g, q.op, q.a, NULL, q.b, q.type, n, &x)) return x;
  u32 zero = against_zero(g, n);
  if (zero && same_text(g, zero, &x))
    return q.op == E_EQ ? x : (Val){emit(g, (Ins){.op = OP_EQ, .ty = T_I32, .a = x.v, .b = con(g, T_I32, 0)}), TY_INT};
  x = ev(g, q.a);
  if (ty_int(a, x.t)) x = cv(g, x, cf_val(a, q.a), q.a);
  y = ev(g, q.b);
  if (ty_int(a, y.t)) y = cv(g, y, cf_val(a, q.b), q.b);
  return q.op >= E_LT && q.op <= E_NE ? compare(g, q.op, x, y, n) : arith(g, q.op, x, y, q.type, n);
}

static Val atomic_rmw(Gen *g, Lval l, int op, Val y, u32 vt, bool post, u32 node) {
  static const char *const text[] = {"*", "/", "%", "+", "-", "<<", ">>", "", "", "", "", "", "", "&", "^", "|"};
  Nat n = {0};
  u32 t = ty_unq(g->a, l.t), p = nat_ref(g, &n, l.a, node);
  bool ptr = TY(t).k == TY_PTR;
  const char *s = ptr ? "char *" : spell(g, node, t), *w = ptr ? s : spell(g, node, vt);
  bprintf(&n.b, "({ %s *q = (%s *)$%u; %s o = __atomic_load_n(q, 5); %s n; do n = (%s)((%s)o %s ", s, s, p, s, s, s, w,
          text[op - E_MUL]);
  if (ptr) y = (Val){bin(g, OP_MUL, T_I64, cv(g, y, TY_LONG, node).v, step_of(g, t, node)), TY_LONG};
  nat_arg(g, &n, y, node);
  bprintf(&n.b, "); while (!__atomic_compare_exchange_n(q, &o, n, 0, 5, 5)); %s; })", post ? "o" : "n");
  return cv(g, nat_end(g, &n, ptr ? ty_ptr(g->a, TY_CHAR) : t, node), t, node);
}
static Val update(Gen *g, Lval l, int op, Val y, bool post, u32 node) {
  Ast *a = g->a;
  u32 t = ty_unq(a, l.t), lt = l.w && l.w < 32 ? TY_INT : t;
  bool ptr = TY(t).k == TY_PTR;
  u32 w = ptr || TY(t).k == TY_VECTOR ? t : op == E_SHL || op == E_SHR ? ty_promote(a, lt) : ty_usual(a, lt, y.t);
  if (TY(l.t).q & Q_ATOMIC) return atomic_rmw(g, l, op, y, w, post, node);
  Val x = load(g, l, node), r;
  if (ptr) {
    y = cv(g, y, ty_signed(a, y.t) ? TY_LONG : TY_ULONG, node);
    u32 d = bin(g, OP_MUL, T_I64, y.v, step_of(g, t, node));
    r = (Val){padd(g, x.v, op == E_SUB ? un(g, OP_NEG, T_I64, d) : d), t};
  } else r = arith(g, op, x, y, w, node);
  r = store(g, l, r, node);
  return post ? x : r;
}

static Val choose(Gen *g, u32 n) {
  Ast *a = g->a;
  Node q = ND(n);
  u32 t = ty_unq(a, q.type);
  bool agg = is_agg(a, t), none = TY(t).k == TY_VOID;
  Val c = {0};
  i64 k;
  if (!t && q.b) t = ty_unq(a, ty_decay(a, ND(q.b).type)), agg = is_agg(a, t);
  if (!t) fail(g, n, "the type of this expression is not known");
  if (TY(ND(q.a).type).k == TY_VECTOR) {
    Val x[3] = {ev(g, q.a)};
    x[1] = q.b ? ev(g, q.b) : x[0], x[2] = ev(g, q.c);
    return nat_pure(g, t, n, "%0 ? %1 : %2", x, 3);
  }
  if (cf_const(a, q.a, &k)) return evc(g, !k ? q.c : q.b ? q.b : q.a, t);
  u32 yes = block(g), no = block(g), out = block(g);
  Lval s = {0};
  if (agg) s = (Lval){slot(g, 8, 8), ty_ptr(a, TY_VOID), 8, 0, 0};
  else if (!none) s = (Lval){slot(g, TY(t).size, TY(t).align), t, align_of(g, t), 0, 0};
  if (q.b) cond(g, q.a, yes, no, 0);
  else c = ev(g, q.a), branch(g, truth(g, c, n).v, yes, no, 0);
  for (u32 i = 0; i < 2; i++) {
    g->bb = i ? no : yes;
    Val x = i ? evc(g, q.c, t) : q.b ? evc(g, q.b, t) : cv(g, c, t, n);
    if (!none) store(g, s, agg ? (Val){x.v, s.t} : x, n);
    jump(g, out);
  }
  g->bb = out;
  return none ? (Val){0, t} : (Val){load(g, s, n).v, t};
}
static u64 digest(const char *s, u64 len, u64 n, u64 k, bool text) {
  u64 h = k, w = 0;
  bool live = true;
  for (u64 i = 0; i < n; i++) {
    u64 c = live && i < len ? (u8)s[i] : 0;
    if (!c && text) live = false;
    w = w << 8 | c;
    if (i % 8 == 7) h = (h ^ w) * k, h ^= h >> 32, w = 0;
  }
  h = (h ^ w) * k;
  return h ^ h >> 29;
}
static bool outside(const Gen *g, u32 c) { return SY(c).link == LK_EXTERNAL && !name_at(g->fr, SY(c).name)->tu; }
static bool same_text(Gen *g, u32 n, Val *r) {
  Ast *a = g->a;
  n = cf_strip(a, n);
  const char *s = callee(a, n);
  if (!s || !g->fr->libc || g->u->libc) return false;
  bool text = !strcmp(s, "strcmp"), some = !strcmp(s, "strncmp"), bytes = !strcmp(s, "memcmp");
  u32 f = ND(cf_strip(a, ND(n).a)).sym, x = ND(n).b, y = x ? ND(x).next : 0, z = y ? ND(y).next : 0;
  if ((!text && !some && !bytes) || f == NONE || !outside(g, f) || !y || (text ? z : !z || ND(z).next)) return false;
  u32 lit = cf_strip(a, y), other = x;
  if (ND(lit).op != E_STR) lit = cf_strip(a, x), other = y;
  i64 k = 0;
  if (ND(lit).op != E_STR || TY(TY(ND(lit).type).base).size != 1 || (z && (!cf_const(a, z, &k) || k < 0))) return false;
  const char *t = istr(ND(lit).a);
  u64 size = ND(lit).v, len = bytes ? size : strnlen(t, size) + 1, count = text ? len : bytes ? (u64)k : MIN((u64)k, len);
  if (len > size || count > len || count < 4 || count > 256) return false;
  Tu *l = g->fr->tu.p[g->fr->libc - 1];
  u32 c = top_of(l, "secrec_digest"), pt = ty_ptr(a, TY_VOID);
  if (c == NONE) return false;
  *flag_at(l, c) |= CF_USED;
  u64 key = rng(&g->fr->rng) | 1;
  u32 arg[4] = {evc(g, other, pt).v, con(g, T_I64, count), con(g, T_I64, key), con(g, T_I32, !bytes)};
  u32 sym = sym_of(g->fr, l, c);
  Ins i = {.op = OP_CALL, .ty = T_I64, .sym = sym, .sig = g->m->sym.p[sym].sig, .list = ir_list(g->f, arg, 4), .nlist = 4};
  i.ct = g->m->sig.p[i.sig].ret.ct;
  u32 h = emit(g, i);
  *r = (Val){emit(g, (Ins){.op = OP_EQ, .ty = T_I32, .a = h, .b = con(g, T_I64, digest(t, size, count, key, !bytes))}), TY_INT};
  return true;
}
static u32 against_zero(Gen *g, u32 n) {
  const Node q = ND(n);
  i64 k;
  if (q.op != E_EQ && q.op != E_NE) return 0;
  if (cf_const(g->a, q.b, &k) && !k) return q.a;
  return cf_const(g->a, q.a, &k) && !k ? q.b : 0;
}

static Val logic(Gen *g, u32 n) {
  u32 yes = block(g), no = block(g), out = block(g);
  Lval s = {slot(g, 4, 4), TY_INT, 4, 0, 0};
  cond(g, n, yes, no, 0);
  g->bb = yes, store(g, s, (Val){con(g, T_I32, 1), TY_INT}, n), jump(g, out);
  g->bb = no, store(g, s, (Val){con(g, T_I32, 0), TY_INT}, n), jump(g, out);
  g->bb = out;
  return load(g, s, n);
}
static void cond(Gen *g, u32 n, u32 yes, u32 no, u32 flags) {
  Ast *a = g->a;
  i64 k;
  n = cf_strip(a, n);
  Node q = ND(n);
  g->line = g->u->x[q.tb].line;
  if (cf_const(a, n, &k) && !cf_effect(a, n)) {
    jump(g, k ? yes : no);
    return;
  }
  bool vec = TY(q.type).k == TY_VECTOR;
  if (q.op == E_NOT && !vec) {
    u32 f = flags & IF_LIKELY ? IF_UNLIKELY : flags & IF_UNLIKELY ? IF_LIKELY : 0;
    cond(g, q.a, no, yes, f);
    return;
  }
  Val same;
  u32 zero = against_zero(g, n);
  if (same_text(g, zero ? zero : n, &same)) {
    bool eq = q.op == E_EQ;
    branch(g, same.v, eq ? yes : no, eq ? no : yes, 0);
    return;
  }
  if ((q.op == E_LAND || q.op == E_LOR) && !vec) {
    u32 mid = block(g);
    if (q.op == E_LAND) cond(g, q.a, mid, no, flags & IF_LIKELY);
    else cond(g, q.a, yes, mid, flags & IF_UNLIKELY);
    g->bb = mid;
    cond(g, q.b, yes, no, flags);
    return;
  }
  const char *s = callee(a, n);
  if (s && starts(s, "__builtin_expect") && q.b && ND(q.b).next && cf_const(a, ND(q.b).next, &k)) {
    cond(g, q.b, yes, no, k ? IF_LIKELY : IF_UNLIKELY);
    return;
  }
  branch(g, truth(g, ev(g, n), n).v, yes, no, flags);
}

static Val number(Gen *g, u32 n) {
  Node q = ND(n);
  u32 t = ty_unq(g->a, q.type);
  u8 ty = ty_of(g->a, t);
  const char *s = istr(g->u->x[q.tb].s);
  if (is_flt(ty)) return (Val){fcon(g, ty, ty == T_F32 ? strtof(s, NULL) : strtod(s, NULL)), t};
  if (ty == T_PTR) return (Val){emit(g, (Ins){.op = OP_CONST, .ty = T_PTR, .imm = q.v}), t};
  if (ty == T_NAT) return nat_pure(g, t, n, s, NULL, 0);
  return (Val){con(g, ty, q.v), t};
}
static Val statements(Gen *g, u32 body, u32 t) {
  u32 last = 0;
  for (u32 s = ND(body).a; s; s = ND(s).next) last = s;
  for (u32 s = ND(body).a; s; s = ND(s).next) if (s != last) stmt(g, s);
  while (last && ND(last).op == S_LABEL) {
    u32 b = g->loc.p[ND(last).sym];
    jump(g, b), g->bb = b, last = ND(last).b;
  }
  if (last && ND(last).op == S_EXPR && ND(last).a) {
    Val x = ev(g, ND(last).a);
    return TY(t).k == TY_VOID ? (Val){0, t} : x;
  }
  if (last) stmt(g, last);
  return (Val){0, TY_VOID};
}
static Val assign(Gen *g, u32 n) {
  static const u8 ops[] = {E_MUL, E_DIV, E_MOD, E_ADD, E_SUB, E_SHL, E_SHR, E_AND, E_XOR, E_OR};
  Ast *a = g->a;
  Node q = ND(n);
  u32 lt = ty_unq(a, ND(q.a).type), mul;
  bool neg;
  if (q.op == E_ASSIGN) {
    Val x = evc(g, q.b, lt);
    return store(g, lv(g, q.a), x, n);
  }
  u8 o = ops[q.op - E_MULA];
  if ((o == E_ADD || o == E_SUB) && g->fr->fma && float_like(a, lt) && !(TY(ND(q.a).type).q & Q_ATOMIC) &&
      contracts(g, q.b, lt, &mul, &neg)) {
    Lval l = lv(g, q.a);
    Val r;
    fused(g, o, 0, &l, q.b, lt, n, &r);
    return store(g, l, r, n);
  }
  Val x = ev(g, q.b);
  if (ty_int(a, x.t)) x = cv(g, x, cf_val(a, q.b), n);
  return update(g, lv(g, q.a), o, x, false, n);
}
static u32 va_address(Gen *g, u32 n) {
  Lval l = lv(g, n);
  const Type *y = &TY(ND(n).type);
  return y->k == TY_PTR && TY(y->base).k == TY_UNKNOWN ? load(g, l, n).v : l.a;
}
static Val ev(Gen *g, u32 n) {
  Ast *a = g->a;
  Node q = ND(n);
  i64 k;
  Val x;
  u32 t = ty_unq(a, q.type);
  if (q.tb < g->u->exp->n) g->line = g->u->x[q.tb].line;
  if (q.op != E_NUM && t && ty_int(a, t) && !cf_effect(a, n) && cf_const(a, n, &k)) {
    if (ty_of(a, t) == T_I128) return cv(g, (Val){con(g, T_I64, (u64)k), ty_signed(a, t) ? TY_LONG : TY_ULONG}, t, n);
    return (Val){con(g, ty_of(a, t), (u64)k), t};
  }
  if (special(g, n, &x)) return x;
  switch (q.op) {
  case E_NUM: return number(g, n);
  case E_PAREN: return ev(g, q.a);
  case E_GENERIC:
    if (!q.c) fail(g, n, "_Generic selects nothing");
    return ev(g, q.c);
  case E_ID: case E_STR: case E_DEREF: case E_INDEX: case E_DOT: case E_ARROW: case E_COMPOUND: return load(g, lv(g, n), n);
  case E_CALL: return call(g, n);
  case E_ADDR: {
    Lval l = lv(g, q.a);
    if (l.w) fail(g, n, "the address of a bit-field is taken");
    return (Val){l.a, t};
  }
  case E_POSTINC: case E_POSTDEC: case E_PREINC: case E_PREDEC: {
    bool inc = q.op == E_POSTINC || q.op == E_PREINC, post = q.op == E_POSTINC || q.op == E_POSTDEC;
    return update(g, lv(g, q.a), inc ? E_ADD : E_SUB, (Val){con(g, T_I32, 1), TY_INT}, post, n);
  }
  case E_PLUS: return evc(g, q.a, t);
  case E_NEG: case E_COMPL:
    x = cv(g, ev(g, q.a), t, n);
    if (ty_of(a, t) == T_NAT) return nat_pure(g, t, n, q.op == E_NEG ? "-%0" : "~%0", &x, 1);
    if (is_flt(ty_of(a, t))) return (Val){un(g, OP_FNEG, ty_of(a, t), x.v), t};
    return (Val){un(g, q.op == E_NEG ? OP_NEG : OP_NOT, ty_of(a, t), x.v), t};
  case E_NOT:
    if (same_text(g, q.a, &x)) return x;
    x = ev(g, q.a);
    if (TY(x.t).k == TY_VECTOR) return nat_pure(g, t, n, "!%0", &x, 1);
    x = truth(g, x, n);
    return (Val){emit(g, (Ins){.op = OP_EQ, .ty = T_I32, .a = x.v, .b = con(g, T_I32, 0)}), TY_INT};
  case E_SIZEOF: case E_ALIGNOF: case E_OFFSETOF:
    if (q.v == ~0ull && q.op == E_SIZEOF) return (Val){extent(g, ND(q.b ? q.b : cf_strip(a, q.a)).type, n), t};
    if (q.v == ~0ull) fail(g, n, "this size is not constant");
    return (Val){con(g, T_I64, q.v), t};
  case E_CAST:
    if (TY(t).k == TY_UNION && !is_agg(a, ND(q.a).type)) {
      x = ev(g, q.a);
      Lval l = {slot(g, TY(t).size, TY(t).align), x.t, align_of(g, t), 0, 0};
      store(g, l, x, n);
      return (Val){l.a, t};
    }
    return evc(g, q.a, t);
  case E_LAND: case E_LOR:
    if (TY(q.type).k != TY_VECTOR) return logic(g, n);
    x = ev(g, q.a);
    return nat_pure(g, t, n, q.op == E_LAND ? "%0 && %1" : "%0 || %1", (Val[]){x, ev(g, q.b)}, 2);
  case E_COND: return choose(g, n);
  case E_COMMA: discard(g, q.a); return ev(g, q.b);
  case E_STMT: return statements(g, q.a, t);
  case E_VAARG:
    x = (Val){va_address(g, q.a), ty_ptr(a, TY_VOID)};
    return nat_fill(g, t, n, 0, xfmt("__builtin_va_arg(*(__builtin_va_list *)%%0, %s)", spell(g, n, t)), &x, 1);
  case E_LABELADDR:
    for (u32 i = 0; i < g->labels.n; i++)
      if (g->labels.p[i] == q.sym) return (Val){emit(g, (Ins){.op = OP_CONST, .ty = T_PTR, .imm = i + 1}), t};
    fail(g, n, "the address of an unknown label is taken");
  case E_OPAQUE: {
    u32 w = g->u->x[q.tb].s;
    if (!q.a || !t) break;
    x = ev(g, q.a);
    if (w == K___real__ || w == K___imag__) {
      if (TY(x.t).k == TY_COMPLEX) return nat_pure(g, t, n, w == K___real__ ? "__real__ %0" : "__imag__ %0", &x, 1);
      return cv(g, w == K___real__ ? x : (Val){con(g, T_I32, 0), TY_INT}, t, n);
    }
    if (w == K___builtin_convertvector)
      return nat_pure(g, t, n, xfmt("__builtin_convertvector(%%0, %s)", spell(g, n, t)), &x, 1);
    if (w == K___builtin_bit_cast) return load(g, (Lval){spill(g, x, n).a, t, 1, 0, 0}, n);
  }
  }
  if (q.op >= E_MUL && q.op <= E_OR) return binary(g, n);
  if (q.op >= E_ASSIGN && q.op <= E_ORA) return assign(g, n);
  if (q.op == E_OPAQUE && q.a && starts(istr(g->u->x[q.tb].s), "__")) {
    const char *s = istr(g->u->x[q.tb].s);
    x = ev(g, q.a);
    if (starts(s, "__real") || starts(s, "__imag"))
      return nat_pure(g, ty_unq(a, t ? t : TY(x.t).k == TY_COMPLEX ? TY(x.t).base : x.t), n, xfmt("%s %%0", s), &x, 1);
  }
  if (q.op == E_OPAQUE && t && g->u->x[q.tb].k == TK_NUM && q.te == q.tb + 1) return nat_pure(g, ty_unq(a, t), n, istr(g->u->x[q.tb].s), NULL, 0);
  fail(g, n, "this expression is not supported");
}

static u32 nodes(const Ast *a, u32 n, VecU *out) {
  for (; n; n = a->nd.p[n].next) vpush(*out, n);
  return out->n;
}
static bool vectorial(const Ast *a, u32 t) {
  u32 n, mem;
  return a->ty.p[t].k == TY_VECTOR || a->ty.p[t].k == TY_FLOAT16 || many(a, t, &n, &mem);
}
static bool impure(Tu *u, u32 n, u16 *fl);
static u16 sys_flags(Tu *u, u32 c) {
  const Ast *a = u->a;
  zero_to(&u->pure, c + 1);
  if (u->pure.p[c]) return (u16)(u->pure.p[c] - 1);
  u->pure.p[c] = 1;
  const CSym *y = a->sy.p + c;
  const Type *f = a->ty.p + y->type;
  u16 fl = IF_PURE;
  for (u32 i = 0; i < f->npar; i++) {
    const Type *p = a->ty.p + a->list.p[f->par + i];
    if (p->k == TY_PTR) fl = flags_min(fl, a->ty.p[p->base].q & Q_CONST ? IF_READS : 0);
  }
  if (a->ty.p[f->base].k == TY_VOID || y->node == NONE || impure(u, y->node, &fl)) fl = 0;
  return u->pure.p[c] = fl + 1u, fl;
}
static bool impure(Tu *u, u32 n, u16 *fl) {
  const Ast *a = u->a;
  const char *s = callee(a, n);
  VecU k = {0};
  bool bad = a->nd.p[n].op == S_ASM || a->nd.p[n].op == E_OPAQUE;
  if (s) {
    u32 c = a->nd.p[cf_strip(a, a->nd.p[n].a)].sym;
    if (target_builtin(s)) *fl = flags_min(*fl, target_flags(s));
    else if (c != NONE && a->sy.p[c].node != NONE) *fl = flags_min(*fl, sys_flags(u, c));
    else if (!(a->nd.p[n].flags & 1)) bad = true;
  } else if (a->nd.p[n].op == E_CALL) bad = true;
  kids(a, n, &k);
  for (u32 i = 0; i < k.n && !bad; i++) bad = impure(u, k.p[i], fl);
  free(k.p);
  return bad || !*fl;
}
static bool sys_native(Gen *g, u32 c, const VecU *arg, u32 node, Val *r) {
  Ast *a = g->a;
  const CSym y = SY(c);
  if (y.node == NONE || !(y.flags & SF_DEFINED) || from_user(g->fr, g->u, y.tok)) return false;
  const Type f = TY(y.type);
  bool vec = vectorial(a, f.base);
  for (u32 i = 0; i < f.npar; i++) vec |= vectorial(a, a->list.p[f.par + i]);
  if (!vec || arg->n != f.npar) return false;
  const char *s = istr(y.name);
  bool x86 = starts(s, "_mm"), si = x86 && (strstr(s, "_si") || strstr(s, "_ps") || strstr(s, "_pd"));
  bool ld = (si && (strstr(s, "_load_") || strstr(s, "_loadu_"))) || ((starts(s, "vld1q_") || starts(s, "vld1_")) && f.npar == 1);
  bool st = (si && (strstr(s, "_store_") || strstr(s, "_storeu_"))) || starts(s, "vst1q_") || starts(s, "vst1_");
  if (st && (f.npar != 2 || TY(a->list.p[f.par + 1]).k != TY_VECTOR)) st = false;
  if (ld && (TY(f.base).k != TY_VECTOR || strstr(s, "_dup") || strstr(s, "_lane"))) ld = false;
  if (ld || st) {
    Val p = ev(g, arg->p[0]);
    u32 vt = ty_unq(a, ld ? f.base : a->list.p[f.par + 1]);
    Lval l = {p.v, vt, x86 ? strstr(s, "u_") ? 1 : (u32)TY(vt).size : (u32)TY(TY(vt).base).size, 0, 0};
    *r = (Val){0, TY_VOID};
    if (ld) *r = load(g, l, node);
    else store(g, l, evc(g, arg->p[1], vt), node);
    return true;
  }
  Val v[10];
  Nat t = {.flags = sys_flags(g->u, c)};
  if (arg->n > 10) return false;
  for (u32 i = 0; i < arg->n; i++) v[i] = evc(g, arg->p[i], a->list.p[f.par + i]);
  bprintf(&t.b, "(%s)(", csym_name(g->fr, g->u, c));
  for (u32 i = 0; i < arg->n; i++) bputs(&t.b, i ? ", " : ""), nat_arg(g, &t, v[i], arg->p[i]);
  bputs(&t.b, ")");
  *r = nat_end(g, &t, ty_unq(a, f.base), node);
  return true;
}

static Val invoke(Gen *g, u32 fn_type, u32 target, u32 sym, const VecU *arg, u32 node, bool noret) {
  Ast *a = g->a;
  const Type f = TY(fn_type);
  VecU list = {0};
  Sig s = {.narg = MAX(f.npar, f.oldstyle ? arg->n : f.npar), .variadic = f.variadic};
  s.arg = slots_new(s.narg), s.ret = slot_of(g->fr, g->u, f.base);
  if (arg->n < f.npar) fail(g, node, "too few arguments");
  for (u32 i = 0; i < arg->n; i++) {
    u32 k = arg->p[i], t;
    Val x;
    if (i < f.npar) t = ty_unq(a, a->list.p[f.par + i]), x = evc(g, k, t);
    else {
      x = ev(g, k), t = x.t;
      if (ty_int(a, t)) x = cv(g, x, cf_val(a, k), k), t = ty_unq(a, ty_promote(a, x.t));
      else if (TY(t).k == TY_FLOAT) t = TY_DOUBLE;
      x = cv(g, x, t, k);
      if (is_agg(a, t) && i >= s.narg) x.v = nat_load(g, x.v, t, align_of(g, t), k);
      if (ty_of(a, t) == T_VOID) fail(g, k, "a void value is used");
    }
    if (i < s.narg) need_ct(g, k, t), s.arg[i] = slot_of(g->fr, g->u, t);
    vpush(list, x.v);
  }
  u32 rt = ty_unq(a, f.base);
  bool agg = is_agg(a, rt);
  if (agg || ty_of(a, rt)) need_ct(g, node, rt), s.ret = slot_of(g->fr, g->u, rt);
  Ins i = {.op = sym == NONE ? OP_ICALL : OP_CALL, .a = target, .sym = sym == NONE ? 0 : sym, .sig = sig_add(g->m, s)};
  if (agg) i.c = slot(g, TY(rt).size, TY(rt).align);
  else i.ty = s.ret.ty, i.ct = s.ret.ct;
  i.list = ir_list(g->f, list.p, list.n), i.nlist = list.n;
  if (noret) i.flags = IF_NORETURN;
  free(list.p);
  u32 v = emit(g, i);
  if (noret) end(g, (Ins){.op = OP_UNREACHABLE});
  return (Val){agg ? i.c : i.ty ? v : 0, rt};
}

static Val memory(Gen *g, bool set, const VecU *arg, u64 size) {
  u32 p = ty_ptr(g->a, TY_VOID);
  Val d = evc(g, arg->p[0], p), s = {0};
  u64 k;
  if (set) {
    s = cv(g, ev(g, arg->p[1]), TY_UCHAR, arg->p[1]);
    if (is_con(g, s.v, &k)) emit(g, (Ins){.op = OP_MSET, .a = d.v, .imm = size, .hi = k, .align = 1});
    else {
      u32 v = bin(g, OP_MUL, T_I64, cv(g, s, TY_ULONG, 0).v, con(g, T_I64, 0x0101010101010101ull));
      for (u32 at = 0, n; at < size; at += n) {
        u8 ty = piece((u32)size - at, &n);
        u32 x = n == 8 ? v : un(g, OP_TRUNC, ty, v);
        emit(g, (Ins){.op = OP_STORE, .a = pconst(g, d.v, at), .b = x, .align = 1});
      }
    }
    return d;
  }
  s = evc(g, arg->p[1], p);
  if (size == 1 || size == 2 || size == 4 || size == 8) {
    u32 n;
    u8 ty = piece((u32)size, &n);
    u32 v = emit(g, (Ins){.op = OP_LOAD, .ty = ty, .a = s.v, .align = 1});
    emit(g, (Ins){.op = OP_STORE, .a = d.v, .b = v, .align = 1});
  } else copy(g, d.v, s.v, size, 1, 0);
  return d;
}

static Val direct(Gen *g, u32 c, const VecU *arg, u32 node) {
  static const char *const never[] = {"exit", "abort", "_exit", "_Exit", "longjmp", "siglongjmp", "_longjmp", "quick_exit"};
  static const char *const math[] = {"fabs", "fabsf", "floor", "floorf", "ceil", "ceilf", "trunc", "truncf", "fmin", "fminf",
    "fmax", "fmaxf", "copysign", "copysignf", "fma", "fmaf", "sqrt", "sqrtf", "abs", "labs", "llabs"};
  Ast *a = g->a;
  const CSym y = SY(c);
  const char *s = istr(y.name);
  bool outside = y.link == LK_EXTERNAL && !name_at(g->fr, y.name)->tu;
  i64 k;
  Val r;
  if (sys_native(g, c, arg, node, &r)) return r;
  if (outside) {
    bool cpy = !strcmp(s, "memcpy"), mv = !strcmp(s, "memmove"), set = !strcmp(s, "memset");
    if ((cpy || mv || set) && arg->n == 3 && cf_const(a, arg->p[2], &k) && k >= 0) {
      bool whole = k == 1 || k == 2 || k == 4 || k == 8 || !k;
      if (cpy || (mv && whole) || (set && (k <= 64 || cf_const(a, arg->p[1], &(i64){0}))))
        return memory(g, set, arg, (u64)k);
    }
    if (!strcmp(s, "strlen") && arg->n == 1) {
      const Node *q = &ND(cf_strip(a, arg->p[0]));
      if (q->op == E_STR && TY(TY(q->type).base).size == 1) return (Val){con(g, T_I64, strlen(istr(q->a))), TY_ULONG};
    }
    for (u32 i = 0; i < LEN(math); i++)
      if (!strcmp(s, math[i]) && arg->n == TY(y.type).npar) {
        Val v[3];
        for (u32 j = 0; j < arg->n; j++) v[j] = evc(g, arg->p[j], a->list.p[TY(y.type).par + j]);
        return nat_pure(g, ty_unq(a, TY(y.type).base), node, xfmt("__builtin_%s(%%0%s%s)", s, arg->n > 1 ? ", %1" : "",
                                                                  arg->n > 2 ? ", %2" : ""), v, arg->n);
      }
  }
  bool noret = y.flags & SF_NORETURN;
  for (u32 i = 0; i < LEN(never) && outside; i++) noret |= !strcmp(s, never[i]);
  u32 sym = NONE;
  if (outside && g->fr->libc && !g->u->libc) {
    Tu *l = g->fr->tu.p[g->fr->libc - 1];
    u32 z = top_of(l, xfmt("secrec_%s", s));
    if (z != NONE) sym = sym_of(g->fr, l, z), *flag_at(l, z) |= CF_USED;
  }
  if (sym == NONE) sym = sym_of(g->fr, g->u, c);
  u32 ft = y.type;
  if (TY(ft).k != TY_FUNC) fail(g, node, "this is not a function");
  return invoke(g, ft, 0, sym, arg, node, noret);
}

static Val atomic(Gen *g, const char *s, const VecU *arg, u32 node) {
  static const struct { const char *from, *to; } map[] = {{"load", "load_n"}, {"store", "store_n"}, {"exchange", "exchange_n"},
    {"compare_exchange_strong", "compare_exchange_n"}, {"compare_exchange_weak", "compare_exchange_n"}};
  Ast *a = g->a;
  bool c11 = starts(s, "__c11_atomic_"), cas = c11 && starts(s + 13, "compare_exchange_");
  const char *op = c11 ? s + 13 : s, *name = s;
  u32 t = ty_unq(a, ND(node).type), pt = arg->n ? ty_decay(a, ND(arg->p[0]).type) : 0, el = TY(pt).k == TY_PTR ? ty_unq(a, TY(pt).base) : 0;
  Nat n = {0};
  if (c11) {
    name = xfmt("__atomic_%s", op);
    for (u32 i = 0; i < LEN(map); i++) if (!strcmp(op, map[i].from)) name = xfmt("__atomic_%s", map[i].to);
    if (!strcmp(op, "init") || (!strcmp(op, "store") && is_agg(a, el))) {
      Val p = ev(g, arg->p[0]), x = evc(g, arg->p[1], el);
      return store(g, (Lval){p.v, !strcmp(op, "init") ? el : ty_qual(a, el, Q_ATOMIC), align_of(g, el), 0, 0}, x, node), (Val){0, TY_VOID};
    }
    if (!strcmp(op, "load") && is_agg(a, el)) return load(g, (Lval){ev(g, arg->p[0]).v, ty_qual(a, el, Q_ATOMIC), align_of(g, el), 0, 0}, node);
    if (starts(op, "fetch") || !strcmp(op, "load") || !strcmp(op, "exchange")) t = el;
  }
  Val v[10];
  if (arg->n > 9) fail(g, node, "too many arguments");
  for (u32 i = 0; i < arg->n; i++) {
    v[i] = ev(g, arg->p[i]);
    bool value = c11 && el && ((cas && i == 2) || (!cas && i == 1 && (starts(op, "fetch") || !strcmp(op, "store") || !strcmp(op, "exchange"))));
    if (value && TY(el).k == TY_PTR && starts(op, "fetch"))
      v[i] = (Val){bin(g, OP_MUL, T_I64, cv(g, v[i], TY_LONG, node).v, step_of(g, el, node)), TY_LONG};
    else if (value) v[i] = cv(g, v[i], el, node);
  }
  bprintf(&n.b, "%s(", name);
  for (u32 i = 0; i < arg->n; i++) {
    const Type *y = &TY(v[i].t);
    if (i) bputs(&n.b, ", ");
    if (cas && i == 3) bputs(&n.b, strstr(op, "weak") ? "1, " : "0, ");
    if (y->k == TY_PTR && TY(y->base).k != TY_VOID && TY(y->base).k != TY_FUNC && TY(y->base).size)
      bprintf(&n.b, "(%s *)$%u", spell(g, node, y->base), nat_ref(g, &n, v[i].v, node));
    else nat_arg(g, &n, v[i], node);
  }
  bputs(&n.b, ")");
  return nat_end(g, &n, t, node);
}

static Val heap(Gen *g, u32 bytes, u32 node) {
  Ast *a = g->a;
  u32 p = ty_ptr(a, TY_VOID);
  if (!g->heap) g->heap = slot(g, 8, 8);
  Lval head = {g->heap, p, 8, 0, 0};
  Val x = nat_fill(g, p, node, 0, "({ void **q = __builtin_malloc(%0 + 16); if (!q) __builtin_trap(); *q = %1; q; })",
                   (Val[]){{bytes, TY_ULONG}, load(g, head, node)}, 2);
  store(g, head, x, node);
  return (Val){pconst(g, x.v, 16), p};
}

static bool builtin(Gen *g, u32 n, const char *s, VecU *arg, Val *r) {
  static const struct { const char *s; u8 at, n; } chk[] = {{"sprintf", 1, 2}, {"vsprintf", 1, 2}, {"snprintf", 2, 2}, {"vsnprintf", 2, 2},
    {"fprintf", 1, 1}, {"vfprintf", 1, 1}, {"printf", 0, 1}, {"vprintf", 0, 1}};
  Ast *a = g->a;
  Node q = ND(n);
  u32 p = ty_ptr(a, TY_VOID), v = TY_VOID;
  i64 k;
  *r = (Val){0, v};
  if (starts(s, "__atomic_") || starts(s, "__sync_") || starts(s, "__c11_atomic_")) return *r = atomic(g, s, arg, n), true;
  if (!starts(s, "__builtin_")) return false;
  const char *b = s + 10;
#define IS(x) !strcmp(b, x)
  if (starts(b, "expect")) {
    *r = evc(g, arg->p[0], TY_LONG);
    for (u32 i = 1; i < arg->n; i++) ev(g, arg->p[i]);
    return true;
  }
  if (IS("constant_p")) return *r = (Val){con(g, T_I32, cf_const(a, arg->p[0], &k)), TY_INT}, true;
  if (IS("object_size") || IS("dynamic_object_size"))
    return cf_const(a, arg->p[1], &k), *r = (Val){con(g, T_I64, k & 2 ? 0 : ~0ull), TY_ULONG}, true;
  if (IS("unreachable")) return end(g, (Ins){.op = OP_UNREACHABLE}), true;
  if (IS("trap") || IS("debugtrap") || IS("verbose_trap")) {
    nat_fill(g, v, n, IF_NORETURN, "__builtin_trap()", NULL, 0);
    return IS("debugtrap") ? (void)0 : end(g, (Ins){.op = OP_UNREACHABLE}), true;
  }
  if (IS("assume") || IS("prefetch") || IS("va_end") || IS("assume_separate_storage")) return true;
  if (IS("assume_aligned")) return *r = evc(g, arg->p[0], p), true;
  if (IS("va_start") || IS("c23_va_start") || IS("stdarg_start")) {
    if (!g->va) fail(g, n, "va_start in a function with fixed arguments");
    Val x[2] = {{va_address(g, arg->p[0]), p}, {g->va, p}};
    nat_fill(g, v, n, 0, "__builtin_va_copy(*(__builtin_va_list *)%0, *(__builtin_va_list *)%1)", x, 2);
    return true;
  }
  if (IS("va_copy")) {
    Val x[2] = {{va_address(g, arg->p[0]), p}, {va_address(g, arg->p[1]), p}};
    nat_fill(g, v, n, 0, "__builtin_va_copy(*(__builtin_va_list *)%0, *(__builtin_va_list *)%1)", x, 2);
    return true;
  }
  if (IS("alloca") || IS("alloca_with_align")) return *r = heap(g, evc(g, arg->p[0], TY_ULONG).v, n), true;
  if (IS("add_overflow") || IS("sub_overflow") || IS("mul_overflow")) {
    Val x[3] = {ev(g, arg->p[0]), ev(g, arg->p[1]), ev(g, arg->p[2])};
    u32 t = ty_unq(a, TY(x[2].t).base);
    const char *ct = spell(g, n, t);
    Val o = nat_pure(g, TY_INT, n, xfmt("({ %s r; %s(%%0, %%1, &r); })", ct, s), x, 2);
    Val w = nat_pure(g, t, n, xfmt("({ %s r; %s(%%0, %%1, &r); r; })", ct, s), x, 2);
    store(g, (Lval){x[2].v, TY(x[2].t).base, align_of(g, t), 0, 0}, w, n);
    return *r = cv(g, o, TY_BOOL, n), true;
  }
  const char *plain = b;
  u32 len = (u32)strlen(b);
  if (starts(b, "__") && len > 6 && !strcmp(b + len - 4, "_chk")) {
    plain = xfmt("%.*s", (int)len - 6, b + 2);
    u32 at = arg->n - 1, cnt = 1;
    for (u32 i = 0; i < LEN(chk); i++) if (!strcmp(plain, chk[i].s)) at = chk[i].at, cnt = chk[i].n;
    if (at + cnt > arg->n) return false;
    memmove(arg->p + at, arg->p + at + cnt, (arg->n - at - cnt) * sizeof *arg->p), arg->n -= cnt;
  }
  u32 c = top_of(g->u, plain);
  if (c != NONE && SY(c).kind == SY_FUNC && !from_user(g->fr, g->u, SY(c).tok)) return *r = direct(g, c, arg, n), true;
  u32 t = q.type ? ty_unq(a, q.type) : g->want;
  if (!t) fail(g, n, xfmt("the result type of %s is not known", s));
  Nat w = {.flags = q.flags & 1 ? IF_PURE : 0};
  if (IS("shufflevector") || IS("shuffle") || starts(b, "elementwise_") || starts(b, "reduce_")) w.flags = IF_PURE;
  bool noret = IS("abort") || IS("exit");
  Buf text = {0};
  bprintf(&text, "__builtin_%s(", plain);
  Val x[10];
  if (arg->n > 9) fail(g, n, "too many arguments");
  for (u32 i = 0; i < arg->n; i++) {
    x[i] = ev(g, arg->p[i]);
    bprintf(&text, "%s%%%u", i ? ", " : "", i);
  }
  bputs(&text, ")"), vpush(text, 0);
  *r = nat_fill(g, t, n, noret ? IF_NORETURN : w.flags, text.p, x, arg->n);
  free(text.p);
  if (noret) end(g, (Ins){.op = OP_UNREACHABLE});
  return true;
#undef IS
}

static Val query(Gen *g, u32 n, bool unlock, const VecU *arg) {
  u64 want;
  Val x;
  if (arg->n != unlock) fail(g, n, "this call takes other arguments");
  if (!unlock) {
    const char *s = guard_ok(g->m, &want);
    x = nat_fill(g, TY_ULONG, n, 0, s, NULL, 0);
    return (Val){emit(g, (Ins){.op = OP_EQ, .ty = T_I32, .a = x.v, .b = con(g, T_I64, want)}), TY_INT};
  }
  const char *id = guard_unlock(g->m, &want);
  Val p = evc(g, arg->p[0], ty_ptr(g->a, TY_VOID));
  x = nat_fill(g, TY_ULONG, n, 0, xfmt("%s((const char *)%%0)", id), &p, 1);
  Lval r = {slot(g, 4, 4), TY_INT, 4, 0, 0};
  u32 yes = block(g), no = block(g), out = block(g);
  branch(g, emit(g, (Ins){.op = OP_EQ, .ty = T_I32, .a = x.v, .b = con(g, T_I64, want)}), yes, no, 0);
  g->bb = yes, store(g, r, (Val){con(g, T_I32, UNLOCK_OK), TY_INT}, n), jump(g, out);
  g->bb = no, store(g, r, cv(g, x, TY_INT, n), n), jump(g, out);
  g->bb = out;
  return load(g, r, n);
}
static Val call(Gen *g, u32 n) {
  Ast *a = g->a;
  Node q = ND(n);
  VecU arg = {0};
  Val r;
  nodes(a, q.b, &arg);
  u32 f = cf_strip(a, q.a);
  while (ND(f).op == E_DEREF || (ND(f).op == E_ADDR && TY(ND(ND(f).a).type).k == TY_FUNC)) {
    u32 in = cf_strip(a, ND(f).a);
    if (ND(f).op == E_DEREF && TY(ty_decay(a, ND(in).type)).k == TY_PTR && TY(TY(ty_decay(a, ND(in).type)).base).k != TY_FUNC) break;
    f = in;
  }
  const char *name = ND(f).op == E_ID ? istr(g->u->x[ND(f).tb].s) : "";
  if (!strcmp(name, "secrec_ok") || !strcmp(name, "secrec_unlock")) r = query(g, n, name[7] == 'u', &arg);
  else if (ND(f).op == E_ID && ND(f).sym == NONE) {
    const char *s = istr(g->u->x[ND(f).tb].s);
    if (!builtin(g, n, s, &arg, &r)) fail(g, n, xfmt("%s is called without a declaration", s));
  } else if (ND(f).op == E_ID && SY(ND(f).sym).kind == SY_FUNC) {
    if (!builtin(g, n, istr(SY(ND(f).sym).name), &arg, &r)) r = direct(g, ND(f).sym, &arg, n);
  } else {
    Val p = ev(g, f);
    u32 ft = TY(p.t).k == TY_PTR ? TY(p.t).base : 0;
    if (TY(ft).k != TY_FUNC) fail(g, n, "this is not a function");
    r = invoke(g, ft, p.v, NONE, &arg, n, false);
  }
  free(arg.p);
  return r;
}

typedef struct { u32 t; u64 i, n, off; } Lvl;
typedef struct { Lvl l[32]; int d; } Cur;
typedef struct {
  const Ast *a;
  void *ctx;
  void (*leaf)(void *ctx, u64 off, u32 t, u32 mem, u32 node);
  void (*again)(void *ctx, u64 off, u64 stride, u64 count);
} Spread;

static bool nests(u8 k) { return k == TY_ARRAY || rec(k); }
static Lvl level_of(const Ast *a, u32 t, u64 off) {
  const Type *y = a->ty.p + t;
  u64 n = y->k == TY_ARRAY || y->k == TY_VECTOR ? y->n : y->k == TY_STRUCT ? y->npar : y->k == TY_UNION ? !!y->npar
          : y->k == TY_COMPLEX ? 2 : 1;
  return (Lvl){t, 0, n, off};
}
static u32 under_level(const Ast *a, Lvl *l, u64 *off, u32 *mem) {
  const Type *y = a->ty.p + l->t;
  *off = l->off, *mem = NONE;
  if (rec(y->k)) {
    for (; l->i < l->n && l->i < y->npar; l->i++) {
      u32 c = a->list.p[y->par + l->i];
      const CSym *s = a->sy.p + c;
      if (s->name || !s->bits) return *off += s->off, *mem = c, s->type;
    }
    return l->i = l->n, 0;
  }
  if (l->i >= l->n) return 0;
  bool seq = y->k == TY_ARRAY || y->k == TY_VECTOR || y->k == TY_COMPLEX;
  if (seq) *off += l->i * a->ty.p[y->base].size * 8;
  return seq ? y->base : l->t;
}
static u32 current(const Ast *a, Cur *c, u64 *off, u32 *mem) {
  for (;;) {
    u32 t = under_level(a, &c->l[c->d], off, mem);
    if (c->l[c->d].i < c->l[c->d].n || !c->d) return t;
    c->l[--c->d].i++;
  }
}
static bool descend(const Ast *a, Cur *c, u32 sym) {
  int d = c->d;
  Type t = a->ty.p[c->l[d].t];
  for (u32 i = 0; rec(t.k) && i < t.npar; i++) {
    u32 s = a->list.p[t.par + i];
    const CSym *y = a->sy.p + s;
    if (s != sym) {
      if (y->name || y->bits || d + 1 >= (int)LEN(c->l)) continue;
      c->l[++c->d] = level_of(a, y->type, c->l[d].off + y->off);
      if (!descend(a, c, sym)) {
        c->d = d;
        continue;
      }
    }
    c->l[d].i = i;
    if (t.k == TY_UNION) c->l[d].n = i + 1;
    return true;
  }
  return false;
}
static bool whole(const Ast *a, u32 e, u32 t) {
  const Node *x = a->nd.p + cf_strip(a, e);
  const Type *y = a->ty.p + t, *z = a->ty.p + x->type;
  if (rec(y->k)) return z->k == y->k && z->sym == y->sym;
  if (x->op == E_STR) return ty_int(a, y->base) && a->ty.p[y->base].size == a->ty.p[z->base].size;
  return z->k == TY_ARRAY && x->op == E_COMPOUND;
}
static bool spread(const Spread *s, u32 t, u32 n, u64 base) {
  const Ast *a = s->a;
  Cur c = {.l = {level_of(a, t, base)}};
  bool first = true;
  for (u32 e = a->nd.p[n].a; e; e = a->nd.p[e].next, first = false) {
    u32 v = e, mem;
    u64 off;
    struct { u64 off, stride, count; } dup[8];
    u32 nd = 0, ranged = NONE;
    u64 last = 0;
    if (a->nd.p[e].op == E_DESIG) {
      c.d = 0, c.l[0] = level_of(a, t, base), v = a->nd.p[e].b;
      for (u32 d = a->nd.p[e].a; d; d = a->nd.p[d].next) {
        const Node *q = a->nd.p + d;
        if (d != a->nd.p[e].a) {
          u32 u = under_level(a, &c.l[c.d], &off, &mem);
          if (c.d + 1 >= (int)LEN(c.l)) return false;
          c.l[++c.d] = level_of(a, u, off);
        }
        Lvl *l = &c.l[c.d];
        i64 lo, hi;
        if (q->op == E_DOT) {
          if (q->sym == NONE || !descend(a, &c, q->sym)) return false;
          continue;
        }
        if (!cf_const((Ast *)a, q->b, &lo) || (hi = lo, q->c && !cf_const((Ast *)a, q->c, &hi)) || hi < lo || nd == 8) return false;
        l->i = (u64)lo;
        u64 stride = a->ty.p[a->ty.p[l->t].base].size * 8;
        if (hi > lo) dup[nd].off = l->off + (u64)lo * stride, dup[nd].stride = stride, dup[nd].count = (u64)(hi - lo) + 1, nd++;
        if (hi > lo) ranged = (u32)c.d, last = (u64)hi;
      }
    }
    u32 sub = current(a, &c, &off, &mem);
    const Node *x = a->nd.p + cf_strip(a, v);
    if (first && v == e && x->op == E_STR && a->ty.p[t].k == TY_ARRAY && whole(a, v, t)) return s->leaf(s->ctx, base, t, NONE, v), true;
    if (!sub) return a->nd.p[n].a == e && x->op == E_INIT;
    if (a->nd.p[v].op == E_INIT) {
      u8 k = a->ty.p[sub].k;
      if (nests(k) || k == TY_VECTOR || k == TY_COMPLEX) {
        if (!spread(s, sub, v, off)) return false;
      } else if (a->nd.p[v].a) s->leaf(s->ctx, off, sub, mem, a->nd.p[v].a);
    } else {
      while (nests(a->ty.p[sub].k) && !whole(a, v, sub) && c.d + 1 < (int)LEN(c.l)) {
        c.l[++c.d] = level_of(a, sub, off);
        sub = under_level(a, &c.l[c.d], &off, &mem);
      }
      s->leaf(s->ctx, off, sub, mem, v);
    }
    while (nd--) s->again(s->ctx, dup[nd].off, dup[nd].stride, dup[nd].count);
    if (ranged != NONE && (u32)c.d >= ranged) c.d = (int)ranged, c.l[ranged].i = last;
    c.l[c.d].i++;
    current(a, &c, &off, &mem);
  }
  return true;
}

static bool fills(const Ast *a, u32 t, u32 n) {
  const Node *q = a->nd.p + cf_strip(a, n);
  const Type *y = a->ty.p + t;
  u64 k = 0;
  if (q->op != E_INIT) return q->op != E_STR || y->k != TY_ARRAY || q->v >= y->size;
  if (y->k == TY_UNION) return false;
  if (!nests(y->k) && y->k != TY_VECTOR) return q->a;
  for (u32 e = q->a; e; e = a->nd.p[e].next, k++) {
    if (a->nd.p[e].op == E_DESIG || (y->k == TY_STRUCT && k >= y->npar)) return false;
    const CSym *m = y->k == TY_STRUCT ? a->sy.p + a->list.p[y->par + k] : NULL;
    u32 s = m ? m->type : y->base;
    if (m && m->bits) return false;
    if (nests(a->ty.p[s].k) && a->nd.p[e].op != E_INIT && !whole(a, e, s)) return false;
    if (!fills(a, s, e)) return false;
  }
  return k == (y->k == TY_STRUCT ? y->npar : y->n);
}
typedef struct { Gen *g; Lval l; } InitTo;
static void init_leaf(void *ctx, u64 off, u32 t, u32 mem, u32 n) {
  InitTo *i = ctx;
  Gen *g = i->g;
  if (mem != NONE && SY(mem).bits) {
    Lval l = {i->l.a, t, 1, (u32)off, SY(mem).bits - 1};
    store(g, l, evc(g, n, ty_unq(g->a, t)), n);
    return;
  }
  init(g, (Lval){pconst(g, i->l.a, off / 8), ty_unq(g->a, t), MIN(i->l.al, low_bit(off / 8)), 0, 0}, n);
}
static void init_again(void *ctx, u64 off, u64 stride, u64 count) {
  InitTo *i = ctx;
  Gen *g = i->g;
  u32 from = pconst(g, i->l.a, off / 8);
  if (count <= 8) {
    for (u64 k = 1; k < count; k++) copy(g, pconst(g, i->l.a, (off + k * stride) / 8), from, stride / 8, 1, 0);
    return;
  }
  Lval k = {slot(g, 8, 8), TY_ULONG, 8, 0, 0};
  u32 head = block(g), body = block(g), out = block(g);
  store(g, k, (Val){con(g, T_I64, 1), TY_ULONG}, 0), jump(g, head);
  g->bb = head;
  u32 at = load(g, k, 0).v;
  branch(g, emit(g, (Ins){.op = OP_ULT, .ty = T_I32, .a = at, .b = con(g, T_I64, count)}), body, out, 0);
  g->bb = body;
  copy(g, padd(g, from, bin(g, OP_MUL, T_I64, at, con(g, T_I64, stride / 8))), from, stride / 8, 1, 0);
  store(g, k, (Val){bin(g, OP_ADD, T_I64, at, con(g, T_I64, 1)), TY_ULONG}, 0), jump(g, head);
  g->bb = out;
}
static void init(Gen *g, Lval l, u32 n) {
  Ast *a = g->a;
  u32 k = cf_strip(a, n);
  Type y = TY(l.t);
  Node q = ND(k);
  if (q.op == E_STR && y.k == TY_ARRAY) {
    u64 len = MIN(q.v, y.size);
    if (y.size > len) emit(g, (Ins){.op = OP_MSET, .a = l.a, .imm = y.size, .align = l.al});
    copy(g, l.a, lv(g, k).a, len, 1, 0);
    return;
  }
  if (ND(n).op != E_INIT) {
    if (y.k == TY_ARRAY) copy(g, l.a, lv(g, k).a, y.size, l.al, 0);
    else store(g, l, evc(g, n, ty_unq(a, l.t)), n);
    return;
  }
  if (!nests(y.k) && y.k != TY_VECTOR && y.k != TY_COMPLEX) {
    if (q.a) init(g, l, q.a);
    else store(g, l, (Val){con(g, T_I32, 0), TY_INT}, n);
    return;
  }
  InitTo to = {g, l};
  if (y.size && !fills(a, l.t, n)) emit(g, (Ins){.op = OP_MSET, .a = l.a, .imm = y.size, .align = l.al});
  if (!spread(&(Spread){a, &to, init_leaf, init_again}, l.t, n, 0)) fail(g, n, "this initialiser is not supported");
}

static u32 decl_align(const Gen *g, u32 tb, u32 te) {
  u32 al = 1;
  for (u32 i = tb; i + 2 < te; i++) {
    const char *s = istr(g->u->x[i].s);
    if (strcmp(s, "_Alignas") && strcmp(s, "aligned") && strcmp(s, "__aligned__") && strcmp(s, "alignas")) continue;
    u32 k = i + 1;
    while (k < te && g->u->x[k].s == P_LP) k++;
    unsigned long v = g->u->x[k].k == TK_NUM && g->u->x[k + 1].s == P_RP ? strtoul(istr(g->u->x[k].s), NULL, 0) : 64;
    al = MAX(al, (u32)v);
  }
  return al;
}
static void hoist_var(Gen *g, u32 c, u32 node) {
  u32 base = TY(ND(node).type).k;
  for (u32 t = ND(node).type; base == TY_ARRAY || base == TY_PTR || rec((u8)base); base = TY(t).k) {
    if (rec((u8)base)) {
      hoist_type(g, t);
      break;
    }
    t = TY(t).base;
  }
  need_hoist(g, ND(g->u->decl.p[c]).tb, ND(node).te);
  if (*flag_at(g->u, c) & CF_HOIST) return;
  *flag_at(g->u, c) |= CF_HOIST;
  set_name(g->u, c, hard_ident(g->m)), vpush(g->hoist, c);
}
static void need_hoist(Gen *g, u32 tb, u32 te) {
  for (u32 i = tb; i < te; i++) {
    u32 c = g->a->bind[i];
    if (c == NONE || c >= g->a->sy.n || !SY(c).scope) continue;
    if (SY(c).kind == SY_TAG || SY(c).kind == SY_TYPEDEF) hoist_type(g, SY(c).type);
    if (SY(c).kind != SY_TYPEDEF || *flag_at(g->u, c) & CF_HOIST || c >= g->u->decl.n || !g->u->decl.p[c]) continue;
    const Node d = ND(g->u->decl.p[c]);
    *flag_at(g->u, c) |= CF_HOIST, set_name(g->u, c, hard_ident(g->m));
    need_hoist(g, d.tb, d.te), vpush(g->hoist, c);
  }
}
static void hoist_extern(Gen *g, u32 c, u32 decl) {
  u32 id = SY(c).name;
  if ((id < g->u->top.n && g->u->top.p[id]) || *flag_at(g->u, c) & CF_HOIST) return;
  zero_to(&g->u->decl, c + 1), g->u->decl.p[c] = decl;
  need_hoist(g, ND(decl).tb, ND(decl).te);
  *flag_at(g->u, c) |= CF_HOIST, vpush(g->hoist, c);
}
static void local(Gen *g, u32 n, u32 decl) {
  Node q = ND(n);
  u32 c = q.sym;
  const CSym y = SY(c);
  zero_to(&g->u->decl, c + 1), g->u->decl.p[c] = decl;
  if (y.flags & SF_CLEANUP) fail(g, n, "the cleanup attribute is not supported");
  if (y.link != LK_NONE) {
    hoist_extern(g, c, decl);
    return;
  }
  if (y.flags & SF_STATIC || y.storage == K_static) {
    hoist_var(g, c, n);
    return;
  }
  u32 al = MAX(align_of(g, y.type), decl_align(g, ND(decl).tb, ND(decl).te));
  zero_to(&g->loc, c + 1);
  bounds(g, y.type);
  if (!TY(y.type).complete) {
    if (TY(y.type).k != TY_ARRAY) fail(g, n, "a variable of an incomplete type");
    g->loc.p[c] = heap(g, extent(g, y.type, n), n).v;
    return;
  }
  Lval l = {slot(g, MAX(TY(y.type).size, 1), al), y.type, al, 0, 0};
  g->loc.p[c] = l.a;
  l.t = ty_unq(g->a, l.t);
  if (q.a) init(g, l, q.a);
}

static void collect(Gen *g, u32 n, Switch *s) {
  Ast *a = g->a;
  u8 op = ND(n).op;
  if (op == S_CASE || op == S_DEFAULT) {
    u32 b = block(g);
    g->u->block.p[n] = b;
    if (op == S_DEFAULT) s->dflt = b;
    else {
      i64 lo, hi;
      if (!cf_const(a, ND(n).a, &lo) || (hi = lo, ND(n).c && !cf_const(a, ND(n).c, &hi))) fail(g, n, "a case label is not constant");
      u8 ty = ty_of(a, s->t);
      bool sg = ty_signed(a, s->t), empty = sg ? hi < lo : (u64)hi < (u64)lo;
      if (!empty && (u64)hi - (u64)lo < 256)
        for (u64 k = 0; k <= (u64)hi - (u64)lo; k++) vpush(s->val, low(ty, (u64)lo + k)), vpush(s->to, b);
      else if (!empty) vpush(s->wide, ((Range){low(ty, (u64)lo), low(ty, (u64)hi - (u64)lo), b}));
    }
  }
  if (op < S_NULL || op > S_OPAQUE || op == S_EXPR || op == S_DECL) return;
  VecU k = {0};
  kids(a, n, &k);
  for (u32 i = 0; i < k.n; i++) if (ND(k.p[i]).op != S_SWITCH) collect(g, k.p[i], s);
  free(k.p);
}
static void cases(Gen *g, u32 v, const Switch *s, u32 dflt) {
  VecU l = {0};
  for (u32 i = 0; i < s->val.n; i++) vpush(g->f->cases, s->val.p[i]), vpush(l, g->f->cases.n - 1), vpush(l, s->to.p[i]);
  end(g, (Ins){.op = OP_SWITCH, .a = v, .t = {dflt}, .list = ir_list(g->f, l.p, l.n), .nlist = l.n});
  free(l.p);
}
static void switch_on(Gen *g, u32 n) {
  Ast *a = g->a;
  Node q = ND(n);
  Switch s = {.up = g->sw, .node = n};
  Val x = ev(g, q.a);
  s.t = ty_unq(a, ty_promote(a, cf_val(a, q.a))), x = cv(g, x, s.t, n);
  zero_to(&g->u->block, a->nd.n + 1);
  if (q.b) collect(g, q.b, &s);
  u32 out = block(g), dflt = s.dflt ? s.dflt : out, was = g->brk;
  u8 ty = ty_of(a, s.t);
  for (u32 i = 0; i < s.wide.n; i++) {
    u32 no = block(g), d = bin(g, OP_SUB, ty, x.v, con(g, ty, s.wide.p[i].lo));
    branch(g, emit(g, (Ins){.op = OP_ULE, .ty = T_I32, .a = d, .b = con(g, ty, s.wide.p[i].hi)}), s.wide.p[i].to, no, 0);
    g->bb = no;
  }
  if (s.val.n) cases(g, x.v, &s, dflt);
  else jump(g, dflt);
  g->brk = out, g->sw = &s;
  if (q.b) stmt(g, q.b);
  jump(g, out), g->bb = out;
  g->brk = was, g->sw = s.up;
  free(s.val.p), free(s.to.p), free(s.wide.p);
}

static void inline_asm(Gen *g, u32 n) {
  Ast *a = g->a;
  Node q = ND(n);
  const XTok *x = g->u->x;
  Nat t = {0};
  Out o = {0};
  Buf before = {0}, after = {0};
  VecU arg = {0};
  for (u32 i = q.tb; i < q.te && x[i].s != P_LP; i++) if (x[i].s == K_goto) fail(g, n, "asm goto is not supported");
  nodes(a, q.a, &arg);
  char **text = xalloc(NULL, (arg.n + 1) * sizeof *text);
  u32 table = arg.n > 9 ? slot(g, arg.n * 8, 8) : 0;
  for (u32 i = 0; i < arg.n; i++) {
    u32 k = arg.p[i], id = cf_strip(a, k), p = ND(k).tb;
    while (p > q.tb && x[p].k != TK_STR) p--;
    const char *c = istr(x[p].s);
    bool out = i < q.d, mem = strpbrk(c, "mgoVQX") && !strpbrk(c, "ri");
    const CSym *y = ND(id).op == E_ID && ND(id).sym != NONE ? &SY(ND(id).sym) : NULL;
    bool pin = y && y->flags & SF_PIN && y->link == LK_NONE;
    if (!out && !mem && !pin && !table) nat_arg(g, &t, ev(g, k), k);
    else {
      Lval l = out || mem || pin ? lv(g, k) : spill(g, ev(g, k), k);
      if (l.w) fail(g, k, "a bit-field is an asm operand");
      const char *ct = TY(l.t).k == TY_ARRAY ? xfmt("char (*)[%llu]", (unsigned long long)TY(l.t).size) : xfmt("%s *", spell(g, k, l.t));
      char *at;
      if (table) {
        emit(g, (Ins){.op = OP_STORE, .a = pconst(g, table, i * 8), .b = l.a, .align = 8});
        at = xfmt("(*(%s)((void **)$%u)[%u])", ct, nat_ref(g, &t, table, n), i);
      } else at = xfmt("(*(%s)$%u)", ct, nat_ref(g, &t, l.a, k));
      if (pin) {
        Out w = {0};
        const char *r = hard_ident(g->m);
        u32 d = y->node, b = ND(d).tb;
        while (b < ND(d).te && x[b].s != K_asm && x[b].s != K___asm && x[b].s != K___asm__) b++;
        put_range(g->fr, g->u, &w, b, ND(d).a ? ND(ND(d).a).tb - 1 : ND(d).te);
        bprintf(&before, "register %s %s %.*s = %s; ", spell(g, k, l.t), r, (int)w.b.n, w.b.p, at);
        if (out) bprintf(&after, "%s = %s; ", at, r);
        at = xfmt("%s", r), free(w.b.p);
      }
      bputs(&t.b, at), free(at);
    }
    vpush(t.b, 0), text[i] = t.b.p, t.b = (Buf){0};
  }
  for (u32 i = q.tb, k = 0; i < q.te; i++) {
    if (k < arg.n && ND(arg.p[k]).tb == i) {
      bputs(&o.b, text[k]), i = ND(arg.p[k]).te - 1, o.k = TK_PUNCT, o.s = P_RP, k++;
      continue;
    }
    put_tok(g->fr, g->u, &o, i);
  }
  bprintf(&t.b, "({ %.*s%.*s%s%.*s(void)0; })", (int)before.n, before.p, (int)o.b.n, o.b.p, x[q.te - 1].s == P_SEMI ? " " : "; ", (int)after.n, after.p);
  nat_end(g, &t, TY_VOID, n);
  for (u32 i = 0; i < arg.n; i++) free(text[i]);
  free(text), free(arg.p), free(o.b.p), free(before.p), free(after.p);
}

static void loop(Gen *g, u32 n) {
  Node q = ND(n);
  u32 brk = g->brk, cont = g->cont, body = block(g), out = block(g), next, head;
  if (q.op == S_DO) {
    next = block(g), jump(g, body), g->bb = body;
    g->brk = out, g->cont = next;
    if (q.b) stmt(g, q.b);
    jump(g, next), g->bb = next;
    cond(g, q.a, body, out, 0);
  } else {
    u32 test = q.op == S_FOR ? q.b : q.a, step = q.op == S_FOR ? q.c : 0, in = q.op == S_FOR ? q.d : q.b;
    if (q.op == S_FOR && q.a) ND(q.a).op >= S_NULL ? stmt(g, q.a) : discard(g, q.a);
    head = block(g), next = step ? block(g) : head;
    jump(g, head), g->bb = head;
    if (test) cond(g, test, body, out, 0);
    else jump(g, body);
    g->bb = body, g->brk = out, g->cont = next;
    if (in) stmt(g, in);
    jump(g, next);
    if (step) g->bb = next, discard(g, step), jump(g, head);
  }
  g->bb = out, g->brk = brk, g->cont = cont;
}

static void stmt(Gen *g, u32 n) {
  Ast *a = g->a;
  Node q = ND(n);
  g->line = g->u->x[q.tb].line;
  switch (q.op) {
  case S_NULL: return;
  case S_EXPR: discard(g, q.a); return;
  case S_BLOCK: for (u32 s = q.a; s; s = ND(s).next) stmt(g, s); return;
  case S_DECL:
    for (u32 s = q.a; s; s = ND(s).next) {
      if (ND(s).op == N_VAR) local(g, s, n);
      else if (ND(s).op == N_FUNC) fail(g, s, "nested functions are not supported");
      else if (ND(s).op == N_FUNCDECL && ND(s).sym != NONE) hoist_extern(g, ND(s).sym, n);
      else if (ND(s).sym != NONE) {
        zero_to(&g->u->decl, ND(s).sym + 1), g->u->decl.p[ND(s).sym] = n;
        if (ND(s).op == N_TYPEDEF) bounds(g, SY(ND(s).sym).type);
      }
    }
    return;
  case S_IF: {
    u32 yes = block(g), no = q.c ? block(g) : 0, out = block(g);
    cond(g, q.a, yes, q.c ? no : out, 0);
    g->bb = yes;
    if (q.b) stmt(g, q.b);
    jump(g, out);
    if (q.c) g->bb = no, stmt(g, q.c), jump(g, out);
    g->bb = out;
    return;
  }
  case S_WHILE: case S_DO: case S_FOR: loop(g, n); return;
  case S_SWITCH: switch_on(g, n); return;
  case S_CASE: case S_DEFAULT: case S_LABEL: {
    u32 b = q.op == S_LABEL ? g->loc.p[q.sym] : g->sw ? g->u->block.p[n] : 0;
    if (!b) fail(g, n, "a case label outside a switch");
    jump(g, b), g->bb = b;
    if (q.b) stmt(g, q.b);
    return;
  }
  case S_GOTO: {
    if (q.sym != NONE) {
      jump(g, g->loc.p[q.sym]);
      return;
    }
    Switch s = {0};
    u32 bad = block(g);
    Val x = cv(g, ev(g, q.a), TY_ULONG, n);
    for (u32 i = 0; i < g->labels.n; i++) vpush(s.val, i + 1), vpush(s.to, g->loc.p[g->labels.p[i]]);
    cases(g, x.v, &s, bad);
    g->bb = bad, end(g, (Ins){.op = OP_UNREACHABLE});
    free(s.val.p), free(s.to.p);
    return;
  }
  case S_BREAK: case S_CONTINUE: jump(g, q.op == S_BREAK ? g->brk : g->cont); return;
  case S_RETURN: {
    u32 rt = ty_unq(a, TY(SY(g->cs).type).base);
    if (q.a && TY(rt).k == TY_VOID) ev(g, q.a);
    else if (q.a) store(g, (Lval){g->ret, rt, align_of(g, rt), 0, 0}, evc(g, q.a, rt), n);
    jump(g, 1);
    return;
  }
  case S_ASM: inline_asm(g, n); return;
  }
  fail(g, n, "this statement is not supported");
}

static bool has_word(const Tu *u, u32 tb, u32 te, const char *const *word, u32 n) {
  for (u32 i = tb; i < te; i++)
    for (u32 k = 0; k < n; k++) if (u->x[i].k == TK_ID && !strcmp(istr(u->x[i].s), word[k])) return true;
  return false;
}
static void find_labels(Gen *g, u32 n) {
  Node q = ND(n);
  if (q.op == S_LABEL) zero_to(&g->loc, q.sym + 1), g->loc.p[q.sym] = block(g);
  if (q.op == E_LABELADDR) {
    u32 i = 0;
    while (i < g->labels.n && g->labels.p[i] != q.sym) i++;
    if (i == g->labels.n) vpush(g->labels, q.sym);
  }
  VecU k = {0};
  kids(g->a, n, &k);
  for (u32 i = 0; i < k.n; i++) find_labels(g, k.p[i]);
  free(k.p);
}
static void drop_blocks(Fn *f) {
  u32 *map = xalloc(NULL, f->blk.n * sizeof *map), n = 0;
  const u32 *s;
  VecU todo = {0};
  for (u32 i = 0; i < f->blk.n; i++) map[i] = NONE;
  vpush(todo, 0), map[0] = 0;
  while (todo.n) {
    u32 b = todo.p[--todo.n];
    for (u32 k = ir_succ(f, b, &s), i = 0; i < k; i++) if (map[s[i]] == NONE) map[s[i]] = 0, vpush(todo, s[i]);
  }
  for (u32 i = 0; i < f->blk.n; i++) {
    if (map[i] == NONE) free(f->blk.p[i].ins.p);
    else map[i] = n, f->blk.p[n++] = f->blk.p[i];
  }
  f->blk.n = n;
  for (u32 b = 0; b < n; b++) {
    Ins *i = f->ins.p + f->blk.p[b].ins.p[f->blk.p[b].ins.n - 1];
    if (i->op == OP_JMP || i->op == OP_BR || i->op == OP_SWITCH) i->t[0] = map[i->t[0]];
    if (i->op == OP_BR) i->t[1] = map[i->t[1]];
    if (i->op == OP_SWITCH) for (u32 k = 1; k < i->nlist; k += 2) f->pool.p[i->list + k] = map[f->pool.p[i->list + k]];
  }
  free(map), free(todo.p);
}
static void lower_body(Gen *g, u32 node) {
  static const char *const starts_va[] = {"__builtin_va_start", "__builtin_c23_va_start", "__builtin_stdarg_start"};
  Ast *a = g->a;
  Fn *f = g->f;
  Node q = ND(node);
  const CSym y = SY(g->cs);
  const Type ft = TY(y.type);
  u32 rt = ty_unq(a, ft.base), n = 0;
  bool vararg = ft.variadic && has_word(g->u, ND(q.a).tb, ND(q.a).te, starts_va, LEN(starts_va));
  for (u32 p = q.b; p; p = ND(p).next) n++;
  Sig s = {.narg = n + vararg, .variadic = vararg, .arg = slots_new(n + 1)};
  if (ty_of(a, rt) || is_agg(a, rt)) need_ct(g, node, rt);
  s.ret = slot_of(g->fr, g->u, rt);
  f->param = xalloc(NULL, (n + 1) * sizeof *f->param);
  block(g), block(g), g->bb = block(g);
  if (TY(rt).k != TY_VOID) g->ret = slot(g, TY(rt).size, TY(rt).align);
  n = 0;
  for (u32 p = q.b; p; p = ND(p).next, n++) {
    u32 c = ND(p).sym;
    if (c == NONE || !SY(c).name) fail(g, p, "a parameter without a name");
    u32 t = SY(c).type;
    if (!TY(t).complete && TY(t).k != TY_PTR) fail(g, p, "the type of this parameter is not known");
    need_ct(g, p, t);
    s.arg[n] = slot_of(g->fr, g->u, t);
    Ins i = {.op = OP_PARAM, .ty = s.arg[n].ty, .ct = s.arg[n].ct, .imm = n, .flags = qflags(g, t) & (IF_RESTRICT | IF_CONST)};
    u32 v = ir_add(f, 0, i);
    f->param[n] = csym_name(g->fr, g->u, c);
    zero_to(&g->loc, c + 1);
    if (s.arg[n].agg && TY(t).size > 256) g->loc.p[c] = v;
    else {
      Lval l = {slot(g, TY(t).size, TY(t).align), ty_unq(a, t), align_of(g, t), 0, 0};
      g->loc.p[c] = l.a;
      store(g, l, (Val){v, l.t}, p);
    }
  }
  for (u32 p = q.b; p; p = ND(p).next) bounds(g, SY(ND(p).sym).type);
  if (vararg) {
    g->va = ir_add(f, 0, (Ins){.op = OP_PARAM, .ty = T_PTR, .imm = n});
    const char *ap = hard_ident(g->m);
    f->param[n] = xfmt("&%s", ap), s.arg[n] = slot_of(g->fr, g->u, ty_ptr(a, TY_VOID));
    bprintf(&f->body, "__builtin_va_list %s; __builtin_va_start(%s, %s); ", ap, ap, n ? f->param[n - 1] : "0");
  }
  f->sig = sig_add(g->m, s);
  find_labels(g, q.a);
  stmt(g, q.a);
  if (y.name == K_main && TY(rt).k == TY_INT) store(g, (Lval){g->ret, rt, 4, 0, 0}, (Val){con(g, T_I32, 0), TY_INT}, node);
  jump(g, 1), g->bb = 1;
  if (g->heap) {
    Val h = {g->heap, ty_ptr(a, TY_VOID)};
    nat_fill(g, TY_VOID, node, 0, "({ void **q = *(void ***)%0; while (q) { void **n = *q; __builtin_free(q); q = n; } })", &h, 1);
    ir_add(f, 0, (Ins){.op = OP_CONST, .ty = T_PTR});
    ir_add(f, 0, (Ins){.op = OP_STORE, .a = g->heap, .b = f->ins.n - 1, .align = 8});
  }
  Val r = {0};
  if (g->ret) r = load(g, (Lval){g->ret, rt, align_of(g, rt), 0, 0}, node);
  emit(g, (Ins){.op = OP_RET, .a = r.v});
  ir_add(f, 0, (Ins){.op = OP_JMP, .t = {2}});
  drop_blocks(f);
}
static bool returns_twice(const Module *m, const Fn *f) {
  static const char *const twice[] = {"setjmp", "_setjmp", "sigsetjmp", "__sigsetjmp", "savectx", "vfork", "getcontext"};
  for (u32 v = 1; v < f->ins.n; v++)
    for (u32 k = 0; k < LEN(twice) && f->ins.p[v].op == OP_CALL; k++)
      if (m->sym.p[f->ins.p[v].sym].fn == NONE && !strcmp(m->sym.p[f->ins.p[v].sym].name, twice[k])) return true;
  return false;
}
static void lower(Front *fr, Tu *u, u32 node, u8 mark) {
  Module *m = fr->m;
  u32 c = u->a->nd.p[node].sym, hoisted = u->hoist.n;
  Gen *g = xalloc(NULL, sizeof *g);
  Fn f = {.name = csym_name(fr, u, c), .level = mark & MARK_MAX ? L_MAX : m->opt.level, .line = u->x[u->a->nd.p[node].tb].line,
          .src = istr(u->a->sy.p[c].name)};
  memset(g, 0, sizeof *g);
  g->fr = fr, g->m = m, g->u = u, g->a = u->a, g->f = &f, g->cs = c, g->ret = 0;
  if (!setjmp(g->out)) {
    for (u32 i = 0; i < u->a->bad.n; i++) {
      u32 t = u->a->bad.p[i];
      if (t >= u->a->nd.p[node].tb && t < u->a->nd.p[node].te)
        g->why = xfmt("%s:%u: unsupported syntax near '%s'", fr->env->file.p[u->x[t].file]->path, u->x[t].line, istr(u->x[t].s)), longjmp(g->out, 1);
    }
    lower_body(g, node);
    f.sym = sym_of(fr, u, c);
    Buf why = {0};
    if (!ir_verify(m, &f, &why)) vpush(why, 0), die("internal: %s", why.p);
    m->sym.p[f.sym].fn = m->fn.n;
    if (mark & MARK_SEALED) f.flags |= FN_SEALED;
    if (f.level != L_FAST && returns_twice(m, &f)) {
      if (mark & MARK_SEALED) die("%s:%u: a sealed function cannot call setjmp", u->file->path, f.line);
      f.level = L_FAST, warn("%s calls setjmp: hardened, not virtualized", f.src);
    }
    for (u32 i = 0; i < g->hoist.n; i++) vpush(u->hoist, g->hoist.p[i]);
    for (u32 i = 0; i < g->labels.n; i++) zero_to(&u->label, g->labels.p[i] + 1), u->label.p[g->labels.p[i]] = i + 1;
    zero_to(&u->fns, c + 1), u->fns.p[c] = m->fn.n + 1;
    vpush(m->fn, f);
  } else {
    u->hoist.n = hoisted;
    for (u32 i = 0; i < g->hoist.n; i++) {
      u32 k = g->hoist.p[i];
      u->flag.p[k] &= (u8)~CF_HOIST;
      if (k < u->name.n) u->name.p[k] = NULL;
      if (k < u->sym.n) u->sym.p[k] = 0;
      if (u->a->sy.p[k].type < u->tname.n) u->tname.p[u->a->sy.p[k].type] = NULL;
      if (u->a->sy.p[k].type < u->ct.n) u->ct.p[u->a->sy.p[k].type] = 0;
    }
    vpush(fr->stay, ((Stay){u->id, node, sym_of(fr, u, c), g->why, mark & (MARK_MAX | MARK_SEALED)}));
  }
  free(g->loc.p), free(g->hoist.p), free(g->labels.p), free(g->bound.p), free(g);
}

typedef struct { Front *fr; Tu *u; u8 *p; u64 size; Vec(Reloc) rel; bool bad; u32 var, fill; } Image;
static bool float_value(const Ast *a, u32 n, double *v) {
  n = cf_strip(a, n);
  const Node *q = a->nd.p + n;
  double x, y;
  i64 k;
  if (q->op == E_NUM && !ty_int(a, q->type)) return *v = strtod(istr(a->x[q->tb].s), NULL), a->ty.p[q->type].k == TY_DOUBLE;
  if (ty_int(a, q->type)) return cf_const((Ast *)a, n, &k) ? (*v = ty_signed(a, q->type) ? (double)k : (double)(u64)k, true) : false;
  if (a->ty.p[q->type].k != TY_DOUBLE) return false;
  if (q->op == E_NEG || q->op == E_PLUS) return float_value(a, q->a, &x) ? (*v = q->op == E_NEG ? -x : x, true) : false;
  if (q->op == E_CAST) return float_value(a, q->a, v);
  if (q->op < E_MUL || q->op > E_SUB || q->op == E_MOD || !float_value(a, q->a, &x) || !float_value(a, q->b, &y)) return false;
  *v = q->op == E_MUL ? x * y : q->op == E_DIV ? x / y : q->op == E_ADD ? x + y : x - y;
  return true;
}
static bool address_value(Image *i, u32 n, bool place, u32 *sym, i64 *add) {
  Ast *a = i->u->a;
  n = cf_strip(a, n);
  Node q = a->nd.p[n];
  const Type *y = a->ty.p + q.type;
  i64 k;
  u64 off = 0;
  if (!place && cf_const(a, n, &k)) return *sym = NONE, *add = k, true;
  if (!place && (y->k == TY_ARRAY || y->k == TY_FUNC)) return address_value(i, n, true, sym, add);
  switch (q.op) {
  case E_ID:
    if (!place || q.sym == NONE) return false;
    if (a->sy.p[q.sym].scope && a->sy.p[q.sym].link == LK_NONE && !(*flag_at(i->u, q.sym) & CF_HOIST)) return false;
    return *sym = sym_of(i->fr, i->u, q.sym), *add = 0, true;
  case E_STR: return *sym = str_sym(i->fr, q.a, (u32)q.v, (u32)a->ty.p[y->base].size), *add = 0, place;
  case E_ADDR: return !place && address_value(i, q.a, true, sym, add);
  case E_DEREF: return place && address_value(i, q.a, false, sym, add);
  case E_LABELADDR:
    if (place || q.sym >= i->u->label.n) return false;
    return *sym = NONE, *add = i->u->label.p[q.sym], true;
  case E_CAST: return !place && ty_of(a, q.type) == T_PTR && address_value(i, q.a, false, sym, add);
  case E_DOT: case E_ARROW: {
    u32 st = q.op == E_DOT ? a->nd.p[q.a].type : a->ty.p[ty_decay(a, a->nd.p[q.a].type)].base;
    if (!place || q.sym == NONE || !member_at(a, st, q.sym, &off) || !address_value(i, q.a, q.op == E_DOT, sym, add)) return false;
    return *add += (i64)(off / 8), true;
  }
  case E_INDEX: case E_ADD: case E_SUB: {
    u32 b = q.a, e = q.b, t = ty_decay(a, a->nd.p[b].type);
    if (a->ty.p[t].k != TY_PTR && q.op != E_SUB) b = q.b, e = q.a, t = ty_decay(a, a->nd.p[b].type);
    if (a->ty.p[t].k != TY_PTR || place != (q.op == E_INDEX) || !cf_const(a, e, &k)) return false;
    u64 size = a->ty.p[a->ty.p[t].base].k == TY_VOID ? 1 : a->ty.p[a->ty.p[t].base].size;
    if (!size || !address_value(i, b, false, sym, add)) return false;
    return *add += (q.op == E_SUB ? -k : k) * (i64)size, true;
  }
  }
  return false;
}
static void image_leaf(void *ctx, u64 off, u32 t, u32 mem, u32 n) {
  Image *i = ctx;
  Ast *a = i->u->a;
  const Node *q = a->nd.p + cf_strip(a, n);
  const Type y = a->ty.p[t];
  u64 at = off / 8, bits = 0, size = y.size;
  u32 w = mem != NONE && a->sy.p[mem].bits ? a->sy.p[mem].bits - 1 : 0;
  i64 k;
  double d;
  float f;
  if (i->bad || at + size > i->size + (w ? 8 : 0)) {
    i->bad = true;
    return;
  }
  u8 ty = ty_of(a, t);
  if (i->u->x[q->tb].k == TK_STR || q->op == E_CAST) {
    u32 z = cf_strip(a, n);
    while (a->nd.p[z].op == E_CAST && y.k == TY_PTR) z = cf_strip(a, a->nd.p[z].a);
    const Node s = a->nd.p[z];
    if (s.op == E_STR && s.v > 1 && a->ty.p[a->ty.p[s.type].base].size == 1 && i->u->x[s.tb].k == TK_STR && (y.k == TY_PTR || y.k == TY_ARRAY))
      vpush(i->u->fill, ((Fill){i->var, s.tb, s.te, (u32)at, str_sym(i->fr, s.a, (u32)s.v, 1), y.k == TY_ARRAY ? (u32)MIN(s.v, size) : 0}));
  }
  if (q->op == E_STR && y.k == TY_ARRAY) memcpy(i->p + at, istr(q->a), MIN(q->v, size));
  else if (w) {
    if (!cf_const(a, n, &k)) i->bad = true;
    else for (u32 b = 0; b < w; b++) {
      u64 z = off + b;
      if (z / 8 < i->size) i->p[z / 8] = (u8)((i->p[z / 8] & ~(1u << z % 8)) | ((u64)k >> b & 1) << z % 8);
    }
  } else if (nests(y.k) || y.q & Q_ATOMIC) i->bad = true;
  else if (is_int(ty) && ty != T_I128 && cf_const(a, n, &k)) {
    if (y.k == TY_BOOL) k = !!k;
    memcpy(i->p + at, &k, size);
  } else if (is_flt(ty) && float_value(a, n, &d)) {
    f = (float)d;
    if (ty == T_F32) memcpy(&bits, &f, 4);
    else memcpy(&bits, &d, 8);
    memcpy(i->p + at, &bits, size);
  } else if (ty == T_F32 && q->op == E_NUM) f = strtof(istr(i->u->x[q->tb].s), NULL), memcpy(i->p + at, &f, 4);
  else if (ty == T_PTR) {
    u32 s;
    if (!address_value(i, n, false, &s, &k)) i->bad = true;
    else if (s == NONE) memcpy(i->p + at, &k, 8);
    else vpush(i->rel, ((Reloc){(u32)at, s, k}));
  } else i->bad = true;
}
static void image_again(void *ctx, u64 off, u64 stride, u64 count) {
  Image *i = ctx;
  u32 n = i->rel.n, nf = i->u->fill.n;
  u64 at = off / 8, size = stride / 8;
  if (i->bad || at + count * size > i->size) return;
  for (u32 f = i->fill; f < nf; f++)
    for (u64 k = 1; k < count; k++) {
      Fill z = i->u->fill.p[f];
      if (z.off >= at && z.off < at + size) z.off += (u32)(k * size), vpush(i->u->fill, z);
    }
  for (u64 k = 1; k < count; k++) memcpy(i->p + at + k * size, i->p + at, size);
  for (u32 r = 0; r < n; r++) {
    Reloc z = i->rel.p[r];
    if (z.off >= at && z.off < at + size) for (u64 k = 1; k < count; k++) vpush(i->rel, ((Reloc){z.off + (u32)(k * size), z.sym, z.add}));
  }
}
static void image(Front *fr, Tu *u, u32 c) {
  Ast *a = u->a;
  const CSym y = a->sy.p[c];
  const Type t = a->ty.p[y.type];
  if (y.kind != SY_VAR || !t.complete || !t.size || t.size > 1u << 26 || y.flags & SF_THREAD || t.q & Q_ATOMIC) return;
  Image i = {.fr = fr, .u = u, .p = xalloc(NULL, t.size), .size = t.size, .var = c, .fill = u->fill.n};
  static const u32 cs[] = {K_const, K___const, K___const__};
  u32 e = y.type;
  bool word = false;
  memset(i.p, 0, t.size);
  u32 n = y.node == NONE ? 0 : a->nd.p[y.node].a;
  const Spread s = {a, &i, image_leaf, image_again};
  if (n && a->nd.p[n].op == E_INIT && (nests(t.k) || t.k == TY_VECTOR || t.k == TY_COMPLEX)) i.bad = !spread(&s, y.type, n, 0) || i.bad;
  else if (n) image_leaf(&i, 0, y.type, NONE, a->nd.p[n].op == E_INIT ? a->nd.p[n].a : n);
  u32 k = sym_of(fr, u, c);
  Sym *z = fr->m->sym.p + k;
  while (a->ty.p[e].k == TY_ARRAY) e = a->ty.p[e].base;
  if (y.node != NONE) for (u32 b = a->nd.p[y.node].tb; b && !word && u->x[b].s != P_SEMI && u->x[b].s != P_RC; b--)
    for (u32 w = 0; w < LEN(cs); w++) word |= u->x[b].s == cs[w];
  if (i.bad || y.flags & SF_PIN || !fr->m->opt.strings || (a->ty.p[e].q & Q_CONST && !word)) u->fill.n = i.fill;
  if (i.bad) free(i.p), free(i.rel.p);
  else z->bytes = i.p, z->rel = i.rel.p, z->nrel = i.rel.n, z->flags |= i.rel.n ? SYM_RELOC : SYM_IMAGE;
}

static u32 name_end(const Ast *a, u32 n) { return a->nd.p[n].op == N_FUNC ? a->nd.p[a->nd.p[n].a].tb : a->nd.p[n].te; }

static const char *const Libc[] = {"strcmp", "strncmp", "memcmp", "strlen", "strtoul", "strcasecmp"};
static const char front_libc[] =
  "typedef __SIZE_TYPE__ size;\n"
  "int strcmp(const char *, const char *); int strncmp(const char *, const char *, size); int strcasecmp(const char *, const char *);\n"
  "int memcmp(const void *, const void *, size); size strlen(const char *); unsigned long strtoul(const char *, char **, int);\n"
  "static size secrec_digest(const char *s, size n, size k, int text) {\n"
  "  size h = k, w = 0, i = 0;\n"
  "  int live = 1;\n"
  "  for (; i < n; i++) {\n"
  "    size c = 0;\n"
  "    if (live) c = (unsigned char)s[i];\n"
  "    if (text && !c) live = 0;\n"
  "    w = w << 8 | c;\n"
  "    if ((i & 7) == 7) h = (h ^ w) * k, h ^= h >> 32, w = 0;\n"
  "  }\n"
  "  h = (h ^ w) * k;\n"
  "  return h ^ h >> 29;\n"
  "}\n"
  "static int secrec_strcmp(const char *a, const char *b) {\n"
  "  for (size i = 0; i < 64; i++) {\n"
  "    unsigned char x = (unsigned char)a[i], y = (unsigned char)b[i];\n"
  "    if (x != y || !x) return (int)x - (int)y;\n"
  "  }\n"
  "  return strcmp(a + 64, b + 64);\n"
  "}\n"
  "static int secrec_strncmp(const char *a, const char *b, size n) {\n"
  "  for (size i = 0; i < 64; i++) {\n"
  "    if (i >= n) return 0;\n"
  "    unsigned char x = (unsigned char)a[i], y = (unsigned char)b[i];\n"
  "    if (x != y || !x) return (int)x - (int)y;\n"
  "  }\n"
  "  return strncmp(a + 64, b + 64, n - 64);\n"
  "}\n"
  "static int secrec_strcasecmp(const char *a, const char *b) {\n"
  "  for (size i = 0; i < 64; i++) {\n"
  "    unsigned x = (unsigned char)a[i], y = (unsigned char)b[i];\n"
  "    if ((x | y) & 128) return strcasecmp(a + i, b + i);\n"
  "    if (x - 65 < 26) x += 32;\n"
  "    if (y - 65 < 26) y += 32;\n"
  "    if (x != y || !x) return (int)x - (int)y;\n"
  "  }\n"
  "  return strcasecmp(a + 64, b + 64);\n"
  "}\n"
  "static int secrec_memcmp(const void *p, const void *q, size n) {\n"
  "  const unsigned char *a = p, *b = q;\n"
  "  if (n > 256) return memcmp(p, q, n);\n"
  "  for (size i = 0; i < n; i++) if (a[i] != b[i]) return (int)a[i] - (int)b[i];\n"
  "  return 0;\n"
  "}\n"
  "static size secrec_strlen(const char *s) {\n"
  "  for (size i = 0; i < 32; i++) if (!s[i]) return i;\n"
  "  return 32 + strlen(s + 32);\n"
  "}\n"
  "static unsigned long secrec_strtoul(const char *s, char **end, int base) {\n"
  "  size i = 0, d = 0;\n"
  "  unsigned long v = 0;\n"
  "  if (base != 10 && base != 16) return strtoul(s, end, base);\n"
  "  for (;; d++, i++) {\n"
  "    unsigned c = (unsigned char)s[i], k = c - 48;\n"
  "    if (base == 16 && k > 9) k = (c | 32) - 97, k = k < 6 ? k + 10 : 99;\n"
  "    if (k >= (unsigned)base) break;\n"
  "    if (d == 15) return strtoul(s, end, base);\n"
  "    v = v * (unsigned long)base + k;\n"
  "  }\n"
  "  if (!d || (d == 1 && s[0] == 48)) return strtoul(s, end, base);\n"
  "  if (end) *end = (char *)s + i;\n"
  "  return v;\n"
  "}\n";

void front_parse(Module *m, const char *path, char **arg, u32 narg) {
  Front *fr = m->front;
  if (!fr) {
    cf_init();
    fr = m->front = xalloc(NULL, sizeof *fr), memset(fr, 0, sizeof *fr);
    rng_seed(&fr->rng, m->opt.seed, "front");
    fr->m = m, fr->env = cf_env(m->opt.cc ? m->opt.cc : "cc", arg, narg, ".");
  }
  Tu *u = xalloc(NULL, sizeof *u);
  memset(u, 0, sizeof *u), u->id = fr->tu.n;
  if (path) u->file = cf_open(fr->env, path);
  else u->file = cf_text(fr->env, "<libc>", front_libc), u->libc = true, fr->libc = u->id + 1;
  if (!u->file) die("cannot read %s", path);
  u->file->system = false;
  u->exp = cf_preprocess(fr->env, u->file);
  if (u->exp->errors) die("%s", u->exp->error);
  Ast *a = u->a = cf_parse(u->exp->x, u->exp->n, &fr->env->abi);
  u->x = u->exp->x;
  vpush(fr->tu, u);
  for (u32 i = 0; i < u->exp->n; i++)
    if (u->x[i].k == TK_ID && !name_at(fr, u->x[i].s)->fixed) name_at(fr, u->x[i].s)->fixed = 1, hard_reserve(m, istr(u->x[i].s));
  for (u32 i = 0; i < u->exp->macro.n; i++) {
    u32 id = u->exp->macro.p[i];
    const char *s = istr(id);
    name_at(fr, id)->macro = 1, hard_reserve(m, s);
    fr->fma |= !strcmp(s, "__FP_FAST_FMA") || !strcmp(s, "__FMA__");
  }
  for (u32 c = 0; c < a->sy.n; c++) {
    const CSym *y = a->sy.p + c;
    if (y->mark) {
      u8 mark = y->mark;
      if (shared(y)) mark = (name_at(fr, y->name)->mark |= mark);
      if ((mark & MARK_NONE) && mark != MARK_NONE)
        die("%s:%u: conflicting annotations for %s", fr->env->file.p[u->x[y->tok].file]->path, u->x[y->tok].line, istr(y->name));
    }
    if (y->scope || !y->name || y->kind == SY_MEMBER || y->kind == SY_LABEL) continue;
    bool tag = y->kind == SY_TAG;
    u32 id = tag ? cf_interns(xfmt("\001%s", istr(y->name))) : y->name;
    if (!from_user(fr, u, y->tok) || (y->tok < u->exp->forced && !y->link)) name_at(fr, id)->sys = 1;
    if (tag) continue;
    zero_to(&u->top, y->name + 1), u->top.p[y->name] = c + 1;
    if (u->libc || !shared(y) || y->node == NONE || !from_user(fr, u, a->nd.p[y->node].tb)) continue;
    const Node *d = a->nd.p + y->node;
    Name *n = name_at(fr, y->name);
    bool weak = y->flags & SF_WEAK;
    if (n->tu && weak) continue;
    if (n->tu && !n->weak) {
      Tu *prev = fr->tu.p[n->tu - 1];
      const CSym *old = prev->a->sy.p + top_of(prev, istr(y->name));
      if (old->kind != y->kind || (d->a && prev->a->nd.p[old->node].a))
        die("%s is defined in both %s and %s", istr(y->name), prev->file->path, path);
      if (!d->a) continue;
    }
    n->tu = u->id + 1, n->weak = weak;
  }
}

static bool owns(Front *fr, const Tu *u, u32 c) {
  const CSym *y = u->a->sy.p + c;
  return !shared(y) || name_at(fr, y->name)->tu == u->id + 1 || !name_at(fr, y->name)->tu;
}
static void reach(Front *fr, Tu *u, u32 c) {
  Ast *a = u->a;
  if (*flag_at(u, c) & CF_USED) return;
  *flag_at(u, c) |= CF_USED;
  const CSym y = a->sy.p[c];
  u32 def = shared(&y) ? name_at(fr, y.name)->tu : 0;
  if (def && def != u->id + 1) {
    u32 k = top_of(fr->tu.p[def - 1], istr(y.name));
    if (k != NONE) reach(fr, fr->tu.p[def - 1], k);
    return;
  }
  if (y.node == NONE || (!u->libc && !from_user(fr, u, a->nd.p[y.node].tb))) return;
  for (u32 i = a->nd.p[y.node].tb; i < a->nd.p[y.node].te; i++) {
    u32 k = u->x[i].k == TK_ID ? a->bind[i] : NONE;
    if (k != NONE && a->sy.p[k].link != LK_NONE) reach(fr, u, k);
  }
}

static void keep_strings(Front *fr, Tu *u) {
  static const char *const refs[] = {"alias", "__alias__", "weakref", "__weakref__", "ifunc", "__ifunc__"};
  bool dl = top_of(u, "dlsym") != NONE && has_word(u, 0, u->exp->n, (const char *const[]){"dlsym"}, 1);
  for (u32 i = 0; i < u->exp->n; i++) {
    if (!from_user(fr, u, i)) continue;
    u32 s = u->x[i].s;
    bool in_asm = s == K_asm || s == K___asm || s == K___asm__, ref = false;
    for (u32 k = 0; k < LEN(refs) && u->x[i].k == TK_ID; k++) ref |= !strcmp(istr(s), refs[k]);
    if (dl && u->x[i].k == TK_STR) name_at(fr, cf_intern(istr(s) + 1, ilen(s) - 2))->keep = 1;
    if (!in_asm && !ref) continue;
    for (u32 k = i + 1, d = 0; k < u->exp->n; k++) {
      if (u->x[k].s == P_LP) d++;
      if (u->x[k].s == P_RP && !--d) break;
      if (!d && u->x[k].s == P_SEMI) break;
      if (u->x[k].k != TK_STR) continue;
      for (const char *q = istr(u->x[k].s); *q;) {
        size_t w = 0;
        while (q[w] == '_' || (q[w] >= '0' && q[w] <= '9') || ((q[w] | 32) >= 'a' && (q[w] | 32) <= 'z')) w++;
        if (w) name_at(fr, cf_intern(q, (u32)w))->keep = 1;
        if (w > 1 && *q == '_') name_at(fr, cf_intern(q + 1, (u32)w - 1))->keep = 1;
        q += w ? w : 1;
      }
    }
  }
}

static bool typeish(u8 k) { return k == SY_TYPEDEF || k == SY_TAG || k == SY_ENUMCONST; }
static u32 key_of(const CSym *y) { return y->kind == SY_TAG ? cf_interns(xfmt("\001%s", istr(y->name))) : y->name; }
static u64 mix(u64 h, u64 v) { return h = (h ^ v) * 0x9e3779b97f4a7c15ull, h ^ h >> 29; }
static u32 spec_end(const Ast *a, u32 n) {
  u32 d = a->nd.p[n].a;
  return !d || a->nd.p[d].op == N_TAGDECL ? a->nd.p[n].te - 1 : a->nd.p[d].tb;
}
static u32 match(const Tu *u, u32 i, u32 end) {
  for (u32 d = 0; i < end; i++) {
    if (u->x[i].s == P_LC) d++;
    if (u->x[i].s == P_RC && !--d) return i;
  }
  return end;
}
static void find_defs(Front *fr, Tu *u) {
  Ast *a = u->a;
  for (u32 n = a->root; n; n = a->nd.p[n].next) {
    const Node q = a->nd.p[n];
    if (q.op != N_DECL || !from_user(fr, u, q.tb)) continue;
    Def d = {.tu = u->id, .node = n, .tb = q.tb, .te = q.te, .text = 1 + q.v};
    u32 se = spec_end(a, n);
    bool td = q.a && a->nd.p[q.a].op == N_TYPEDEF, vars = q.a && a->nd.p[q.a].op == N_VAR, body = false;
    for (u32 i = q.tb; i < (td ? q.te : se); i++) {
      u32 c = u->x[i].k == TK_ID ? a->bind[i] : NONE;
      bool ref = c != NONE && !a->sy.p[c].scope && typeish(a->sy.p[c].kind), tag = ref && a->sy.p[c].kind == SY_TAG;
      body |= u->x[i].s == P_LC;
      d.text = mix(d.text, u->x[i].s);
      if (!ref) continue;
      bool own = tag ? u->x[i + 1].s == P_LC : a->sy.p[c].tok >= q.tb && a->sy.p[c].tok < q.te;
      vpush(d.ref, c);
      if (!own || (c < u->def.n && u->def.p[c])) continue;
      zero_to(&u->def, c + 1), u->def.p[c] = fr->def.n + 1, vpush(d.sym, c);
    }
    if (vars && body) d.text = mix(d.text, u->id + 7u);
    if (!td && !body) free(d.ref.p);
    else vpush(fr->def, d);
  }
}
static Def *def_of(Front *fr, Tu *u, u32 c) {
  if (c < u->def.n && u->def.p[c]) return fr->def.p + u->def.p[c] - 1;
  const CSym *y = u->a->sy.p + c;
  if (y->kind != SY_TAG || !y->name) return NULL;
  for (u32 t = 0; t < fr->tu.n; t++) {
    Tu *w = fr->tu.p[t];
    for (u32 k = 0; k < fr->def.n; k++)
      for (u32 j = 0; fr->def.p[k].tu == t && j < fr->def.p[k].sym.n; j++) {
        const CSym *z = w->a->sy.p + fr->def.p[k].sym.p[j];
        if (z->kind == SY_TAG && z->name == y->name) return zero_to(&u->def, c + 1), u->def.p[c] = k + 1, fr->def.p + k;
      }
  }
  return NULL;
}
static const char *variant(Front *fr, const CSym *y, u64 h) {
  u32 key = key_of(y);
  Name *n = name_at(fr, key);
  for (u32 v = n->variant; v; v = fr->var.p[v - 1].next) if (fr->var.p[v - 1].h == h) return fr->var.p[v - 1].name;
  Variant w = {h, n->variant || n->sys ? hard_ident(fr->m) : istr(y->name), n->variant, false};
  vpush(fr->var, w), n->variant = fr->var.n;
  return w.name;
}
static void name_types(Front *fr) {
  for (u32 t = 0; t < fr->tu.n; t++) find_defs(fr, fr->tu.p[t]);
  for (u32 k = 0; k < fr->def.n; k++) fr->def.p[k].h = fr->def.p[k].text;
  for (u32 round = 0; round < 16 && fr->tu.n > 1; round++) {
    for (u32 k = 0; k < fr->def.n; k++) {
      Def *d = fr->def.p + k;
      d->next = d->text;
      for (u32 r = 0; r < d->ref.n; r++) {
        const Def *o = def_of(fr, fr->tu.p[d->tu], d->ref.p[r]);
        d->next = mix(d->next, o ? o->h : 3);
      }
    }
    for (u32 k = 0; k < fr->def.n; k++) fr->def.p[k].h = fr->def.p[k].next;
  }
  for (u32 t = 0; t < fr->tu.n; t++) {
    Tu *u = fr->tu.p[t];
    for (u32 c = 0; c < u->a->sy.n; c++) {
      const CSym y = u->a->sy.p[c];
      if (y.scope || !y.name || !typeish(y.kind) || !from_user(fr, u, y.tok)) continue;
      const Def *d = def_of(fr, u, c);
      if (d) set_name(u, c, variant(fr, &y, d->h));
    }
  }
}
static void name_values(Front *fr) {
  for (u32 t = 0; t < fr->tu.n; t++) {
    Tu *u = fr->tu.p[t];
    for (u32 c = 0; c < u->a->sy.n; c++) {
      const CSym y = u->a->sy.p[c];
      if (y.scope || !y.name || (y.kind != SY_VAR && y.kind != SY_FUNC) || y.link == LK_NONE) continue;
      Name *n = name_at(fr, y.name);
      bool pin = y.flags & SF_PIN;
      if (shared(&y)) {
        if (n->tu && (pin || y.name == K_main)) n->keep = 1;
        if (y.kind == SY_VAR && !u->a->ty.p[y.type].complete && u->a->ty.p[y.type].k != TY_ARRAY) n->loose = 1;
      } else if (!pin && !n->keep && (u->libc || from_user(fr, u, y.tok))) set_name(u, c, hard_ident(fr->m));
    }
  }
  for (u32 t = 0; t < fr->tu.n; t++) {
    Tu *u = fr->tu.p[t];
    for (u32 c = 0; c < u->a->sy.n; c++) {
      const CSym y = u->a->sy.p[c];
      if (!y.name || (y.kind != SY_VAR && y.kind != SY_FUNC) || !shared(&y)) continue;
      Name *n = name_at(fr, y.name);
      if (!fr->program || !n->tu || n->keep) continue;
      if (!n->name) n->name = hard_ident(fr->m);
      set_name(u, c, n->name);
    }
  }
}

static bool inner(Front *fr, const Tu *u, u32 c) {
  const CSym *y = u->a->sy.p + c;
  if (!shared(y)) return y->link != LK_NONE;
  const Name *n = name_at(fr, y->name);
  return fr->program && n->tu && !n->keep && !n->loose;
}
static u64 bound_of(Front *fr, Tu *u, u32 c) {
  const CSym *y = u->a->sy.p + c;
  const Type *t = u->a->ty.p + y->type;
  u32 at = shared(y) ? name_at(fr, y->name)->tu : 0;
  if (t->k != TY_ARRAY || t->complete || !at) return t->k == TY_ARRAY ? t->n : 0;
  Tu *w = fr->tu.p[at - 1];
  u32 k = top_of(w, istr(y->name));
  return k == NONE ? 0 : w->a->ty.p[w->a->sy.p[k].type].n;
}
static bool shown(Front *fr, Tu *u, u32 brace) {
  u32 c = brace ? u->a->bind[brace - 1] : NONE;
  if (u->x[brace - 1].k != TK_ID || c == NONE || u->a->sy.p[c].kind != SY_TAG) return false;
  if (*flag_at(u, c) & CF_HOIST) return true;
  const Def *d = c < u->def.n && u->def.p[c] ? fr->def.p + u->def.p[c] - 1 : NULL;
  return d && d->shown;
}
static void put_spec(Front *fr, Tu *u, Out *o, u32 tb, u32 te, bool in, bool hoist) {
  Ast *a = u->a;
  if (in) put_text(o, "static", TK_ID);
  for (u32 i = tb, e; i < te; i++) {
    u32 s = u->x[i].s, c = u->x[i].k == TK_ID && i < te ? a->bind[i] : NONE;
    if (put_blank(u, o, &i)) continue;
    else if (mark_attr(u, i, &e)) i = e;
    else if (s == K_static || (s == K_extern && in) || (hoist && s == K_register)) continue;
    else if (s == P_LC && shown(fr, u, i)) i = match(u, i, te);
    else if (hoist && s == K_enum) {
      u32 k = i + 1;
      while (k < te && u->x[k].s != P_LC && u->x[k].k != TK_ID) k++;
      c = k < te ? a->bind[k] : NONE;
      bool local = u->x[k].s == P_LC || (c != NONE && a->sy.p[c].scope);
      if (!local) put_tok(fr, u, o, i);
      else {
        const char *p = c != NONE && u->x[k].k == TK_ID ? prim_name(a, a->sy.p[c].type) : "unsigned";
        put_text(o, p, TK_ID);
        if (u->x[k].k == TK_ID && u->x[k + 1].s == P_LC) k++;
        i = u->x[k].s == P_LC ? match(u, k, te) : k;
      }
    } else if (hoist && (s == K_struct || s == K_union) && i + 1 < te) {
      u32 k = i + 1, d = 0, tag = NONE;
      while (k < te && (d || (u->x[k].s != P_LC && !(u->x[k].k == TK_ID && a->bind[k] != NONE)))) {
        if (u->x[k].s == P_LP) d++;
        if (u->x[k].s == P_RP) d--;
        k++;
      }
      if (k < te && u->x[k].s == P_LC)
        for (u32 z = 0; z < a->sy.n && tag == NONE; z++)
          if (a->sy.p[z].kind == SY_MEMBER && a->sc.p[a->sy.p[z].scope].tb == k) tag = a->sy.p[z].owner;
      put_tok(fr, u, o, i);
      if (tag == NONE || !(*flag_at(u, tag) & CF_HOIST)) continue;
      put_text(o, u->name.p[tag], TK_ID), i = match(u, k, te);
    } else if (hoist && s == P_LAND && i + 1 < te && a->bind[i + 1] != NONE && a->sy.p[a->bind[i + 1]].kind == SY_LABEL) {
      c = a->bind[i + 1];
      put_text(o, xfmt("(void *)%u", c < u->label.n ? u->label.p[c] : 0), TK_PUNCT), o->s = P_RP, i++;
    } else if (hoist && c != NONE && a->sy.p[c].kind == SY_ENUMCONST && a->sy.p[c].scope)
      put_text(o, xfmt("(%lld)", (long long)a->sy.p[c].off), TK_NUM);
    else put_tok(fr, u, o, i);
  }
}
static void put_value(Front *fr, Tu *u, Out *o, u32 tb, u32 te, bool hoist) {
  if (hoist) put_spec(fr, u, o, tb, te, false, true);
  else put_range(fr, u, o, tb, te);
}
static bool wanted(Front *fr, Tu *u, u32 c) {
  const CSym *y = u->a->sy.p + c;
  if (y->link == LK_NONE) return true;
  if (!shared(y)) return *flag_at(u, c) & CF_USED;
  const Name *n = name_at(fr, y->name);
  if (!n->tu && y->kind == SY_FUNC && (!strcmp(istr(y->name), "secrec_ok") || !strcmp(istr(y->name), "secrec_unlock"))) return false;
  if (!n->tu) return !n->sys && *flag_at(u, c) & CF_USED;
  u32 k = top_of(fr->tu.p[n->tu - 1], istr(y->name));
  return k == NONE || *flag_at(fr->tu.p[n->tu - 1], k) & CF_USED;
}
static void put_var(Front *fr, Tu *u, Out *o, u32 n, bool in, bool hoist) {
  Ast *a = u->a;
  const Node q = a->nd.p[n];
  u32 te = q.te, i = q.tb;
  bool away = q.a && !owns(fr, u, q.sym);
  if (away) te = a->nd.p[q.a].tb - 1;
  u64 k = in || o->fill ? bound_of(fr, u, q.sym) : 0;
  while (i < te && a->bind[i] != q.sym) i++;
  if ((!q.a || away || o->fill) && k && i + 2 < te && u->x[i + 1].s == P_LB && u->x[i + 2].s == P_RB) {
    put_value(fr, u, o, q.tb, i + 2, hoist);
    put_text(o, xfmt("%llu", (unsigned long long)k), TK_NUM);
    put_value(fr, u, o, i + 2, te, hoist);
  } else put_value(fr, u, o, q.tb, te, hoist);
}
static bool moved(Front *fr, Tu *u, u32 c) {
  const CSym *y = u->a->sy.p + c;
  u32 s = shared(y) ? name_at(fr, y->name)->sym : c < u->sym.n ? u->sym.p[c] : 0;
  return s && fr->m->sym.p[s - 1].flags & SYM_MOVED;
}
static void put_decl(Front *fr, Tu *u, Out *o, u32 n, bool hoist) {
  Ast *a = u->a;
  const Node q = a->nd.p[n];
  u32 se = spec_end(a, n), kept = 0;
  Def *d = NULL;
  for (u32 k = 0; k < fr->def.n && !hoist; k++) if (fr->def.p[k].tu == u->id && fr->def.p[k].node == n) d = fr->def.p + k;
  bool body = false, again = false;
  for (u32 i = q.tb; i < se; i++) body |= u->x[i].s == P_LC;
  if (d) {
    for (u32 k = 0; k < fr->def.n && !again; k++) {
      const Def *e = fr->def.p + k;
      again = e->shown && e->h == d->h && e->sym.n == d->sym.n && fr->tu.n > 1;
    }
    if (!again) for (u32 k = 0; k < d->sym.n; k++) {
      const CSym y = a->sy.p[d->sym.p[k]];
      if (y.kind == SY_TAG) for (u32 v = name_at(fr, key_of(&y))->variant; v; v = fr->var.p[v - 1].next)
        if (fr->var.p[v - 1].h == d->h) d->shown |= fr->var.p[v - 1].printed, fr->var.p[v - 1].printed = true;
    }
    if (again) d->shown = true;
  }
  bool pack = body && !again && q.v, prev = false;
  if (pack) bprintf(&o->b, "#pragma pack(push,%u)\n", (u32)q.v);
  for (u32 v = q.a; v; v = a->nd.p[v].next) {
    const Node w = a->nd.p[v];
    if (w.op == N_TAGDECL || (w.op == N_TYPEDEF && again)) continue;
    if (w.sym != NONE && w.op != N_TYPEDEF && (!wanted(fr, u, w.sym) || moved(fr, u, w.sym))) continue;
    bool in = w.sym != NONE && w.op != N_TYPEDEF && (hoist ? a->sy.p[w.sym].link != LK_EXTERNAL : inner(fr, u, w.sym));
    bool split = w.op == N_VAR || in != prev;
    prev = in, o->fill = 0, o->bare = false;
    o->in = in || (w.sym != NONE && (a->sy.p[w.sym].flags & SF_WEAK) && !owns(fr, u, w.sym));
    if (w.op == N_VAR && w.sym != NONE) fill_from(fr, u, o, w.sym);
    if (kept++ && split) put_text(o, ";", TK_PUNCT);
    if (kept == 1 || split) put_spec(fr, u, o, q.tb, se, in, hoist);
    else put_text(o, ",", TK_PUNCT);
    if (kept == 1 && d && !again) d->shown = true;
    if (w.op == N_VAR) put_var(fr, u, o, v, in, hoist);
    else put_value(fr, u, o, w.tb, w.te, hoist);
  }
  o->in = o->bare = false, o->fill = 0;
  bool tag_only = q.a && a->nd.p[q.a].op == N_TAGDECL;
  if (!kept && !again && (body || tag_only) && !hoist) put_spec(fr, u, o, q.tb, se, false, false), kept = 1;
  if (d) d->shown = true;
  if (kept) put_text(o, ";", TK_PUNCT), bputs(&o->b, "\n"), o->k = 0;
  if (pack) bputs(&o->b, "#pragma pack(pop)\n");
}
static void put_head(Front *fr, Tu *u, Out *o, u32 n, bool proto) {
  Ast *a = u->a;
  const Node q = a->nd.p[n];
  u32 end = a->nd.p[q.a].tb, i = q.tb;
  while (i < end && a->bind[i] != q.sym) i++;
  o->in = inner(fr, u, q.sym);
  put_spec(fr, u, o, q.tb, i, o->in, false);
  if (proto && a->ty.p[a->sy.p[q.sym].type].oldstyle) {
    put_tok(fr, u, o, i), put_text(o, "(", TK_PUNCT);
    for (u32 p = q.b, k = 0; p; p = a->nd.p[p].next) {
      u32 t = a->sy.p[a->nd.p[p].sym].type, c = ctype(fr, u, a->ty.p[t].k == TY_FLOAT ? TY_DOUBLE : ty_int(a, t) ? ty_promote(a, t) : t);
      if (c != NONE) bprintf(&o->b, "%s%s", k++ ? ", " : "", fr->m->ct.p[c].name);
    }
    if (!q.b) put_text(o, "void", TK_ID);
    put_text(o, ")", TK_PUNCT), o->in = false;
    return;
  }
  put_range(fr, u, o, i, end), o->in = false;
}

typedef struct { u32 tb, te; const char *s; } Swap;
typedef Vec(Swap) Swaps;
static void find_strings(Front *fr, Tu *u, u32 n, Swaps *out) {
  const Ast *a = u->a;
  const Node q = a->nd.p[n];
  if (q.op == S_ASM || (q.op == N_VAR && q.sym != NONE && (a->sy.p[q.sym].storage == K_static || a->sy.p[q.sym].flags & SF_STATIC))) return;
  if (q.op == E_INIT || (q.op == N_VAR && q.a && a->nd.p[cf_strip(a, q.a)].op == E_STR && a->ty.p[q.type].k == TY_ARRAY)) return;
  if (q.op == E_STR && u->x[q.tb].k == TK_STR) {
    u32 elem = (u32)a->ty.p[a->ty.p[q.type].base].size;
    if (elem != 1 || q.v < 2) return;
    const char *s = hard_str(fr->m, str_sym(fr, q.a, (u32)q.v, elem));
    vpush(*out, ((Swap){q.tb, q.te, xfmt("(*(char (*)[%llu])%s)", (unsigned long long)q.v, s)}));
    return;
  }
  VecU k = {0};
  kids(a, n, &k);
  for (u32 i = 0; i < k.n; i++) find_strings(fr, u, k.p[i], out);
  free(k.p);
}
static void put_native(Front *fr, Tu *u, Out *o, u32 n) {
  const Ast *a = u->a;
  Swaps s = {0};
  if (fr->m->opt.strings) find_strings(fr, u, a->nd.p[n].a, &s);
  for (u32 i = a->nd.p[a->nd.p[n].a].tb, e, k; i < a->nd.p[n].te; i++) {
    for (k = 0; k < s.n && s.p[k].tb != i; k++);
    if (k < s.n) bprintf(&o->b, " %s", s.p[k].s), o->k = TK_PUNCT, o->s = P_RP, i = s.p[k].te - 1;
    else if (mark_attr(u, i, &e)) i = e;
    else put_tok(fr, u, o, i);
  }
  free(s.p);
}
static void put_hoist(Front *fr, Tu *u, Out *o, u32 c) {
  Ast *a = u->a;
  const CSym y = a->sy.p[c];
  if (y.kind == SY_TAG) {
    const Type t = a->ty.p[y.type];
    if (!t.npar) return;
    const CScope *s = a->sc.p + a->sy.p[a->list.p[t.par]].scope;
    u32 open = s->tb, k = open, end = match(u, open, u->exp->n);
    while (k && u->x[k].s != K_struct && u->x[k].s != K_union) k--;
    put_range(fr, u, o, k, u->x[open - 1].k == TK_ID && a->bind[open - 1] == c ? open - 1 : open);
    put_text(o, u->name.p[c], TK_ID), put_text(o, "{", TK_PUNCT);
    put_spec(fr, u, o, open + 1, end, false, true), put_text(o, "}", TK_PUNCT);
    if (u->x[end + 1].s == K___attribute__) {
      u32 d = 0, z = end + 1;
      do put_tok(fr, u, o, ++end), d += u->x[end].s == P_LP, d -= u->x[end].s == P_RP; while (d || end == z);
    }
    put_text(o, ";", TK_PUNCT), bputs(&o->b, "\n"), o->k = 0;
    return;
  }
  if (c >= u->decl.n || !u->decl.p[c]) return;
  u32 n = u->decl.p[c];
  if (y.link == LK_EXTERNAL && name_at(fr, y.name)->tu) return;
  if (moved(fr, u, c)) return;
  for (u32 v = a->nd.p[n].a; v; v = a->nd.p[v].next) {
    if (a->nd.p[v].sym != c) continue;
    if (y.kind == SY_VAR) fill_from(fr, u, o, c);
    put_spec(fr, u, o, a->nd.p[n].tb, spec_end(a, n), y.link != LK_EXTERNAL && y.kind == SY_VAR, true);
    if (a->nd.p[v].op == N_VAR) put_var(fr, u, o, v, true, true);
    else put_value(fr, u, o, a->nd.p[v].tb, a->nd.p[v].te, true);
    o->fill = 0, o->bare = false, put_text(o, ";", TK_PUNCT), bputs(&o->b, "\n"), o->k = 0;
  }
}

static void put_fills(Front *fr) {
  Module *m = fr->m;
  Buf b = {0};
  for (u32 t = 0; t < fr->tu.n; t++) {
    Tu *u = fr->tu.p[t];
    for (u32 k = 0; k < u->fill.n; k++) {
      const Fill f = u->fill.p[k];
      if (moved(fr, u, f.var)) continue;
      const char *s = hard_str(m, f.sym), *to = csym_name(fr, u, f.var);
      if (f.size) bprintf(&b, "  __builtin_memcpy((char *)&%s + %u, %s, %u);\n", to, f.off, s, f.size);
      else bprintf(&b, "  { char *p = %s; __builtin_memcpy((char *)&%s + %u, &p, sizeof p); }\n", s, to, f.off);
    }
  }
  if (!b.n) return;
  const char *id = hard_ident(m);
  irc_ctor(&m->tail, id, "");
  bprintf(&m->tail, "%.*s}\n", (int)b.n, b.p);
  free(b.p);
}

void front_splice(Module *m, Buf *out) {
  Front *fr = m->front;
  Out decl = {0}, code = {0};
  put_fills(fr);
  for (u32 t = 0; t < fr->tu.n; t++) {
    Tu *u = fr->tu.p[t];
    const Ast *a = u->a;
    for (u32 n = a->root; n; n = a->nd.p[n].next) {
      const Node q = a->nd.p[n];
      if (!u->libc && !from_user(fr, u, q.tb)) continue;
      if (q.op == N_ASMDECL) put_range(fr, u, &decl, q.tb, q.te), bputs(&decl.b, "\n"), decl.k = 0;
      if (q.op == N_DECL) put_decl(fr, u, &decl, n, false);
      if (q.op != N_FUNC || !(*flag_at(u, q.sym) & CF_USED) || !owns(fr, u, q.sym)) continue;
      const Fn *f = q.sym < u->fns.n && u->fns.p[q.sym] ? m->fn.p + u->fns.p[q.sym] - 1 : NULL;
      if (f && f->flags & FN_GONE && inner(fr, u, q.sym)) continue;
      put_head(fr, u, &decl, n, true), put_text(&decl, ";", TK_PUNCT), bputs(&decl.b, "\n"), decl.k = 0;
      put_head(fr, u, &code, n, false);
      if (!f) put_native(fr, u, &code, n);
      else bprintf(&code.b, " {%.*s}", (int)f->body.n, f->body.p);
      bputs(&code.b, "\n"), code.k = 0;
    }
    for (u32 k = 0; k < u->hoist.n; k++) put_hoist(fr, u, &decl, u->hoist.p[k]);
  }
  static const char *const quiet[] = {"pragmas", "unknown-warning-option", "unused", "missing-braces", "missing-field-initializers",
    "old-style-definition", "deprecated-non-prototype", "atomic-alignment", "unused-parameter", "strict-prototypes", "sign-compare",
    "unused-function", "unused-variable", "unused-but-set-variable", "unused-value", "unused-label", "int-in-bool-context",
    "maybe-uninitialized", "stringop-overread", "stringop-overflow", "array-bounds"};
  for (u32 i = 0; i < LEN(quiet); i++) bprintf(out, "#pragma GCC diagnostic ignored \"-W%s\"\n", quiet[i]);
  Vec(const char *) seen = {0};
  for (u32 pass = 0; pass < 2; pass++)
    for (u32 t = 0; t < fr->tu.n; t++) {
      const Exp *e = fr->tu.p[t]->exp;
      for (u32 k = 0; k < e->pre.n; k++) {
        bool def = starts(e->pre.p[k], "#define"), dup = false;
        if (def == pass) continue;
        for (u32 z = 0; z < seen.n && !dup; z++) dup = !strcmp(seen.p[z], e->pre.p[k]);
        if (!dup) bprintf(out, "%s\n", e->pre.p[k]), vpush(seen, e->pre.p[k]);
      }
    }
  for (u32 i = 1; i < fr->nm.n; i++)
    if (fr->nm.p[i].used && fr->nm.p[i].macro) bprintf(out, "#undef %s\n", istr(i));
  bput(out, decl.b.p, decl.b.n), bput(out, m->head.p, m->head.n);
  bput(out, code.b.p, code.b.n), bput(out, m->tail.p, m->tail.n);
  free(decl.b.p), free(code.b.p), free(seen.p);
}

static const char *const Roots[] = {"constructor", "__constructor__", "destructor", "__destructor__", "used", "__used__",
  "section", "__section__", "alias", "__alias__", "ifunc", "__ifunc__", "interrupt", "naked", "__naked__"};

static void reach_roots(Front *fr) {
  for (u32 t = 0; t < fr->tu.n; t++) {
    Tu *u = fr->tu.p[t];
    const Ast *a = u->a;
    if (u->libc) continue;
    for (u32 n = a->root; n; n = a->nd.p[n].next) {
      const Node q = a->nd.p[n];
      if (!from_user(fr, u, q.tb)) continue;
      bool root = (q.op == N_FUNC || q.op == N_DECL) && has_word(u, q.tb, q.op == N_FUNC ? name_end(a, n) : q.te, Roots, LEN(Roots));
      for (u32 d = q.op == N_FUNC ? n : q.op == N_DECL ? q.a : 0; d; d = a->nd.p[d].next) {
        u32 c = a->nd.p[d].sym;
        const CSym *y = c == NONE ? NULL : a->sy.p + c;
        if (y && (y->kind == SY_FUNC || y->kind == SY_VAR)) {
          const Name *k = name_at(fr, y->name);
          bool def = shared(y) ? k->tu == u->id + 1 : y->node != NONE;
          if (def && (root || k->keep || (shared(y) && !fr->program))) reach(fr, u, c);
          if (def && root) *flag_at(u, c) |= CF_SEEN;
        }
        if (q.op == N_FUNC) break;
      }
    }
  }
}
static void see(Front *fr, Tu *u, u32 tb, u32 te) {
  for (u32 i = tb; i < te; i++) {
    u32 c = u->x[i].k == TK_ID ? u->a->bind[i] : NONE;
    if (c == NONE) continue;
    const CSym *y = u->a->sy.p + c;
    if (y->link == LK_NONE || (y->kind != SY_FUNC && y->kind != SY_VAR)) continue;
    Name *n = shared(y) ? name_at(fr, y->name) : NULL;
    if (n && n->tu) {
      Tu *w = fr->tu.p[n->tu - 1];
      u32 k = top_of(w, istr(y->name));
      if (k != NONE) *flag_at(w, k) |= CF_SEEN;
    }
    *flag_at(u, c) |= CF_SEEN;
  }
}
static bool escapes(Fn *f, u32 sym) {
  u8 *own = xalloc(NULL, f->ins.n + 1);
  memset(own, 0, f->ins.n + 1);
  bool grow = false, out = false;
  for (u32 v = 1; v < f->ins.n; v++) if (f->ins.p[v].op == OP_ADDR && f->ins.p[v].sym == sym) own[v] = grow = true;
  while (grow && !out) {
    grow = false;
    for (u32 b = 0; b < f->blk.n && !out; b++)
      for (u32 k = 0; k < f->blk.p[b].ins.n && !out; k++) {
        u32 v = f->blk.p[b].ins.p[k], *use[64], n = ir_uses(f, f->ins.p + v, use, LEN(use));
        const Ins *i = f->ins.p + v;
        if (n > LEN(use)) n = LEN(use);
        for (u32 z = 0; z < n; z++) {
          if (!own[*use[z]]) continue;
          bool through = i->op == OP_PADD || i->op == OP_PHI || i->op == OP_SELECT;
          bool at = (i->op == OP_LOAD || i->op == OP_MSET) || (i->op == OP_STORE && use[z] == &i->a && !own[i->b]) || i->op == OP_MCOPY
                    || (i->op >= OP_EQ && i->op <= OP_SLE);
          if (through && !own[v]) own[v] = 1, grow = true;
          if (!through && !at) out = true;
        }
        if (i->op == OP_CALL || i->op == OP_ICALL || i->op == OP_NATIVE)
          for (u32 z = 0; z < i->nlist; z++) out |= own[f->pool.p[i->list + z]];
      }
  }
  return free(own), out;
}
static void privacy(Front *fr, bool data) {
  Module *m = fr->m;
  for (u32 t = 0; t < fr->tu.n; t++) {
    Tu *u = fr->tu.p[t];
    const u32 n = u->a->sy.n;
    for (u32 c = 0; c < n; c++) {
      const CSym *y = u->a->sy.p + c;
      if ((y->kind != SY_FUNC && y->kind != SY_VAR) || y->link == LK_NONE || *flag_at(u, c) & CF_SEEN || y->flags & (SF_PIN | SF_THREAD)) continue;
      u32 s = shared(y) ? name_at(fr, y->name)->sym : c < u->sym.n ? u->sym.p[c] : 0;
      if (!s || (!y->scope && !inner(fr, u, c)) || (shared(y) && name_at(fr, y->name)->tu != u->id + 1)) continue;
      if (y->kind == SY_FUNC) m->sym.p[s - 1].flags |= SYM_PRIVATE;
      else if (data) {
        bool out = false;
        for (u32 k = 0; k < m->fn.n && !out; k++) out = m->fn.p[k].blk.n && escapes(m->fn.p + k, s - 1);
        if (!out) m->sym.p[s - 1].flags |= SYM_PRIVATE;
      }
    }
  }
}
static void spread_seal(Front *fr) {
  Module *m = fr->m;
  bool any = false;
  for (u32 k = 0; k < m->fn.n; k++) any |= m->fn.p[k].flags & FN_SEALED;
  if (!any) return;
  u8 *open = xalloc(NULL, m->fn.n + 1);
  for (u32 k = 0; k < m->fn.n; k++) open[k] = !(m->sym.p[m->fn.p[k].sym].flags & SYM_PRIVATE);
  for (bool grow = true; grow;) {
    grow = false;
    for (u32 k = 0; k < m->fn.n; k++) {
      const Fn *f = m->fn.p + k;
      if (!open[k] || f->flags & FN_SEALED) continue;
      for (u32 v = 1; v < f->ins.n; v++) {
        const Ins *i = f->ins.p + v;
        u32 to = i->op == OP_CALL || i->op == OP_ADDR ? m->sym.p[i->sym].fn : NONE;
        if (to != NONE && !open[to]) open[to] = 1, grow = true;
      }
    }
  }
  bool told = false;
  for (u32 k = 0; k < m->fn.n; k++) if (!open[k]) m->fn.p[k].flags |= FN_SEALED;
  for (u32 k = 0; k < m->fn.n && !told; k++)
    for (u32 v = 1; m->fn.p[k].flags & FN_SEALED && v < m->fn.p[k].ins.n && !told; v++) {
      const Ins *i = m->fn.p[k].ins.p + v;
      const Sym *s = i->op == OP_CALL ? m->sym.p + i->sym : NULL;
      if (!s || s->fn == NONE || m->fn.p[s->fn].flags & FN_SEALED || s->std) continue;
      warn("%s is sealed but calls %s, which is not", m->fn.p[k].src, m->fn.p[s->fn].src), told = true;
    }
  free(open);
}

bool front_main(const Module *m) {
  Front *fr = m->front;
  return fr && name_at(fr, K_main)->tu;
}

void front_lower(Module *m, bool program, char *const *keep, u32 nkeep) {
  Front *fr = m->front;
  bool libc = false;
  fr->program = program;
  for (u32 k = 0; k < nkeep; k++) name_at(fr, cf_interns(keep[k]))->keep = 1;
  for (u32 t = 0; t < fr->tu.n; t++) {
    keep_strings(fr, fr->tu.p[t]);
    for (u32 k = 0; k < LEN(Libc); k++) libc |= top_of(fr->tu.p[t], Libc[k]) != NONE;
  }
  if (libc) front_parse(m, NULL, NULL, 0);
  for (u32 i = fr->env->narg; fr->fma && i; i--) {
    const char *s = fr->env->arg[i - 1];
    if (!starts(s, "-ffp-contract=")) continue;
    fr->fma = strcmp(s, "-ffp-contract=off") != 0;
    break;
  }
  name_values(fr), name_types(fr), reach_roots(fr);
  for (bool more = true; more;) {
    more = false;
    for (u32 t = 0; t < fr->tu.n; t++) {
      Tu *u = fr->tu.p[t];
      const Ast *a = u->a;
      for (u32 n = a->root; n; n = a->nd.p[n].next) {
        u32 c = a->nd.p[n].sym;
        if (a->nd.p[n].op != N_FUNC || (!u->libc && !from_user(fr, u, a->nd.p[n].tb))) continue;
        if (!(*flag_at(u, c) & CF_USED) || *flag_at(u, c) & CF_SKIP || !owns(fr, u, c)) continue;
        *flag_at(u, c) |= CF_SKIP, more = true;
        u8 mark = shared(a->sy.p + c) ? name_at(fr, a->sy.p[c].name)->mark : a->sy.p[c].mark;
        if (mark & MARK_NONE) vpush(fr->stay, ((Stay){t, n, sym_of(fr, u, c), NULL, false}));
        else lower(fr, u, n, mark);
      }
    }
  }
  u32 bad = 0;
  for (u32 k = 0; k < fr->stay.n; k++) {
    const Stay s = fr->stay.p[k];
    Tu *u = fr->tu.p[s.tu];
    const Node q = u->a->nd.p[s.node];
    see(fr, u, u->a->nd.p[q.a].tb, q.te);
    if (!s.why) continue;
    const char *name = istr(u->a->sy.p[q.sym].name);
    if (s.marked) warn("error: %s cannot be protected: %s", name, s.why), bad++;
    else warn("%s stays native: %s", name, s.why);
  }
  if (bad) die("%u marked function%s could not be protected", bad, bad > 1 ? "s" : "");
  for (u32 t = 0; t < fr->tu.n; t++) {
    Tu *u = fr->tu.p[t];
    for (u32 c = 0; c < u->a->sy.n; c++) {
      const CSym y = u->a->sy.p[c];
      if (y.kind != SY_VAR || y.node == NONE || y.link == LK_NONE || (!u->libc && !from_user(fr, u, u->a->nd.p[y.node].tb))) continue;
      if (y.scope ? !(*flag_at(u, c) & CF_HOIST) : !(*flag_at(u, c) & CF_USED)) continue;
      if (shared(&y) && name_at(fr, y.name)->tu != u->id + 1) continue;
      if (u->a->nd.p[y.node].a) see(fr, u, u->a->nd.p[u->a->nd.p[y.node].a].tb, u->a->nd.p[y.node].te);
      image(fr, u, c);
    }
  }
  privacy(fr, false), spread_seal(fr);
}

void front_prune(Module *m) { privacy(m->front, true); }

void front_load(Module *m, const char *path, char **arg, u32 narg) {
  front_parse(m, path, arg, narg), front_lower(m, front_main(m), NULL, 0);
}
