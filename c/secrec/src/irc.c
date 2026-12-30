#include "guard.h"
#include "hard.h"

static const char *const utype[] = {"void", "unsigned char", "unsigned short", "unsigned", "unsigned long",
  "unsigned __int128", "float", "double", "char *"};
static const char *const stype[] = {"void", "signed char", "short", "int", "long", "__int128"};
static const u8 width[] = {0, 1, 2, 4, 8, 16, 4, 8, 8};

void irc_type(const Module *m, const Ins *i, Buf *out) {
  bputs(out, i->ty == T_NAT ? m->ct.p[i->ct].name : utype[i->ty]);
}

void irc_ctor(Buf *out, const char *name, const char *label) {
  bprintf(out, "#if defined __APPLE__ && !defined __clang__\nstatic __attribute__((constructor)) void %s(void) %s;\n#else\n"
               "static __attribute__((constructor(101))) void %s(void) %s;\n#endif\nstatic void %s(void) {\n",
          name, label, name, label, name);
}

static const char *access_type(Module *m, u8 ty, u32 align) {
  static struct { Module *m; const char *name[T_NAT][6]; } t;
  if (t.m != m) memset(&t, 0, sizeof t), t.m = m;
  if (!align || align > width[ty]) align = width[ty];
  u32 k = 0;
  while (2u << k <= align) k++;
  if (!t.name[ty][k]) {
    t.name[ty][k] = hard_ident(m);
    bprintf(&m->head, "typedef %s %s __attribute__((may_alias, aligned(%u)));\n", utype[ty], t.name[ty][k], 1u << k);
  }
  return t.name[ty][k];
}

static void lit(u8 ty, u64 v, u64 hi, Buf *o) {
  double d;
  float s;
  u32 w = (u32)v;
  switch (ty) {
  case T_I8: bprintf(o, "(unsigned char)%u", (u8)v); break;
  case T_I16: bprintf(o, "(unsigned short)%u", (u16)v); break;
  case T_I32: bprintf(o, "%uu", w); break;
  case T_I64: bprintf(o, "%lluul", (unsigned long long)v); break;
  case T_I128:
    if (hi) bprintf(o, "((unsigned __int128)%lluul << 64 | %lluul)", (unsigned long long)hi, (unsigned long long)v);
    else bprintf(o, "(unsigned __int128)%lluul", (unsigned long long)v);
    break;
  case T_F32:
    memcpy(&s, &w, 4);
    if (s - s == 0) bprintf(o, "(%af)", (double)s);
    else bprintf(o, "((union { unsigned a; float b; }){%#xu}.b)", w);
    break;
  case T_F64:
    memcpy(&d, &v, 8);
    if (d - d == 0) bprintf(o, "(%a)", d);
    else bprintf(o, "((union { unsigned long a; double b; }){%#llxul}.b)", (unsigned long long)v);
    break;
  case T_PTR: bprintf(o, "((char *)%lluul)", (unsigned long long)v); break;
  default: die("internal: constant of type %s", ty_name[ty]);
  }
}

static bool word(char c) { return c == '_' || c == '$' || (c >= '0' && c <= '9') || ((c | 32) >= 'a' && (c | 32) <= 'z'); }

static void native(Fn *f, const Ins *i, const Irc *c, Buf *o) {
  const char *s = i->text;
  for (char q = 0, prev = 0; *s; prev = *s++) {
    if (q) {
      if (*s == '\\' && s[1]) vpush(*o, *s), s++;
      else if (*s == q) q = 0;
    } else if (*s == '"' || (*s == '\'' && !(prev >= '0' && prev <= '9'))) q = *s;
    else if (*s == '$' && s[1] >= '0' && s[1] <= '9' && (u32)(s[1] - '0') < i->nlist && !word(prev)) {
      bprintf(o, "(%s)", c->name(c->ctx, f->pool.p[i->list + (u32)(*++s - '0')]));
      continue;
    }
    vpush(*o, *s);
  }
}

static const char *slot_type(const Module *m, const Slot *s) {
  return s->ty == T_VOID && !s->agg ? "void" : m->ct.p[s->ct].name;
}

static void call(Module *m, Fn *f, const Ins *i, const Irc *c, Buf *o) {
  const Sig *g = m->sig.p + i->sig;
  bool agg = g->ret.agg && i->c, value = i->ty && !agg;
  if (agg) bprintf(o, "*(%s *)%s = ", slot_type(m, &g->ret), c->name(c->ctx, i->c));
  else if (!value && (g->ret.ty || g->ret.agg)) bputs(o, "(void)");
  if (value) bputs(o, "(");
  if (value && i->ty != T_NAT) bprintf(o, "(%s)", utype[i->ty]);
  if (i->op == OP_CALL) {
    const char *at = c->strength > 2 ? hard_address(m, c->rng, i->sym) : NULL;
    if (at) bprintf(o, "((__typeof__(%s) *)%s)(", m->sym.p[i->sym].name, at);
    else bprintf(o, "(%s)(", m->sym.p[i->sym].name);
  }
  else {
    bprintf(o, "((%s (*)(", slot_type(m, &g->ret));
    for (u32 k = 0; k < g->narg; k++) bprintf(o, "%s%s", k ? ", " : "", slot_type(m, g->arg + k));
    bprintf(o, "%s))%s)(", g->variadic ? g->narg ? ", ..." : "" : g->narg ? "" : "void", c->name(c->ctx, i->a));
  }
  for (u32 k = 0; k < i->nlist; k++) {
    const char *v = c->name(c->ctx, f->pool.p[i->list + k]);
    if (k) bputs(o, ", ");
    if (k >= g->narg) bputs(o, v);
    else if (g->arg[k].agg) bprintf(o, "*(%s *)%s", slot_type(m, g->arg + k), v);
    else if (g->arg[k].ty == T_NAT) bputs(o, v);
    else bprintf(o, "(%s)%s", slot_type(m, g->arg + k), v);
  }
  bputs(o, value ? "))" : ");");
}

void irc_ins(Module *m, Fn *f, u32 value, const Irc *c, Buf *o) {
  if (c->strength && hard_ins(m, f, value, c, o)) return;
  const Ins *i = f->ins.p + value;
  const Ins *ia = i->a ? f->ins.p + i->a : NULL, *ib = i->b ? f->ins.p + i->b : NULL;
  const char *a = i->a ? c->name(c->ctx, i->a) : "", *b = i->b ? c->name(c->ctx, i->b) : "";

  bool narrow = i->ty == T_I8 || i->ty == T_I16;
  const char *t = utype[i->ty < T_NAT ? i->ty : 0], *s = stype[i->ty <= T_I128 ? i->ty : 0], *u = narrow ? "(unsigned)" : "";
  const char *sa = ia && ia->ty <= T_I128 ? stype[ia->ty] : "", *op = NULL;
  switch (i->op) {
  case OP_CONST: lit(i->ty, i->imm, i->hi, o); break;
  case OP_COPY: bputs(o, a); break;
  case OP_ADDR: {
    const Sym *y = m->sym.p + i->sym;
    if (y->kind == SYM_STR) bprintf(o, "(%s", hard_str(m, i->sym));
    else bprintf(o, "((char *)%s%s", y->kind == SYM_FUNC ? "" : "&", y->name);
    if (i->imm) bprintf(o, " + %lldl", (long long)i->imm);
    bputs(o, ")");
    break;
  }
  case OP_ADD: op = "+"; break;
  case OP_SUB: op = "-"; break;
  case OP_MUL: op = "*"; break;
  case OP_UDIV: op = "/"; break;
  case OP_UREM: op = "%"; break;
  case OP_AND: op = "&"; break;
  case OP_OR: op = "|"; break;
  case OP_XOR: op = "^"; break;
  case OP_SDIV: case OP_SREM:
    bprintf(o, "(%s)((%s)%s %c (%s)%s)", t, s, a, i->op == OP_SDIV ? '/' : '%', s, b);
    break;
  case OP_SHL: bprintf(o, "(%s)(%s%s << (unsigned)%s)", t, u, a, b); break;
  case OP_LSHR: bprintf(o, "(%s)(%s >> (unsigned)%s)", t, a, b); break;
  case OP_ASHR: bprintf(o, "(%s)((%s)%s >> (unsigned)%s)", t, s, a, b); break;
  case OP_NEG: bprintf(o, "(%s)(0u - %s)", t, a); break;
  case OP_NOT: bprintf(o, "(%s)~%s", t, a); break;
  case OP_EQ: case OP_FEQ: bprintf(o, "(unsigned)(%s == %s)", a, b); break;
  case OP_NE: case OP_FNE: bprintf(o, "(unsigned)(%s != %s)", a, b); break;
  case OP_ULT: case OP_FLT: bprintf(o, "(unsigned)(%s < %s)", a, b); break;
  case OP_ULE: case OP_FLE: bprintf(o, "(unsigned)(%s <= %s)", a, b); break;
  case OP_SLT: bprintf(o, "(unsigned)((%s)%s < (%s)%s)", sa, a, sa, b); break;
  case OP_SLE: bprintf(o, "(unsigned)((%s)%s <= (%s)%s)", sa, a, sa, b); break;
  case OP_SELECT: bprintf(o, "(%s ? %s : %s)", a, b, c->name(c->ctx, i->c)); break;
  case OP_TRUNC: case OP_ZEXT: case OP_U2F: case OP_F2U: case OP_F2F: bprintf(o, "(%s)%s", t, a); break;
  case OP_SEXT: bprintf(o, "(%s)(%s)(%s)%s", t, s, sa, a); break;
  case OP_FADD: op = "+"; break;
  case OP_FSUB: op = "-"; break;
  case OP_FMUL: op = "*"; break;
  case OP_FDIV: op = "/"; break;
  case OP_FNEG: bprintf(o, "(-%s)", a); break;
  case OP_S2F: bprintf(o, "(%s)(%s)%s", t, sa, a); break;
  case OP_F2S: bprintf(o, "(%s)(%s)%s", t, s, a); break;
  case OP_BITCAST:
    if (ia->ty == i->ty && i->ty != T_NAT) { bputs(o, a); break; }
    bputs(o, "((union { "), irc_type(m, ia, o), bputs(o, " a; "), irc_type(m, i, o), bprintf(o, " b; }){.a = %s}.b)", a);
    break;
  case OP_PADD: bprintf(o, "(%s + (long)%s)", a, b); break;
  case OP_P2I: bprintf(o, "(%s)(unsigned long)%s", t, a); break;
  case OP_I2P: bprintf(o, "((char *)(unsigned long)%s)", a); break;
  case OP_LOAD:
    if (i->ty != T_NAT) bprintf(o, "*(%s%s *)%s", i->flags & IF_VOLATILE ? "volatile " : "", access_type(m, i->ty, i->align), a);
    else if (i->flags & IF_VOLATILE) bprintf(o, "*(volatile %s *)%s", m->ct.p[i->ct].name, a);
    else {
      const char *x = hard_ident(m);
      bprintf(o, "({ %s %s; __builtin_memcpy(&%s, %s, sizeof %s); %s; })", m->ct.p[i->ct].name, x, x, a, x, x);
    }
    break;
  case OP_STORE:
    if (ib->ty != T_NAT)
      bprintf(o, "*(%s%s *)%s = %s;", i->flags & IF_VOLATILE ? "volatile " : "", access_type(m, ib->ty, i->align), a, b);
    else if (i->flags & IF_VOLATILE) bprintf(o, "*(volatile %s *)%s = %s;", m->ct.p[ib->ct].name, a, b);
    else {
      const char *x = hard_ident(m);
      bprintf(o, "{ %s %s = %s; __builtin_memcpy(%s, &%s, sizeof %s); }", m->ct.p[ib->ct].name, x, b, a, x, x);
    }
    break;
  case OP_MCOPY:
    if (i->flags & IF_VOLATILE) {
      const char *x = hard_ident(m);
      bprintf(o, "for (unsigned long %s = 0; %s < %lluul; %s++) ((volatile char *)%s)[%s] = ((volatile char *)%s)[%s];",
              x, x, (unsigned long long)i->imm, x, a, x, b, x);
    } else bprintf(o, "__builtin_memcpy(%s, %s, %lluul);", a, b, (unsigned long long)i->imm);
    break;
  case OP_MSET: bprintf(o, "__builtin_memset(%s, %u, %lluul);", a, (u8)i->hi, (unsigned long long)i->imm); break;
  case OP_NATIVE:
    if (i->ty == T_NAT) bputs(o, "(");
    else bprintf(o, "((%s)(", t);
    native(f, i, c, o), bputs(o, !i->ty ? "));" : i->ty == T_NAT ? ")" : "))");
    break;
  case OP_CALL: case OP_ICALL: call(m, f, i, c, o); break;
  default: die("internal: irc_ins cannot emit %s", op_name[i->op]);
  }
  if (op && narrow) bprintf(o, "(%s)(%s%s %s %s)", t, u, a, op, b);
  else if (op) bprintf(o, "(%s %s %s)", a, op, b);
}

typedef struct {
  u8 *strength;
  bool *flat;
  u32 *code, *twin;
  const char **twin_label, **enc, **bias;
  const char *state, *hub, *mul, *inv, *base, *seen, *watch;
  u64 value;
  u32 live;
} Plan;

typedef struct {
  Module *m;
  Fn *f;
  const Irc *c;
  void (*leave)(void *ctx, u32 from, u32 to, Buf *out);
  bool *in, *target;
  const char **label;
  bool *live;
  const Plan *plan;
  Buf *o;
  u32 *decoy, decoys;
} Reg;

typedef struct { u32 **p; u32 cap; } Uses;

static u32 uses_of(Fn *f, u32 v, Uses *u) {
  Ins *i = f->ins.p + v;
  u32 n = ir_uses(f, i, NULL, 0);
  if (n > u->cap) u->cap = 2 * n, u->p = xalloc(u->p, u->cap * sizeof *u->p);
  return ir_uses(f, i, u->p, u->cap);
}

static bool *live_values(Fn *f) {
  bool *live = xalloc(NULL, f->ins.n);
  Uses u = {0};
  VecU work = {0};
  memset(live, 0, f->ins.n);
  for (u32 b = 0; b < f->blk.n; b++)
    for (u32 k = 0; k < f->blk.p[b].ins.n; k++) {
      const Ins *i = f->ins.p + f->blk.p[b].ins.p[k];
      if (i->op == OP_PHI || op_has_effect(i)) vpush(work, f->blk.p[b].ins.p[k]);
    }
  while (work.n)
    for (u32 n = uses_of(f, work.p[--work.n], &u); n--;) if (!live[*u.p[n]]) live[*u.p[n]] = true, vpush(work, *u.p[n]);
  free(u.p), free(work.p);
  return live;
}

static u32 phi_input(const Fn *f, const Ins *i, u32 from) {
  for (u32 k = 0; k < i->nlist; k += 2) if (f->pool.p[i->list + k] == from) return f->pool.p[i->list + k + 1];
  return 0;
}

static void assign(const Irc *c, const Plan *p, u32 v, const char *value, u32 len, const char *end, Buf *o) {
  if (p && p->enc[v]) bprintf(o, "%s = (unsigned long)(%.*s) * %s + %s;%s", p->enc[v], (int)len, value, p->mul, p->bias[v], end);
  else bprintf(o, "%s = %.*s;%s", c->name(c->ctx, v), (int)len, value, end);
}

static void phis(Module *m, Fn *f, u32 from, u32 to, const Irc *c, const Plan *p, Buf *o) {
  const VecU *l = &f->blk.p[to].ins;
  Vec(const char *) tmp = {0};
  u32 n = 0;
  while (n < l->n && f->ins.p[l->p[n]].op == OP_PHI) n++;
  for (u32 k = 0; k < n; k++) {
    u32 v = phi_input(f, f->ins.p + l->p[k], from), j = 0;
    while (j < n && l->p[j] != v) j++;
    vpush(tmp, NULL);
    if (!v || v == l->p[k] || j == n) continue;
    irc_type(m, f->ins.p + v, o);
    bprintf(o, " %s = %s; ", tmp.p[k] = hard_ident(m), c->name(c->ctx, v));
  }
  for (u32 k = 0; k < n; k++) {
    u32 v = phi_input(f, f->ins.p + l->p[k], from);
    const char *x = tmp.p[k] ? tmp.p[k] : v ? c->name(c->ctx, v) : "";
    if (v && v != l->p[k]) assign(c, p, l->p[k], x, (u32)strlen(x), " ", o);
  }
  free(tmp.p);
}

void irc_phis(Module *m, Fn *f, u32 from, u32 to, const Irc *c, Buf *o) { phis(m, f, from, to, c, NULL, o); }

static u32 live_int(Reg *r, u32 b) {
  const VecU *l = &r->f->blk.p[b].ins;
  for (u32 k = l->n; k--;) {
    const Ins *i = r->f->ins.p + l->p[k];
    if (r->live[l->p[k]] && i->ty >= T_I8 && i->ty <= T_I64 && i->op != OP_CONST && !(i->op >= OP_EQ && i->op <= OP_SLE)) return l->p[k];
  }
  return r->plan->live;
}

static void edge(Reg *r, u32 from, u32 to, u32 next) {
  const Plan *p = r->plan;
  Buf *o = r->o;
  bputs(o, "{ ");
  if (!r->in[to]) r->leave(r->c->ctx, from, to, o);
  else {
    phis(r->m, r->f, from, to, r->c, p, o);
    if (p && p->flat && p->flat[to]) {
      unsigned long long base = p->flat[from] ? p->code[from] : 0, d1 = p->code[to] - base, d2 = p->twin[to] - base;
      u32 w = p->twin[to] ? live_int(r, from) : 0;
      if (p->flat[from]) bprintf(o, "%s += %s * ", p->state, p->mul);
      else bprintf(o, "%s = %s + %s + %s * ", p->state, p->base, p->seen, p->mul);
      if (w) bprintf(o, "((unsigned long)%s >> %u & 1 ? %lluul : %lluul); ", r->c->name(r->c->ctx, w), rng_below(r->c->rng, 3), d1, d2);
      else if (r->decoys && !rng_below(r->c->rng, 3) && (w = live_int(r, from))) {
        const char *x = r->c->name(r->c->ctx, w);
        u32 stray = r->decoy[rng_below(r->c->rng, r->decoys)];
        bprintf(o, "((unsigned long)%s * %s * %s ^ (unsigned long)%s ? %lluul : %lluul); ", x, p->mul, p->inv, x,
                (unsigned long long)p->code[stray] - base, d1);
      } else bprintf(o, "%lluul; ", d1);
      bprintf(o, "goto %s; ", p->hub);
    } else if (to != next) r->target[to] = true, bprintf(o, "goto %s; ", r->label[to]);
  }
  bputs(o, "}\n");
}

static void terminator(Reg *r, u32 b, const Ins *i, u32 next) {
  Buf *o = r->o;
  switch (i->op) {
  case OP_JMP: edge(r, b, i->t[0], next); break;
  case OP_BR:
    bprintf(o, i->flags & IF_LIKELY ? "if (__builtin_expect(%s != 0, 1)) " : i->flags & IF_UNLIKELY ? "if (__builtin_expect(%s != 0, 0)) " :
      "if (%s) ", r->c->name(r->c->ctx, i->a));
    edge(r, b, i->t[0], NONE), bputs(o, "else "), edge(r, b, i->t[1], next);
    break;
  case OP_SWITCH: {
    const Ins *a = r->f->ins.p + i->a;
    u64 mask = a->ty >= T_I64 ? ~0ull : (1ull << 8 * width[a->ty]) - 1;
    const char *x = r->c->name(r->c->ctx, i->a);
    if (a->ty == T_I128) bprintf(o, "if (%s >> 64) ", x), edge(r, b, i->t[0], NONE), bputs(o, "else ");
    bool hide = r->plan && r->plan->strength[b] > 1;
    unsigned long long factor = hide ? rng(r->c->rng) | 1 : 1, shift = hide ? rng(r->c->rng) : 0;
    if (hide) bprintf(o, "switch ((unsigned long)%s * %lluul + %lluul) {\n", x, factor, shift);
    else bprintf(o, "switch ((unsigned long)%s) {\n", x);
    for (u32 k = 0; k < i->nlist; k += 2) {
      u32 to = r->f->pool.p[i->list + k + 1];
      bprintf(o, "case %lluul: ", (unsigned long long)(r->f->cases.p[r->f->pool.p[i->list + k]] & mask) * factor + shift);
      if (k + 3 >= i->nlist || r->f->pool.p[i->list + k + 3] != to) edge(r, b, to, NONE);
    }
    bputs(o, "default: "), edge(r, b, i->t[0], NONE), bputs(o, "}\n");
    break;
  }
  case OP_RET: bputs(o, "{ "), r->leave(r->c->ctx, b, NONE, o), bputs(o, "}\n"); break;
  default: bputs(o, "__builtin_unreachable();\n");
  }
}

static void block(Reg *r, u32 b, u32 next, bool entry, Buf *decl) {
  Fn *f = r->f;
  Module *m = r->m;
  const Plan *p = r->plan;
  const VecU *l = &f->blk.p[b].ins;
  Irc c = *r->c;
  Buf x = {0};
  if (p) c.strength = p->strength[b];
  for (u32 j = 0; j < l->n; j++) {
    u32 v = l->p[j];
    const Ins *i = f->ins.p + v;
    bool phi = i->op == OP_PHI, used = i->ty && r->live[v];
    if (op_is_term(i->op)) { terminator(r, b, i, next); break; }
    if (i->op == OP_NOP || i->op == OP_PARAM || (i->ty && !used && !phi && !op_has_effect(i))) continue;
    if (decl && (phi ? !entry : used)) {
      const char *quiet = used && !(p && i->op == OP_CONST) ? "" : "__attribute__((unused)) ";
      const char *init = !p || !p->flat ? "" : i->ty == T_NAT ? " = {0}" : " = 0";
      if (p && p->enc[v]) bprintf(decl, "unsigned long %s%s%s;\n", quiet, p->enc[v], init);
      else irc_type(m, i, decl), bprintf(decl, " %s%s%s;\n", quiet, c.name(c.ctx, v), init);
    }
    if (phi) continue;
    if (i->op == OP_SLOT) {
      const char *s = hard_ident(m);
      bprintf(decl, "_Alignas(%u) char %s[%llu];\n", MAX(i->align, 1), s, (unsigned long long)MAX(i->imm, 1));
      bprintf(r->o, "%s = %s;\n", c.name(c.ctx, v), s);
      continue;
    }
    x.n = 0, irc_ins(m, f, v, &c, &x);
    if (used) assign(&c, p, v, x.p, x.n, "\n", r->o);
    else bprintf(r->o, i->ty ? "(void)%.*s;\n" : "%.*s\n", (int)x.n, x.p);
  }
  free(x.p);
}

static void region(Module *m, Fn *f, const u32 *blk, u32 nblk, const Irc *c, const Plan *p,
                   void (*leave)(void *ctx, u32 from, u32 to, Buf *out), Buf *out) {
  u32 nb = f->blk.n;
  Buf code = {0};
  Reg r = {m, f, c, leave, xalloc(NULL, nb), xalloc(NULL, nb), xalloc(NULL, nb * sizeof *r.label), live_values(f), p, &code, xalloc(NULL, nblk * sizeof *r.decoy), 0};
  u32 *start = xalloc(NULL, (nblk + 1) * sizeof *start);
  bool flat = p && p->flat;
  memset(r.in, 0, nb), memset(r.target, 0, nb);
  for (u32 k = 0; k < nblk; k++) {
    r.in[blk[k]] = true, r.label[blk[k]] = hard_ident(m);
    if (flat && k && p->flat[blk[k]]) r.decoy[r.decoys++] = blk[k];
  }
  for (u32 k = 0; k < nblk; k++) {
    u32 b = blk[k];
    start[k] = code.n;
    if (flat && p->flat[b] && k) r.target[b] = true;
    block(&r, b, k + 1 < nblk && !(flat && p->flat[blk[k + 1]]) ? blk[k + 1] : NONE, !k && b, out);
  }
  start[nblk] = code.n;
  if (flat) {
    bprintf(&code, "%s:;\nswitch ((%s - %s - ", p->hub, p->state, p->base), hard_secret(m, c->rng, p->value, &code);
    bprintf(&code, ") * %s) {\n", p->inv);
    for (u32 k = 1; k < nblk; k++) {
      u32 b = blk[k];
      if (p->flat[b]) bprintf(&code, "case %uul: goto %s;\n", p->code[b], r.label[b]);
      if (p->flat[b] && p->twin[b]) bprintf(&code, "case %uul: goto %s;\n", p->twin[b], p->twin_label[b]);
    }
    bprintf(&code, "default: %s();\n}\n", guard_stop(m));
    for (u32 k = 1; k < nblk; k++)
      if (p->twin[blk[k]]) bprintf(&code, "%s: %s -= %s * %lluul;\n", p->twin_label[blk[k]], p->state, p->mul,
                                   (unsigned long long)p->twin[blk[k]] - p->code[blk[k]]), block(&r, blk[k], NONE, false, NULL);
    bprintf(out, "unsigned long %s = %s((unsigned long)%s), %s = %s + %s + %s * %uul;\n", p->seen, p->watch, p->live ? c->name(c->ctx, p->live) : p->mul,
            p->state, p->base, p->seen, p->mul, p->code[blk[0]]);
  }
  for (u32 k = 0; k < nblk; k++) {
    if (r.target[blk[k]]) bprintf(out, "%s:;\n", r.label[blk[k]]);
    bput(out, code.p + start[k], start[k + 1] - start[k]);
  }
  bput(out, code.p + start[nblk], code.n - start[nblk]);
  free(code.p), free(start), free(r.in), free(r.target), free(r.label), free(r.live), free(r.decoy);
}

static u8 *strengths(const Fn *f, u32 base, u32 heat) {
  u8 *s = xalloc(NULL, f->blk.n);
  for (u32 b = 0; b < f->blk.n; b++) {
    u32 w = heat + f->blk.p[b].depth + 2 * f->blk.p[b].hot;
    s[b] = (u8)(w == 0 ? base : w == 1 ? MIN(base, 2) : MIN(base, 1));
  }
  return s;
}

void irc_region(Module *m, Fn *f, const u32 *blk, u32 nblk, const Irc *c,
                void (*leave)(void *ctx, u32 from, u32 to, Buf *out), Buf *out) {
  if (!c->strength) { region(m, f, blk, nblk, c, NULL, leave, out); return; }
  Plan p = {.strength = strengths(f, c->strength, 0), .enc = xalloc(NULL, f->ins.n * sizeof *p.enc)};
  memset(p.enc, 0, f->ins.n * sizeof *p.enc);
  region(m, f, blk, nblk, c, &p, leave, out);
  free(p.strength), free(p.enc);
}

static bool returns_twice(const Module *m, const Fn *f) {
  for (u32 b = 0; b < f->blk.n; b++)
    for (u32 k = 0; k < f->blk.p[b].ins.n; k++) {
      const Ins *i = f->ins.p + f->blk.p[b].ins.p[k];
      if (i->op == OP_CALL && hard_twice(m->sym.p[i->sym].name)) return true;
    }
  return false;
}

static void stub(Module *m, Fn *f, const char **arg, Buf *out) {
  const Sig *g = m->sig.p + f->sig;
  bool mem = g->ret.agg || g->ret.ty == T_NAT, returns = false, twice = returns_twice(m, f);
  const char *impl = hard_ident(m), *r = hard_ident(m), *sep = "", *t = mem ? "void" : g->ret.ty == T_PTR ? "void *" : utype[g->ret.ty];
  Buf decl = {0}, def = {0}, *b = &f->body;
  for (u32 k = 0; k < f->blk.n; k++) {
    const VecU *l = &f->blk.p[k].ins;
    returns |= l->n && f->ins.p[l->p[l->n - 1]].op == OP_RET;
  }
  if (mem) bprintf(b, "%s %s; ", m->ct.p[g->ret.ct].name, r);
  bprintf(b, "%s%s(", mem || !g->ret.ty ? "" : "return ", impl);
  for (u32 k = 0; k < g->narg + mem; k++) {
    bool ref = k == g->narg || g->arg[k].agg || g->arg[k].ty == T_NAT;
    const char *ty = ref ? "void *" : utype[g->arg[k].ty];
    arg[k] = hard_ident(m);
    bprintf(&decl, "%s%s", sep, ty), bprintf(&def, "%s%s __attribute__((unused)) %s", sep, ty, arg[k]);
    bprintf(b, "%s%s%s", sep, ref ? "(void *)&" : g->arg[k].ty == T_PTR ? "(char *)" : "", k == g->narg ? r : f->param[k]);
    sep = ", ";
  }
  if (!*sep) bputs(&decl, "void"), bputs(&def, "void");
  bputs(b, mem ? "); return " : ");");
  if (mem) bprintf(b, "%s;", r);
  const char *how = twice ? "static __attribute__((noinline" : "static __inline__ __attribute__((always_inline";
  bprintf(&m->head, "%s%s)) %s %s(%.*s) %s;\n", how, returns ? "" : ", noreturn", t, impl, (int)decl.n, decl.p, hard_label(m, impl));
  bprintf(out, "%s)) %s %s(%.*s) {\n", how, t, impl, (int)def.n, def.p);
  free(decl.p), free(def.p);
}

typedef struct { Module *m; Fn *f; const char **name, *ret; } Whole;

static const char *whole_name(void *ctx, u32 v) {
  Whole *w = ctx;
  return w->name[v] ? w->name[v] : (w->name[v] = hard_ident(w->m));
}

static void whole_leave(void *ctx, u32 from, u32 to, Buf *o) {
  Whole *w = ctx;
  const VecU *l = &w->f->blk.p[from].ins;
  const Ins *i = w->f->ins.p + l->p[l->n - 1];
  const Slot *s = &w->m->sig.p[w->f->sig].ret;
  (void)to;
  if (!i->a) bputs(o, s->ty && !s->agg && s->ty != T_NAT ? "return 0; " : "return; ");
  else if (s->agg) bprintf(o, "__builtin_memcpy(%s, %s, %uul); return; ", w->ret, whole_name(w, i->a), w->m->ct.p[s->ct].size);
  else if (s->ty == T_NAT) bprintf(o, "*(%s *)%s = %s; return; ", w->m->ct.p[s->ct].name, w->ret, whole_name(w, i->a));
  else bprintf(o, "return %s; ", whole_name(w, i->a));
}

static void order(Rng *r, u32 *v, u32 n) {
  for (u32 i = n; i > 1; i--) {
    u32 j = rng_below(r, i), t = v[i - 1];
    v[i - 1] = v[j], v[j] = t;
  }
}

static void encode_values(Whole *w, Plan *p, Rng *r) {
  Fn *f = w->f;
  u32 *home = xalloc(NULL, f->ins.n * sizeof *home);
  bool *across = xalloc(NULL, f->ins.n), *hot = xalloc(NULL, f->ins.n);
  Uses u = {0};
  memset(across, 0, f->ins.n), memset(hot, 0, f->ins.n);
  for (u32 b = 0; b < f->blk.n; b++) for (u32 k = 0; k < f->blk.p[b].ins.n; k++) home[f->blk.p[b].ins.p[k]] = b;
  for (u32 b = 0; b < f->blk.n; b++)
    for (u32 k = 0; k < f->blk.p[b].ins.n; k++) {
      u32 v = f->blk.p[b].ins.p[k];
      if (f->ins.p[v].op == OP_PHI) across[v] = true, hot[v] |= !p->flat[b];
      for (u32 n = uses_of(f, v, &u); n--;) across[*u.p[n]] |= home[*u.p[n]] != b, hot[*u.p[n]] |= !p->flat[b];
    }
  for (u32 v = 1; v < f->ins.n; v++) {
    const Ins *i = f->ins.p + v;
    if (!across[v] || hot[v] || !p->flat[home[v]] || w->name[v] || i->ty < T_I8 || i->ty > T_I64 || i->op == OP_CONST) continue;
    unsigned long long k1 = rng(r), k2 = rng(r) | 1;
    p->enc[v] = hard_ident(w->m);
    p->bias[v] = p->live ? xfmt("((unsigned long)%s ^ %lluul) * ((unsigned long)%s + %lluul)", w->name[p->live], k1, w->name[p->live], k2) :
      xfmt("%lluul", k1);
    w->name[v] = xfmt("((%s)((%s - %s) * %s))", utype[i->ty], p->enc[v], p->bias[v], p->inv);
  }
  free(home), free(across), free(hot), free(u.p);
}

static void flatten(Whole *w, Plan *p, u32 *blk, Rng *r) {
  Fn *f = w->f;
  u32 n = f->blk.n, flat = 0, *code = xalloc(NULL, 2 * n * sizeof *code);
  p->flat = xalloc(NULL, n), p->code = xalloc(NULL, n * sizeof *p->code), p->twin = xalloc(NULL, n * sizeof *p->twin);
  p->twin_label = xalloc(NULL, n * sizeof *p->twin_label);
  memset(p->twin, 0, n * sizeof *p->twin);
  for (u32 b = 0; b < n; b++) flat += p->flat[b] = !f->blk.p[b].hot && !f->blk.p[b].depth;
  hard_pair(w->m, r, &p->mul, &p->inv, &p->base);
  if (flat < 3) {
    free(p->flat), free(code), p->flat = NULL;
    return;
  }
  p->state = hard_ident(w->m), p->hub = hard_ident(w->m), p->seen = hard_ident(w->m), p->watch = hard_watch(w->m, r, &p->value);
  for (u32 i = 0; i < 2 * n; i++) code[i] = i + 1;
  order(r, code, 2 * n), order(r, blk + 1, n - 1);
  for (u32 b = 0; b < n; b++) {
    p->code[b] = code[b];
    if (b && p->flat[b] && f->blk.p[b].ins.n <= 14 && !rng_below(r, 3) && (!w->m->opt.small || f->sens >= 100)) p->twin[b] = code[n + b], p->twin_label[b] = hard_ident(w->m);
  }
  encode_values(w, p, r);
  free(code);
}

void irc_fn(Module *m, Fn *f, u32 strength) { irc_hard(m, f, strength, 0); }

void irc_hard(Module *m, Fn *f, u32 strength, u32 heat) {
  const Sig *g = m->sig.p + f->sig;
  Whole w = {m, f, xalloc(NULL, f->ins.n * sizeof *w.name), NULL};
  const char **arg = xalloc(NULL, (g->narg + 1) * sizeof *arg);
  u32 *blk = xalloc(NULL, f->blk.n * sizeof *blk);
  Rng r;
  rng_seed(&r, m->opt.seed, f->name);
  Irc c = {whole_name, &w, &r, strength};
  Buf head = {0}, body = {0};
  Plan p = {0};
  memset(w.name, 0, f->ins.n * sizeof *w.name);
  stub(m, f, arg, &head), w.ret = arg[g->narg];
  for (u32 b = 0; b < f->blk.n; b++) {
    blk[b] = b;
    for (u32 k = 0; k < f->blk.p[b].ins.n; k++) {
      u32 v = f->blk.p[b].ins.p[k], a = (u32)f->ins.p[v].imm;
      if (f->ins.p[v].op != OP_PARAM) continue;
      w.name[v] = g->arg[a].agg ? xfmt("((char *)%s)", arg[a]) : g->arg[a].ty == T_NAT ? xfmt("(*(%s *)%s)", m->ct.p[g->arg[a].ct].name, arg[a]) : arg[a];
      if (f->ins.p[v].ty >= T_I8 && f->ins.p[v].ty <= T_I64) p.live = v;
    }
  }
  if (strength) {
    p.strength = strengths(f, strength, heat);
    p.enc = xalloc(NULL, f->ins.n * sizeof *p.enc), p.bias = xalloc(NULL, f->ins.n * sizeof *p.bias);
    memset(p.enc, 0, f->ins.n * sizeof *p.enc);
    if (strength > 1 && !heat && !returns_twice(m, f)) flatten(&w, &p, blk, &r);
  }
  region(m, f, blk, f->blk.n, &c, strength ? &p : NULL, whole_leave, &body);
  bput(&m->tail, head.p, head.n), bput(&m->tail, body.p, body.n), bputs(&m->tail, "}\n");
  free(head.p), free(body.p), free(blk), free(arg), free(w.name);
  free(p.strength), free(p.flat), free(p.code), free(p.twin), free(p.twin_label), free(p.enc), free(p.bias);
}
