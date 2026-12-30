#include "hard.h"
#include "vm.h"

enum { POWER_UNSET, POWER_LIGHT, POWER_STRONG, POWER_FULL };

typedef struct { VecU rpo; u32 *num, *idom, *tin, *tout, *home; } Dom;

static Rng R;
static Module *Seeded;
static Graph G;
static u32 **Use, Uses, Buried, Absorbed, Cuts, Joined, Shells;

#define EACH_BLOCK(f, b) for (u32 b = 0; b < (f)->blk.n; b++)
#define EACH_INS(f, b, k) for (u32 k = 0; k < (f)->blk.p[b].ins.n; k++)
#define AT(f, b, k) ((f)->ins.p + (f)->blk.p[b].ins.p[k])

static u32 uses(Fn *f, Ins *i) {
  u32 n = ir_uses(f, i, Use, Uses);
  if (n <= Uses) return n;
  Uses = n + 64, Use = xalloc(Use, Uses * sizeof *Use);
  return ir_uses(f, i, Use, Uses);
}

static void *zalloc(size_t n) { return memset(xalloc(NULL, n), 0, n); }

static void shuffle(u32 *v, u32 n) {
  for (u32 i = n; i > 1; i--) {
    u32 j = rng_below(&R, i), t = v[i - 1];
    v[i - 1] = v[j], v[j] = t;
  }
}

static bool lists(const VecU *l, u32 x) {
  for (u32 k = 0; k < l->n; k++) if (l->p[k] == x) return true;
  return false;
}

static void include(VecU *l, u32 x) { if (!lists(l, x)) vpush(*l, x); }

static VecU succs(const Fn *f, u32 b) {
  const u32 *s;
  VecU l = {0};
  for (u32 n = ir_succ(f, b, &s), k = 0; k < n; k++) include(&l, s[k]);
  return l;
}

static Ins *term(Fn *f, u32 b) { return AT(f, b, f->blk.p[b].ins.n - 1); }

static u32 new_block(Fn *f, double freq) {
  vpush(f->blk, ((Block){.loop = NONE, .freq = (float)freq}));
  return f->blk.n - 1;
}

static u32 weight(const Ins *i) {
  switch (i->op) {
  case OP_NOP: case OP_CONST: case OP_PARAM: case OP_ADDR: case OP_SLOT: case OP_PHI: case OP_TRUNC: case OP_COPY: return 0;
  case OP_UDIV: case OP_SDIV: case OP_UREM: case OP_SREM: case OP_FDIV: case OP_CALL: case OP_ICALL: return 8;
  case OP_MCOPY: case OP_MSET: return 4 + (u32)MIN(i->imm / 16, 1u << 20);
  default: return 1;
  }
}

static u32 block_cost(const Fn *f, u32 b) {
  u32 n = 0;
  EACH_INS(f, b, k) n += weight(AT(f, b, k));
  return n;
}

static bool active(const Fn *f) { return f->level != L_NONE && f->blk.n && !(f->flags & FN_GONE); }

static bool contains(const char *s, const char *const *list) {
  for (; *list; list++) if (strstr(s, *list)) return true;
  return false;
}

static bool named(const char *s, const char *const *list) {
  if (!s) return false;
  if (!strncmp(s, "__builtin_", 10)) s += 10;
  for (; *list; list++) if (!strcmp(s, *list)) return true;
  return false;
}

static bool alike(const Fn *f, const Fn *g) { return f->level == g->level && !((f->flags ^ g->flags) & FN_SEALED); }

static u8 text_traits(const char *s) {
  static const char *const jumps[] = {"setjmp", "vfork", "getcontext", "swapcontext", NULL};
  static const char *const frame[] = {"va_start", "alloca", "frame_address", "return_address", "stack_save", NULL};
  static const char *const code[] = {"asm", NULL};
  return (contains(s, jumps) ? HAS_JUMPS : 0) | (contains(s, frame) ? HAS_FRAME : 0) | (contains(s, code) ? HAS_ASM : 0);
}

static u8 ins_traits(const Module *m, const Ins *i) {
  if (i->op == OP_NATIVE) return i->text ? text_traits(i->text) : 0;
  if (i->op != OP_CALL && i->op != OP_ADDR) return 0;
  const Sym *y = m->sym.p + i->sym;
  return y->kind == SYM_FUNC && y->name && y->fn == NONE ? text_traits(y->name) & ~HAS_ASM : 0;
}

static u32 target(const Module *m, const Ins *i) {
  if ((i->op != OP_CALL && i->op != OP_ADDR) || m->sym.p[i->sym].kind != SYM_FUNC) return NONE;
  return m->sym.p[i->sym].fn;
}

static void check(Module *m, u32 k, const char *step) {
  Buf why = {0};
  if (!ir_verify(m, m->fn.p + k, &why)) die("internal: after %s: %s", step, why.p);
  free(why.p);
}

static void dom_free(Dom *d) {
  free(d->rpo.p), free(d->num), free(d->idom), free(d->tin), free(d->tout), free(d->home);
  *d = (Dom){0};
}

static u32 meet(const Dom *d, u32 x, u32 y) {
  while (x != y) {
    while (d->num[x] > d->num[y]) x = d->idom[x];
    while (d->num[y] > d->num[x]) y = d->idom[y];
  }
  return x;
}

static void find_dom(Fn *f, Dom *d) {
  u32 nb = f->blk.n;
  const u32 *s;
  VecU st = {0}, at = {0};
  *d = (Dom){{0}, xalloc(NULL, nb * sizeof(u32)), xalloc(NULL, nb * sizeof(u32)), zalloc(nb * sizeof(u32)),
    zalloc(nb * sizeof(u32)), xalloc(NULL, f->ins.n * sizeof(u32))};
  ir_preds(f);
  for (u32 b = 0; b < nb; b++) d->num[b] = d->idom[b] = NONE;
  for (u32 v = 0; v < f->ins.n; v++) d->home[v] = NONE;
  EACH_BLOCK(f, b) EACH_INS(f, b, k) d->home[f->blk.p[b].ins.p[k]] = b;
  vpush(st, 0), vpush(at, 0), d->num[0] = 0;
  while (st.n) {
    u32 b = st.p[st.n - 1], n = ir_succ(f, b, &s), k = at.p[at.n - 1]++;
    if (k >= n) { vpush(d->rpo, b), st.n--, at.n--; continue; }
    u32 t = s[k];
    if (d->num[t] == NONE) d->num[t] = 0, vpush(st, t), vpush(at, 0);
  }
  for (u32 i = 0; i < d->rpo.n / 2; i++) {
    u32 t = d->rpo.p[i];
    d->rpo.p[i] = d->rpo.p[d->rpo.n - 1 - i], d->rpo.p[d->rpo.n - 1 - i] = t;
  }
  for (u32 i = 0; i < d->rpo.n; i++) d->num[d->rpo.p[i]] = i;
  d->idom[0] = 0;
  for (bool again = true; again;) {
    again = false;
    for (u32 i = 1; i < d->rpo.n; i++) {
      u32 b = d->rpo.p[i], x = NONE;
      const VecU *p = &f->blk.p[b].pred;
      for (u32 k = 0; k < p->n; k++) if (d->idom[p->p[k]] != NONE) x = x == NONE ? p->p[k] : meet(d, x, p->p[k]);
      if (x != d->idom[b]) d->idom[b] = x, again = true;
    }
  }
  u32 *size = xalloc(NULL, nb * sizeof *size), *next = xalloc(NULL, nb * sizeof *next);
  for (u32 b = 0; b < nb; b++) size[b] = 1;
  for (u32 i = d->rpo.n; i-- > 1;) size[d->idom[d->rpo.p[i]]] += size[d->rpo.p[i]];
  d->tin[0] = 1, d->tout[0] = 1 + size[0], next[0] = 2;
  for (u32 i = 1; i < d->rpo.n; i++) {
    u32 b = d->rpo.p[i], p = d->idom[b];
    d->tin[b] = next[p], next[p] += size[b], next[b] = d->tin[b] + 1, d->tout[b] = d->tin[b] + size[b];
  }
  free(size), free(next), free(st.p), free(at.p);
}

static bool dominates(const Dom *d, u32 a, u32 b) { return d->tin[a] <= d->tin[b] && d->tin[b] < d->tout[a]; }

static void phi_rename(Fn *f, u32 b, u32 from, u32 to) {
  EACH_INS(f, b, k) {
    const Ins *i = AT(f, b, k);
    if (i->op != OP_PHI) break;
    for (u32 j = 0; j < i->nlist; j += 2) if (f->pool.p[i->list + j] == from) f->pool.p[i->list + j] = to;
  }
}

static void retarget(Fn *f, u32 b, u32 from, u32 to) {
  Ins *t = term(f, b);
  if (t->t[0] == from) t->t[0] = to;
  if (t->op == OP_BR && t->t[1] == from) t->t[1] = to;
  if (t->op == OP_SWITCH) for (u32 k = 1; k < t->nlist; k += 2) if (f->pool.p[t->list + k] == from) f->pool.p[t->list + k] = to;
}

static void prepend(Fn *f, u32 b, const VecU *v) {
  VecU *l = &f->blk.p[b].ins;
  if (!v->n) return;
  vgrow(*l, v->n);
  memmove(l->p + v->n, l->p, l->n * sizeof *l->p), memcpy(l->p, v->p, v->n * sizeof *l->p), l->n += v->n;
}

static u32 split_block(Fn *f, u32 b, u32 k) {
  u32 n = new_block(f, f->blk.p[b].freq);
  VecU *l = &f->blk.p[b].ins, *r = &f->blk.p[n].ins;
  for (u32 j = k; j < l->n; j++) vpush(*r, l->p[j]);
  l->n = k;
  f->blk.p[n].hot = f->blk.p[b].hot, f->blk.p[n].depth = f->blk.p[b].depth;
  VecU out = succs(f, n);
  for (u32 j = 0; j < out.n; j++) phi_rename(f, out.p[j], b, n);
  free(out.p);
  return n;
}

static u32 funnel(Fn *f, u32 to, const VecU *from) {
  u32 n = new_block(f, 0);
  double freq = 0;
  EACH_INS(f, to, k) {
    u32 v = f->blk.p[to].ins.p[k], x;
    if (f->ins.p[v].op != OP_PHI) break;
    VecU stay = {0}, move = {0};
    for (u32 j = 0; j < f->ins.p[v].nlist; j += 2) {
      u32 at = f->ins.p[v].list + j, p = f->pool.p[at], y = f->pool.p[at + 1];
      VecU *l = lists(from, p) ? &move : &stay;
      vpush(*l, p), vpush(*l, y);
    }
    if (move.n == 2) x = move.p[1];
    else {
      u32 list = ir_list(f, move.p, move.n);
      x = ir_add(f, n, (Ins){.op = OP_PHI, .ty = f->ins.p[v].ty, .ct = f->ins.p[v].ct, .list = list, .nlist = move.n});
    }
    vpush(stay, n), vpush(stay, x);
    u32 list = ir_list(f, stay.p, stay.n);
    f->ins.p[v].list = list, f->ins.p[v].nlist = stay.n;
    free(stay.p), free(move.p);
  }
  for (u32 k = 0; k < from->n; k++) retarget(f, from->p[k], to, n), freq += f->blk.p[from->p[k]].freq;
  ir_add(f, n, (Ins){.op = OP_JMP, .t = {to}});
  f->blk.p[n].freq = (float)MIN(freq, f->blk.p[to].freq);
  return n;
}

static u32 slot_bytes(const Fn *f) {
  u64 n = 0;
  EACH_INS(f, 0, k) if (AT(f, 0, k)->op == OP_SLOT) n += AT(f, 0, k)->imm;
  return (u32)MIN(n, NONE / 4);
}

typedef struct { u32 *low, *num, clock; VecU stack, *out; } Scc;

static void find_groups(Scc *c, u32 k) {
  c->low[k] = c->num[k] = ++c->clock, vpush(c->stack, k);
  for (u32 e = 0; e < c->out[k].n; e++) {
    u32 g = c->out[k].p[e];
    if (g == k) G.fn.p[k].cyclic = true;
    if (!c->num[g]) find_groups(c, g), c->low[k] = MIN(c->low[k], c->low[g]);
    else if (G.fn.p[g].group == NONE) c->low[k] = MIN(c->low[k], c->num[g]);
  }
  if (c->low[k] != c->num[k]) return;
  for (bool many = c->stack.p[c->stack.n - 1] != k, more = true; more;) {
    u32 g = c->stack.p[--c->stack.n];
    G.fn.p[g].group = k, G.fn.p[g].cyclic |= many, more = g != k;
  }
}

static bool *find_doomed(const Module *m, Fn *f) {
  bool *doom = zalloc(f->blk.n);
  for (bool again = true; again;) {
    again = false;
    EACH_BLOCK(f, b) {
      if (doom[b] || !f->blk.p[b].ins.n) continue;
      bool bad = term(f, b)->op == OP_UNREACHABLE;
      EACH_INS(f, b, k) {
        const Ins *i = AT(f, b, k);
        bad |= (i->flags & IF_NORETURN) || (i->op == OP_CALL && target(m, i) != NONE && G.fn.p[target(m, i)].final);
      }
      VecU s = succs(f, b);
      if (!bad && s.n) {
        bad = true;
        for (u32 k = 0; k < s.n; k++) bad &= doom[s.p[k]];
      }
      free(s.p);
      if (bad) doom[b] = again = true;
    }
  }
  return doom;
}

static void loops_free(Loops *l) {
  for (u32 k = 0; k < l->n; k++) free(l->p[k].blk.p);
  free(l->p);
}

static void local_freq(Module *m, u32 at) {
  Fn *f = m->fn.p + at;
  Loops ls = {0};
  Dom d;
  opt_loops(m, f, &ls), find_dom(f, &d);
  bool *doom = find_doomed(m, f);
  u32 *in = xalloc(NULL, f->blk.n * sizeof *in);
  double *sum = zalloc(f->blk.n * sizeof *sum);
  EACH_BLOCK(f, b) in[b] = NONE, f->blk.p[b].freq = 0;
  for (u32 k = 0; k < ls.n; k++) for (u32 j = 0; j < ls.p[k].blk.n; j++) in[ls.p[k].blk.p[j]] = k;
  sum[0] = 1;
  for (u32 r = 0; r < d.rpo.n; r++) {
    u32 b = d.rpo.p[r], l = in[b];
    double trip = l == NONE ? 1 : ls.p[l].trip ? ls.p[l].trip : 10, x = sum[b], all = 0;
    if (l != NONE && ls.p[l].head == b) x *= trip;
    f->blk.p[b].freq = (float)(x = MIN(x, 1e12));
    VecU s = succs(f, b);
    double *w = xalloc(NULL, (s.n + 1) * sizeof *w);
    const Ins *t = term(f, b);
    for (u32 k = 0; k < s.n; k++) {
      u32 up = in[s.p[k]];
      while (up != NONE && up != l) up = ls.p[up].parent;
      w[k] = doom[s.p[k]] && !doom[b] ? 0.01 : 1;
      if (l != NONE && up != l) w[k] /= trip;
      if (t->op == OP_BR && t->flags & (s.p[k] == t->t[0] ? IF_LIKELY : IF_UNLIKELY)) w[k] *= 20;
      all += w[k];
    }
    for (u32 k = 0; k < s.n; k++) if (d.num[s.p[k]] > r) sum[s.p[k]] += x * w[k] / all;
    free(w), free(s.p);
  }
  loops_free(&ls), free(doom), free(in), free(sum), dom_free(&d);
}

static void reach(Module *m, u32 root) {
  VecU work = {0};
  if (!G.fn.p[root].reached) G.fn.p[root].reached = true, vpush(work, root);
  while (work.n) {
    const Fn *f = m->fn.p + work.p[--work.n];
    EACH_BLOCK(f, b) EACH_INS(f, b, k) {
      const Ins *i = AT(f, b, k);
      u32 g = target(m, i);
      if (g == NONE) continue;
      if (i->op == OP_ADDR) G.fn.p[g].taken = true;
      else G.fn.p[g].sites++;
      if (!G.fn.p[g].reached) G.fn.p[g].reached = true, vpush(work, g);
    }
  }
  free(work.p);
}

const Graph *whole_graph(Module *m) {
  static const char *const once[] = {"pthread_create", "thrd_create", "atexit", "on_exit", "signal", "sigaction", "bsd_signal", NULL};
  u32 nf = m->fn.n;
  G.fn.n = G.site.n = 0;
  for (u32 k = 0; k <= nf; k++) vpush(G.fn, ((FnInfo){.group = NONE}));
  G.fn.n = nf;
  for (u32 k = 0; k < nf; k++) {
    const Fn *f = m->fn.p + k;
    if (!(f->flags & FN_GONE) && (f->level == L_NONE || !(m->sym.p[f->sym].flags & SYM_PRIVATE))) reach(m, k);
  }
  for (u32 y = 0; y < m->sym.n; y++) for (u32 k = 0; k < m->sym.p[y].nrel; k++) {
    u32 g = m->sym.p[m->sym.p[y].rel[k].sym].fn;
    if (m->sym.p[m->sym.p[y].rel[k].sym].kind == SYM_FUNC && g != NONE) reach(m, g), G.fn.p[g].taken = true;
  }
  for (bool again = true; again;) {
    again = false;
    for (u32 k = 0; k < nf; k++) {
      if (!active(m->fn.p + k) || G.fn.p[k].final) continue;
      bool *doom = find_doomed(m, m->fn.p + k);
      if (doom[0]) G.fn.p[k].final = again = true;
      free(doom);
    }
  }
  double *base = zalloc((nf + 1) * sizeof *base), *next = xalloc(NULL, (nf + 1) * sizeof *next), indirect = 0;
  Scc c = {zalloc((nf + 1) * sizeof(u32)), zalloc((nf + 1) * sizeof(u32)), 0, {0}, zalloc((nf + 1) * sizeof(VecU))};
  for (u32 k = 0; k < nf; k++) {
    Fn *f = m->fn.p + k;
    FnInfo *x = G.fn.p + k;
    bool internal = m->sym.p[f->sym].flags & SYM_PRIVATE && !x->taken && f->level != L_NONE;
    f->flags = (u8)((f->flags & ~FN_INTERNAL) | (internal ? FN_INTERNAL : 0));
    if (x->reached && !internal) base[k] = MAX(base[k], 1);
    if (!active(f)) continue;
    local_freq(m, k), x->slots = slot_bytes(f);
    EACH_BLOCK(f, b) {
      x->cost += block_cost(f, b);
      EACH_INS(f, b, j) {
        Ins *i = AT(f, b, j);
        u32 g = target(m, i);
        x->traits |= ins_traits(m, i);
        if (!x->reached) continue;
        if (i->op == OP_CALL && g != NONE && active(m->fn.p + g))
          vpush(G.site, ((CallSite){k, g, f->blk.p[b].freq})), include(c.out + k, g);
        if (i->op == OP_ICALL) indirect += f->blk.p[b].freq;
        if (i->op != OP_CALL || g != NONE || named(m->sym.p[i->sym].name, once)) continue;
        for (u32 n = uses(f, i), q = 0; q < n; q++) {
          u32 h = target(m, f->ins.p + *Use[q]);
          if (h != NONE) base[h] = 100;
        }
      }
    }
  }
  for (u32 k = 0; k < nf; k++) if (!c.num[k]) find_groups(&c, k);
  for (u32 k = 0; k < nf; k++) {
    if (G.fn.p[k].taken) base[k] = MIN(MAX(base[k], indirect), 1e4);
    m->fn.p[k].freq = (float)base[k];
  }
  for (u32 round = 0; round < 10; round++) {
    memcpy(next, base, nf * sizeof *next);
    for (u32 e = 0; e < G.site.n; e++) {
      const CallSite *s = G.site.p + e;
      double share = G.fn.p[s->from].group == G.fn.p[s->to].group ? MIN(s->share, 2) : s->share;
      next[s->to] = MIN(next[s->to] + m->fn.p[s->from].freq * share, 1e12);
    }
    for (u32 k = 0; k < nf; k++) m->fn.p[k].freq = (float)next[k];
  }
  G.total = 0;
  for (u32 k = 0; k < nf; k++) {
    Fn *f = m->fn.p + k;
    if (active(f)) EACH_BLOCK(f, b) f->blk.p[b].freq *= f->freq, G.total += (double)f->blk.p[b].freq * block_cost(f, b);
  }
  G.total = MAX(G.total, 1e5);
  for (u32 k = 0; k < nf; k++) free(c.out[k].p);
  free(base), free(next), free(c.low), free(c.num), free(c.out), free(c.stack.p);
  return &G;
}

static void retire(Fn *f) {
  f->flags |= FN_GONE, f->level = L_NONE, f->blk.n = 0, f->body.n = 0;
  if (!(f->flags & FN_SYNTH)) bputs(&f->body, "__builtin_trap();");
}

static void bury(Module *m) {
  whole_graph(m);
  for (u32 k = 0; k < m->fn.n; k++) {
    Fn *f = m->fn.p + k;
    if (!G.fn.p[k].reached && active(f) && m->sym.p[f->sym].flags & SYM_PRIVATE) retire(f), Buried++;
  }
}

static u32 base_ct(Module *m, u8 ty) {
  static const Ctype base[] = {{"void", 0, 1}, {"unsigned char", 1, 1}, {"unsigned short", 2, 2}, {"unsigned", 4, 4},
    {"unsigned long", 8, 8}, {"unsigned __int128", 16, 16}, {"float", 4, 4}, {"double", 8, 8}, {"char *", 8, 8}};
  for (u32 k = 0; k < m->ct.n; k++) if (!strcmp(m->ct.p[k].name, base[ty].name)) return k;
  vpush(m->ct, base[ty]);
  return m->ct.n - 1;
}

static u32 new_fn(Module *m, u8 ret, const u8 *arg, u32 n, u32 like) {
  const char *name = hard_ident(m), **param = xalloc(NULL, (n + 1) * sizeof *param);
  Sig s = {.ret = {ret, false, ret ? base_ct(m, ret) : 0}, .arg = xalloc(NULL, n * sizeof *s.arg), .narg = n};
  for (u32 k = 0; k < n; k++) s.arg[k] = (Slot){arg[k], false, base_ct(m, arg[k])}, param[k] = hard_ident(m);
  vpush(m->sig, s);
  vpush(m->sym, ((Sym){.kind = SYM_FUNC, .name = name, .sig = m->sig.n - 1, .fn = m->fn.n, .flags = SYM_PRIVATE}));
  vpush(m->fn, ((Fn){.name = name, .sym = m->sym.n - 1, .sig = m->sig.n - 1,
    .level = m->fn.p[like].level, .line = m->fn.p[like].line, .param = param,
    .flags = (u8)(FN_SYNTH | FN_INTERNAL | (m->fn.p[like].flags & FN_SEALED))}));
  return m->fn.n - 1;
}

static u32 copy_ins(const Fn *g, u32 v, Fn *f, const u32 *where, u32 cases) {
  Ins i = g->ins.p[v];
  u32 at = f->pool.n;
  for (u32 e = 0; e < i.nlist; e++) {
    u32 x = g->pool.p[i.list + e];
    if (i.op == OP_SWITCH) x = e & 1 ? where[x] : x + cases;
    if (i.op == OP_PHI && !(e & 1)) x = where[x];
    vpush(f->pool, x);
  }
  i.list = at;
  if (i.op == OP_JMP || i.op == OP_BR || i.op == OP_SWITCH) i.t[0] = where[i.t[0]];
  if (i.op == OP_BR) i.t[1] = where[i.t[1]];
  return ir_new(f, i);
}

static void remap(Fn *f, u32 from, u32 to, const u32 *map) {
  for (u32 b = from; b < to; b++) EACH_INS(f, b, k) {
    Ins *i = AT(f, b, k);
    for (u32 n = uses(f, i), e = 0; e < n; e++) *Use[e] = map[*Use[e]];
  }
}

typedef struct { u32 from; VecU slot; } Lent;
static Vec(Lent) Lents;

static void paste(Module *m, u32 to, u32 b, u32 k, u32 from) {
  Fn *f = m->fn.p + to;
  const Fn *g = m->fn.p + from;
  const Sig *sig = m->sig.p + g->sig;
  u32 cv = f->blk.p[b].ins.p[k], rest = split_block(f, b, k + 1), base = f->blk.n, cases = f->cases.n;
  Ins call = f->ins.p[cv];
  u32 *map = zalloc(g->ins.n * sizeof *map), *where = xalloc(NULL, g->blk.n * sizeof *where);
  VecU head = {0}, rets = {0};
  u32 lent = 0, used = 0;
  while (lent < Lents.n && (Lents.p[lent].from != from || G.fn.p[from].cyclic)) lent++;
  if (lent == Lents.n) vpush(Lents, ((Lent){from, {0}}));
  double scale = g->freq > 0 ? f->blk.p[b].freq / g->freq : 0;
  f->blk.p[b].ins.n--;
  EACH_BLOCK(g, q) where[q] = new_block(f, g->blk.p[q].freq * scale);
  for (u32 q = 0; q < g->cases.n; q++) vpush(f->cases, g->cases.p[q]);
  EACH_BLOCK(g, q) EACH_INS(g, q, j) {
    u32 v = g->blk.p[q].ins.p[j];
    const Ins *i = g->ins.p + v;
    if (i->op == OP_PARAM) {
      map[v] = f->pool.p[call.list + (u32)i->imm];
      if (!sig->arg[i->imm].agg) continue;
      const Ctype *c = m->ct.p + sig->arg[i->imm].ct;
      u32 slot = ir_new(f, (Ins){.op = OP_SLOT, .ty = T_PTR, .imm = c->size, .align = c->align});
      vpush(head, slot);
      ir_add(f, b, (Ins){.op = OP_MCOPY, .a = slot, .b = map[v], .imm = c->size, .align = c->align}), map[v] = slot;
      continue;
    }
    if (i->op == OP_SLOT) {
      VecU *l = &Lents.p[lent].slot;
      if (used == l->n) vpush(*l, ir_new(f, *i)), vpush(head, l->p[used]);
      map[v] = l->p[used++];
      continue;
    }
    map[v] = copy_ins(g, v, f, where, cases), vpush(f->blk.p[where[q]].ins, map[v]);
  }
  remap(f, base, base + g->blk.n, map);
  for (u32 q = base; q < base + g->blk.n; q++) {
    Ins *t = term(f, q);
    if (t->op != OP_RET) continue;
    u32 v = t->a;
    *t = (Ins){.op = OP_JMP, .t = {rest}, .line = t->line};
    if (!v && call.ty) {
      VecU *l = &f->blk.p[q].ins;
      u32 last = l->p[--l->n];
      if (call.ty == T_NAT)
        v = ir_add(f, q, (Ins){.op = OP_NATIVE, .ty = T_NAT, .ct = call.ct, .flags = IF_PURE, .text = xfmt("(%s){0}", m->ct.p[call.ct].name)});
      else v = ir_add(f, q, (Ins){.op = OP_CONST, .ty = call.ty});
      vpush(f->blk.p[q].ins, last);
    }
    vpush(rets, q), vpush(rets, v);
    if (!sig->ret.agg || !call.c || !v) continue;
    const Ctype *c = m->ct.p + sig->ret.ct;
    VecU *l = &f->blk.p[q].ins;
    u32 mv = ir_new(f, (Ins){.op = OP_MCOPY, .a = call.c, .b = v, .imm = c->size, .align = c->align}), last = l->p[l->n - 1];
    l->p[l->n - 1] = mv, vpush(*l, last);
  }
  ir_add(f, b, (Ins){.op = OP_JMP, .t = {where[0]}});
  if (call.ty) {
    VecU def = {0};
    vpush(def, cv);
    if (rets.n) {
      u32 list = ir_list(f, rets.p, rets.n);
      f->ins.p[cv] = (Ins){.op = OP_PHI, .ty = call.ty, .ct = call.ct, .list = list, .nlist = rets.n};
    } else if (call.ty == T_NAT)
      f->ins.p[cv] = (Ins){.op = OP_NATIVE, .ty = T_NAT, .ct = call.ct, .flags = IF_PURE, .text = xfmt("(%s){0}", m->ct.p[call.ct].name)};
    else f->ins.p[cv] = (Ins){.op = OP_CONST, .ty = call.ty};
    prepend(f, rest, &def), free(def.p);
  }
  prepend(f, 0, &head);
  G.fn.p[to].traits |= G.fn.p[from].traits, G.fn.p[to].slots = slot_bytes(f), G.fn.p[to].cost += G.fn.p[from].cost, Absorbed++;
  free(map), free(where), free(head.p), free(rets.p);
}

static bool fits(const Fn *f, const Ins *i, const Sig *s) {
  if (s->variadic || s->narg != i->nlist) return false;
  if (s->ret.agg ? !i->c || i->ty : i->ty && (i->ty != s->ret.ty || (i->ty == T_NAT && i->ct != s->ret.ct))) return false;
  for (u32 k = 0; k < i->nlist; k++) {
    const Ins *a = f->ins.p + f->pool.p[i->list + k];
    if (a->ty != (s->arg[k].agg ? T_PTR : s->arg[k].ty) || (a->ty == T_NAT && a->ct != s->arg[k].ct)) return false;
  }
  return true;
}

static double Growth;

static double work_of(const Fn *g) {
  double sum = 0;
  EACH_BLOCK(g, b) sum += (double)g->blk.p[b].freq * block_cost(g, b);
  return g->freq > 0 ? sum / g->freq : 0;
}

static bool specializes(const Fn *f, const Ins *i, const Fn *g) {
  bool fixed = false, loops = false;
  for (u32 k = 0; k < i->nlist; k++) {
    const Ins *a = f->ins.p + f->pool.p[i->list + k];
    fixed |= a->op == OP_CONST && a->ty >= T_I8 && a->ty <= T_I64;
  }
  EACH_BLOCK(g, b) loops |= g->blk.p[b].depth > 0;
  return fixed && loops;
}

static bool absorbs(const Module *m, u32 at, u32 b, const Ins *i, const bool *done) {
  u32 to = i->op == OP_CALL ? target(m, i) : NONE;
  if (to == NONE || to == at || !done[to]) return false;
  const Fn *f = m->fn.p + at, *g = m->fn.p + to;
  const FnInfo *x = G.fn.p + at, *y = G.fn.p + to;
  if (!active(g) || !alike(f, g) || x->group == y->group || !fits(f, i, m->sig.p + g->sig)) return false;
  if (x->traits & HAS_JUMPS || y->traits & (HAS_JUMPS | HAS_FRAME)) return false;
  bool sole = y->sites == 1 && g->flags & FN_INTERNAL;
  if (y->traits & HAS_ASM && !sole) return false;
  bool special = !m->opt.small && specializes(f, i, g) && f->blk.p[b].freq * work_of(g) > G.total * 0.001;
  u32 room = x->cyclic ? 256 : x->taken ? special ? 4096 : 256 : 16384;
  if (y->slots > room || x->slots + y->slots > 65536) return false;
  if (x->cost + y->cost > 9000) return false;
  if (sole) return true;
  if (m->opt.small) return y->cost <= 4 + i->nlist;
  double part = (double)f->blk.p[b].freq * 12 / G.total;
  if (part > 0.01) return y->cost <= 900 && Growth > -20000;
  if (special) return y->cost <= 900 && Growth > -12000;
  if (part > 0.001 || f->blk.p[b].depth) return y->cost <= 260 && Growth > -4000;
  return y->cost <= 16 + rng_below(&R, 32) && Growth > 0;
}

static void absorb_into(Module *m, u32 at, bool *seen, bool *done) {
  Fn *f = m->fn.p + at;
  seen[at] = true;
  EACH_BLOCK(f, b) EACH_INS(f, b, k) {
    u32 g = AT(f, b, k)->op == OP_CALL ? target(m, AT(f, b, k)) : NONE;
    if (g != NONE && !seen[g] && active(m->fn.p + g)) absorb_into(m, g, seen, done);
  }
  bool any = false;
  Lents.n = 0;
  for (u32 b = 0; b < f->blk.n; b++) for (u32 k = 0; k < f->blk.p[b].ins.n; k++) {
    if (!absorbs(m, at, b, AT(f, b, k), done)) continue;
    u32 g = target(m, AT(f, b, k));
    if (G.fn.p[g].sites != 1) Growth -= G.fn.p[g].cost;
    paste(m, at, b, k, g), any = true;
    break;
  }
  if (any) {
    opt_run(m, f), G.fn.p[at].cost = 0, G.fn.p[at].slots = slot_bytes(f);
    EACH_BLOCK(f, b) G.fn.p[at].cost += block_cost(f, b);
  }
  done[at] = true;
}

static bool passes(u8 ty) { return (ty >= T_I8 && ty <= T_I64) || ty == T_F32 || ty == T_F64 || ty == T_PTR; }

typedef struct { VecU blk, in, keep, out, exit; u32 phis; bool rets; } Region;

static void region_free(Region *r) { free(r->blk.p), free(r->in.p), free(r->keep.p), free(r->out.p), free(r->exit.p); }

static bool scan_region(const Module *m, Fn *f, const Dom *d, u32 h, bool closed, Region *r) {
  const Slot *ret = &m->sig.p[f->sig].ret;
  bool ok = true;
  *r = (Region){0};
  for (u32 k = 0; ok && k < d->rpo.n; k++) {
    u32 b = d->rpo.p[k];
    bool inside = dominates(d, h, b);
    if (inside) {
      vpush(r->blk, b);
      VecU s = succs(f, b);
      for (u32 j = 0; j < s.n; j++) if (!dominates(d, h, s.p[j])) include(&r->exit, s.p[j]);
      free(s.p);
    }
    for (u32 q = 0; ok && q < f->blk.p[b].ins.n; q++) {
      Ins *i = AT(f, b, q);
      if (inside) {
        if (i->op == OP_PARAM || i->op == OP_SLOT || ins_traits(m, i) & (HAS_FRAME | HAS_JUMPS)) ok = false;
        if (i->op == OP_RET) r->rets = true, ok &= ret->agg || !ret->ty || passes(ret->ty);
      }
      bool mixed = false;
      u32 sent = 0;
      for (u32 n = uses(f, i), e = 0; e < n; e++) {
        u32 v = *Use[e], home = d->home[v];
        u32 p = i->op == OP_PHI ? f->pool.p[i->list + 2 * e] : b;
        if (d->num[p] == NONE) continue;
        const Ins *x = f->ins.p + v;
        bool from = dominates(d, h, p), there = home != NONE && dominates(d, h, home);
        if (i->op == OP_PHI && !inside && from && sent++) ok &= passes(i->ty);
        if (inside && !from && !closed) { mixed = true; continue; }
        if (inside && !there) {
          if (x->op == OP_CONST || x->op == OP_ADDR) include(&r->keep, v);
          else include(&r->in, v), ok &= passes(x->ty);
        } else if (!inside && there) include(&r->out, v), ok &= passes(x->ty);
      }
      if (mixed) r->phis++, ok &= passes(i->ty);
    }
  }
  return ok;
}

static u32 call_ins(Module *m, Fn *f, u32 b, u32 g, const u32 *arg, u32 n, u16 flags) {
  const Fn *t = m->fn.p + g;
  u32 list = ir_list(f, arg, n);
  return ir_add(f, b, (Ins){.op = OP_CALL, .ty = m->sig.p[t->sig].ret.ty, .sym = t->sym, .sig = t->sig, .list = list, .nlist = n, .flags = flags});
}

static u32 field(Fn *f, u32 b, u32 base, u32 k) {
  if (!k) return base;
  u32 c = ir_add(f, b, (Ins){.op = OP_CONST, .ty = T_I64, .imm = 8ull * k});
  return ir_add(f, b, (Ins){.op = OP_PADD, .ty = T_PTR, .a = base, .b = c});
}

static void flood(const Fn *f, const VecU *from, bool back, bool *seen) {
  VecU work = {0};
  for (u32 k = 0; k < from->n; k++) if (!seen[from->p[k]]) seen[from->p[k]] = true, vpush(work, from->p[k]);
  while (work.n) {
    u32 b = work.p[--work.n];
    VecU next = {0};
    if (back) for (u32 k = 0; k < f->blk.p[b].pred.n; k++) vpush(next, f->blk.p[b].pred.p[k]);
    else next = succs(f, b);
    for (u32 k = 0; k < next.n; k++) if (!seen[next.p[k]]) seen[next.p[k]] = true, vpush(work, next.p[k]);
    free(next.p);
  }
  free(work.p);
}

static bool contained(Fn *f, const Dom *d, u32 h, const Region *r, const bool *near, u32 slot, bool *own) {
  bool ok = true;
  memset(own, 0, f->ins.n), own[slot] = true;
  for (u32 k = 0; k < d->rpo.n; k++) EACH_INS(f, d->rpo.p[k], j) {
    const Ins *i = AT(f, d->rpo.p[k], j);
    if ((i->op == OP_PADD || i->op == OP_COPY) && own[i->a]) own[f->blk.p[d->rpo.p[k]].ins.p[j]] = true;
  }
  for (u32 k = 0; ok && k < d->rpo.n; k++) EACH_INS(f, d->rpo.p[k], j) {
    u32 b = d->rpo.p[k], hits = 0;
    Ins *i = AT(f, b, j);
    bool plain = i->op == OP_PADD || i->op == OP_COPY, access = i->op == OP_LOAD || i->op == OP_STORE || i->op == OP_MCOPY || i->op == OP_MSET;
    for (u32 n = uses(f, i), e = 0; e < n; e++) hits += own[*Use[e]];
    if (!hits) continue;
    ok &= (plain || access) && !(i->op == OP_STORE && own[i->b]) && !(access && !dominates(d, h, b) && near[b]);
  }
  for (u32 k = 0; k < r->out.n; k++) ok &= !own[r->out.p[k]];
  for (u32 k = 0; k < r->in.n; k++)
    for (u32 v = r->in.p[k]; ok && own[v] && v != slot; v = f->ins.p[v].a)
      ok &= f->ins.p[v].op == OP_COPY || f->ins.p[f->ins.p[v].b].op == OP_CONST;
  return ok;
}

static u32 rebuild(Fn *f, Fn *g, u32 *map, u32 v) {
  if (map[v]) return map[v];
  Ins i = f->ins.p[v];
  if (i.a) i.a = rebuild(f, g, map, i.a);
  if (i.b) i.b = rebuild(f, g, map, i.b);
  return map[v] = ir_add(g, 0, i);
}

static VecU take_slots(Fn *f, const Dom *d, u32 h, Region *r) {
  VecU taken = {0}, start = {0};
  bool *near = zalloc(f->blk.n), *own = xalloc(NULL, f->ins.n);
  flood(f, &r->exit, false, near);
  bool again = near[h];
  for (u32 k = 0; k < f->blk.p[h].pred.n; k++) if (!dominates(d, h, f->blk.p[h].pred.p[k])) vpush(start, f->blk.p[h].pred.p[k]);
  flood(f, &start, true, near);
  EACH_INS(f, 0, k) {
    u32 slot = f->blk.p[0].ins.p[k], n = 0;
    if (again || f->ins.p[slot].op != OP_SLOT || !contained(f, d, h, r, near, slot, own)) continue;
    for (u32 j = 0; j < r->in.n; j++) if (own[r->in.p[j]]) vpush(taken, r->in.p[j]); else r->in.p[n++] = r->in.p[j];
    r->in.n = n;
  }
  free(near), free(own), free(start.p);
  return taken;
}

static void outline(Module *m, u32 at, u32 h) {
  Fn *f = m->fn.p + at;
  Dom d;
  Region r;
  VecU from = {0};
  find_dom(f, &d);
  for (u32 k = 0; k < f->blk.p[h].pred.n; k++) {
    u32 p = f->blk.p[h].pred.p[k];
    if (d.num[p] != NONE && !dominates(&d, h, p)) vpush(from, p);
  }
  scan_region(m, f, &d, h, false, &r);
  VecU targets = r.exit, blk = r.blk;
  r.exit = r.blk = (VecU){0};
  region_free(&r);
  u32 e = funnel(f, h, &from);
  for (u32 k = 0; k < targets.n; k++) {
    ir_preds(f), from.n = 0;
    for (u32 j = 0; j < blk.n; j++) if (lists(&f->blk.p[targets.p[k]].pred, blk.p[j])) vpush(from, blk.p[j]);
    funnel(f, targets.p[k], &from);
  }
  dom_free(&d), find_dom(f, &d);
  if (!scan_region(m, f, &d, h, true, &r)) die("internal: region of %s changed", f->name);
  VecU taken = take_slots(f, &d, h, &r);
  const Slot ret = m->sig.p[f->sig].ret;
  u8 rty = ret.agg ? T_PTR : ret.ty;
  u32 nex = r.exit.n;
  bool tail = r.rets && !nex, never = !r.rets && !nex, direct = !r.rets && nex == 1 && r.out.n == 1;
  bool codes = nex + r.rets > 1, memory = !tail && !direct && (r.out.n || (r.rets && rty));
  shuffle(r.out.p, r.out.n);
  u32 box = 0;
  if (memory) {
    VecU one = {0};
    vpush(one, ir_new(f, (Ins){.op = OP_SLOT, .ty = T_PTR, .imm = 8ull * (r.out.n + 1), .align = 8}));
    prepend(f, 0, &one), box = one.p[0], vpush(r.in, box), free(one.p);
  }
  shuffle(r.in.p, r.in.n);
  u8 *arg = xalloc(NULL, r.in.n + 1), gty = tail ? rty : direct ? f->ins.p[r.out.p[0]].ty : codes ? T_I32 : T_VOID;
  for (u32 k = 0; k < r.in.n; k++) arg[k] = f->ins.p[r.in.p[k]].ty;
  u32 gi = new_fn(m, gty, arg, r.in.n, at);
  f = m->fn.p + at;
  Fn *g = m->fn.p + gi;
  u32 *map = zalloc(f->ins.n * sizeof *map), *where = xalloc(NULL, f->blk.n * sizeof *where), gbox = 0;
  EACH_BLOCK(f, b) where[b] = NONE;
  new_block(g, f->blk.p[e].freq), where[e] = 0, g->freq = f->blk.p[e].freq;
  for (u32 k = 0; k < r.in.n; k++) {
    u32 v = r.in.p[k];
    map[v] = ir_add(g, 0, (Ins){.op = OP_PARAM, .ty = arg[k], .imm = k});
    if (v == box) gbox = map[v];
  }
  for (u32 k = 0; k < r.keep.n; k++) map[r.keep.p[k]] = ir_add(g, 0, f->ins.p[r.keep.p[k]]);
  for (u32 k = 0; k < taken.n; k++) rebuild(f, g, map, taken.p[k]);
  for (u32 k = 0; k < r.blk.n; k++) where[r.blk.p[k]] = new_block(g, f->blk.p[r.blk.p[k]].freq);
  ir_add(g, 0, (Ins){.op = OP_JMP, .t = {where[h]}});
  for (u32 k = 0; k < f->cases.n; k++) vpush(g->cases, f->cases.p[k]);
  VecU land = {0}, backs = {0};
  for (u32 k = 0; k < nex; k++) for (u32 j = 0; j < r.blk.n; j++)
    if (lists(&f->blk.p[r.exit.p[k]].pred, r.blk.p[j])) vpush(land, r.blk.p[j]);
  for (u32 k = 0; k < r.blk.n; k++) {
    u32 b = r.blk.p[k];
    EACH_INS(f, b, j) {
      u32 v = f->blk.p[b].ins.p[j];
      if (lists(&land, b) && op_is_term(f->ins.p[v].op)) continue;
      if (!tail && f->ins.p[v].op == OP_RET) { vpush(backs, b), vpush(backs, f->ins.p[v].a); continue; }
      u32 x = copy_ins(f, v, g, where, 0);
      map[v] = x, vpush(g->blk.p[where[b]].ins, x);
    }
  }
  remap(g, 1, g->blk.n, map);
  u32 *code = xalloc(NULL, (nex + 1) * sizeof *code);
  for (u32 k = 0; k <= nex; k++) for (bool again = true; again;) {
    code[k] = (u32)rng(&R), again = false;
    for (u32 j = 0; j < k; j++) again |= code[j] == code[k];
  }
  for (u32 k = 0; k < nex; k++) {
    u32 b = where[land.p[k]], out = 0;
    for (u32 j = 0; memory && j < r.out.n; j++) {
      u32 v = r.out.p[j];
      if (!dominates(&d, d.home[v], land.p[k])) continue;
      u32 p = field(g, b, gbox, j);
      ir_add(g, b, (Ins){.op = OP_STORE, .a = p, .b = map[v], .align = 8});
    }
    if (direct) out = map[r.out.p[0]];
    else if (codes) out = ir_add(g, b, (Ins){.op = OP_CONST, .ty = T_I32, .imm = code[k]});
    ir_add(g, b, (Ins){.op = OP_RET, .a = out});
  }
  for (u32 k = 0; k < backs.n; k += 2) {
    u32 b = where[backs.p[k]], out = 0;
    if (backs.p[k + 1]) {
      u32 p = field(g, b, gbox, r.out.n);
      ir_add(g, b, (Ins){.op = OP_STORE, .a = p, .b = map[backs.p[k + 1]], .align = 8});
    }
    if (codes) out = ir_add(g, b, (Ins){.op = OP_CONST, .ty = T_I32, .imm = code[nex]});
    ir_add(g, b, (Ins){.op = OP_RET, .a = out});
  }
  double *lands = xalloc(NULL, (nex + 1) * sizeof *lands);
  for (u32 k = 0; k < nex; k++) lands[k] = f->blk.p[land.p[k]].freq;
  for (u32 k = 0; k < r.blk.n; k++) f->blk.p[r.blk.p[k]].ins.n = 0;
  f->blk.p[e].ins.n--;
  u32 call = call_ins(m, f, e, gi, r.in.p, r.in.n, never ? IF_NORETURN : 0);
  if (never) ir_add(f, e, (Ins){.op = OP_UNREACHABLE});
  else if (tail) ir_add(f, e, (Ins){.op = OP_RET, .a = rty ? call : 0});
  else if (!codes) {
    u32 *to = xalloc(NULL, f->ins.n * sizeof *to), was = f->ins.n;
    for (u32 v = 0; v < was; v++) to[v] = v;
    for (u32 j = 0; j < r.out.n; j++) {
      u32 v = r.out.p[j];
      if (direct) { to[v] = call; continue; }
      u32 p = field(f, e, box, j);
      to[v] = ir_add(f, e, (Ins){.op = OP_LOAD, .ty = f->ins.p[v].ty, .a = p, .align = 8});
    }
    EACH_BLOCK(f, b) EACH_INS(f, b, k) {
      Ins *i = AT(f, b, k);
      for (u32 n = uses(f, i), j = 0; j < n; j++) if (*Use[j] < was) *Use[j] = to[*Use[j]];
    }
    phi_rename(f, r.exit.p[0], land.p[0], e), ir_add(f, e, (Ins){.op = OP_JMP, .t = {r.exit.p[0]}});
    free(to);
  } else {
    VecU pads = {0}, list = {0}, order = {0};
    u32 *defs = zalloc((r.out.n * nex + 1) * sizeof *defs);
    for (u32 k = 0; k < nex + r.rets; k++) {
      u32 b = new_block(f, k < nex ? lands[k] : f->blk.p[e].freq / 2);
      vpush(pads, b), vpush(order, k);
      if (k == nex) {
        u32 x = 0;
        if (rty) {
          u32 p = field(f, b, box, r.out.n);
          x = ir_add(f, b, (Ins){.op = OP_LOAD, .ty = rty, .a = p, .align = 8});
        }
        ir_add(f, b, (Ins){.op = OP_RET, .a = x});
        continue;
      }
      for (u32 j = 0; j < r.out.n; j++) {
        u32 v = r.out.p[j];
        if (!dominates(&d, d.home[v], land.p[k])) continue;
        u32 p = field(f, b, box, j);
        defs[j * nex + k] = ir_add(f, b, (Ins){.op = OP_LOAD, .ty = f->ins.p[v].ty, .a = p, .align = 8});
      }
      phi_rename(f, r.exit.p[k], land.p[k], b), ir_add(f, b, (Ins){.op = OP_JMP, .t = {r.exit.p[k]}});
    }
    shuffle(order.p, order.n);
    for (u32 k = 1; k < order.n; k++) vpush(f->cases, code[order.p[k]]), vpush(list, f->cases.n - 1), vpush(list, pads.p[order.p[k]]);
    u32 l = ir_list(f, list.p, list.n);
    ir_add(f, e, (Ins){.op = OP_SWITCH, .a = call, .t = {pads.p[order.p[0]]}, .list = l, .nlist = list.n});
    for (u32 j = 0; j < r.out.n; j++) {
      VecU bs = {0}, vs = {0};
      for (u32 k = 0; k < nex; k++) if (defs[j * nex + k]) vpush(bs, pads.p[k]), vpush(vs, defs[j * nex + k]);
      opt_repair(m, f, r.out.p[j], bs.p, vs.p, bs.n), free(bs.p), free(vs.p);
    }
    free(pads.p), free(list.p), free(order.p), free(defs);
  }
  opt_clean(m, f), opt_clean(m, g);
  check(m, at, "splitting"), check(m, gi, "splitting"), Cuts++;
  free(map), free(where), free(arg), free(code), free(lands), free(from.p), free(targets.p), free(taken.p), free(blk.p), free(land.p), free(backs.p);
  region_free(&r), dom_free(&d);
}

static void loosen(Fn *f) {
  for (u32 b = 0, n = f->blk.n; b < n; b++) {
    const Block *q = f->blk.p + b;
    u32 k = 0, len = q->ins.n;
    if (q->hot || q->freq * 24 > G.total * 0.0005) continue;
    while (k < len && (AT(f, b, k)->op == OP_PHI || AT(f, b, k)->op == OP_PARAM || AT(f, b, k)->op == OP_SLOT)) k++;
    if (len < k + 6 || !rng_below(&R, 3)) continue;
    u32 to = split_block(f, b, k + 1 + rng_below(&R, len - k - 2));
    ir_add(f, b, (Ins){.op = OP_JMP, .t = {to}});
  }
}

static u32 pick_cut(Module *m, u32 at, u32 want) {
  Fn *f = m->fn.p + at;
  Dom d;
  find_dom(f, &d);
  u32 *cost = zalloc(f->blk.n * sizeof *cost), best = 0, all;
  VecU can = {0};
  double low = 1e30;
  for (u32 k = d.rpo.n; k-- > 0;) {
    u32 b = d.rpo.p[k];
    cost[b] += block_cost(f, b);
    if (k) cost[d.idom[b]] += cost[b];
  }
  all = cost[0];
  for (u32 k = 1; k < d.rpo.n; k++) {
    u32 b = d.rpo.p[k];
    double entry = 0;
    bool hot = false;
    for (u32 j = 0; j < f->blk.p[b].pred.n; j++) {
      u32 p = f->blk.p[b].pred.p[j];
      if (d.num[p] != NONE && !dominates(&d, b, p)) entry += f->blk.p[p].freq, hot |= f->blk.p[p].hot;
    }
    if (hot || cost[b] < 24 || cost[b] * 4 > all * 3 || MIN(entry, f->blk.p[b].freq) * 24 > G.total * 0.0005) continue;
    vpush(can, b);
  }
  shuffle(can.p, can.n);
  for (u32 k = 0; k < MIN(can.n, 64); k++) {
    u32 b = can.p[k], c = cost[b];
    Region r;
    if (scan_region(m, f, &d, b, false, &r) && r.in.n + r.phis <= 8 && r.out.n <= 5 && r.exit.n <= 5) {
      double off = c > want ? (double)c / want - 1 : (double)want / c - 1;
      double score = 10.0 * (r.in.n + r.phis + 2 * r.out.n + 2 * r.exit.n) + 25 * off + rng_below(&R, 50);
      if (score < low) low = score, best = b;
    }
    region_free(&r);
  }
  free(cost), free(can.p), dom_free(&d);
  return best;
}

static void split_all(Module *m) {
  for (u32 k = 0; k < m->fn.n; k++) {
    if (!active(m->fn.p + k)) continue;
    for (u32 round = 0; round < 60; round++) {
      Fn *f = m->fn.p + k;
      u32 cost = 0, limit = 70 + rng_below(&R, 140), h;
      u8 traits = 0;
      EACH_BLOCK(f, b) {
        cost += block_cost(f, b);
        EACH_INS(f, b, j) traits |= ins_traits(m, AT(f, b, j));
      }
      if (cost <= limit || traits & HAS_JUMPS) break;
      loosen(f), h = pick_cut(m, k, limit);
      if (!h) { opt_clean(m, f); break; }
      outline(m, k, h);
    }
  }
}

static bool cold(const Fn *f, double pay) { return f->freq * pay <= G.total * 0.0005; }

static void shell(Module *m, u32 k) {
  const Fn *was = m->fn.p + k;
  const Sig *s = m->sig.p + was->sig;
  const FnInfo *x = G.fn.p + k;
  if (!active(was) || was->flags & (FN_SYNTH | FN_INTERNAL | FN_SEALED) || !x->reached || x->cost < 8 || !cold(was, 14)) return;
  if (x->traits & (HAS_FRAME | HAS_JUMPS) || s->variadic || s->ret.agg || (s->ret.ty && !passes(s->ret.ty)) || s->narg > 12) return;
  u8 ty[12], ret = s->ret.ty;
  u32 n = s->narg, arg[12];
  bool agg = false;
  for (u32 j = 0; j < n; j++) {
    ty[j] = s->arg[j].agg ? T_PTR : s->arg[j].ty, agg |= s->arg[j].agg;
    if (!passes(ty[j])) return;
  }
  u32 gi = new_fn(m, ret, ty, n, k);
  Fn *f = m->fn.p + k, *g = m->fn.p + gi;
  memcpy(&g->ins, &f->ins, sizeof g->ins), memcpy(&g->blk, &f->blk, sizeof g->blk), memcpy(&g->cases, &f->cases, sizeof g->cases);
  g->pool = f->pool, g->freq = f->freq, g->sens = f->sens;
  memset(&f->ins, 0, sizeof f->ins), memset(&f->blk, 0, sizeof f->blk), memset(&f->cases, 0, sizeof f->cases), f->pool = (VecU){0};
  new_block(f, f->freq);
  for (u32 j = 0; j < n; j++) arg[j] = ir_add(f, 0, (Ins){.op = OP_PARAM, .ty = ty[j], .imm = j});
  u32 call = call_ins(m, f, 0, gi, arg, n, x->final ? IF_NORETURN : 0);
  ir_add(f, 0, x->final ? (Ins){.op = OP_UNREACHABLE} : (Ins){.op = OP_RET, .a = ret ? call : 0});
  check(m, k, "wrapping"), Shells++;
  for (u32 q = 0; !agg && q < m->fn.n; q++) {
    Fn *c = m->fn.p + q;
    if (active(c)) EACH_BLOCK(c, b) EACH_INS(c, b, j) {
      Ins *i = AT(c, b, j);
      if (i->op == OP_CALL && target(m, i) == k && fits(c, i, m->sig.p + g->sig)) i->sym = g->sym, i->sig = g->sig;
    }
  }
}

static u32 widen(Fn *f, u32 b, u32 v) {
  u8 ty = f->ins.p[v].ty;
  if (ty == T_I64) return v;
  if (ty == T_F32) v = ir_add(f, b, (Ins){.op = OP_BITCAST, .ty = T_I32, .a = v});
  return ir_add(f, b, (Ins){.op = ty == T_PTR ? OP_P2I : ty == T_F64 ? OP_BITCAST : OP_ZEXT, .ty = T_I64, .a = v});
}

static Ins narrow(Fn *f, u32 b, u32 v, u8 ty) {
  if (ty == T_F32) v = ir_add(f, b, (Ins){.op = OP_TRUNC, .ty = T_I32, .a = v});
  return (Ins){.op = ty == T_I64 ? OP_COPY : ty == T_PTR ? OP_I2P : ty == T_F32 || ty == T_F64 ? OP_BITCAST : OP_TRUNC, .ty = ty, .a = v};
}

typedef struct { u32 fn; u64 code; u32 *place; } Member;
typedef struct { Member *p; u32 n, narg, sel, live, into; u64 mul; } Club;

static void redirect(Module *m, const Club *c, u32 at) {
  Fn *f = m->fn.p + at;
  bool any = false;
  EACH_BLOCK(f, b) {
    VecU old = f->blk.p[b].ins;
    f->blk.p[b].ins = (VecU){0};
    for (u32 k = 0; k < old.n; k++) {
      u32 v = old.p[k], g = f->ins.p[v].op == OP_CALL ? target(m, f->ins.p + v) : NONE, q = 0;
      while (q < c->n && (g == NONE || c->p[q].fn != g)) q++;
      if (q == c->n) { vpush(f->blk.p[b].ins, v); continue; }
      const Ins call = f->ins.p[v];
      const Member *e = c->p + q;
      const Fn *t = m->fn.p + c->into;
      u32 *arg = zalloc((c->narg + 1) * sizeof *arg), pos = 0;
      for (u32 j = 0; j < call.nlist; j++) arg[e->place[j]] = widen(f, b, f->pool.p[call.list + j]);
      for (u32 j = 0; j < c->narg; j++) if (!arg[j]) {
        u32 from = call.nlist ? arg[e->place[rng_below(&R, call.nlist)]] : 0;
        if (!from || rng_below(&R, 2)) {
          u64 bits = rng(&R);
          from = ir_add(f, b, (Ins){.op = OP_CONST, .ty = T_I64, .imm = bits >> rng_below(&R, 60)});
        }
        arg[j] = from;
      }
      u32 sel = ir_add(f, b, (Ins){.op = OP_CONST, .ty = T_I64, .imm = e->code});
      if (c->narg) {
        u32 k1 = ir_add(f, b, (Ins){.op = OP_CONST, .ty = T_I64, .imm = c->mul});
        k1 = ir_add(f, b, (Ins){.op = OP_MUL, .ty = T_I64, .a = arg[c->live], .b = k1});
        sel = ir_add(f, b, (Ins){.op = OP_ADD, .ty = T_I64, .a = k1, .b = sel});
      }
      u32 *all = xalloc(NULL, (c->narg + 1) * sizeof *all);
      for (u32 j = 0; j <= c->narg; j++) all[j] = j == c->sel ? sel : arg[pos++];
      Ins i = {.op = OP_CALL, .ty = call.ty ? T_I64 : T_VOID, .sym = t->sym, .sig = t->sig, .list = ir_list(f, all, c->narg + 1),
        .nlist = c->narg + 1, .flags = call.flags, .line = call.line};
      if (call.ty && call.ty != T_I64) i = narrow(f, b, ir_add(f, b, i), call.ty);
      f->ins.p[v] = i, vpush(f->blk.p[b].ins, v), any = true;
      free(arg), free(all);
    }
    free(old.p);
  }
  if (any) opt_clean(m, f), check(m, at, "merging");
}

static void merge(Module *m, const VecU *who) {
  Club c = {xalloc(NULL, who->n * sizeof *c.p), who->n, 0, 0, 0, 0, rng(&R) | 1};
  bool value = false;
  double freq = 0;
  for (u32 q = 0; q < c.n; q++) {
    const Fn *g = m->fn.p + who->p[q];
    c.narg = MAX(c.narg, m->sig.p[g->sig].narg), value |= m->sig.p[g->sig].ret.ty != T_VOID;
    freq += g->freq;
  }
  for (u32 q = 0; q < c.n; q++) {
    Member *e = c.p + q;
    *e = (Member){who->p[q], rng(&R), xalloc(NULL, (c.narg + 1) * sizeof *e->place)};
    for (u32 j = 0; j < c.narg; j++) e->place[j] = j;
    shuffle(e->place, c.narg);
    for (u32 j = 0; j < q; j++) if (c.p[j].code == e->code) e->code++, j = NONE;
  }
  c.sel = rng_below(&R, c.narg + 1), c.live = rng_below(&R, c.narg);
  u8 *ty = xalloc(NULL, c.narg + 1);
  memset(ty, T_I64, c.narg + 1);
  c.into = new_fn(m, value ? T_I64 : T_VOID, ty, c.narg + 1, who->p[0]), free(ty);
  Fn *f = m->fn.p + c.into;
  VecU params = {0}, list = {0}, slots = {0};
  u32 sel = 0, first = 0;
  f->freq = (float)freq, new_block(f, freq);
  for (u32 j = 0; j <= c.narg; j++) {
    u32 v = ir_add(f, 0, (Ins){.op = OP_PARAM, .ty = T_I64, .imm = j});
    if (j == c.sel) sel = v;
    else vpush(params, v);
  }
  if (c.narg) {
    u32 k = ir_add(f, 0, (Ins){.op = OP_CONST, .ty = T_I64, .imm = c.mul});
    k = ir_add(f, 0, (Ins){.op = OP_MUL, .ty = T_I64, .a = params.p[c.live], .b = k});
    sel = ir_add(f, 0, (Ins){.op = OP_SUB, .ty = T_I64, .a = sel, .b = k});
  }
  for (u32 q = 0; q < c.n; q++) {
    Fn *g = m->fn.p + c.p[q].fn;
    const Sig *s = m->sig.p + g->sig;
    u32 *map = zalloc(g->ins.n * sizeof *map), *where = xalloc(NULL, g->blk.n * sizeof *where), stub = new_block(f, g->freq);
    u32 base = f->blk.n, cases = f->cases.n, taken = 0;
    if (!q) first = stub;
    else vpush(f->cases, c.p[q].code), vpush(list, f->cases.n - 1), vpush(list, stub), cases++;
    EACH_BLOCK(g, b) where[b] = new_block(f, g->blk.p[b].freq);
    for (u32 j = 0; j < g->cases.n; j++) vpush(f->cases, g->cases.p[j]);
    EACH_BLOCK(g, b) EACH_INS(g, b, j) {
      u32 v = g->blk.p[b].ins.p[j];
      const Ins *i = g->ins.p + v;
      if (i->op == OP_PARAM) {
        Ins x = narrow(f, stub, params.p[c.p[q].place[i->imm]], i->ty);
        map[v] = ir_add(f, stub, x);
      } else if (i->op == OP_SLOT) {
        if (taken == slots.n) vpush(slots, ir_new(f, *i));
        Ins *x = f->ins.p + slots.p[taken];
        x->imm = MAX(x->imm, i->imm), x->align = MAX(x->align, i->align), map[v] = slots.p[taken++];
      } else map[v] = copy_ins(g, v, f, where, cases), vpush(f->blk.p[where[b]].ins, map[v]);
    }
    remap(f, base, f->blk.n, map);
    ir_add(f, stub, (Ins){.op = OP_JMP, .t = {where[0]}});
    for (u32 b = base; value && b < base + g->blk.n; b++) {
      if (term(f, b)->op != OP_RET) continue;
      VecU *l = &f->blk.p[b].ins;
      u32 t = l->p[--l->n], v = f->ins.p[t].a;
      v = v && s->ret.ty ? widen(f, b, v) : ir_add(f, b, (Ins){.op = OP_CONST, .ty = T_I64, .imm = rng(&R)});
      f->ins.p[t].a = v, vpush(f->blk.p[b].ins, t);
    }
    free(map), free(where);
  }
  u32 l = ir_list(f, list.p, list.n);
  ir_add(f, 0, (Ins){.op = OP_SWITCH, .a = sel, .t = {first}, .list = l, .nlist = list.n});
  prepend(f, 0, &slots);
  for (u32 q = 0; q < c.n; q++) retire(m->fn.p + c.p[q].fn);
  for (u32 k = 0; k < m->fn.n; k++) if (active(m->fn.p + k)) redirect(m, &c, k);
  opt_clean(m, f), check(m, c.into, "merging"), Joined += c.n;
  for (u32 q = 0; q < c.n; q++) free(c.p[q].place);
  free(c.p), free(params.p), free(list.p), free(slots.p);
}

static bool *odd_calls(const Module *m) {
  bool *odd = zalloc(m->fn.n + 1);
  for (u32 k = 0; k < m->fn.n; k++) {
    const Fn *f = m->fn.p + k;
    if (active(f)) EACH_BLOCK(f, b) EACH_INS(f, b, j) {
      const Ins *i = AT(f, b, j);
      u32 g = i->op == OP_CALL ? target(m, i) : NONE;
      if (g != NONE && !fits(f, i, m->sig.p + m->fn.p[g].sig)) odd[g] = true;
    }
  }
  return odd;
}

static void merge_all(Module *m) {
  bool *odd = odd_calls(m);
  VecU pool[2 * L_MAX + 2] = {0};
  for (u32 k = 0; k < m->fn.n; k++) {
    const Fn *f = m->fn.p + k;
    const Sig *s = m->sig.p + f->sig;
    const FnInfo *x = G.fn.p + k;
    if (!active(f) || !(f->flags & FN_INTERNAL) || !x->reached || odd[k] || !cold(f, 10)) continue;
    if (x->traits || s->variadic || s->ret.agg || (s->ret.ty && !passes(s->ret.ty)) || s->narg > 9) continue;
    if (x->slots > 512 || x->cost > 2500) continue;
    bool ok = true;
    for (u32 j = 0; j < s->narg; j++) ok &= !s->arg[j].agg && passes(s->arg[j].ty);
    if (ok) vpush(pool[2 * f->level + !!(f->flags & FN_SEALED)], k);
  }
  for (u32 l = 0; l < LEN(pool); l++) {
    shuffle(pool[l].p, pool[l].n);
    for (u32 k = 0; k < pool[l].n;) {
      VecU who = {0};
      u32 cost = 0, room = 2 + rng_below(&R, 5);
      while (k < pool[l].n && who.n < room && (who.n < 2 || cost < 1800)) cost += G.fn.p[pool[l].p[k]].cost, vpush(who, pool[l].p[k++]);
      if (pool[l].n - k == 1) vpush(who, pool[l].p[k++]);
      if (who.n > 1) merge(m, &who);
      free(who.p);
    }
    free(pool[l].p);
  }
  free(odd);
}

static bool telling(const Fn *f, u32 v) {
  const Ins *i = f->ins.p + v;
  u64 x = i->imm;
  return i->op == OP_CONST && i->ty >= T_I8 && i->ty <= T_I64 && x > 255 && x & (x - 1) && x & (x + 1) &&
         x != 0xffffffffull && x < 0xffffffffffffff00ull;
}

static bool decides(const Module *m, Fn *f, u32 v, u32 deep, u8 *sens) {
  Ins *i = f->ins.p + v;
  bool any = false;
  if (i->op == OP_CALL && target(m, i) != NONE) return sens[target(m, i)] = MAX(sens[target(m, i)], 120), true;
  if (i->op == OP_CALL) return true;
  if (!deep || i->op == OP_ICALL || i->op == OP_NATIVE || i->op == OP_LOAD) return false;
  u32 n = uses(f, i), *in = xalloc(NULL, (n + 1) * sizeof *in);
  for (u32 k = 0; k < n; k++) in[k] = *Use[k];
  for (u32 k = 0; k < n; k++) any |= decides(m, f, in[k], deep - 1, sens);
  free(in);
  return any;
}

static u32 block_sens(const Module *m, Fn *f, u32 b, const bool *doom, u8 *sens) {
  static const char *const compare[] = {"strcmp", "strncmp", "memcmp", "bcmp", "strcasecmp", "strncasecmp", "timingsafe_bcmp",
    "strcoll", "wcscmp", "wmemcmp", "strstr", "memmem", NULL};
  static const char *const world[] = {"time", "getenv", "gettimeofday", "clock_gettime", "localtime", "gmtime", "mktime", "difftime",
    "sysctl", "sysctlbyname", "ptrace", "gethostname", "getifaddrs", NULL};
  u32 score = 0, mix = 0, all = 0;
  EACH_INS(f, b, k) {
    const Ins *i = AT(f, b, k);
    if (i->op == OP_CALL && m->sym.p[i->sym].fn == NONE) score += named(m->sym.p[i->sym].name, compare) ? 120 : named(m->sym.p[i->sym].name, world) ? 60 : 0;
    if ((i->op == OP_EQ || i->op == OP_NE) && (telling(f, i->a) || telling(f, i->b))) score += 90;
    if (i->op >= OP_ULT && i->op <= OP_SLE && (telling(f, i->a) || telling(f, i->b))) score += 30;
    mix += i->op == OP_XOR || i->op == OP_SHL || i->op == OP_LSHR || i->op == OP_AND || i->op == OP_OR || i->op == OP_NOT ||
           (i->op == OP_MUL && (telling(f, i->a) || telling(f, i->b)));
    all += weight(i);
  }
  if (mix >= 6 && mix * 5 >= all * 2) score += MIN(8 * mix, 120);
  const Ins t = *term(f, b);
  if (t.op == OP_SWITCH) for (u32 k = 0; k < t.nlist; k += 2) if (f->cases.p[f->pool.p[t.list + k]] > 0xffff) { score += 60; break; }
  if (t.op == OP_BR && !doom[b] && doom[t.t[0]] != doom[t.t[1]]) score += decides(m, f, t.a, 6, sens) ? 80 : 30;
  return MIN(score, 255);
}

typedef struct { u32 fn, blk; double rank; } Spot;

static int by_rank(const void *a, const void *b) {
  const Spot *x = a, *y = b;
  if (x->rank != y->rank) return x->rank < y->rank ? -1 : 1;
  return x->fn != y->fn ? x->fn < y->fn ? -1 : 1 : (x->blk > y->blk) - (x->blk < y->blk);
}

void whole_place(Module *m) {
  static const double pay[] = {0, 1, 8, 24};
  whole_graph(m);
  u8 *sens = zalloc(m->fn.n + 1);
  Vec(Spot) spot = {0};
  for (u32 round = 0; round < 2; round++) for (u32 k = 0; k < m->fn.n; k++) {
    Fn *f = m->fn.p + k;
    if (!active(f)) continue;
    bool *doom = find_doomed(m, f);
    u32 top = f->level == L_MAX && m->opt.level != L_MAX ? 255 : sens[k];
    EACH_BLOCK(f, b) f->blk.p[b].sens = (u8)block_sens(m, f, b, doom, sens), top = MAX(top, f->blk.p[b].sens);
    f->sens = (u8)top, free(doom);
  }
  for (u32 k = 0; k < m->fn.n; k++) {
    Fn *f = m->fn.p + k;
    if (!active(f)) continue;
    u32 own = MAX(sens[k], f->level == L_MAX && m->opt.level != L_MAX ? 255 : 0);
    EACH_BLOCK(f, b) {
      Block *q = f->blk.p + b;
      q->sens = (u8)MAX(q->sens, MAX(own, f->sens / 2u));
      vpush(spot, ((Spot){k, b, q->freq / (1 + q->sens / 32.0)}));
    }
  }
  if (spot.n) qsort(spot.p, spot.n, sizeof *spot.p, by_rank);
  double left = m->opt.level == L_MAX ? 1e300 : MAX(G.total * 0.5, 4e6);
  for (u32 k = 0; k < spot.n; k++) {
    const Fn *f = m->fn.p + spot.p[k].fn;
    Block *q = f->blk.p + spot.p[k].blk;
    double work = (double)q->freq * MAX(block_cost(f, spot.p[k].blk), 1);
    u32 power = POWER_FULL;
    if (q->hot && m->opt.level != L_MAX && f->level != L_MAX) power = q->sens >= 100 && work < G.total * 0.2 ? POWER_STRONG : POWER_LIGHT;
    while (power > POWER_LIGHT && work * pay[power] > left) power--;
    left -= work * pay[power], q->power = (u8)power;
    q->clones = (u8)(power < POWER_FULL || q->hot || (m->opt.small && q->sens < 100) ? 0 : 1 + (q->sens >= 100));
  }
  free(spot.p), free(sens);
}

static void seed(Module *m) {
  if (Seeded != m) Seeded = m, rng_seed(&R, m->opt.seed, "whole"), Buried = Absorbed = Cuts = Joined = Shells = 0;
}

void whole_inline(Module *m) {
  seed(m);
  for (u32 k = 0; k < m->fn.n; k++) if (active(m->fn.p + k)) opt_run(m, m->fn.p + k);
  bury(m);
  bool *seen = zalloc(m->fn.n + 1), *done = zalloc(m->fn.n + 1);
  Growth = 1500;
  for (u32 k = 0; k < m->fn.n; k++) Growth += G.fn.p[k].cost * 0.6;
  for (u32 k = 0; k < m->fn.n; k++) if (!seen[k] && active(m->fn.p + k)) absorb_into(m, k, seen, done);
  for (u32 k = 0; k < m->fn.n; k++) if (active(m->fn.p + k)) check(m, k, "inlining");
  free(seen), free(done), bury(m);
}

void whole_cut(Module *m) {
  seed(m), whole_graph(m);
  for (u32 k = 0, n = m->fn.n; k < n; k++) shell(m, k);
  whole_graph(m), split_all(m), whole_graph(m), merge_all(m), bury(m);
  if (m->opt.stats) fprintf(stderr, "secrec: %u inlined, %u removed, %u cuts, %u wrapped, %u merged\n", Absorbed, Buried, Cuts, Shells, Joined);
}

void whole_run(Module *m) { whole_inline(m), whole_cut(m), whole_place(m); }

void whole_finish(Module *m) {
  for (u32 k = 0; k < m->fn.n; k++) {
    const Fn *f = m->fn.p + k;
    const Sig *s = m->sig.p + f->sig;
    if (!(f->flags & FN_SYNTH) || f->flags & FN_GONE || !f->body.n) continue;
    Buf d = {0};
    bprintf(&d, "static __attribute__((noinline)) %s %s(", s->ret.ty ? m->ct.p[s->ret.ct].name : "void", f->name);
    for (u32 j = 0; j < s->narg; j++) bprintf(&d, "%s%s %s", j ? ", " : "", m->ct.p[s->arg[j].ct].name, f->param[j]);
    bputs(&d, s->narg ? ")" : "void)");
    bprintf(&m->head, "%s %s;\n", d.p, hard_label(m, f->name));
    bprintf(&m->tail, "%s {%.*s}\n", d.p, (int)f->body.n, f->body.p);
    free(d.p);
  }
}
