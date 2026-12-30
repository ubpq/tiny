#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { const char *name; int bits, sign; } Type;
static const Type types[] = {{"int", 32, 1}, {"unsigned", 32, 0}, {"long", 64, 1}, {"unsigned long", 64, 0}, {"signed char", 8, 1},
  {"unsigned char", 8, 0}, {"short", 16, 1}, {"unsigned short", 16, 0}, {"long long", 64, 1}, {"_Bool", 1, 0}};
enum { NTYPE = 10, NFUN = 7, NGLOBAL = 8 };

static uint64_t s;
static int nlocal, local_type[64], frozen[64], fn, depth, loops, label, global_type[NGLOBAL], arity[NFUN], arg_type[NFUN][4], ret_type[NFUN];

static unsigned rnd(unsigned n) {
  s ^= s << 13, s ^= s >> 7, s ^= s << 17;
  return (unsigned)((s * 0x2545f4914f6cdd1dull) >> 33) % n;
}

static void constant(void) {
  static const char *const k[] = {"0", "1", "2", "7", "-1", "255", "256", "0x7fffffff", "0x80000000u", "65535", "-128", "0xffffffffu", "1000003",
    "0x9e3779b97f4a7c15ul", "0x7fffffffffffffffl", "~0ul", "'a'", "0x100000001l"};
  if (rnd(3)) printf("%s", k[rnd(18)]);
  else printf("%d", (int)rnd(100000) - 50000);
}

static void expr(int d);

static void integer(int d, const char *cast) { printf("(%s)(", cast), expr(d), printf(")"); }

static void variable(void) {
  switch (rnd(9)) {
  case 0: printf("g%d", rnd(NGLOBAL)); break;
  case 1: printf("arr[(unsigned)v%d & 15]", rnd((unsigned)nlocal)); break;
  case 2: printf("rec.%s", (const char *[]){"a", "b", "c", "d", "e"}[rnd(5)]); break;
  case 3: printf("tab[%d][(unsigned)v%d %% 6]", rnd(4), rnd((unsigned)nlocal)); break;
  case 4: printf("p->%s", (const char *[]){"a", "b", "c", "d", "e"}[rnd(5)]); break;
  default: printf("v%d", rnd((unsigned)nlocal));
  }
}

static void truth(int d) {
  static const char *const op[] = {"<", "<=", ">", ">=", "==", "!="};
  switch (rnd(5)) {
  case 0: printf("("), truth(d > 1 ? d - 1 : 0), printf(rnd(2) ? " && " : " || "), expr(d - 1), printf(")"); break;
  case 1: printf("!"), integer(d - 1, types[rnd(NTYPE)].name); break;
  case 2: integer(d - 1, "int"), printf(" * 0.25 %s ", op[rnd(6)]), integer(d - 1, "unsigned"), printf(" * 0.5"); break;
  default: printf("("), integer(d - 1, types[rnd(NTYPE)].name), printf(" %s ", op[rnd(6)]), integer(d - 1, types[rnd(NTYPE)].name), printf(")");
  }
}

static void expr(int d) {
  if (d <= 0) { if (rnd(3)) variable(); else constant(); return; }
  int large = (int)rnd(2);
  const char *u = large ? "unsigned long" : "unsigned";
  static const char *const plain[] = {"+", "-", "*", "&", "|", "^"};
  switch (rnd(16)) {
  case 0: case 1: case 2: case 3: case 4: printf("("), integer(d - 1, u), printf(" %s ", plain[rnd(6)]), integer(d - 1, u), printf(")"); break;
  case 5: printf("("), integer(d - 1, "int"), printf(" %% 10007 %s ", plain[rnd(6)]), integer(d - 1, "short"), printf(")"); break;
  case 6: printf("("), integer(d - 1, u), printf(" %s (", rnd(2) ? "/" : "%"), integer(d - 1, u), printf(" | 1))"); break;
  case 7: printf("("), integer(d - 1, rnd(2) ? "int" : "long"), printf(" %s ((", rnd(2) ? "/" : "%"), integer(d - 1, "int"), printf(" & 63) + 1))"); break;
  case 8: printf("("), integer(d - 1, u), printf(" %s (", rnd(2) ? "<<" : ">>"), integer(d - 1, "unsigned"), printf(" & %d))", large ? 63 : 31); break;
  case 9: printf("("), integer(d - 1, rnd(2) ? "int" : "long"), printf(" >> %d)", rnd(32)); break;
  case 10: printf("("), truth(d - 1), printf(" ? "), integer(d - 1, "long"), printf(" : "), integer(d - 1, u), printf(")"); break;
  case 11: truth(d); break;
  case 12: printf("%s", rnd(2) ? "~" : "-"), integer(d - 1, u); break;
  case 13: printf("(long)((unsigned __int128)"), integer(d - 1, "unsigned long"), printf(" * "), integer(d - 1, "unsigned long"), printf(" >> %d)", rnd(128)); break;
  case 14: printf("(long)("), integer(d - 1, "int"), printf(" * %u.%u)", rnd(100), rnd(1000)); break;
  default: printf("("), integer(d - 1, u), printf(" %s %uu)", rnd(2) ? "/" : "%", 1 + rnd(rnd(2) ? 12 : 100000));
  }
}

static void indent(void) { printf("%*s", 2 * depth, ""); }

static int target(void) {
  int v = (int)rnd((unsigned)nlocal);
  for (int i = 0; i < nlocal && frozen[v]; i++) v = (v + 1) % nlocal;
  return v;
}

static void statement(void);

static void body(int n) {
  int keep = nlocal;
  printf("{\n"), depth++;
  while (n--) statement();
  depth--, indent(), printf("}\n"), nlocal = keep;
}

static void counted(void) {
  int i = nlocal++, up = (int)rnd(2);
  frozen[i] = 1, local_type[i] = up ? 0 : 1;
  int from = (int)rnd(5), to = from + (int)rnd(loops > 1 ? 4 : 20), step = 1 + (int)rnd(3);
  if (up) printf("for (int v%d = %d; v%d < %d; v%d += %d) ", i, from, i, to, i, step);
  else printf("for (unsigned v%d = %d; v%d-- > %d;) ", i, to, i, from);
  loops++, body(1 + (int)rnd(4)), loops--, frozen[i] = 0, nlocal--;
}

static void statement(void) {
  static const char *const op[] = {"+=", "-=", "*=", "&=", "|=", "^="}, *const field[] = {"a", "b", "c", "d", "e"};
  indent();
  int v = target(), k = (int)rnd(depth > 4 ? 12 : 22), l = label++;
  switch (k) {
  case 0: case 1: case 2: printf("v%d = ", v), expr(3), printf(";\n"); break;
  case 3: printf("v%d = (%s)((unsigned long)v%d %s ", v, types[local_type[v]].name, v, (const char *[]){"+", "-", "*", "^"}[rnd(4)]), integer(2, "unsigned long"), printf(");\n"); break;
  case 4: printf("arr[(unsigned)v%d & 15] %s ", v, op[rnd(6)]), integer(2, "unsigned long"), printf(";\n"); break;
  case 5: printf("g%d = ", rnd(NGLOBAL)), expr(2), printf(";\n"); break;
  case 6: printf("%s%s = ", rnd(2) ? "rec." : "p->", field[rnd(5)]), expr(2), printf(";\n"); break;
  case 7: printf(rnd(2) ? "rec = *p;\n" : "*p = rec;\n"); break;
  case 8: printf("tab[(unsigned)v%d & 3][%d] ^= ", v, rnd(6)), integer(2, "unsigned"), printf(";\n"); break;
  case 9: printf("h = (h ^ (unsigned long)v%d) * 0x100000001b3ul;\n", v); break;
  case 10:
    printf("{ unsigned *q%d = arr + ((unsigned)v%d & 7), *r%d = arr + (", l, v, l), integer(1, "unsigned"), printf(" & 7); q%d[%d] += r%d[%d], *r%d ^= q%d[%d]; }\n",
      l, rnd(8), l, rnd(8), l, l, rnd(8));
    break;
  case 11: printf("{ union { double d; unsigned long u; unsigned char c[8]; } u%d = {.u = ", l), integer(2, "unsigned long"),
    printf("}; u%d.c[%d] ^= %d; __builtin_memcpy(arr + %d, &u%d, 8); }\n", l, rnd(8), rnd(256), rnd(14), l); break;
  case 12: case 13: printf("if ("), truth(2), printf(") "), body(1 + (int)rnd(3)); if (rnd(2)) indent(), printf("else "), body(1 + (int)rnd(3)); break;
  case 14: case 15: case 16: if (loops < 3) counted(); else printf(";\n"); break;
  case 17:
    printf("switch ("), integer(1, "int"), printf(" & 15) {\n");
    for (int c = 0; c < 6; c++) {
      indent(), printf("case %d:\n", c * 2 + (int)rnd(2)), depth++, statement(), depth--;
      if (rnd(3)) indent(), printf("  break;\n");
    }
    indent(), printf("default: ;\n"), indent(), printf("}\n");
    break;
  case 18: case 19: {
    if (fn + 1 >= NFUN || loops > 1) { printf(";\n"); break; }
    int f = fn + 1 + (int)rnd((unsigned)(NFUN - fn - 1));
    printf(rnd(3) ? "v%d = (%s)f%d(" : "v%d = (%s)(*fp%d)(", v, types[local_type[v]].name, f);
    for (int i = 0; i < arity[f]; i++) printf(i ? ", " : ""), expr(1);
    printf(");\n");
    break;
  }
  case 20:
    if (loops > 2) { printf(";\n"); break; }
    printf("{ int n%d = 0;\n", l), printf("l%d:;\n", l), depth++, loops += 3;
    for (int i = 0; i < 2; i++) indent(), printf("v%d ^= ", target()), expr(2), printf(";\n");
    loops -= 3, depth--, indent(), printf("if (++n%d < %d) goto l%d; }\n", l, 2 + rnd(4), l);
    break;
  default: printf("{ static int once%d = %d; once%d ^= (int)v%d & 255; v%d = once%d; }\n", l, rnd(100), l, v, v, l);
  }
  if (loops && loops < 3 && !rnd(12)) indent(), printf("if ("), truth(1), printf(rnd(2) ? ") break;\n" : ") continue;\n");
}

int main(int argc, char **argv) {
  s = (argc > 1 ? strtoull(argv[1], NULL, 0) : 1) * 0x9e3779b97f4a7c15ull | 1;
  for (int i = 0; i < 9; i++) rnd(2);
  printf("#include <stdio.h>\ntypedef struct { int a; unsigned long b; unsigned c : 5; int d : 9; signed char e; } Rec;\nstatic unsigned long h = 14695981039346656037ul;\n"
         "static Rec rec = {1, 2, 3, 4, 5}, other, *p = &other;\nstatic unsigned arr[16];\nstatic long tab[4][6] = {{1, 2, 3}, {4}, {[5] = 9}};\n");
  for (int i = 0; i < NGLOBAL; i++) printf("static %s%s g%d = %u;\n", rnd(6) ? "" : "volatile ", types[global_type[i] = (int)rnd(NTYPE)].name, i, rnd(100));
  for (int f = 0; f < NFUN; f++) {
    ret_type[f] = (int)rnd(NTYPE), arity[f] = f ? 1 + (int)rnd(4) : 2;
    printf("static %s f%d(", types[ret_type[f]].name, f);
    for (int i = 0; i < arity[f]; i++) printf("%s%s", i ? ", " : "", types[arg_type[f][i] = (int)rnd(NTYPE)].name);
    printf(");\nstatic __typeof__(f%d) *volatile fp%d = f%d;\n", f, f, f);
  }
  for (fn = 0; fn < NFUN; fn++) {
    printf("static %s f%d(", types[ret_type[fn]].name, fn), nlocal = 0;
    for (int i = 0; i < arity[fn]; i++) printf("%s%s v%d", i ? ", " : "", types[local_type[nlocal] = arg_type[fn][i]].name, i), nlocal++;
    printf(") {\n"), depth = 1;
    for (int i = 0; i < 5; i++) printf("  %s v%d = %d;\n", types[local_type[nlocal] = (int)rnd(NTYPE)].name, nlocal, rnd(100)), nlocal++;
    if (rnd(3) == 0) printf("  static int deep; if (deep < 3) { deep++; v%d = (%s)f%d(%s); deep--; }\n", nlocal - 1, types[local_type[nlocal - 1]].name, fn,
      (const char *[]){"", "v0", "v0, 3", "v0, 3, v0", "v0, 3, v0, 9"}[arity[fn]]);
    for (int i = 0; i < 9; i++) statement();
    printf("  return "), expr(2), printf(";\n}\n");
  }
  printf("int main(void) {\n  for (int i = 0; i < 6; i++) { unsigned long r = (unsigned long)f0(i * 77 - 200, i); h = (h ^ r) * 0x100000001b3ul; }\n"
         "  for (int i = 0; i < 16; i++) h = (h ^ arr[i]) * 0x100000001b3ul;\n  for (int i = 0; i < 24; i++) h = (h ^ (unsigned long)tab[i / 6][i %% 6]) * 0x100000001b3ul;\n"
         "  h ^= (unsigned long)rec.a + rec.b * 3 + rec.c * 5 + (unsigned long)(rec.d * 7) + (unsigned long)(rec.e * 11) + (unsigned long)p->d;\n");
  for (int i = 0; i < NGLOBAL; i++) printf("  h = (h ^ (unsigned long)g%d) * 0x100000001b3ul;\n", i);
  printf("  printf(\"%%016lx\\n\", h);\n}\n");
}
