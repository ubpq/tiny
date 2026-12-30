#include "crypt.h"
#include "hard.h"
#include <errno.h>
#include <fcntl.h>
#include <spawn.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#define GD_INLINE static inline

SHARED(fold0_text,
GD_INLINE u64 gd_fold0(const u8 *p, u32 n, u64 m, u64 s, int x, int y, int z) {
  u64 a = s, b = ~s, v, w;
  for (; n; n -= 16, p += 16) {
    __builtin_memcpy(&v, p, 8), __builtin_memcpy(&w, p + 8, 8);
    a = (a ^ v) * m, b = (b ^ w) * m;
    a ^= a >> x, b ^= b >> y;
  }
  u64 c = m, d = s * m;
  for (n = 0; n < 4; n++) {
    a += b, b = (b << 13 | b >> 51) ^ a, a = a << 32 | a >> 32;
    c += d, d = (d << 16 | d >> 48) ^ c;
    a += d, d = (d << z | d >> (64 - z)) ^ a;
    c += b, b = (b << 17 | b >> 47) ^ c, c = c << 32 | c >> 32;
    d ^= m;
  }
  return a ^ b ^ c ^ d;
}
)
SHARED(fold1_text,
GD_INLINE u64 gd_fold1(const u8 *p, u32 n, u64 m, u64 s, int x, int y, int z) {
  u64 a = s * m, b = s ^ m, v, w;
  const u8 *end = p + n;
  while (p != end) {
    __builtin_memcpy(&w, p, 8), p += 16, __builtin_memcpy(&v, p - 8, 8);
    unsigned __int128 t = (unsigned __int128)(v ^ a) * (w ^ b);
    a = (a << z | a >> (64 - z)) + v + (u64)(t >> 64), b = (b ^ (u64)t) + (w << y | w >> (64 - y));
  }
  for (n = 0; n < 3; n++) a = (a ^ b >> x) * m, b = (b + (a << y | a >> (64 - y))) * (s | 1), a ^= b >> z;
  return a ^ (b << 32 | b >> 32);
}
)
SHARED(fold2_text,
GD_INLINE u64 gd_fold2(const u8 *p, u32 n, u64 m, u64 s, int x, int y, int z) {
  u64 a = m - s, b = s, v, w;
  for (u32 i = n; i; i -= 16) {
    __builtin_memcpy(&v, p + (n - i), 8), __builtin_memcpy(&w, p + (n - i) + 8, 8);
    b = ((b ^ w) + a) * m, b ^= b >> y;
    a ^= v, a = (a >> x | a << (64 - x)) + b;
  }
  a = (a ^ s) * m, a ^= a >> x, b += a, b = (b ^ b >> z) * m;
  a += b ^ b >> y, a *= m, a ^= a >> 32;
  return a + (b >> x | b << (64 - x));
}
)
SHARED(tag_text,
GD_INLINE u64 gd_tag(u64 at, u64 x, u64 m) {
  u64 t = (at ^ x) * m;
  return (t ^ t >> 29) * m;
}
)
SHARED(turn0_text,
GD_INLINE u64 gd_turn0(u64 x, u64 w, u64 k, u64 q, int h) {
  w = (w ^ k) * q, w ^= w >> h;
  return x * (w | 1) + (w << 23 | w >> 41);
}
)
SHARED(turn1_text,
GD_INLINE u64 gd_turn1(u64 x, u64 w, u64 k, u64 q, int h) {
  w = (w + k) * q, w ^= w >> h;
  return (x + k) * ((w << 9 | w >> 55) | 1) - w;
}
)
SHARED(turn2_text,
GD_INLINE u64 gd_turn2(u64 x, u64 w, u64 k, u64 q, int h) {
  w ^= k, w ^= w >> h, w *= q;
  return ((w >> 31 | w << 33) | 1) * (w - x);
}
)

typedef u64 Fold(const u8 *p, u32 n, u64 m, u64 s, int x, int y, int z);
typedef u64 Bend(u64 x, u64 w, u64 k, u64 q, int h);
static const struct { const char *name, *text; Fold *f; } fold[] = {
  {"gd_fold0", fold0_text, gd_fold0}, {"gd_fold1", fold1_text, gd_fold1}, {"gd_fold2", fold2_text, gd_fold2}};
static const struct { const char *name, *text; Bend *f; } bend[] = {
  {"gd_turn0", turn0_text, gd_turn0}, {"gd_turn1", turn1_text, gd_turn1}, {"gd_turn2", turn2_text, gd_turn2}};

static const char base_text[] =
  "typedef unsigned char u8; typedef unsigned u32; typedef unsigned long long u64;\n"
  "typedef struct { u64 at, tag, fix; } gd_Row;\n"
  "static __inline__ __attribute__((__always_inline__)) u64 gd_clock(void) {\n"
  "  u64 v;\n"
  "#ifdef __aarch64__\n"
  "  __asm__ volatile(\"mrs %0, cntvct_el0\" : \"=r\"(v));\n"
  "#else\n"
  "  u32 h, l;\n"
  "  __asm__ volatile(\"rdtsc\" : \"=a\"(l), \"=d\"(h));\n"
  "  v = (u64)h << 32 | l;\n"
  "#endif\n"
  "  return v;\n"
  "}\n"
  "static __inline__ __attribute__((__always_inline__)) long gd_call(long n, long a, long b, long c, long d, long e, long f) {\n"
  "  long r;\n"
  "#if defined __aarch64__ && defined __APPLE__\n"
  "  __asm__ volatile(\"mov x16, %1\\n mov x0, %2\\n mov x1, %3\\n mov x2, %4\\n mov x3, %5\\n mov x4, %6\\n mov x5, %7\\n\"\n"
  "                   \"svc #0x80\\n csinv %0, x0, xzr, cc\" : \"=r\"(r) : \"r\"(n), \"r\"(a), \"r\"(b), \"r\"(c), \"r\"(d), \"r\"(e), \"r\"(f)\n"
  "                   : \"x0\", \"x1\", \"x2\", \"x3\", \"x4\", \"x5\", \"x16\", \"x17\", \"cc\", \"memory\");\n"
  "#elif defined __aarch64__\n"
  "  __asm__ volatile(\"mov x8, %1\\n mov x0, %2\\n mov x1, %3\\n mov x2, %4\\n mov x3, %5\\n mov x4, %6\\n mov x5, %7\\n\"\n"
  "                   \"svc #0\\n mov %0, x0\" : \"=r\"(r) : \"r\"(n), \"r\"(a), \"r\"(b), \"r\"(c), \"r\"(d), \"r\"(e), \"r\"(f)\n"
  "                   : \"x0\", \"x1\", \"x2\", \"x3\", \"x4\", \"x5\", \"x8\", \"cc\", \"memory\");\n"
  "#elif defined __APPLE__\n"
  "  __asm__ volatile(\"movq %5, %%r10\\n movq %6, %%r8\\n movq %7, %%r9\\n syscall\\n sbbq %%rcx, %%rcx\\n orq %%rcx, %%rax\"\n"
  "                   : \"=a\"(r), \"+d\"(c) : \"0\"(n | 33554432), \"D\"(a), \"S\"(b), \"g\"(d), \"g\"(e), \"g\"(f)\n"
  "                   : \"r8\", \"r9\", \"r10\", \"r11\", \"rcx\", \"cc\", \"memory\");\n"
  "#else\n"
  "  __asm__ volatile(\"movq %5, %%r10\\n movq %6, %%r8\\n movq %7, %%r9\\n syscall\"\n"
  "                   : \"=a\"(r) : \"0\"(n), \"D\"(a), \"S\"(b), \"d\"(c), \"g\"(d), \"g\"(e), \"g\"(f)\n"
  "                   : \"r8\", \"r9\", \"r10\", \"r11\", \"rcx\", \"cc\", \"memory\");\n"
  "#endif\n"
  "  return r;\n"
  "}\n";

TEXT(read_text,
GD_CODE static long gd_read(const char *path, char *s, long n) {
  long f = gd_call(GD_OPENAT, GD_CWD, (long)path, 0, 0, 0, 0), r;
  if (f < 0) return 0;
  r = gd_call(GD_READ, f, (long)s, n - 1, 0, 0, 0);
  gd_call(GD_CLOSE, f, 0, 0, 0, 0, 0);
  s[r > 0 ? r : 0] = 0;
  return r > 0 ? r : 0;
}
)

#ifdef __APPLE__
TEXT(traced_text,
GD_CODE static int gd_traced(void) {
  int q[4] = {1, 14, 1, 0};
  u32 info[162];
  u64 n = sizeof info;
  q[3] = (int)gd_call(20, 0, 0, 0, 0, 0, 0);
  info[8] = 0;
  return !gd_call(202, (long)q, 4, (long)info, (long)&n, 0, 0) && n == sizeof info && (info[8] >> 11 & 1);
}
)
static const char *const call_write = "4", *const call_exit = "1";
#define CALL_CWD "-2"
#define CALL_OPENAT "463"
#define CALL_READ "3"
#define CALL_CLOSE "6"
#else
TEXT(traced_text,
GD_CODE static const char *gd_find(const char *s, const char *want) {
  for (; *s; s++) {
    long i = 0;
    while (want[i] && s[i] == want[i]) i++;
    if (!want[i]) return s + i;
  }
  return 0;
}
GD_CODE static int gd_traced(void) {
  char s[4096];
  const char *p = gd_read(GD_STATUS, s, sizeof s) ? gd_find(s, GD_TRACER) : 0;
  while (p && (*p == ' ' || *p == '\t')) p++;
  return p && *p > '0' && *p <= '9';
}
)
#ifdef __aarch64__
#define CALL_CWD "-100"
static const char *const call_write = "64", *const call_exit = "94";
#define CALL_OPENAT "56"
#define CALL_READ "63"
#define CALL_CLOSE "57"
#else
#define CALL_CWD "-100"
static const char *const call_write = "1", *const call_exit = "231";
#define CALL_OPENAT "257"
#define CALL_READ "0"
#define CALL_CLOSE "3"
#endif
#endif

#ifdef __APPLE__
TEXT(guest_text,
GD_CODE static int gd_guest(void) {
  int v = 0;
  u64 n = sizeof v;
  const char *s = GD_VMM;
  long k = 0;
  while (s[k]) k++;
  return !gd_call(274, (long)s, k, (long)&v, (long)&n, 0, 0) && v;
}
)
#elif defined __x86_64__
TEXT(guest_text,
GD_CODE static int gd_guest(void) {
  u32 a = 1, b, c = 0, d;
  __asm__ volatile("cpuid" : "+a"(a), "=b"(b), "+c"(c), "=d"(d));
  return (int)(c >> 31);
}
)
#else
TEXT(guest_text,
GD_CODE static int gd_guest(void) {
  char s[256];
  if (gd_read(GD_VMM, s, sizeof s)) return 1;
  if (!gd_read(GD_VENDOR, s, sizeof s)) return 0;
  return gd_find(s, GD_QEMU) || gd_find(s, GD_VMWARE) || gd_find(s, GD_PARALLELS);
}
)
#endif

TEXT(stop_text,
GD_CODE static void gd_say(const char *s) {
  long n = 0;
  while (n < 80 && s[n]) n++;
  gd_call(GD_WRITE, 2, (long)s, n, 0, 0, 0);
}
GD_CODE static _Noreturn void gd_quit(const char *s) {
  gd_say(s);
  gd_call(GD_EXIT, 1, 0, 0, 0, 0, 0);
  for (;;) __builtin_trap();
}
GD_CODE static _Noreturn void gd_stop(void) { gd_quit(gd_traced() ? GD_SAY_TRACED : GD_SAY_CHANGED); }
)

TEXT(engine0_text,
GD_CODE static u64 GD_ENGINE(u64 live, const gd_Row *row, u64 m, u64 s, u64 *cell) {
  u64 now = gd_clock(), k = cell ? __atomic_load_n(cell, __ATOMIC_ACQUIRE) : 0, sum = k;
  u32 i = k ? (u32)((((now ^ live) * m) >> 32) * GD_N >> 32) : 0, end = k ? i + 1 : GD_N;
  for (; i < end; i++) {
    u64 at = *(const volatile u64 *)&row[i].at, x = (s ^ i) * m, v;
    at = *(const volatile u64 *)&row[i].tag == gd_tag(at, x, m) ? at ^ x : 0;
    v = *(const volatile u64 *)&row[i].fix + GD_FOLD((const u8 *)gd_rows + (int)(u32)at, (u32)(at >> 32), m, s + i, GD_X, GD_Y, GD_Z);
    if (k) v -= __atomic_load_n(cell + 2 + i, __ATOMIC_RELAXED);
    else if (cell) __atomic_store_n(cell + 2 + i, v, __ATOMIC_RELAXED);
    sum += v;
  }
  if (!k) sum += GD_FIRST;
  if (!k || !((now * m) >> 60)) sum += (u64)(GD_BAD) * (m | 1);
  if (!cell) return sum;
  u64 cost = (gd_clock() - now) * 256;
  __atomic_store_n(cell + 1, now + (cost < GD_PAUSE ? GD_PAUSE : cost < GD_SPAN ? cost : GD_SPAN - 1), __ATOMIC_RELAXED);
  __atomic_store_n(cell, sum, __ATOMIC_RELEASE);
  return sum;
}
)
TEXT(engine1_text,
GD_CODE static u64 GD_ENGINE(u64 live, const gd_Row *row, u64 m, u64 s, u64 *cell) {
  u64 was = cell ? __atomic_load_n(cell, __ATOMIC_ACQUIRE) : 0, sum = was ? 0 : GD_FIRST, t = gd_clock(), wait;
  u32 n = was ? 1 : GD_N, from = was ? (u32)(((live + t * (s | 1)) * m) >> 40) % GD_N : 0;
  do {
    u32 i = from + --n;
    u64 fix = *(const volatile u64 *)&row[i].fix, x = (s ^ i) * m, at = *(const volatile u64 *)&row[i].at;
    if (*(const volatile u64 *)&row[i].tag != gd_tag(at, x, m)) at = x;
    at ^= x;
    fix += GD_FOLD((const u8 *)gd_rows + (int)(u32)at, (u32)(at >> 32), m, s + i, GD_X, GD_Y, GD_Z);
    if (was) fix -= __atomic_load_n(cell + 2 + i, __ATOMIC_RELAXED);
    else if (cell) __atomic_store_n(cell + 2 + i, fix, __ATOMIC_RELAXED);
    sum += fix;
  } while (n);
  if (!was || !((t ^ live) & 15)) sum -= (u64)(GD_BAD) * (s | 1);
  sum += was;
  if (cell) {
    wait = gd_clock() - t, wait = wait > GD_SPAN / 256 - 1 ? GD_SPAN - 1 : wait * 256;
    if (wait < GD_PAUSE) wait = GD_PAUSE;
    __atomic_store_n(cell + 1, t + wait, __ATOMIC_RELAXED), __atomic_store_n(cell, sum, __ATOMIC_RELEASE);
  }
  return sum;
}
)
TEXT(clone_text,
GD_CODE static u64 GD_SELF(u64 x, u64 w) {
  static u64 cell[GD_N + 2];
  u64 k = __atomic_load_n(cell, __ATOMIC_ACQUIRE);
  if (!k || __atomic_load_n(cell + 1, __ATOMIC_RELAXED) - gd_clock() >= GD_SPAN) k = GD_ENGINE(x ^ w, GD_ROWS, GD_M, GD_S, cell);
  k += __atomic_load_n(cell + 2 + ((w >> 32) * GD_PICK >> 32), __ATOMIC_RELAXED);
  return GD_TURN(x, w, k, GD_Q, GD_H);
}
)
TEXT(whole_text,
GD_CODE static u64 GD_SELF(u64 live) { return GD_ENGINE(live, GD_ROWS, GD_M, GD_S, 0); }
)
TEXT(seal_text,
GD_CODE static u64 gd_seal(void) {
  static u64 cell;
  u64 k = __atomic_load_n(&cell, __ATOMIC_RELAXED), m = GD_M, s = GD_S;
  if (k) return k;
  cr_Sha h;
  u8 b[64];
  const gd_Row *row = gd_rows;
  __asm__ volatile("" : "+r"(row));
  const u8 *base = (const u8 *)row;
  cr_sha_open(&h), cr_sha_add(&h, base + GD_END, 32), cr_sha_add(&h, base, GD_END), row += GD_AT;
  for (u32 i = 0; i < GD_N; i++) {
    u64 x = (s ^ i) * m, at = row[i].tag == gd_tag(row[i].at, x, m) ? row[i].at ^ x : 0;
    cr_sha_add(&h, base + (int)(u32)at, at >> 32);
  }
  cr_sha_close(&h, b), cr_reduce(b, b, 64);
  if (!cr_commit(b, base + GD_END, b, base + GD_END + 32)) b[0] ^= 1;
  __builtin_memcpy(&k, b, 8);
  __atomic_store_n(&cell, k, __ATOMIC_RELAXED);
  return k;
}
)

typedef struct {
  const char *name;
  u64 value, m, s, hide, q;
  const struct Engine *engine;
  u32 bend;
  int h;
  bool whole, used;
} Clone;
typedef struct Engine { const char *name; int x, y, z; u32 fold, form; } Engine;
typedef struct { const char *name; u32 clone; u64 word, value, mul; } Fixed;

static struct {
  Module *m;
  const Key *key;
  u32 flags, n, least, next, limit;
  Rng r;
  const char *code, *data, *rows, *attr_code, *attr_data, *attr_rows, *rows_name, *row_type;
  Vec(Clone) clone;
  Vec(Subst) name;
  Vec(Fixed) fixed;
  Engine engine[4];
  Clone seal;
  u8 nonce[32], point[32];
  bool stop, done;
} gd;

static const char *section(const char *name) {
#ifdef __APPLE__
  return xfmt("__TEXT,%s", name);
#else
  return name;
#endif
}

#define NO_CHECKS "no_sanitize(\"address\"), no_sanitize(\"thread\"), no_sanitize(\"undefined\")"

static void seal_open(Module *m) {
  u8 h[64];
  u64 v = 0;
  for (u32 i = 0; !v; i++) {
    crypt_hash(h, PARTS({"secrec commit", 13}, {m->opt.seed.b, 32}, {&i, 4}));
    crypt_scalar(h, gd.nonce), crypt_point(gd.nonce, gd.point), memcpy(&v, gd.point, 8);
  }
  crypt_wipe(h, sizeof h);
  gd.seal = (Clone){.value = v, .m = rng(&gd.r) | 1, .s = rng(&gd.r)};
}

static void open_guard(Module *m) {
  if (gd.m == m) return;
  Module *old = gd.m;
  if (old) free(gd.clone.p), free(gd.name.p), free(gd.fixed.p);
  memset(&gd, 0, sizeof gd);
  gd.m = m, rng_seed(&gd.r, m->opt.seed, "guard");
  gd.code = hard_ident(m), gd.data = hard_ident(m), gd.rows = hard_ident(m);
#ifdef __APPLE__
  gd.attr_code = xfmt("__attribute__((noinline, section(\"%s,regular,pure_instructions\")))", section(gd.code));
#else
  gd.attr_code = xfmt("__attribute__((noinline, section(\"%s\")))", section(gd.code));
#endif
  gd.attr_data = xfmt("__attribute__((section(\"%s\")))", section(gd.data));
  gd.attr_rows = xfmt("__attribute__((used, aligned(16), section(\"%s\")))", section(gd.rows));
  gd.limit = m->opt.small ? 4 : 8 + rng_below(&gd.r, 5), gd.least = m->opt.small ? 7 : 15;
  u32 first = rng_below(&gd.r, 3), form = rng_below(&gd.r, 2);
  for (u32 i = 0; i < LEN(gd.engine); i++)
    gd.engine[i] = (Engine){hard_ident(m), 27 + (int)rng_below(&gd.r, 10), 27 + (int)rng_below(&gd.r, 10), 18 + (int)rng_below(&gd.r, 8),
                            (first + i) % LEN(fold), (form + i) % 2};
  if (!m->opt.small) seal_open(m);
}

void guard_use(Module *m, const Key *k, u32 flags) { open_guard(m), gd.key = k, gd.flags = flags; }
const char *guard_code(Module *m) { return open_guard(m), gd.attr_code; }
const char *guard_data(Module *m) { return open_guard(m), gd.attr_data; }
const Key *guard_held(Module *m) {
  open_guard(m);
  if (!gd.key) die("sealed functions and secrec_unlock need a key: add -k file");
  return gd.key;
}

const char *guard_name(Module *m, const char *name) {
  open_guard(m);
  for (u32 i = 0; i < gd.name.n; i++) if (!strcmp(gd.name.p[i].name, name)) return gd.name.p[i].with;
  const char *id = hard_ident(m);
  vpush(gd.name, ((Subst){xfmt("%s", name), id}));
  return id;
}

void guard_strings(Module *m, const Subst *s, u32 n, Subst *out) {
  Buf b = {0};
  for (u32 i = 0; i < n; i++) out[i] = (Subst){s[i].name, xfmt("%u", b.n)}, bput(&b, s[i].with, strlen(s[i].with) + 1);
  vpush(m->sym, ((Sym){.kind = SYM_STR, .fn = NONE, .bytes = (const u8 *)b.p, .size = b.n, .elem = 1}));
  const char *e = hard_str(m, m->sym.n - 1);
  for (u32 i = 0; i < n; i++) out[i].with = xfmt("(%s + %s)", e, out[i].with);
}

static bool kept(const char *s, size_t n) {
  static const char words[] = " typedef unsigned signed char short int long void struct static const volatile extern inline "
    "return if else for while do break continue goto switch case default sizeof enum union _Noreturn _Alignas "
    "defined ifdef ifndef elif endif secrec_ok secrec_unlock ";
  if (n > 2 && s[0] == '_' && s[1] == '_') return true;
  for (const char *p = words; (p = strchr(p, ' ')) && p[1]; p++) if (!strncmp(p + 1, s, n) && p[1 + n] == ' ') return true;
  return false;
}

static bool word(char c) { return c == '_' || (c >= '0' && c <= '9') || ((c | 32) >= 'a' && (c | 32) <= 'z'); }

void guard_text(Module *m, const char *text, const Subst *s, Buf *out) {
  int deep = 0;
  for (const char *p = text; *p;) {
    const char *q = p;
    if (*p == '"' || *p == '\'') {
      while (*++q != *p) q += *q == '\\';
      bput(out, p, (size_t)(++q - p));
    } else if (*p >= '0' && *p <= '9') {
      while (word(*q)) q++;
      bput(out, p, (size_t)(q - p));
    } else if (word(*p)) {
      while (word(*q)) q++;
      char *id = xfmt("%.*s", (int)(q - p), p);
      const Subst *t = s;
      while (t && t->name && strcmp(t->name, id)) t++;
      if (t && t->name) bputs(out, t->with);
      else bputs(out, kept(id, (size_t)(q - p)) ? id : guard_name(m, id));
      free(id);
    } else {
      deep += (*p == '{') - (*p == '}'), q++;
      bput(out, p, 1);
      if (!deep && (*p == '}' || *p == ';') && *q == ' ') bputs(out, "\n");
    }
    p = q;
  }
  bputs(out, "\n");
}

static u32 engines(const Module *m) { return m->opt.small ? 2 : 4; }

static Clone *clone_new(Module *m, bool whole) {
  open_guard(m);
  if (gd.done) die("internal: guard used after guard_build");
  Clone c = {.name = hard_ident(m), .m = rng(&gd.r) | 1, .s = rng(&gd.r), .hide = rng(&gd.r), .q = rng(&gd.r) | 1, .whole = whole};
  while (!(c.value = rng(&gd.r)));
  c.engine = gd.engine + gd.clone.n % engines(m), c.bend = rng_below(&gd.r, LEN(bend)), c.h = 27 + (int)rng_below(&gd.r, 10);
  bprintf(&m->head, "static __attribute__((unused)) unsigned long long %s(%s);\n", c.name, whole ? "unsigned long long" : "unsigned long long, unsigned long long");
  vpush(gd.clone, c);
  return gd.clone.p + gd.clone.n - 1;
}

static u64 row_goal(const Clone *c, u32 i) {
  if (!c->hide) return 0;
  if (i + 1 != gd.n) return gd_tag(i, c->hide, c->q);
  u64 v = c->value - gd.seal.value;
  for (u32 k = 0; k < i; k++) v -= gd_tag(k, c->hide, c->q);
  return v;
}

static u32 turn_new(Module *m, u64 *word, u64 *mul, u64 *add) {
  open_guard(m);
  u32 n = 0, pick;
  for (u32 i = 0; i < gd.clone.n; i++) n += !gd.clone.p[i].whole;
  if (n < gd.limit) clone_new(m, false), pick = gd.clone.n - 1;
  else for (n = rng_below(&gd.r, n), pick = 0; gd.clone.p[pick].whole || n--;) pick++;
  const Clone *c = gd.clone.p + pick;
  *word = rng(&gd.r);
  u64 k = c->value + gd_tag((*word >> 32) * (gd.least - 1) >> 32, c->hide, c->q);
  *add = bend[c->bend].f(0, *word, k, c->q, c->h), *mul = bend[c->bend].f(1, *word, k, c->q, c->h) - *add;
  return pick;
}

Turn guard_turn(Module *m, u64 a, u64 b) {
  Turn t;
  u64 mul, add;
  if (!a) die("internal: a guarded value needs a factor");
  u32 pick = turn_new(m, &t.word, &mul, &add);
  u64 inv = mul;
  for (int i = 0; i < 5; i++) inv *= 2 - mul * inv;
  t.mul = a * inv, t.add = b - t.mul * add, t.name = gd.clone.p[pick].name;
  return t;
}

const char *guard_key(Module *m, u64 *value) {
  open_guard(m);
  if (gd.fixed.n < gd.limit) {
    Fixed f = {.name = hard_ident(m)};
    f.clone = turn_new(m, &f.word, &f.mul, &f.value);
    bprintf(&m->head, "static __attribute__((unused)) unsigned long long %s(unsigned long long);\n", f.name);
    vpush(gd.fixed, f);
    return *value = f.value, f.name;
  }
  const Fixed *f = gd.fixed.p + gd.next++ % gd.fixed.n;
  return *value = f->value, f->name;
}

const char *guard_ok(Module *m, u64 *value) {
  Clone *c = clone_new(m, true);
  return *value = c->value, xfmt("%s(0)", c->name);
}

const char *guard_stop(Module *m) {
  open_guard(m);
  if (!gd.stop) bprintf(&m->head, "static __attribute__((unused)) _Noreturn void %s(void);\n", guard_name(m, "gd_stop"));
  gd.stop = true;
  return guard_name(m, "gd_stop");
}

static u32 mentions(const Buf *b, const char *name) {
  u32 n = 0, k = (u32)strlen(name);
  for (const char *p = b->p, *end = b->p + b->n; p && (p = memmem(p, (size_t)(end - p), name, k)); p += k)
    n += (p == b->p || !word(p[-1])) && (p + k == end || !word(p[k]));
  return n;
}

static bool mentioned(const Module *m, const char *name) {
  u32 n = mentions(&m->head, name) + mentions(&m->tail, name);
  for (u32 i = 0; i < m->fn.n && n < 2; i++) n += mentions(&m->fn.p[i].body, name);
  return n > 1;
}

static u32 clones_keep(const Module *m) {
  u32 n = 0, at = 0, live = 0;
  for (u32 i = 0; i < gd.clone.n; i++) gd.clone.p[i].used = mentioned(m, gd.clone.p[i].name);
  for (u32 i = 0; i < gd.fixed.n; i++) if (mentioned(m, gd.fixed.p[i].name)) {
    gd.clone.p[gd.fixed.p[i].clone].used = true, gd.fixed.p[n++] = gd.fixed.p[i];
  }
  gd.fixed.n = n;
  for (u32 i = 0; i < gd.clone.n; i++) {
    const Clone c = gd.clone.p[i];
    if (!c.used) continue;
    for (u32 k = 0; k < n; k++) if (gd.fixed.p[k].clone == i) gd.fixed.p[k].clone = at;
    live += !c.whole, gd.clone.p[at++] = c;
  }
  gd.clone.n = at;
  return live;
}

static u64 row_mask(const Clone *c, u32 i) { return (c->s ^ i) * c->m; }

static void row_set(const Clone *c, u32 i, u32 off, u32 len, u64 fold, u8 row[24]) {
  u64 x = row_mask(c, i), at = ((u64)len << 32 | off) ^ x, fix = row_goal(c, i) - fold, tag = gd_tag(at, x, c->m);
  memcpy(row, &at, 8), memcpy(row + 8, &tag, 8), memcpy(row + 16, &fix, 8);
}

static u64 row_fold(const Clone *c, u32 i, const u8 *p, u32 len) {
  return fold[c->engine->fold].f(p, len, c->m, c->s + i, c->engine->x, c->engine->y, c->engine->z);
}

static void seal_sign(const u8 secret[64], const u8 *rows, const Part *part, u32 n, u8 *out) {
  Vec(Part) all = {0};
  u8 a[32], h[64];
  crypt_scalar(secret, a), crypt_point(a, out);
  vpush(all, ((Part){out, 32})), vpush(all, ((Part){rows, 24ull * gd.n * (gd.clone.n + 1)}));
  for (u32 i = 0; i < n; i++) vpush(all, part[i]);
  crypt_hash(h, all.p, all.n), crypt_answer(gd.nonce, a, h, out + 32);
  crypt_wipe(a, sizeof a), free(all.p);
}

static const char *constant(Module *m, u64 v) {
  Buf b = {0};
  hard_const(m, &gd.r, v, &b);
  return xfmt("(%s)", b.p);
}

bool guard_build(Module *m) {
  open_guard(m);
  if (!gd.clone.n && !gd.stop && !license_used(m)) return false;
  if (!clones_keep(m) && !(gd.flags & GUARD_OFF)) die("internal: the protected program does not use its integrity checks");
  hard_open(m), clones_keep(m);
  guard_stop(m);
  size_t size = (size_t)m->head.n + m->tail.n;
  for (u32 i = 0; i < m->fn.n; i++) size += m->fn.p[i].body.n;
  gd.n = (u32)MIN(MAX(size / (m->opt.small ? 131072 : 65536), gd.least), 63);
  bool sealed = !m->opt.small && gd.clone.n;
  gd.rows_name = guard_name(m, "gd_rows"), gd.row_type = guard_name(m, "gd_Row");
  const char *tight = guard_name(m, "GD_TIGHT"), *traced = guard_name(m, "gd_traced"), *guest = guard_name(m, "gd_guest");
  static const Subst say[] = {
    {"GD_SAY_TRACED", "this program does not run under a debugger\n"},
    {"GD_SAY_CHANGED", "this program was modified and will not run\n"},
#ifndef __APPLE__
    {"GD_STATUS", "/proc/self/status"}, {"GD_TRACER", "TracerPid:"},
#endif
  }, ask[] = {
#ifdef __APPLE__
    {"GD_VMM", "kern.hv_vmm_present"},
#else
    {"GD_VMM", "/sys/firmware/devicetree/base/hypervisor/compatible"}, {"GD_VENDOR", "/sys/class/dmi/id/sys_vendor"},
    {"GD_QEMU", "QEMU"}, {"GD_VMWARE", "VMware"}, {"GD_PARALLELS", "Parallels"},
#endif
  };
  Subst common[11 + LEN(say) + LEN(ask) + 1] = {
    {"GD_CODE", xfmt("%s __attribute__((" NO_CHECKS ")) %s", tight, gd.attr_code)},
    {"GD_INLINE", "static __inline__ __attribute__((always_inline, " NO_CHECKS "))"},
    {"GD_CWD", CALL_CWD}, {"GD_OPENAT", CALL_OPENAT}, {"GD_READ", CALL_READ}, {"GD_CLOSE", CALL_CLOSE},
    {"GD_WRITE", call_write}, {"GD_EXIT", call_exit},
    {"CR_CODE", ""}, {"CR_QUICK", gd.attr_code}, {"CR_FAST", "static __inline__ __attribute__((always_inline))"},
  };
  common[8].with = common[0].with;
  guard_strings(m, say, LEN(say), common + 11);
  if (gd.flags & GUARD_VM) guard_strings(m, ask, LEN(ask), common + 11 + LEN(say));
  Buf *t = &m->tail;
  bprintf(t, "\n#ifdef __clang__\n#define %s __attribute__((minsize))\n", tight);
  bprintf(t, "#else\n#define %s __attribute__((optimize(\"Os\")))\n#endif\n", tight);
  guard_text(m, base_text, common, t), guard_text(m, tag_text, common, t);
#ifdef __APPLE__
  if (license_used(m))
#endif
    guard_text(m, read_text, common, t);
  guard_text(m, traced_text, common, t), guard_text(m, stop_text, common, t);
  if (gd.flags & GUARD_VM) guard_text(m, guest_text, common, t);
  crypt_text(m, &gd.r, common, license_used(m) | (sealed ? CRYPT_CURVE : 0), t);
  license_text(m, common, t);
  if (gd.clone.n) {
    u32 end = gd.clone.n * gd.n, rows = end + (sealed ? gd.n + 3 : 0);
    u8 *table = xalloc(NULL, 24ull * rows), secret[64];
    for (u32 i = 0; i < end; i++) {
      const Clone *k = gd.clone.p + i / gd.n;
      row_set(k, i % gd.n, 0, 0, row_fold(k, i % gd.n, NULL, 0), table + 24ull * i);
    }
    if (sealed) {
      for (u32 i = 0; i < gd.n; i++) row_set(&gd.seal, i, 0, 0, rng(&gd.r), table + 24ull * (end + i));
      for (u32 i = 0; i < 64; i++) secret[i] = (u8)rng(&gd.r);
      seal_sign(secret, table, NULL, 0, table + 24ull * (end + gd.n));
      for (u32 i = 0; i < 8; i++) table[24ull * rows - 8 + i] = (u8)rng(&gd.r);
    }
    bprintf(t, "static const %s %s %s[%u] = {\n", gd.attr_rows, gd.row_type, gd.rows_name, rows);
    for (u32 i = 0; i < rows; i++) {
      unsigned long long v[3];
      memcpy(v, table + 24ull * i, 24), bprintf(t, "{%lluull, %lluull, %lluull},\n", v[0], v[1], v[2]);
    }
    bputs(t, "};\n"), free(table);
  }
  if (sealed) {
    Subst own[] = {
      common[0], {"GD_M", constant(m, gd.seal.m)}, {"GD_S", constant(m, gd.seal.s)}, {"GD_N", xfmt("%uu", gd.n)},
      {"GD_AT", xfmt("%u", gd.clone.n * gd.n)}, {"GD_END", xfmt("%u", 24 * gd.n * (gd.clone.n + 1))}, {0}
    };
    guard_text(m, seal_text, own, t);
  }
  const char *cell = guard_name(m, "cell");
  bool watch = !(gd.flags & GUARD_TRACED);
  u32 folds = 0, bends = 0;
  for (u32 i = 0; i < engines(m); i++) {
    const Engine *g = gd.engine + i;
    bool used = false;
    for (u32 c = 0; c < gd.clone.n; c++) used |= gd.clone.p[c].engine == g;
    if (!used) continue;
    if (!(folds >> g->fold & 1)) guard_text(m, fold[g->fold].text, common, t);
    folds |= 1u << g->fold;
    const char *bad = watch ? xfmt("%s()", traced) : xfmt("(%s ? 0 : %s())", cell, traced);
    if (gd.flags & GUARD_VM) bad = xfmt("%s + (%s ? 0 : 2 * %s())", bad, cell, guest);
    Subst own[] = {
      common[0], {"GD_ENGINE", g->name}, {"GD_BAD", bad}, {"GD_N", xfmt("%uu", gd.n)}, {"GD_FOLD", guard_name(m, fold[g->fold].name)},
      {"GD_FIRST", sealed ? xfmt("%s()", guard_name(m, "gd_seal")) : "0"}, {"GD_X", xfmt("%d", g->x)}, {"GD_Y", xfmt("%d", g->y)},
      {"GD_Z", xfmt("%d", g->z)}, {"GD_SPAN", "4294967296ull"},
      {"GD_PAUSE", xfmt("%uull", (1u << 20) + rng_below(&gd.r, 1u << 20))}, {0}
    };
    guard_text(m, g->form ? engine1_text : engine0_text, own, t);
  }
  for (u32 c = 0; c < gd.clone.n; c++) {
    const Clone *k = gd.clone.p + c;
    if (!k->whole && !(bends >> k->bend & 1)) guard_text(m, bend[k->bend].text, common, t), bends |= 1u << k->bend;
    Subst own[] = {
      common[0], {"GD_SELF", k->name}, {"GD_ENGINE", k->engine->name}, {"GD_ROWS", xfmt("%s + %u", gd.rows_name, c * gd.n)},
      {"GD_M", constant(m, k->m)}, {"GD_S", constant(m, k->s)}, {"GD_SPAN", "4294967296ull"}, {"GD_N", xfmt("%u", gd.n)},
      {"GD_PICK", xfmt("%u", gd.least - 1)}, {"GD_TURN", guard_name(m, bend[k->bend].name)}, {"GD_Q", xfmt("%lluull", (unsigned long long)k->q)},
      {"GD_H", xfmt("%d", k->h)}, {0}
    };
    guard_text(m, k->whole ? whole_text : clone_text, own, t);
  }
  for (u32 i = 0; i < gd.fixed.n; i++) {
    const Fixed *f = gd.fixed.p + i;
    bprintf(t, "static %s unsigned long long %s(unsigned long long %s) { return %s(%s, %lluull) + %s * %lluull; }\n", gd.attr_code, f->name, cell,
            gd.clone.p[f->clone].name, cell, (unsigned long long)f->word, cell, (unsigned long long)-f->mul);
  }
  gd.done = true;
  return gd.clone.n != 0;
}

typedef struct { u64 addr, at, size; bool own; } Region;
typedef struct { u8 *p; u64 n; Vec(Region) region; Region rows; const char *path; } Image;

static u64 rd(const Image *f, u64 at, u32 n) {
  u64 v = 0;
  if (at > f->n || f->n - at < n) die("%s is damaged", f->path);
  memcpy(&v, f->p + at, n);
  return v;
}

static bool named(const Image *f, u64 at, u64 max, const char *s) {
  size_t n = strlen(s);
  if (at > f->n || f->n - at < max) die("%s is damaged", f->path);
  return n <= max && !memcmp(f->p + at, s, n) && (n == max || !f->p[at + n]);
}

static void region_add(Image *f, u64 addr, u64 at, u64 size, bool own, bool rows) {
  if (at < 16 || at > f->n || size > f->n - at) die("%s is damaged", f->path);
  if (rows) f->rows = (Region){addr, at, size, true};
  else if (size >= 16) vpush(f->region, ((Region){addr, at, size, own}));
}

static void region_span(Image *f, u64 lo, u64 hi, i64 shift) {
  const Region r = f->rows;
  if (hi <= lo) return;
  if (r.size && r.addr >= lo && r.addr < hi) region_span(f, lo, r.addr, shift), region_span(f, r.addr + r.size, hi, shift);
  else region_add(f, lo, (u64)((i64)lo + shift), hi - lo, false, false);
}

static bool macho_scan(Image *f) {
  u32 type = (u32)rd(f, 12, 4), ncmds = (u32)rd(f, 16, 4);
  if (type != 2 && type != 6 && type != 8) return false;
  for (u64 at = 32, size; ncmds--; at += size) {
    size = rd(f, at + 4, 4);
    if (size < 8 || size % 4) die("%s is damaged", f->path);
    if (rd(f, at, 4) != 0x19 || !named(f, at + 8, 16, "__TEXT")) continue;
    u32 n = (u32)rd(f, at + 64, 4);
    u64 lo = ~0ull, hi = 0, shift = rd(f, at + 40, 8) - rd(f, at + 24, 8);
    for (u64 s = at + 72; n--; s += 80) {
      u64 addr = rd(f, s + 32, 8), len = rd(f, s + 40, 8);
      bool own = named(f, s, 16, gd.code) || named(f, s, 16, gd.data), rows = named(f, s, 16, gd.rows);
      if (own || rows) region_add(f, addr, rd(f, s + 48, 4), len, own, rows);
      if (len) lo = MIN(lo, addr), hi = MAX(hi, addr + len);
    }
    region_span(f, lo, hi, (i64)shift);
  }
  return true;
}

static bool elf_scan(Image *f) {
  u32 type = (u32)rd(f, 16, 2), size = (u32)rd(f, 58, 2), n = (u32)rd(f, 60, 2);
  u64 base = rd(f, 40, 8), names = base + rd(f, 62, 2) * size, lo = ~0ull, hi = 0, shift = 0;
  if (type != 2 && type != 3) return false;
  if (rd(f, 4, 1) != 2 || rd(f, 5, 1) != 1) die("%s is not a 64-bit little-endian program", f->path);
  if (!base || size < 64) return false;
  names = rd(f, names + 24, 8);
  for (u32 i = 0; i < n; i++) {
    u64 s = base + (u64)i * size, name = names + rd(f, s, 4), left = name < f->n ? f->n - name : 0;
    u64 flags = rd(f, s + 8, 8), addr = rd(f, s + 16, 8), at = rd(f, s + 24, 8), len = rd(f, s + 32, 8);
    if (rd(f, s + 4, 4) != 1 || !(flags & 2)) continue;
    bool own = named(f, name, left, gd.code) || named(f, name, left, gd.data), rows = named(f, name, left, gd.rows);
    if (own || rows || named(f, name, left, ".rodata")) region_add(f, addr, at, len, own, rows);
    if (!(flags & 4) || (hi && at - addr != shift)) continue;
    lo = MIN(lo, addr), hi = MAX(hi, addr + len), shift = at - addr;
  }
  region_span(f, lo, hi, (i64)shift);
  for (u32 i = 0; i < n; i++) {
    u64 s = base + (u64)i * size, kind = rd(f, s + 4, 4), at = rd(f, s + 24, 8), end = at + rd(f, s + 32, 8);
    if ((kind != 4 && kind != 9) || !(rd(f, s + 8, 8) & 2)) continue;
    for (; at < end; at += kind == 4 ? 24 : 16) {
      u64 where = rd(f, at, 8);
      if (where - f->rows.addr < f->rows.size) die("%s has relocations in protected data", f->path);
      for (u32 k = 0; k < f->region.n; k++) {
        const Region *g = f->region.p + k;
        if (where + 8 <= g->addr || where >= g->addr + g->size) continue;
        if (g->own) die("%s has relocations in protected data", f->path);
        f->region.p[k--] = f->region.p[--f->region.n];
      }
    }
  }
  return true;
}

static void clone_fix(const Image *f, u32 which, Rng *r) {
  const Clone *c = gd.clone.p + which;
  u64 step = 24ull * gd.n, first = f->rows.at + which * step, total = 0, rest = 0, grow;
  Vec(Region) part = {0};
  u32 *order = xalloc(NULL, gd.n * sizeof *order), at = 0, need = 0;
  for (u32 i = 0; i < gd.n; i++) {
    u8 row[24];
    row_set(c, i, 0, 0, row_fold(c, i, NULL, 0), row);
    if (memcmp(f->p + first + 24ull * i, row, 24)) die("%s: the guard table is not the one of this build", f->path);
    u32 j = rng_below(r, i + 1);
    if (i != j) order[i] = order[j];
    order[j] = i;
  }
  for (u32 i = 0; i < f->region.n; i++) if (!f->region.p[i].own) rest += f->region.p[i].size;
  u64 share = MIN(MAX((4u << 20) / MAX(rest, 1), 2), gd.clone.n);
  for (u32 i = 0; i < f->region.n; i++) {
    Region g = f->region.p[i];
    if (g.own) grow = -g.size & 15, g.addr -= grow, g.at -= grow, g.size += grow;
    else if (share < gd.clone.n) {
      u64 size = MAX(g.size * share / gd.clone.n, 16), lo = (g.size - size) * which / (gd.clone.n - 1);
      g.addr += lo, g.at += lo, g.size = size;
    }
    vpush(part, g);
  }
  if (which) grow = which * step % 16, vpush(part, ((Region){f->rows.addr - grow, f->rows.at - grow, which * step + grow, true}));
  for (u32 i = 0; i < part.n; i++) total += part.p[i].size, need += part.p[i].own ? 1 : 2;
  if (need > gd.n) die("%s has too many protected parts", f->path);
  for (u32 i = 0; i < part.n; i++) {
    const Region g = part.p[i];
    u32 least = g.own ? 1 : 2, room = gd.n - at - (need -= least);
    u32 n = i + 1 == part.n ? room : (u32)MIN(MAX((u128)g.size * gd.n / total, least), room);
    n = (u32)MIN(n, MAX(g.size / 16, least));
    for (u32 k = 0; k < n; k++) {
      u64 lo = g.size * k / n, hi = g.size * (k + 1) / n, more = (hi - lo) / 2 + 16;
      u64 before = rng(r) % more, after = rng(r) % more;
      lo -= MIN(lo, before), hi += MIN(g.size - hi, after);
      u64 len = (hi - lo + 15) & ~15ull;
      if (len > g.size) len = g.size & ~15ull, lo = k ? g.size - len : 0;
      if (lo + len > g.size) lo = g.size - len;
      if (len > 0x7fffffff) die("%s is too large", f->path);
      i64 off = (i64)(g.addr + lo - f->rows.addr);
      if (off != (i32)off) die("%s is too large", f->path);
      row_set(c, order[at], (u32)off, (u32)len, row_fold(c, order[at], f->p + g.at + lo, (u32)len), f->p + first + 24ull * order[at]);
      at++;
    }
  }
  free(order), free(part.p);
}

static void seal_fix(const Image *f) {
  u64 first = f->rows.at + 24ull * gd.n * gd.clone.n;
  Vec(Part) part = {0};
  u32 at = 0;
  if (f->region.n > gd.n) die("%s has too many protected parts", f->path);
  for (u32 i = 0; i < f->region.n; i++) {
    const Region *g = f->region.p + i;
    i64 off = (i64)(g->addr - f->rows.addr);
    if (off != (i32)off || g->size > 0x7fffffff) die("%s is too large", f->path);
    row_set(&gd.seal, at, (u32)off, (u32)g->size, f->rows.at ^ at, f->p + first + 24ull * at), at++;
    vpush(part, ((Part){f->p + g->at, g->size}));
  }
  u8 secret[64];
  crypt_random(secret, sizeof secret);
  seal_sign(secret, f->p + f->rows.at, part.p, part.n, f->p + first + 24ull * gd.n);
  crypt_wipe(secret, sizeof secret), free(part.p);
}

static bool image_fix(u8 *p, u64 n, const char *path, Rng *r) {
  Image f = {.p = p, .n = n, .path = path};
  bool ok = rd(&f, 0, 4) == 0xfeedfacf ? macho_scan(&f) : rd(&f, 0, 4) == 0x464c457f && elf_scan(&f);
  if (ok && f.rows.size && f.rows.size < 24ull * gd.n * gd.clone.n + (gd.m->opt.small ? 0 : 24ull * (gd.n + 3))) die("%s: the guard table is incomplete", path);
  ok = ok && f.rows.size && f.region.n;
  for (u32 i = 0; ok && i < gd.clone.n; i++) clone_fix(&f, i, r);
  if (ok && !gd.m->opt.small) seal_fix(&f);
  free(f.region.p);
  return ok;
}

static u32 big(const u8 *p) { return (u32)p[0] << 24 | (u32)p[1] << 16 | (u32)p[2] << 8 | p[3]; }

static bool file_fix(u8 *p, u64 n, const char *path) {
  Rng r;
  rng_seed(&r, gd.m->opt.seed, "finish");
  if (n < 64) return false;
  if (big(p) != 0xcafebabe) return image_fix(p, n, path, &r);
  bool ok = true;
  u32 count = big(p + 4);
  for (u32 i = 0; i < count; i++) {
    if (8 + 20ull * (i + 1) > n) die("%s is damaged", path);
    u64 at = big(p + 8 + 20 * i + 8), size = big(p + 8 + 20 * i + 12);
    if (at > n || size > n - at) die("%s is damaged", path);
    ok &= image_fix(p + at, size, path, &r);
  }
  return ok;
}

#ifdef __APPLE__
static bool sign(const char *path, const char *name, const char *identity) {
  extern char **environ;
  const char *base = strrchr(name, '/');
  char *argv[] = {"codesign", "-f", "-s", (char *)(identity ? identity : "-"), "-i", (char *)(base ? base + 1 : name), (char *)path, NULL};
  posix_spawn_file_actions_t a;
  posix_spawn_file_actions_init(&a);
  if (!identity) posix_spawn_file_actions_addopen(&a, 2, "/dev/null", O_WRONLY, 0);
  pid_t pid;
  int st = -1, e = posix_spawn(&pid, "/usr/bin/codesign", &a, NULL, argv, environ);
  posix_spawn_file_actions_destroy(&a);
  if (e) return false;
  while (waitpid(pid, &st, 0) < 0 && errno == EINTR);
  return st == 0;
}
#endif

static const char *temp_path;
static void temp_drop(void) { if (temp_path) unlink(temp_path); }

bool guard_finish(const char *in, const char *out, const char *identity) {
  static bool hooked;
  struct stat st;
  int fd = open(in, O_RDONLY | O_CLOEXEC);
  if (fd < 0 || fstat(fd, &st) || !S_ISREG(st.st_mode)) die("cannot read %s", in);
  u64 n = (u64)st.st_size;
  u8 *p = xalloc(NULL, n);
  for (u64 at = 0; at < n;) {
    ssize_t k = read(fd, p + at, n - at);
    if (k < 0 && errno == EINTR) continue;
    if (k <= 0) die("cannot read %s", in);
    at += (u64)k;
  }
  close(fd);
  bool ok = gd.clone.n && gd.done && file_fix(p, n, in);
  if (!ok) return free(p), false;
  char *tmp = xfmt("%s.XXXXXX", out);
  if ((fd = mkstemp(tmp)) < 0) die("cannot write %s: %s", out, strerror(errno));
  if (!hooked) atexit(temp_drop), hooked = true;
  temp_path = tmp;
  bool wrote = !fchmod(fd, st.st_mode & 0777);
  for (u64 at = 0; wrote && at < n;) {
    ssize_t k = write(fd, p + at, n - at);
    if (k < 0 && errno == EINTR) continue;
    if (k <= 0) wrote = false;
    else at += (u64)k;
  }
  wrote = !close(fd) && wrote;
  free(p);
  if (!wrote) die("cannot write %s", out);
#ifdef __APPLE__
  if (!sign(tmp, out, identity)) die("cannot sign %s", out);
#else
  (void)identity;
#endif
  if (rename(tmp, out)) die("cannot write %s: %s", out, strerror(errno));
  temp_path = NULL, free(tmp);
  return ok;
}
