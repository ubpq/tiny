#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <math.h>
#include <pthread.h>
#include <setjmp.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

#define COUNT(a) (sizeof(a) / sizeof *(a))
#define add(a, b) ((a) * (b))
#define SHOW(x) printf("%s = %lld\n", #x, (long long)(x))

typedef struct { int x, y; } Point;
typedef struct { char tag; Point p[3]; double w; struct { short a, b; } in; } Nest;
typedef struct { unsigned a : 3, b : 5; int c : 7; unsigned long long d : 40; signed e : 4; _Bool f : 1; } Bits;
typedef union { float f; uint32_t u; unsigned char b[4]; } Pun;
typedef struct { long v[9]; } Big;
typedef struct { float x, y, z; } Vec3;
typedef struct Node { struct Node *next; int v; } Node;
typedef int (*Binary)(int, int);
enum Color { RED = -2, GREEN, BLUE = 40, LAST };

static int counter;
static const int table[16] = {3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3};
static const char *const names[] = {"alpha", "beta", "gamma", "delta"};
static _Thread_local int local_count = 5;
static int grid[4][5];
extern int shared;
int shared = 17;
volatile int sink;

static void integers(int n) {
  signed char a = (signed char)(n - 100);
  unsigned char b = (unsigned char)(n * 77);
  short c = (short)(n * -3001);
  unsigned short d = (unsigned short)(n * 40503u);
  int e = n * 1234567;
  unsigned f = (unsigned)n * 4000000007u;
  long g = (long)n * -9000000000001L;
  unsigned long h = (unsigned long)n * 0x9e3779b97f4a7c15ul;
  printf("%d %d %d %d\n", a + b, a * b, a - d, c * d);
  printf("%d %d %d %u\n", a < b, c < d, e < (int)f, f - e);
  printf("%ld %lu %d\n", g / 7, h % 1000003, (int)(g % 1000));
  printf("%d %d %d\n", a >> 2, c >> 3, (int)(f >> 5));
  printf("%lu %ld\n", h >> 33, g >> 13);
  printf("%d %d\n", (unsigned)a > 5u, (long)a < (long)f);
  a += 300, b -= 250, c *= 4, d >>= 3, e ^= 0x5a5a5a5a, f |= 0x10001, g &= ~255L, h = -h;
  printf("%d %d %d %d %d %u %ld %lu\n", a, b, c, d, e, f, g, h);
  a++, --b, c--, ++d;
  printf("%d %d %d %d\n", a++, b--, --c, ++d);
  printf("%d %d %d %d\n", !n, ~n, -n, +n);
  printf("%d %d\n", INT_MIN / (n + 1), INT_MIN % (n + 3));
  printf("%lld %lld\n", LLONG_MIN / (n + 2), LLONG_MAX % (n + 2));
  for (int k = -7; k <= 7; k += 7) printf("%d %d %d %d\n", k / 3, k % 3, (k + n) / 10, (k - n) % 10);
  for (unsigned k = 1; k < 1000; k = k * 7 + 1) printf("%u %u %lu\n", f / k, f % k, h / k);
  printf("%u %u %d %d %d\n", f / 10, f % 1000, e / 1000, e % 7, e / -12);
  printf("%lu %lu %ld %ld\n", h / 10, h % 1000000007, g / 60, g % 86400);
  for (int s = 0; s < 32; s += 5) printf("%x %x %x ", 1u << s, f >> s, (unsigned)(e >> s));
  for (int s = 0; s < 64; s += 9) printf("%lx ", h << s | h >> (63 - s));
  puts("");
}

static void wide(int n) {
  __int128 a = (__int128)n << 90 | 12345;
  unsigned __int128 b = (unsigned __int128)0x123456789abcdefull * (unsigned long)n * 0xfedcba987654321ull;
  a = -a / 1000003 + (__int128)(b >> 64);
  printf("%lx %lx\n", (unsigned long)(a >> 64), (unsigned long)a);
  printf("%lx %lx %d\n", (unsigned long)((b % 1000000007) >> 3), (unsigned long)(b / 999983), a < 0);
}

static void floats(int n) {
  double a = n * 0.37, b = 1.0 / (n + 3), zero = n - n;
  float f = (float)a * 1.1f, g = f / 3;
  printf("%a %a %a %a\n", a + b, a - b, a * b, a / b);
  printf("%a %a %d %d\n", (double)f, (double)g, (int)(f * 100), (int)-a);
  printf("%d %d %d %d\n", a < b, a >= b, a == a, zero / 1 == -zero);
  double nan = zero * INFINITY, inf = a / fabs(zero);
  printf("%d %d %d %d %d\n", nan == nan, nan < 1, !(nan > 1), nan != nan, inf > 1e308);
  printf("%lu %ld %d\n", (unsigned long)(a * 1e15), (long)(-a * 1e14), (int)(signed char)(a / 9));
  printf("%a %a\n", (double)(unsigned long)(n * 0x7000000000000001ul), (double)(float)16777217);
  printf("%.17g %.9g %g\n", sqrt(a) + sin(b), (double)powf(f, 0.5f), fmod(a, 0.25));
  long double q = a;
  printf("%.10Lf\n", q * 3 + 0.5L);
}

static Point move(Point p, int dx, int dy) { return (Point){p.x + dx, p.y + dy}; }
static Big spread(Big b, long k) {
  for (size_t i = 0; i < COUNT(b.v); i++) b.v[i] += k * (long)i;
  return b;
}
static Vec3 cross(Vec3 a, Vec3 b) { return (Vec3){a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x}; }
static Nest nested(int n) {
  Nest s = {.tag = 'q', .p = {[1] = {n, -n}}, .in.b = 7};
  s.p[2] = move(s.p[1], 3, 4), s.w = n / 4.0;
  return s;
}

static void aggregates(int n) {
  Point p = move((Point){n, 2 * n}, 5, -5), *q = &p, copy = *q;
  q->x++, copy.y--;
  printf("%d %d %d %d\n", p.x, p.y, copy.x, copy.y);
  Big b = {{1, 2, 3}}, c = spread(b, n);
  printf("%ld %ld %ld %ld\n", c.v[1], c.v[8], b.v[1], spread(c, 2).v[8]);
  Vec3 v = cross((Vec3){1, 2, (float)n}, (Vec3){(float)n, 4, 5});
  printf("%g %g %g\n", (double)v.x, (double)v.y, (double)v.z);
  Nest s = nested(n), t[2] = {s, nested(n + 1)};
  printf("%c %d %d %d %g %d %zu\n", s.tag, s.p[2].x, s.p[2].y, t[1].p[1].y, t[1].w, t[0].in.b, offsetof(Nest, w));
  t[0] = t[1], t[1].p[0].x = 9;
  printf("%d %d %d\n", t[0].p[2].x, t[1].p[0].x, memcmp(&t[0].p[1], &t[1].p[1], sizeof(Point)));
  int *lit = (int[]){n, n + 1, n + 2}, sum = 0;
  for (int i = 0; i < 3; i++) sum += lit[i];
  printf("%d %d\n", sum, (&(Point){n, 8})->y);
}

static void bitfields(int n) {
  Bits b = {.a = (unsigned)n, .b = 21, .c = -5, .d = 0xabcdef1234ull, .e = -3, .f = 1};
  b.a++, b.b += 13, b.c -= 40, b.d <<= 3, b.e ^= 5, b.f = n > 500;
  printf("%u %u %d %llx %d %d\n", b.a, b.b, b.c, (unsigned long long)b.d, b.e, b.f);
  Bits c = b;
  c.d--, c.c = (int)c.d;
  printf("%d %llu %d\n", c.c, (unsigned long long)c.d, c.a == b.a);
  Pun u = {.f = (float)n + 0.5f};
  printf("%x %d %d\n", u.u, u.b[0], u.b[3]);
  u.b[2] ^= 0x40;
  printf("%a\n", (double)u.f);
}

static int choose(int k) {
  int r = 0;
  switch (k) {
  case -3: r += 1;
  case 0: r += 10; break;
  case 5 ... 9: r = k * 3; break;
  case 1000: return 77;
  case INT_MAX: r = 5;
  default: r += 100;
  case 12: r -= 7;
  }
  return r;
}

static const char *word(unsigned long long k) {
  switch (k) {
  case 0x1234567890ull: return "wide";
  case ~0ull: return "all";
  case 'x': return "letter";
  }
  return "none";
}

static void control(int n) {
  for (int k = -4; k < 14; k++) printf("%d ", choose(k));
  printf("%d %d %s %s %s\n", choose(1000), choose(INT_MAX), word(0x1234567890ull), word(~0ull), word((unsigned)n));
  int i = 0, j = 0;
again:
  if (++i % 3) goto again;
  while (1) {
    if (j++ > n) break;
    if (j & 1) continue;
    i += j;
  }
  do i ^= j--; while (j > 0);
  for (int a = 0, b = 10; a < b; a++, b--) for (int c = 0; c < 3; c++) if (c == a) goto next; else i += a * b;
next:
  printf("%d %d %d\n", i, j, n ? (n > 5 && n < 500) || i == 3 : -1);
  static void *const jump[] = {&&one, &&two, &&done};
  int at = 0, trail = 0;
  goto *jump[at];
one: trail = trail * 10 + 1, at = 1; goto *jump[at];
two: trail = trail * 10 + 2, at = trail > 100 ? 2 : 0; goto *jump[at];
done: printf("%d %d\n", trail, (sink = n, i ? 3 : 4));
}

static long ackermann(long m, long n) { return !m ? n + 1 : !n ? ackermann(m - 1, 1) : ackermann(m - 1, ackermann(m, n - 1)); }
static int odd(unsigned n);
static int even(unsigned n) { return n ? odd(n - 1) : 1; }
static int odd(unsigned n) { return n ? even(n - 1) : 0; }
static int plus(int a, int b) { return a + b; }
static int minus(int a, int b) { return a - b; }
static int times(int a, int b) { return add(a, b); }
static Binary pick(int k) { return k == 0 ? plus : k == 1 ? minus : times; }
static int by_value(const void *a, const void *b) { return (*(const int *)a > *(const int *)b) - (*(const int *)a < *(const int *)b); }

static int total(int n, ...) {
  va_list ap, again;
  int s = 0;
  va_start(ap, n);
  va_copy(again, ap);
  for (int i = 0; i < n; i++) s += va_arg(ap, int);
  va_end(ap);
  s = s * 100 + va_arg(again, int);
  va_end(again);
  return s;
}

static void format(char *out, size_t n, const char *f, ...) {
  va_list ap;
  va_start(ap, f);
  vsnprintf(out, n, f, ap);
  va_end(ap);
}

static void calls(int n) {
  static const Binary ops[] = {plus, minus, times};
  int v[] = {5, -3, 99, n, 0, 12};
  unsigned r = 0;
  char text[64];
  for (int i = 0; i < 3; i++) r = r * 31 + (unsigned)(ops[i](n, i + 2) + (*pick(i))(i, n));
  qsort(v, COUNT(v), sizeof *v, by_value);
  for (size_t i = 0; i < COUNT(v); i++) r = r * 7 + (unsigned)v[i];
  printf("%u %ld %d %d\n", r, ackermann(2, n % 5), even((unsigned)n), odd((unsigned)n));
  format(text, sizeof text, "%s:%05d:%c:%.2f:%lx", names[n & 3], n, 'k', n / 8.0, 123456789012ul);
  printf("%s %d\n", text, total(4, n, 2, 3, 4));
}

static int remember(int k) {
  static int seen = 40, last[3] = {1, 2, 3};
  last[k % 3] += k;
  return seen += last[(k + 1) % 3];
}

static void statics(int n) {
  for (int i = 0; i < 5; i++) counter += remember(n + i);
  extern int shared;
  shared += counter, local_count *= 3;
  int *p = &grid[1][2], (*row)[5] = grid + 2;
  *p = n, p[5] = n + 1, (*row)[4] = 6, row[1][0] = 8;
  int s = 0;
  for (int i = 0; i < 4; i++) for (int j = 0; j < 5; j++) s = s * 3 + grid[i][j];
  printf("%d %d %d %d %d\n", counter, shared, local_count, s, (int)(&grid[3][0] - &grid[0][0]));
}

static size_t reversed(char *s) {
  size_t n = strlen(s);
  for (size_t i = 0; i < n / 2; i++) {
    char t = s[i];
    s[i] = s[n - 1 - i], s[n - 1 - i] = t;
  }
  return n;
}

static void strings(int n) {
  char a[32] = "Protected Text", b[] = {'a', 'b', 0, 'c'};
  const char *s = "literal \"quoted\" \x41\102\n", *same = s;
  wchar_t w[] = L"wide";
  printf("%zu %s %zu %zu\n", reversed(a), a, sizeof b, sizeof "four");
  printf("%s%d %d %ls %zu\n", s, same == s, "index"[n % 5], w, wcslen(L"four"));
  strcat(a, "+tail"), a[0] = (char)toupper(a[0]);
  printf("%s %d %d\n", a, strcmp(a, "zzz") < 0, !strcmp(names[1], "beta"));
  printf("%s %s\n", __func__, u8"utf\u00e9");
  char *end;
  errno = 0;
  long v = strtol("99999999999999999999", &end, 10);
  printf("%d %d %d\n", v == LONG_MAX, errno == ERANGE, *end);
}

static void memory(int n) {
  int m = n % 7 + 3, vla[m][m];
  unsigned s = 0;
  for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) vla[i][j] = i * j + n;
  for (int i = 0; i < m; i++) s += (unsigned)vla[i][m - 1 - i];
  Node *head = NULL;
  for (int i = 0; i < 10; i++) {
    Node *x = malloc(sizeof *x);
    *x = (Node){head, i * n}, head = x;
  }
  for (Node *x = head, *y; x; x = y) y = x->next, s = s * 5 + (unsigned)x->v, free(x);
  volatile int v = n;
  v += 2, v++, sink = v, sink ^= sink;
  unsigned char raw[16];
  memset(raw, 0xa5, sizeof raw), memcpy(raw + 3, &n, 4), memmove(raw + 1, raw, 8);
  uint64_t word64;
  memcpy(&word64, raw + 3, 8);
  printf("%u %d %lx %zu\n", s, v + sink, (unsigned long)word64, sizeof vla / sizeof *vla);
  int *p = vla[0] + 2, *q = vla[1];
  printf("%td %d %d\n", q - p, p < q, p == vla[0] + 2);
}

static jmp_buf back;
static void leap(int n) { if (n > 3) longjmp(back, n); leap(n + 1); }
static void jumps(int n) {
  volatile int tries = 0;
  int r = setjmp(back);
  tries += r + 1;
  if (tries < 12) leap(n & 1);
  printf("%d %d\n", r, tries);
}

static atomic_int hits;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static long shared_sum;
static void *work(void *arg) {
  long k = *(long *)arg;
  for (int i = 0; i < 1000; i++) {
    atomic_fetch_add(&hits, 1), local_count += (int)k;
    if (i % 10) continue;
    pthread_mutex_lock(&lock), shared_sum += table[i & 15] * k, pthread_mutex_unlock(&lock);
  }
  *(long *)arg = local_count + (long)strlen("thread text");
  return arg;
}

static void threads(void) {
  pthread_t t[6];
  long arg[6], s = 0;
  void *r;
  for (long i = 0; i < 6; i++) arg[i] = i, pthread_create(t + i, NULL, work, arg + i);
  for (int i = 0; i < 6; i++) pthread_join(t[i], &r), s = s * 3 + *(long *)r;
  printf("%d %ld %ld %d\n", atomic_load(&hits), shared_sum, s, local_count);
}

static void misc(int n) {
  enum Color c = n & 1 ? BLUE : RED;
  _Bool b = n, z = n / 100.0 > 0.4;
  typeof(n) k = ({ int t = n * 2; t + 1; });
  printf("%d %d %d %d %d\n", c, LAST, b, z, k ?: 9);
  printf("%d %s %d\n", _Generic(n, int: 1, long: 2, default: 3), _Generic(1.0f, float: "f", default: "d"), __builtin_popcount((unsigned)n * 0x01010101u));
  printf("%zu %zu %d\n", sizeof(Bits), _Alignof(Nest), (int)__builtin_expect(n > 3, 1));
  _Alignas(64) char aligned[3] = {1, 2, 3};
  printf("%d %d\n", (int)((uintptr_t)aligned % 64), aligned[n % 3]);
  SHOW(__builtin_clz((unsigned)n) + __builtin_ctzll(1ull << (n % 60)));
  unsigned r;
  printf("%d %u\n", __builtin_mul_overflow((unsigned)n, 100000000u, &r), r);
}

__attribute__((constructor)) static void early(void) { counter = (int)strlen("before main"); }
static void bye(void) { puts("exit handler"); }

int main(int argc, char **argv) {
  int n = argc > 1 ? atoi(argv[1]) : 42;
  atexit(bye);
  integers(n), wide(n), floats(n), aggregates(n), bitfields(n), control(n), calls(n), statics(n), strings(n), memory(n), jumps(n);
  threads(), misc(n);
  return n == 42 ? 3 : 0;
}
