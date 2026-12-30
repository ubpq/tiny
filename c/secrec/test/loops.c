#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__aarch64__)
#include <arm_neon.h>
typedef int32x4_t V;
#define LOAD(p) vld1q_s32(p)
#define SAVE(p, v) vst1q_s32(p, v)
#define ADD(a, b) vaddq_s32(a, b)
#define MUL(a, b) vmulq_s32(a, b)
#define FILL(x) vdupq_n_s32(x)
#define LANE(v) vgetq_lane_s32(v, 2)
#else
#include <immintrin.h>
typedef __m128i V;
#define LOAD(p) _mm_loadu_si128((const __m128i *)(p))
#define SAVE(p, v) _mm_storeu_si128((__m128i *)(p), v)
#define ADD(a, b) _mm_add_epi32(a, b)
#define MUL(a, b) _mm_mul_epu32(a, b)
#define FILL(x) _mm_set1_epi32(x)
#define LANE(v) _mm_cvtsi128_si32(_mm_srli_si128(v, 8))
#endif

enum { N = 1200 };
typedef uint32_t u32;
typedef uint64_t u64;
typedef struct { V a, b; } Pair;
static u32 a[N], b[N], c[N];
static u64 wide[N];
static double real[N];
static unsigned char bytes[N];
static const u32 twist[8] = {0x9e3779b9, 0x7f4a7c15, 0xbf58476d, 0x1ce4e5b9, 0x94d049bb, 0x133111eb, 0xdeadbeef, 0x0badcafe};

static u64 digest(const void *p, size_t n) {
  const unsigned char *s = p;
  u64 h = 0xcbf29ce484222325ul;
  for (size_t i = 0; i < n; i++) h = (h ^ s[i]) * 0x100000001b3ul;
  return h;
}

static void refill(u32 seed) {
  for (int i = 0; i < N; i++) {
    seed = seed * 1664525 + 1013904223;
    a[i] = seed, b[i] = seed >> 7 ^ (u32)i, c[i] = ~seed, wide[i] = (u64)seed << 21 | seed, bytes[i] = (unsigned char)(seed >> 11);
    real[i] = (double)(seed % 1000) / 8;
  }
}

static void report(const char *what) {
  printf("%s %016lx\n", what, (unsigned long)(digest(a, sizeof a) ^ digest(b, sizeof b) * 3 ^ digest(c, sizeof c) * 5 ^
         digest(wide, sizeof wide) * 7 ^ digest(real, sizeof real) * 9 ^ digest(bytes, sizeof bytes) * 11));
}

static void axpy(u32 *d, const u32 *x, const u32 *y, size_t n, u32 k) {
  for (size_t i = 0; i < n; i++) d[i] = x[i] * k + (y[i] ^ 0x5bd1e995u);
}

static void shift(u32 *d, const u32 *s, size_t n) { for (size_t i = 0; i < n; i++) d[i] = s[i] + 1; }
static void downward(u32 *d, const u32 *s, int n) { for (int i = n - 1; i >= 0; i--) d[i] = s[n - 1 - i] * 3u; }
static void strided(u32 *d, const u32 *s, size_t n, size_t step) { for (size_t i = 0; i < n; i += step) d[i] += s[n - 1 - i]; }

static u32 total(const u32 *p, size_t n) { u32 s = 0; for (size_t i = 0; i < n; i++) s += p[i]; return s; }
static u32 fold(const u32 *p, size_t n) { u32 s = ~0u; for (size_t i = 0; i < n; i++) s ^= p[i] << (i & 7); return s; }
static u32 largest(const u32 *p, size_t n) { u32 s = 0; for (size_t i = 0; i < n; i++) if (p[i] > s) s = p[i]; return s; }
static int lowest(const int *p, int n) { int s = 0; for (int i = 0; i < n; i++) s = p[i] < s ? p[i] : s; return s; }
static u64 dot(const u32 *x, const u32 *y, size_t n) { u64 s = 0; for (size_t i = 0; i < n; i++) s += (u64)x[i] * y[i]; return s; }
static double serial(const double *p, int n) { double s = 0; for (int i = 0; i < n; i++) s += p[i] * 0.5; return s; }

static u32 wrapping(u32 from, u32 count) {
  u32 s = 0;
  for (u32 i = from; i != from + count; i++) s = s * 31 + a[i % N];
  for (unsigned char k = 250; k > 3; k++) s += k;
  return s;
}

static u32 crc(const unsigned char *p, size_t n) {
  u32 r = ~0u;
  while (n--) {
    r ^= *p++;
    for (int k = 0; k < 8; k++) r = r >> 1 ^ (0xedb88320u & -(r & 1));
  }
  return ~r;
}

static u32 montgomery(u32 x, u32 y, u32 p, u32 inv) {
  u64 v = (u64)x * y;
  u32 t = (u32)(v >> 32) + p - (u32)((u64)((u32)v * inv) * p >> 32);
  return t < p ? t : t - p;
}

static void modular(u32 *d, const u32 *x, size_t n) {
  const u32 p = 469762049, inv = 3825205249u;
  for (size_t i = 0; i < n; i++) d[i] = montgomery(d[i] % p, x[i] % p, p, inv);
}

static void butterflies(u32 *v, int n) {
  for (int len = n / 2; len; len /= 2)
    for (int i = 0; i < n; i += 2 * len)
      for (int j = 0; j < len; j++) {
        u32 x = v[i + j], y = v[i + j + len];
        v[i + j] = x + y, v[i + j + len] = (x - y) * twist[j & 7];
      }
}

static void matrix(int n) {
  u32 *r = calloc((size_t)(n * n), sizeof *r);
  for (int i = 0; i < n; i++) for (int k = 0; k < n; k++) for (int j = 0; j < n; j++) r[i * n + j] += a[i * n + k] * b[k * n + j];
  memcpy(c, r, (size_t)(n * n) * sizeof *r), free(r);
}

static Pair mix(Pair p, V k) { return (Pair){ADD(MUL(p.a, k), p.b), ADD(p.b, k)}; }

static int vectors(int *p, int n) {
  V k = FILL(0x1000193), sum = FILL(0);
  for (int i = 0; i + 8 <= n; i += 8) {
    Pair q = mix((Pair){LOAD(p + i), LOAD(p + i + 4)}, k);
    SAVE(p + i, q.a), SAVE(p + i + 4, q.b), sum = ADD(sum, q.a);
  }
  return LANE(sum);
}

static int search(const u32 *p, size_t n, u32 x) {
  for (size_t i = 0; i < n; i++) if (p[i] == x) return (int)i;
  return -1;
}

static void primes(void) {
  memset(bytes, 1, sizeof bytes);
  for (int i = 2; i * i < N; i++) if (bytes[i]) for (int j = i * i; j < N; j += i) bytes[j] = 0;
}

int main(int argc, char **argv) {
  u32 seed = argc > 1 ? (u32)strtoul(argv[1], NULL, 0) : 1;
  static const size_t sizes[] = {0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 33, 63, 64, 65, 127, 200, 1000};
  refill(seed);
  for (size_t k = 0; k < sizeof sizes / sizeof *sizes; k++) {
    size_t n = sizes[k];
    axpy(c, a, b, n, seed), axpy(a + 3, a, b, n, 7), axpy(b, b + 1, a, n, 9), shift(a + 1, a, n), shift(a, a + 1, n);
    shift(b + 4, b, n), shift(b + 64, b, n), shift(b, b, n), shift(c, c + 65, n);
    downward(c, a, (int)n), downward(b + 10, b, (int)n), strided(a, b, n, 1 + k % 5), modular(c, a, n);
    printf("%zu %08x %08x %08x %d %016lx %a %d %d\n", n, total(a, n), fold(b, n), largest(c, n), lowest((int *)c, (int)n), (unsigned long)dot(a, b, n),
           serial(real, (int)n), vectors((int *)a, (int)n), search(a, n, a[n / 2]));
    report("arrays");
  }
  for (int i = 0; i < N; i++) a[i] = (u32)i, wide[i] = wide[i] * 0x100000001b3ul + (wide[i] >> 29), real[i] = real[i] * 1.25 - 3;
  printf("%08x %08x\n", wrapping(0xfffffff0u, 40), crc(bytes, sizeof bytes));
  refill(seed ^ 77), butterflies(a, 1024), matrix(30), report("nests");
  primes(), report("primes");
  for (int i = 0; i < N - 1; i++) bytes[i] = (unsigned char)(bytes[i] * 3 + bytes[i + 1] / 5), wide[i + 1] += wide[i] * 5;
  report("chains");
  return 0;
}
