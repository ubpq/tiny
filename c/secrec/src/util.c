#include "util.h"

static void complain(const char *tag, const char *fmt, va_list ap) {
  fprintf(stderr, "secrec: %s", tag);
  vfprintf(stderr, fmt, ap);
  fputc('\n', stderr);
}

void die(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt), complain("", fmt, ap), va_end(ap);
  exit(1);
}

void warn(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt), complain("warning: ", fmt, ap), va_end(ap);
}

void *xalloc(void *p, size_t n) {
  if (!(p = realloc(p, n ? n : 1))) die("out of memory");
  return p;
}

void bput(Buf *b, const void *p, size_t n) {
  if (n > UINT32_MAX / 2 - b->n) die("output too large");
  vgrow(*b, (u32)n + 1);
  if (n) memcpy(b->p + b->n, p, n);
  b->n += (u32)n, b->p[b->n] = 0;
}

void bputs(Buf *b, const char *s) { bput(b, s, strlen(s)); }

static char *vfmt(const char *fmt, va_list ap, int *len) {
  va_list aq;
  va_copy(aq, ap);
  int n = vsnprintf(NULL, 0, fmt, aq);
  va_end(aq);
  if (n < 0) die("bad format");
  char *s = xalloc(NULL, (size_t)n + 1);
  vsnprintf(s, (size_t)n + 1, fmt, ap);
  *len = n;
  return s;
}

void bprintf(Buf *b, const char *fmt, ...) {
  va_list ap;
  int n;
  va_start(ap, fmt);
  char *s = vfmt(fmt, ap, &n);
  va_end(ap);
  bput(b, s, (size_t)n), free(s);
}

char *xfmt(const char *fmt, ...) {
  va_list ap;
  int n;
  va_start(ap, fmt);
  char *s = vfmt(fmt, ap, &n);
  va_end(ap);
  return s;
}

void chacha_block(const u32 in[16], u32 out[16]) {
  u32 x[16];
  memcpy(x, in, sizeof x);
#define ROT(v, n) ((v) << (n) | (v) >> (32 - (n)))
#define QR(a, b, c, d) (a += b, d = ROT(d ^ a, 16), c += d, b = ROT(b ^ c, 12), \
  a += b, d = ROT(d ^ a, 8), c += d, b = ROT(b ^ c, 7))
  for (int i = 0; i < 10; i++) {
    QR(x[0], x[4], x[8], x[12]), QR(x[1], x[5], x[9], x[13]);
    QR(x[2], x[6], x[10], x[14]), QR(x[3], x[7], x[11], x[15]);
    QR(x[0], x[5], x[10], x[15]), QR(x[1], x[6], x[11], x[12]);
    QR(x[2], x[7], x[8], x[13]), QR(x[3], x[4], x[9], x[14]);
  }
#undef QR
#undef ROT
  for (int i = 0; i < 16; i++) out[i] = x[i] + in[i];
}

static const u32 sigma[4] = {0x61707865, 0x3320646e, 0x79622d32, 0x6b206574};

static void absorb(u32 key[8], const char *text) {
  size_t n = strlen(text), at = 0;
  for (bool last = false; !last; at += 32) {
    u32 in[16] = {0}, out[16];
    u8 chunk[32] = {0};
    last = n - at < 32;
    memcpy(chunk, text + at, last ? n - at : 32);
    memcpy(in, sigma, sizeof sigma), memcpy(in + 4, chunk, 32);
    for (int i = 0; i < 8; i++) in[4 + i] ^= key[i];
    in[12] = last ? (u32)n : 0, in[13] = 1 + last;
    chacha_block(in, out), memcpy(key, out, 32);
  }
}

bool seed_random(Seed *s) {
  FILE *f = fopen("/dev/urandom", "rb");
  bool ok = f && fread(s->b, sizeof s->b, 1, f) == 1;
  if (f) fclose(f);
  return ok;
}

void seed_text(Seed *s, const char *text) {
  u32 key[8] = {0};
  if (strlen(text) == 64 && strspn(text, "0123456789abcdefABCDEF") == 64) {
    for (int i = 0; i < 32; i++) s->b[i] = (u8)strtoul((char[]){text[2 * i], text[2 * i + 1], 0}, NULL, 16);
    return;
  }
  absorb(key, text), memcpy(s->b, key, sizeof s->b);
}

void rng_seed(Rng *r, Seed seed, const char *domain) {
  u32 key[8];
  memcpy(key, seed.b, sizeof key), absorb(key, domain);
  memset(r, 0, sizeof *r), memcpy(r->key, sigma, sizeof sigma), memcpy(r->key + 4, key, sizeof key);
  r->at = 16;
}

u64 rng(Rng *r) {
  if (r->at > 14) {
    chacha_block(r->key, r->out), r->at = 0;
    if (!++r->key[12]) r->key[13]++;
  }
  u64 lo = r->out[r->at++];
  return lo | (u64)r->out[r->at++] << 32;
}

u32 rng_below(Rng *r, u32 n) { return n ? (u32)((u128)rng(r) * n >> 64) : 0; }
