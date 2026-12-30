#include "crypt.h"

static const u64 cr_mask = 0;
static const u64 cr_k[88] = {
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538, 0x59f111f1b605d019,
  0x923f82a4af194f9b, 0xab1c5ed5da6d8118, 0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694, 0xe49b69c19ef14ad2, 0xefbe4786384f25e3,
  0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65, 0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4, 0xc6e00bf33da88fc2, 0xd5a79147930aa725,
  0x06ca6351e003826f, 0x142929670a0e6e70, 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b, 0xa2bfe8a14cf10364, 0xa81a664bbc423001,
  0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb,
  0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3, 0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b, 0xca273eceea26619c, 0xd186b8c721c0c207,
  0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c, 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a,
  0x5fcb6fab3ad6faec, 0x6c44198c4a475817, 0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};

#define CR_CODE
#define CR_QUICK
#define CR_FAST static inline

SHARED(wipe_text,
CR_FAST void cr_wipe(void *p, u64 n) {
  __builtin_memset(p, 0, n);
  __asm__ volatile("" : : "r"(p) : "memory");
}
)
SHARED(aead_text,
CR_FAST u32 cr_load(const u8 *p) {
  u32 v;
  __builtin_memcpy(&v, p, 4);
  return v;
}
CR_FAST u64 cr_load8(const u8 *p) {
  u64 v;
  __builtin_memcpy(&v, p, 8);
  return v;
}
CR_FAST void cr_store(u8 *p, u64 v, int n) { __builtin_memcpy(p, &v, (u64)n); }
CR_FAST void cr_quarter(u32 *a, u32 *b, u32 *c, u32 *d) {
  *a += *b, *d ^= *a, *d = *d << 16 | *d >> 16, *c += *d, *b ^= *c, *b = *b << 12 | *b >> 20;
  *a += *b, *d ^= *a, *d = *d << 8 | *d >> 24, *c += *d, *b ^= *c, *b = *b << 7 | *b >> 25;
}
CR_QUICK static void cr_rounds(u32 *x) {
  for (int i = 0; i < 10; i++) {
    cr_quarter(x, x + 4, x + 8, x + 12), cr_quarter(x + 1, x + 5, x + 9, x + 13);
    cr_quarter(x + 2, x + 6, x + 10, x + 14), cr_quarter(x + 3, x + 7, x + 11, x + 15);
    cr_quarter(x, x + 5, x + 10, x + 15), cr_quarter(x + 1, x + 6, x + 11, x + 12);
    cr_quarter(x + 2, x + 7, x + 8, x + 13), cr_quarter(x + 3, x + 4, x + 9, x + 14);
  }
}
CR_QUICK static void cr_state(u32 *s, const u8 *key, const u8 *tail) {
  s[0] = 1634760805u, s[1] = 857760878u, s[2] = 2036477234u, s[3] = 1797285236u;
  for (int i = 0; i < 8; i++) s[4 + i] = cr_load(key + 4 * i);
  for (int i = 0; i < 4; i++) s[12 + i] = cr_load(tail + 4 * i);
}
CR_QUICK static void cr_begin(u32 *s, const u8 *key, const u8 *nonce) {
  u8 k[32], t[16] = {0};
  cr_state(s, key, nonce), cr_rounds(s);
  for (int i = 0; i < 8; i++) cr_store(k + 4 * i, s[i < 4 ? i : 8 + i], 4);
  __builtin_memcpy(t + 8, nonce + 16, 8);
  cr_state(s, k, t), cr_wipe(k, 32);
}
CR_QUICK static void cr_block(u32 *s, u8 *out) {
  u32 x[16];
  __builtin_memcpy(x, s, 64), cr_rounds(x);
  for (int i = 0; i < 16; i++) cr_store(out + 4 * i, x[i] + s[i], 4);
  s[12]++;
}
CR_QUICK static void cr_crypt(u32 *s, const u8 *in, u8 *out, u64 n) {
  u8 k[64];
  s[12] = 1;
  for (u64 i = 0; i < n; i += 64) {
    cr_block(s, k);
    for (u64 j = i; j < n && j < i + 64; j++) out[j] = in[j] ^ k[j - i];
  }
  cr_wipe(k, 64);
}
CR_QUICK static void cr_absorb(u64 *h, const u8 *p, u64 n) {
  for (; n; n -= n < 16 ? n : 16, p += 16) {
    u8 b[16] = {0};
    if (n > 15) __builtin_memcpy(b, p, 16);
    else for (u64 i = 0; i < n; i++) b[i] = p[i];
    u64 r = h[3], q = h[4], s = q + (q >> 2);
    u128 t = (u128)h[0] + cr_load8(b), u;
    h[0] = (u64)t, t = (u128)h[1] + cr_load8(b + 8) + (u64)(t >> 64);
    h[1] = (u64)t, h[2] += (u64)(t >> 64) + 1;
    t = (u128)h[0] * r + (u128)h[1] * s;
    u = (u128)h[0] * q + (u128)h[1] * r + h[2] * s + (u64)(t >> 64);
    h[2] = h[2] * r + (u64)(u >> 64);
    t = (u128)(u64)t + (h[2] >> 2) + (h[2] & ~3ull);
    h[0] = (u64)t, h[2] &= 3;
    t = (u128)(u64)u + (u64)(t >> 64);
    h[1] = (u64)t, h[2] += (u64)(t >> 64);
  }
}
CR_QUICK static void cr_mac(u32 *s, const u8 *ad, u64 nad, const u8 *in, u64 n, u8 *tag) {
  u8 k[64], len[16];
  s[12] = 0, cr_block(s, k);
  u64 h[5] = {0, 0, 0, cr_load8(k) & 0x0ffffffc0fffffffull, cr_load8(k + 8) & 0x0ffffffc0ffffffcull};
  cr_store(len, nad, 8), cr_store(len + 8, n, 8);
  cr_absorb(h, ad, nad), cr_absorb(h, in, n), cr_absorb(h, len, 16);
  u128 t = (u128)h[0] + 5, v = (t >> 64) + h[1];
  u64 past = -((h[2] + (u64)(v >> 64)) >> 2);
  h[0] = (h[0] & ~past) | ((u64)t & past), h[1] = (h[1] & ~past) | ((u64)v & past);
  t = (u128)h[0] + cr_load8(k + 16);
  cr_store(tag, (u64)t, 8), cr_store(tag + 8, h[1] + cr_load8(k + 24) + (u64)(t >> 64), 8);
  cr_wipe(k, 64), cr_wipe(h, sizeof h);
}
CR_QUICK static int cr_open(const u8 *key, const u8 *nonce, const u8 *ad, u64 nad, const u8 *in, u64 n, u8 *out, const u8 *tag) {
  u32 s[16];
  u8 t[16];
  u32 bad = 0;
  cr_begin(s, key, nonce), cr_mac(s, ad, nad, in, n, t);
  for (int i = 0; i < 16; i++) bad |= (u32)(t[i] ^ tag[i]);
  if (!bad) cr_crypt(s, in, out, n);
  cr_wipe(s, sizeof s);
  return !bad;
}
)

SHARED(hash_text,
typedef struct { u64 h[8]; u8 b[128]; u64 n; } cr_Sha;
CR_CODE static u64 cr_turn(u64 x, int n) { return x >> n | x << (64 - n); }
CR_CODE static void cr_sha_block(cr_Sha *s) {
  u64 w[80], v[8];
  for (int i = 0; i < 16; i++) {
    w[i] = 0;
    for (int j = 0; j < 8; j++) w[i] = w[i] << 8 | s->b[8 * i + j];
  }
  for (int i = 16; i < 80; i++) {
    u64 a = w[i - 15], b = w[i - 2];
    w[i] = w[i - 16] + w[i - 7] + (cr_turn(a, 1) ^ cr_turn(a, 8) ^ a >> 7) + (cr_turn(b, 19) ^ cr_turn(b, 61) ^ b >> 6);
  }
  __builtin_memcpy(v, s->h, 64);
  for (int i = 0; i < 80; i++) {
    u64 e = v[4], a = v[0];
    u64 t = v[7] + (cr_turn(e, 14) ^ cr_turn(e, 18) ^ cr_turn(e, 41)) + ((e & v[5]) ^ (~e & v[6])) + (cr_k[i] ^ cr_mask) + w[i];
    u64 u = (cr_turn(a, 28) ^ cr_turn(a, 34) ^ cr_turn(a, 39)) + ((a & v[1]) ^ (a & v[2]) ^ (v[1] & v[2]));
    for (int j = 7; j; j--) v[j] = v[j - 1];
    v[4] += t, v[0] = t + u;
  }
  for (int i = 0; i < 8; i++) s->h[i] += v[i];
  cr_wipe(w, sizeof w);
}
CR_CODE static void cr_sha_open(cr_Sha *s) {
  for (int i = 0; i < 8; i++) s->h[i] = cr_k[80 + i] ^ cr_mask;
  s->n = 0;
}
CR_CODE static void cr_sha_add(cr_Sha *s, const void *p, u64 n) {
  for (const u8 *q = p; n--;) {
    s->b[s->n++ & 127] = *q++;
    if (!(s->n & 127)) cr_sha_block(s);
  }
}
CR_CODE static void cr_sha_close(cr_Sha *s, u8 *out) {
  u64 bits = s->n * 8;
  u8 b = 128;
  cr_sha_add(s, &b, 1);
  for (b = 0; (s->n & 127) != 112;) cr_sha_add(s, &b, 1);
  for (int i = 0; i < 8; i++) cr_sha_add(s, &b, 1);
  for (int i = 56; i >= 0; i -= 8) b = (u8)(bits >> i), cr_sha_add(s, &b, 1);
  for (int i = 0; i < 64; i++) out[i] = (u8)(s->h[i / 8] >> (56 - i % 8 * 8));
  cr_wipe(s, sizeof *s);
}
)

SHARED(curve_text,
typedef struct { u64 v[5]; } cr_Fe;
typedef struct { cr_Fe c[4]; } cr_Pt;
typedef struct { cr_Fe d, d2, root; } cr_Curve;
CR_CODE static void cr_carry(cr_Fe *r, u128 *t) {
  u128 c = 0;
  for (int i = 0; i < 5; i++) t[i] += c, r->v[i] = (u64)t[i] & 2251799813685247ull, c = t[i] >> 51;
  c = c * 19 + r->v[0];
  r->v[0] = (u64)c & 2251799813685247ull, r->v[1] += (u64)(c >> 51);
}
CR_CODE static void cr_mul(cr_Fe *r, const cr_Fe *a, const cr_Fe *b) {
  u128 t[5] = {0};
  for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) t[(i + j) % 5] += (u128)a->v[i] * (b->v[j] * (i + j > 4 ? 19 : 1));
  cr_carry(r, t);
}
CR_CODE static void cr_sum(cr_Fe *r, const cr_Fe *a, const cr_Fe *b, int minus) {
  for (int i = 0; i < 5; i++) r->v[i] = a->v[i] + (minus ? (i ? 9007199254740988ull : 9007199254740916ull) - b->v[i] : b->v[i]);
}
CR_CODE static void cr_small(cr_Fe *r, u64 v) { *r = (cr_Fe){{v, 0, 0, 0, 0}}; }
CR_CODE static void cr_power(cr_Fe *r, const cr_Fe *a, int top, u32 skip) {
  cr_Fe c = *a, x = *a;
  for (int i = top; i >= 0; i--) {
    cr_mul(&c, &c, &c);
    if (i > 4 || !(skip >> i & 1)) cr_mul(&c, &c, &x);
  }
  *r = c;
}
CR_CODE static void cr_bytes(u8 *out, const cr_Fe *a) {
  u128 t[5];
  cr_Fe r = *a;
  for (int k = 0; k < 3; k++) {
    for (int i = 0; i < 5; i++) t[i] = r.v[i] + (k == 2 && !i ? 19 : 0);
    cr_carry(&r, t);
  }
  r.v[0] += 2251799813685229ull;
  for (int i = 1; i < 5; i++) r.v[i] += 2251799813685247ull;
  for (int i = 0; i < 4; i++) r.v[i + 1] += r.v[i] >> 51, r.v[i] &= 2251799813685247ull;
  r.v[4] &= 2251799813685247ull;
  for (int i = 0; i < 32; i++) out[i] = 0;
  for (int i = 0; i < 255; i++) out[i / 8] |= (u8)((r.v[i / 51] >> i % 51 & 1) << i % 8);
}
CR_CODE static void cr_field(cr_Fe *r, const u8 *p) {
  cr_small(r, 0);
  for (int i = 0; i < 255; i++) r->v[i / 51] |= (u64)(p[i / 8] >> i % 8 & 1) << i % 51;
}
CR_CODE static int cr_same(const u8 *a, const u8 *b, int n) {
  u32 d = 0;
  while (n--) d |= (u32)(a[n] ^ b[n]);
  return !d;
}
CR_CODE static int cr_equal(const cr_Fe *a, const cr_Fe *b) {
  u8 x[32], y[32];
  cr_bytes(x, a), cr_bytes(y, b);
  return cr_same(x, y, 32);
}
CR_CODE static void cr_add(const cr_Curve *k, cr_Pt *p, const cr_Pt *q) {
  cr_Fe a, b, c, d, t;
  cr_sum(&a, p->c + 1, p->c, 1), cr_sum(&t, q->c + 1, q->c, 1), cr_mul(&a, &a, &t);
  cr_sum(&b, p->c, p->c + 1, 0), cr_sum(&t, q->c, q->c + 1, 0), cr_mul(&b, &b, &t);
  cr_mul(&c, p->c + 3, q->c + 3), cr_mul(&c, &c, &k->d2);
  cr_mul(&d, p->c + 2, q->c + 2), cr_sum(&d, &d, &d, 0);
  cr_Fe e, f, g, h;
  cr_sum(&e, &b, &a, 1), cr_sum(&f, &d, &c, 1), cr_sum(&g, &d, &c, 0), cr_sum(&h, &b, &a, 0);
  cr_mul(p->c, &e, &f), cr_mul(p->c + 1, &h, &g), cr_mul(p->c + 2, &g, &f), cr_mul(p->c + 3, &e, &h);
}
CR_CODE static void cr_pack(u8 *out, const cr_Pt *p) {
  cr_Fe z, x, y;
  u8 odd[32];
  cr_power(&z, p->c + 2, 253, 20), cr_mul(&x, p->c, &z), cr_mul(&y, p->c + 1, &z);
  cr_bytes(out, &y), cr_bytes(odd, &x), out[31] ^= (u8)(odd[0] << 7);
}
CR_CODE static int cr_unpack(const cr_Curve *k, cr_Pt *r, const u8 *p) {
  cr_Fe one, zero, num, den, t, u;
  u8 b[32];
  cr_small(&one, 1), cr_small(&zero, 0), cr_field(r->c + 1, p), r->c[2] = one;
  cr_mul(&num, r->c + 1, r->c + 1), cr_mul(&den, &num, &k->d);
  cr_sum(&num, &num, &one, 1), cr_sum(&den, &den, &one, 0);
  cr_mul(&t, &den, &den), cr_mul(&u, &t, &t), cr_mul(&t, &u, &t), cr_mul(&t, &t, &num), cr_mul(&t, &t, &den);
  cr_power(&t, &t, 250, 2);
  cr_mul(&t, &t, &num), cr_mul(&t, &t, &den), cr_mul(&t, &t, &den), cr_mul(r->c, &t, &den);
  cr_mul(&t, r->c, r->c), cr_mul(&t, &t, &den);
  if (!cr_equal(&t, &num)) cr_mul(r->c, r->c, &k->root);
  cr_mul(&t, r->c, r->c), cr_mul(&t, &t, &den);
  if (!cr_equal(&t, &num)) return 0;
  cr_bytes(b, r->c);
  if ((b[0] & 1) == p[31] >> 7) cr_sum(&t, &zero, r->c, 1), cr_mul(r->c, &t, &one);
  cr_mul(r->c + 3, r->c, r->c + 1);
  return 1;
}
CR_CODE static void cr_curve(cr_Curve *k, cr_Pt *base) {
  cr_Fe a, b, zero;
  u8 g[32];
  cr_small(&a, 121665), cr_small(&b, 121666), cr_small(&zero, 0);
  cr_power(&b, &b, 253, 20), cr_mul(&a, &a, &b), cr_sum(&a, &zero, &a, 1), cr_small(&b, 1), cr_mul(&k->d, &a, &b);
  cr_sum(&a, &k->d, &k->d, 0), cr_mul(&k->d2, &a, &b);
  cr_small(&a, 2), cr_power(&b, &a, 250, 2), cr_mul(&b, &b, &b), cr_mul(&k->root, &b, &a);
  for (int i = 0; i < 32; i++) g[i] = 102;
  g[0] = 88, g[31] = 230;
  cr_unpack(k, base, g);
}
CR_CODE static void cr_order(u8 *r, i64 *x) {
  static const u8 low[16] = {237, 211, 245, 92, 26, 99, 18, 88, 214, 156, 247, 162, 222, 249, 222, 20};
  i64 l[32] = {0}, c;
  for (int i = 0; i < 16; i++) l[i] = low[i];
  l[31] = 16;
  for (int i = 63, j; i >= 32; i--) {
    for (c = 0, j = i - 32; j < i - 12; j++) x[j] += c - 16 * x[i] * l[j - (i - 32)], c = (x[j] + 128) >> 8, x[j] -= c * 256;
    x[j] += c, x[i] = 0;
  }
  c = 0;
  for (int j = 0; j < 32; j++) x[j] += c - (x[31] >> 4) * l[j], c = x[j] >> 8, x[j] &= 255;
  for (int j = 0; j < 32; j++) x[j] -= c * l[j];
  for (int i = 0; i < 32; i++) x[i + 1] += x[i] >> 8, r[i] = (u8)(x[i] & 255);
}
CR_CODE static void cr_reduce(u8 *r, const u8 *h, int n) {
  i64 x[64] = {0};
  for (int i = 0; i < n; i++) x[i] = h[i];
  cr_order(r, x);
}
CR_CODE static int cr_commit(u8 *out, const u8 *pub, const u8 *h, const u8 *s) {
  cr_Curve k;
  cr_Pt base, a, p;
  cr_curve(&k, &base);
  if (!cr_unpack(&k, &a, pub)) return 0;
  for (int i = 0; i < 4; i++) cr_small(p.c + i, i == 1 || i == 2);
  for (int i = 252; i >= 0; i--) {
    cr_add(&k, &p, &p);
    if (s[i / 8] >> (i & 7) & 1) cr_add(&k, &p, &base);
    if (h[i / 8] >> (i & 7) & 1) cr_add(&k, &p, &a);
  }
  cr_pack(out, &p);
  return 1;
}
)
SHARED(verify_text,
CR_CODE static int cr_verify(const u8 *pub, const u8 *msg, u64 n, const u8 *sig) {
  cr_Sha s;
  u8 h[64], r[32];
  cr_reduce(h, sig + 32, 32);
  if (!cr_same(h, sig + 32, 32)) return 0;
  cr_sha_open(&s), cr_sha_add(&s, sig, 32), cr_sha_add(&s, pub, 32), cr_sha_add(&s, msg, n), cr_sha_close(&s, h);
  cr_reduce(h, h, 64);
  return cr_commit(r, pub, h, sig + 32) && cr_same(r, sig, 32);
}
)

void crypt_wipe(void *p, size_t n) { cr_wipe(p, n); }

void crypt_random(void *p, size_t n) {
  FILE *f = fopen("/dev/urandom", "rb");
  if (!f || fread(p, n, 1, f) != 1) die("no randomness from the system");
  fclose(f);
}

void crypt_hash(u8 out[64], const Part *p, size_t n) {
  cr_Sha s;
  cr_sha_open(&s);
  for (size_t i = 0; i < n; i++) cr_sha_add(&s, p[i].p, p[i].n);
  cr_sha_close(&s, out);
}

static void seal(u32 s[16], const void *ad, u64 nad, const void *in, u64 n, u8 *out, u8 tag[16]) {
  cr_crypt(s, in, out, n), cr_mac(s, ad, nad, out, n, tag), cr_wipe(s, 64);
}

void crypt_seal(const u8 key[32], const u8 nonce[24], const void *ad, u64 nad, const void *in, u64 n, u8 *out, u8 tag[16]) {
  u32 s[16];
  cr_begin(s, key, nonce), seal(s, ad, nad, in, n, out, tag);
}

bool crypt_open(const u8 key[32], const u8 nonce[24], const void *ad, u64 nad, const void *in, u64 n, u8 *out,
                const u8 tag[16]) {
  return cr_open(key, nonce, ad, nad, in, n, out, tag);
}

static void expand(const u8 seed[32], u8 d[64]) {
  crypt_hash(d, PARTS({seed, 32}));
  d[0] &= 248, d[31] = (d[31] & 127) | 64;
}

static void cr_swap(cr_Pt *p, cr_Pt *q, u64 bit) {
  for (int i = 0; i < 20; i++) {
    u64 *a = p->c[i / 5].v + i % 5, *b = q->c[i / 5].v + i % 5, t = (*a ^ *b) & -bit;
    *a ^= t, *b ^= t;
  }
}
static void cr_times(const cr_Curve *k, cr_Pt *p, cr_Pt *q, const u8 *s) {
  for (int i = 0; i < 4; i++) cr_small(p->c + i, i == 1 || i == 2);
  for (int i = 255; i >= 0; i--) {
    u64 bit = s[i / 8] >> (i & 7) & 1;
    cr_swap(p, q, bit), cr_add(k, q, p), cr_add(k, p, p), cr_swap(p, q, bit);
  }
}

static void base_times(u8 out[32], const u8 s[32]) {
  cr_Curve k;
  cr_Pt base, p;
  cr_curve(&k, &base), cr_times(&k, &p, &base, s), cr_pack(out, &p);
  cr_wipe(&p, sizeof p), cr_wipe(&base, sizeof base);
}

void crypt_public(const u8 seed[32], u8 pub[32]) {
  u8 d[64];
  expand(seed, d), base_times(pub, d), cr_wipe(d, sizeof d);
}

void crypt_point(const u8 r[32], u8 out[32]) { base_times(out, r); }
void crypt_scalar(const u8 h[64], u8 out[32]) { cr_reduce(out, h, 64); }
bool crypt_commit(const u8 pub[32], const u8 h[32], const u8 s[32], u8 out[32]) { return cr_commit(out, pub, h, s); }

void crypt_answer(const u8 r[32], const u8 a[32], const u8 h[64], u8 s[32]) {
  i64 x[64] = {0};
  u8 e[32];
  cr_reduce(e, h, 64);
  for (int i = 0; i < 32; i++) x[i] = r[i];
  for (int i = 0; i < 32; i++) for (int j = 0; j < 32; j++) x[i + j] += (i64)e[i] * a[j];
  cr_order(s, x), cr_wipe(x, sizeof x);
}

void crypt_sign(const u8 seed[32], const void *msg, u64 n, u8 sig[64]) {
  u8 d[64], pub[32], r[64], h[64];
  expand(seed, d), base_times(pub, d);
  crypt_hash(r, PARTS({d + 32, 32}, {msg, n})), cr_reduce(r, r, 64), base_times(sig, r);
  crypt_hash(h, PARTS({sig, 32}, {pub, 32}, {msg, n}));
  crypt_answer(r, d, h, sig + 32);
  cr_wipe(d, sizeof d), cr_wipe(r, sizeof r);
}

bool crypt_verify(const u8 pub[32], const void *msg, u64 n, const u8 sig[64]) { return cr_verify(pub, msg, n, sig); }

void crypt_text(Module *m, Rng *r, const Subst *s, u32 parts, Buf *out) {
  if (!parts) return;
  guard_text(m, "typedef unsigned __int128 u128; typedef long long i64;", s, out), guard_text(m, wipe_text, s, out);
  if (parts & CRYPT_AEAD) guard_text(m, aead_text, s, out);
  if (!(parts & CRYPT_CURVE)) return;
  u64 mask = rng(r);
  bprintf(out, "static const volatile unsigned long long %s = %lluull;\n", guard_name(m, "cr_mask"), (unsigned long long)mask);
  bprintf(out, "static const unsigned long long %s[88] = {", guard_name(m, "cr_k"));
  for (u32 i = 0; i < 88; i++) bprintf(out, "%lluull,", (unsigned long long)(cr_k[i] ^ mask));
  bputs(out, "};\n");
  guard_text(m, hash_text, s, out), guard_text(m, curve_text, s, out);
  if (parts & CRYPT_VERIFY) guard_text(m, verify_text, s, out);
}
