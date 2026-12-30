#ifndef SECREC_UTIL_H
#define SECREC_UTIL_H
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int32_t i32;
typedef int64_t i64;
typedef unsigned __int128 u128;

#define NONE (~0u)
#define LEN(a) (sizeof(a) / sizeof *(a))
#define MIN(a, b) ((a) < (b) ? (a) : (b))
#define MAX(a, b) ((a) > (b) ? (a) : (b))

#define Vec(T) struct { T *p; u32 n, cap; }
#define vgrow(v, k) ((v).n + (k) > (v).cap ? (void)((v).cap = MAX((v).cap * 2, (v).n + (k) + 8), \
  (v).p = xalloc((v).p, (size_t)(v).cap * sizeof *(v).p)) : (void)0)
#define vpush(v, x) (vgrow(v, 1), (v).p[(v).n++] = (x))
typedef Vec(u32) VecU;
typedef Vec(char) Buf;

_Noreturn void die(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
void warn(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
void *xalloc(void *p, size_t n);
void bput(Buf *b, const void *p, size_t n);
void bputs(Buf *b, const char *s);
void bprintf(Buf *b, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
char *xfmt(const char *fmt, ...) __attribute__((format(printf, 1, 2)));

typedef struct { u8 b[32]; } Seed;
typedef struct { u32 key[16], out[16], at; } Rng;
void chacha_block(const u32 in[16], u32 out[16]);
bool seed_random(Seed *s);
void seed_text(Seed *s, const char *text);
void rng_seed(Rng *r, Seed seed, const char *domain);
u64 rng(Rng *r);
u32 rng_below(Rng *r, u32 n);
#endif
