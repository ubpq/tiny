#ifndef SECREC_CRYPT_H
#define SECREC_CRYPT_H
#include "guard.h"

#define TEXT(name, ...) static const char name[] = #__VA_ARGS__;
#define SHARED(name, ...) __VA_ARGS__ static const char name[] = #__VA_ARGS__;

typedef struct { const void *p; size_t n; } Part;
#define PARTS(...) (const Part[]){__VA_ARGS__}, LEN(((const Part[]){__VA_ARGS__}))

typedef struct { const char *name, *with; } Subst;

void crypt_hash(u8 out[64], const Part *p, size_t n);
void crypt_seal(const u8 key[32], const u8 nonce[24], const void *ad, u64 nad, const void *in, u64 n, u8 *out, u8 tag[16]);
bool crypt_open(const u8 key[32], const u8 nonce[24], const void *ad, u64 nad, const void *in, u64 n, u8 *out,
                const u8 tag[16]);
void crypt_public(const u8 seed[32], u8 pub[32]);
void crypt_sign(const u8 seed[32], const void *msg, u64 n, u8 sig[64]);
bool crypt_verify(const u8 pub[32], const void *msg, u64 n, const u8 sig[64]);
void crypt_wipe(void *p, size_t n);
void crypt_random(void *p, size_t n);

void crypt_point(const u8 r[32], u8 out[32]);
void crypt_scalar(const u8 h[64], u8 out[32]);
bool crypt_commit(const u8 pub[32], const u8 h[32], const u8 s[32], u8 out[32]);
void crypt_answer(const u8 r[32], const u8 a[32], const u8 h[64], u8 s[32]);

enum { CRYPT_AEAD = 1, CRYPT_CURVE = 2, CRYPT_VERIFY = 4 };
void crypt_text(Module *m, Rng *r, const Subst *s, u32 parts, Buf *out);
void guard_text(Module *m, const char *text, const Subst *s, Buf *out);
const Key *guard_held(Module *m);
void license_text(Module *m, const Subst *common, Buf *out);
u32 license_used(Module *m);
const char *guard_name(Module *m, const char *name);
void guard_strings(Module *m, const Subst *s, u32 n, Subst *out);
#endif
