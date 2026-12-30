#include "crypt.h"
#include "hard.h"
#include <errno.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

enum { WAYS = 4, WRAP = 32 + WAYS * 48, PAD = 64 };

static i64 today(void) {
  const char *s = getenv("SOURCE_DATE_EPOCH");
  char *end;
  if (s && *s) {
    i64 v = strtoll(s, &end, 10);
    if (*end || v < 0) die("bad SOURCE_DATE_EPOCH");
    return v / 86400;
  }
  return (i64)time(NULL) / 86400;
}

static bool hex_read(const char *s, size_t len, u8 *out, size_t n) {
  if (len != 2 * n) return false;
  for (size_t i = 0; i < len; i++) {
    int c = s[i] | 32, v = c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1;
    if (v < 0) return false;
    out[i / 2] = (u8)(i & 1 ? out[i / 2] | v : v << 4);
  }
  return true;
}

static void hex_put(Buf *b, const void *p, size_t n) {
  for (size_t i = 0; i < n; i++) bprintf(b, "%02x", ((const u8 *)p)[i]);
}

static bool weak(const u8 k[32]) {
  u8 seen[256] = {0};
  u32 kinds = 0, text = 0, steps = 0;
  for (int i = 0; i < 32; i++) {
    kinds += !seen[k[i]]++, text += k[i] >= 32 && k[i] < 127;
    steps += i > 1 && (u8)(k[i] - k[i - 1]) == (u8)(k[i - 1] - k[i - 2]);
  }
  return kinds < 20 || text == 32 || steps > 8;
}

static void key_make(const char *path) {
  u8 k[64], sum[64];
  Buf b = {0};
  crypt_random(k, sizeof k), crypt_hash(sum, PARTS({k, 64}));
  bputs(&b, "secrec key\nsign "), hex_put(&b, k, 32), bputs(&b, "\ncontent "), hex_put(&b, k + 32, 32);
  bputs(&b, "\ncheck "), hex_put(&b, sum, 8), bputs(&b, "\n");
  char *tmp = xfmt("%s.XXXXXX", path);
  int fd = mkstemp(tmp);
  bool ok = fd >= 0 && !fchmod(fd, 0600) && write(fd, b.p, b.n) == (ssize_t)b.n && !fsync(fd);
  if (fd >= 0) ok = !close(fd) && ok;
  int e = errno;
  if (ok && link(tmp, path) && errno != EEXIST) e = errno, ok = false;
  if (fd >= 0) unlink(tmp);
  crypt_wipe(k, sizeof k), crypt_wipe(b.p, b.n), free(b.p), free(tmp);
  if (!ok) die("cannot create %s: %s", path, strerror(e));
}

static bool take(const char **p, const char *word, const char **at, size_t *n) {
  size_t k = strlen(word);
  if (strncmp(*p, word, k)) return false;
  *at = *p + k, *n = strcspn(*at, "\n");
  *p = *at + *n + ((*at)[*n] == '\n');
  return true;
}

void key_load(Key *k, const char *path, bool create) {
  int fd = open(path, O_RDONLY | O_CLOEXEC);
  if (fd < 0 && errno == ENOENT && create) key_make(path), fd = open(path, O_RDONLY | O_CLOEXEC);
  struct stat st;
  char s[512];
  if (fd < 0 || fstat(fd, &st)) die("cannot read %s: %s", path, strerror(errno));
  if (!S_ISREG(st.st_mode)) die("%s is not a key file", path);
  if (st.st_mode & 077) die("%s can be read by others: run chmod 600 on it", path);
  ssize_t n = read(fd, s, sizeof s - 1);
  close(fd), s[n > 0 ? n : 0] = 0;
  const char *p = s, *a[4];
  size_t len[4];
  u8 sum[64], check[8];
  bool ok = take(&p, "secrec key", a, len) && !len[0] && take(&p, "sign ", a + 1, len + 1) && take(&p, "content ", a + 2, len + 2) &&
            take(&p, "check ", a + 3, len + 3) && !*p && hex_read(a[1], len[1], k->sign, 32) &&
            hex_read(a[2], len[2], k->content, 32) && hex_read(a[3], len[3], check, 8);
  crypt_wipe(s, sizeof s);
  if (!ok) die("%s is not a key file", path);
  crypt_hash(sum, PARTS({k->sign, 32}, {k->content, 32}));
  if (memcmp(sum, check, 8)) die("%s is damaged", path);
  if (weak(k->sign) || weak(k->content) || !memcmp(k->sign, k->content, 32)) die("%s holds a weak key", path);
  crypt_public(k->sign, k->pub);
}


TEXT(open_text,
static u64 lc_key[4];
static u32 lc_ready;
GD_CODE static u32 lc_open(void *out, const void *blob, u64 id) {
  const u8 *b = blob;
  u8 *o = out;
  u8 ad[8], k[32];
  u64 n = cr_load(b) & 16777152;
  if (!__atomic_load_n(&lc_ready, __ATOMIC_ACQUIRE)) gd_quit(GD_SAY_LOCKED);
  for (int i = 0; i < 4; i++) cr_store(k + 8 * i, __atomic_load_n(lc_key + i, __ATOMIC_RELAXED), 8);
  cr_store(ad, id, 8);
  int ok = cr_open(k, b + 4, ad, 8, b + 44, n, o, b + 28);
  cr_wipe(k, 32);
  if (!ok || !n) gd_stop();
  return cr_load(o + n - 4);
}
)

#ifdef __APPLE__
TEXT(machine_text,
GD_CODE static i64 lc_now(void) {
  i64 t[2] = {0, 0};
  gd_call(116, (long)t, 0, 0, 0, 0, 0);
  return t[0];
}
GD_CODE static u64 lc_query(const char *name, u8 *out, u64 n) {
  long k = 0;
  while (name[k]) k++;
  return gd_call(274, (long)name, k, (long)out, (long)&n, 0, 0) ? 0 : n;
}
GD_CODE static u64 lc_part(int i, u8 *raw, u64 max) {
  if (!i) {
    i64 wait[2] = {5, 0};
    return gd_call(142, (long)raw, (long)wait, 0, 0, 0, 0) ? 0 : 16;
  }
  if (i == 1) {
    u32 want[6] = {5, 0, 2147745792u, 0, 0, 0};
    if (gd_call(220, (long)GD_VOLUME, (long)want, (long)raw, 20, 0, 0) &&
        gd_call(220, (long)"/", (long)want, (long)raw, 20, 0, 0)) return 0;
    return 20;
  }
  if (i == 2) {
    int q[6] = {4, 17, 0, 18, 3, 0};
    u8 list[32768];
    u64 n = sizeof list;
    if (gd_call(202, (long)q, 6, (long)list, (long)&n, 0, 0)) return 0;
    for (u64 at = 0, size; at + 126 <= n; at += size) {
      const u8 *m = list + at, *a = m + 112;
      size = m[0] | (u64)m[1] << 8;
      if (size < 4) return 0;
      if (m[3] == 14 && a[1] == 18 && a[5] == 3 && a[6] == 6 && a[8] == 'e' && a[9] == 'n' && a[10] == '1') {
        __builtin_memcpy(raw, a + 11, 6);
        return 6;
      }
    }
    return 0;
  }
  u64 n = lc_query(GD_MODEL, raw, 64);
  n += lc_query(GD_BRAND, raw + n, 64);
  return n + lc_query(GD_MEMORY, raw + n, max - n);
}
)
#else
TEXT(machine_text,
GD_CODE static i64 lc_now(void) {
  i64 t[2] = {0, 0};
  gd_call(GD_CLOCK_CALL, 0, (long)t, 0, 0, 0, 0);
  return t[0];
}
GD_CODE static u64 lc_part(int i, u8 *raw, u64 max) {
  char s[4096];
  if (!i) return (u64)gd_read(GD_MACHINE, (char *)raw, (long)max);
  if (i == 1) {
    u64 fs[32] = {0};
    if (gd_call(GD_STATFS, (long)"/", (long)fs, 0, 0, 0, 0)) return 0;
    __builtin_memcpy(raw, fs + 7, 8);
    return 8;
  }
  if (i == 2) {
    u64 found = 0;
    long f = gd_call(GD_OPENAT, GD_CWD, (long)GD_NET, 65536, 0, 0, 0), n;
    while (f >= 0 && (n = gd_call(GD_LIST, f, (long)s, sizeof s, 0, 0, 0)) > 0) {
      for (long at = 0; at < n; at += (u8)s[at + 16] | (long)(u8)s[at + 17] << 8) {
        char path[320], mac[20];
        const char *parts[4] = {GD_NET, s + at + 19, GD_ADDRESS, GD_DEVICE};
        long k[2] = {0, 0};
        if (s[at + 19] == '.') continue;
        for (int w = 1; w >= 0; w--) {
          long e = 0;
          for (int j = 0; j < 3; j++) for (const char *c = parts[j == 2 ? 2 + w : j]; *c; c++) path[e++] = *c;
          path[e] = 0;
          k[w] = w ? gd_call(GD_OPENAT, GD_CWD, (long)path, 0, 0, 0, 0) : gd_read(path, mac, sizeof mac);
          if (w && k[w] >= 0) gd_call(GD_CLOSE, k[w], 0, 0, 0, 0, 0);
        }
        if (k[1] < 0 || k[0] < 17 || (mac[1] <= '9' ? mac[1] - '0' : mac[1] - 'a' + 10) & 2) continue;
        int less = !found;
        for (int j = 0; j < 17 && !less; j++) {
          if ((u8)mac[j] > raw[j]) break;
          less = (u8)mac[j] < raw[j];
        }
        if (less) __builtin_memcpy(raw, mac, 17), found = 17;
      }
    }
    if (f >= 0) gd_call(GD_CLOSE, f, 0, 0, 0, 0, 0);
    return found;
  }
  u64 n = (u64)gd_read(GD_PRODUCT, (char *)raw, 128);
  n += (u64)gd_read(GD_BOARD, (char *)raw + n, 128);
  return n + (u64)gd_read(GD_TREE, (char *)raw + n, 128);
}
)
#ifdef __aarch64__
#define CALL_CLOCK "113"
#define CALL_STATFS "43"
#define CALL_LIST "61"
#else
#define CALL_CLOCK "228"
#define CALL_STATFS "137"
#define CALL_LIST "217"
#endif
#endif

TEXT(unlock_text,
GD_CODE static void lc_machine(u8 *out) {
  for (int i = 0; i < 4; i++) {
    u8 raw[512], h[64], c = (u8)i;
    u64 n = lc_part(i, raw, sizeof raw);
    cr_Sha s;
    cr_sha_open(&s), cr_sha_add(&s, lc_pub, 32), cr_sha_add(&s, &c, 1), cr_sha_add(&s, raw, n), cr_sha_close(&s, h);
    __builtin_memcpy(out + 8 * i, h, 8);
  }
}
GD_CODE static int lc_take(const char **p, const char *word, const char **at) {
  const char *s = *p;
  while (*word) if (*s++ != *word++) return -1;
  for (*at = s; *s && *s != '\n';) s++;
  *p = s + (*s == '\n');
  return (int)(s - *at);
}
GD_CODE static int lc_hex(const char *s, int len, u8 *out, int n) {
  if (len != 2 * n) return 0;
  for (int i = 0; i < len; i++) {
    int c = s[i], v = c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1;
    if (v < 0) return 0;
    out[i / 2] = (u8)(i & 1 ? out[i / 2] | v : v << 4);
  }
  return 1;
}
GD_CODE static i64 lc_day(const char *s, int n) {
  i64 v[3] = {0, 0, 0};
  int k = 0;
  if (n != 10) return 4611686018427387904;
  for (int i = 0; i < n; i++) {
    if (s[i] == '-') k += k < 2;
    else v[k] = v[k] * 10 + s[i] - '0';
  }
  i64 m = v[1] < 3 ? v[1] + 9 : v[1] - 3, y = v[0] - (v[1] < 3);
  return 365 * y + y / 4 - y / 100 + y / 400 + (153 * m + 2) / 5 + v[2] - 719469;
}
GD_CODE static u64 lc_show(void) {
  u8 id[34], h[64];
  char s[69];
  cr_Sha a;
  lc_machine(id);
  cr_sha_open(&a), cr_sha_add(&a, id, 32), cr_sha_close(&a, h), id[32] = h[0], id[33] = h[1];
  for (int i = 0; i < 68; i++) {
    int v = id[i / 2] >> (i & 1 ? 0 : 4) & 15;
    s[i] = (char)(v < 10 ? '0' + v : 'a' + v - 10);
  }
  s[68] = '\n';
  gd_call(GD_WRITE, 1, (long)s, 69, 0, 0, 0);
  return 1;
}
GD_CODE static u64 lc_unlock(const char *path) {
  char s[4096];
  const char *p = s, *at[7];
  u8 machine[32] = {0}, wrap[224], sig[64], k[32], h[64], c[33];
  int n[7], ok = 1;
  if (!path) return lc_show();
  long size = gd_read(path, s, sizeof s), keep = 0;
  if (size <= 0) return 1;
  for (long i = 0; i < size; i++) if (s[i] != '\r') s[keep++] = s[i];
  s[keep] = 0;
  n[0] = lc_take(&p, GD_W_TITLE, at), n[1] = lc_take(&p, GD_W_NAME, at + 1), n[2] = lc_take(&p, GD_W_ISSUED, at + 2);
  n[3] = lc_take(&p, GD_W_EXPIRES, at + 3), n[4] = lc_take(&p, GD_W_MACHINE, at + 4);
  const char *head = p;
  n[5] = lc_take(&p, GD_W_KEY, at + 5);
  const char *body = p;
  n[6] = lc_take(&p, GD_W_SIGN, at + 6);
  for (int i = 0; i < 7; i++) ok &= n[i] >= 0;
  if (!ok || !lc_hex(at[5], n[5], wrap, 224) || !lc_hex(at[6], n[6], sig, 64)) return 2;
  if (!cr_verify(lc_pub, (const u8 *)s, (u64)(body - s), sig)) return 2;
  i64 now = lc_now() / 86400, issued = lc_day(at[2], n[2]);
  now = now < GD_BUILT ? GD_BUILT : now;
  if ((now < issued ? issued : now) > lc_day(at[3], n[3])) return 3;
  int locked = *at[4] == 't';
  if (locked) lc_machine(machine);
  ok = 0;
  for (int w = 0; w < 4 && !ok; w++) {
    cr_Sha a;
    for (int i = 0; i < 32; i++) c[i] = i / 8 == w ? 0 : machine[i];
    c[32] = (u8)w;
    cr_sha_open(&a), cr_sha_add(&a, lc_pub, 32), cr_sha_close(&a, h);
    cr_sha_open(&a), cr_sha_add(&a, h, 64), cr_sha_add(&a, wrap, 32), cr_sha_add(&a, c, 33);
    cr_sha_add(&a, s, (u64)(head - s)), cr_sha_close(&a, h);
    for (int i = 32; i < 56; i++) h[i] = 0;
    ok = cr_open(h, h + 32, h, 0, wrap + 32 + 48 * w, 32, k, wrap + 64 + 48 * w);
  }
  cr_wipe(h, 64), cr_wipe(machine, 32), cr_wipe(c, 33);
  if (!ok) return locked ? 4 : 2;
  for (int i = 0; i < 4; i++) __atomic_store_n(lc_key + i, cr_load8(k + 8 * i), __ATOMIC_RELAXED);
  __atomic_store_n(&lc_ready, 1, __ATOMIC_RELEASE);
  cr_Sha a;
  cr_sha_open(&a), cr_sha_add(&a, k, 32), cr_sha_add(&a, lc_pub, 32), cr_sha_close(&a, h);
  cr_wipe(k, 32);
  return cr_load8(h);
}
)

static struct { Module *m; bool open, unlock, wipe; } lc;

static void use(Module *m) { if (lc.m != m) memset(&lc, 0, sizeof lc), lc.m = m; }

const char *guard_unlock(Module *m, u64 *value) {
  const Key *k = guard_held(m);
  u8 h[64];
  use(m), crypt_hash(h, PARTS({k->content, 32}, {k->pub, 32})), memcpy(value, h, 8);
  const char *id = guard_name(m, "lc_unlock");
  if (!lc.unlock) bprintf(&m->head, "static __attribute__((unused)) unsigned long long %s(const char *);\n", id);
  return lc.unlock = true, id;
}

const char *guard_open(Module *m) {
  guard_held(m), use(m);
  const char *id = guard_name(m, "lc_open");
  if (!lc.open) bprintf(&m->head, "static __attribute__((unused)) unsigned %s(void *, const void *, unsigned long long);\n", id);
  return lc.open = true, id;
}

const char *guard_wipe(Module *m) {
  use(m);
  const char *id = guard_name(m, "lc_wipe");
  const char *p = guard_name(m, "p"), *n = guard_name(m, "n");
  if (!lc.wipe) bprintf(&m->head, "static __inline__ __attribute__((unused)) void %s(void *%s, unsigned long long %s) {\n"
                        "  __builtin_memset(%s, 0, %s);\n  __asm__ volatile(\"\" : : \"r\"(%s) : \"memory\");\n}\n", id, p, n, p, n, p);
  return lc.wipe = true, id;
}

void guard_seal(Module *m, const char *name, u64 id, const void *data, u32 n, Buf *out) {
  const Key *k = guard_held(m);
  if (n > 16777152 - PAD) die("%s is too large to seal", name);
  u32 size = (n + 4 + PAD - 1) / PAD * PAD, len = (u32)strlen(name);
  u8 *p = xalloc(NULL, size), h[64], tag[16];
  memset(p, 0, size);
  if (n) memcpy(p, data, n);
  memcpy(p + size - 4, &n, 4);
  crypt_hash(h, PARTS({"nonce", 5}, {k->content, 32}, {&len, 4}, {name, len}, {&id, 8}, {p, size}));
  crypt_seal(k->content, h, &id, 8, p, size, p, tag);
  bput(out, &size, 4), bput(out, h, 24), bput(out, tag, 16), bput(out, p, size);
  crypt_wipe(h, sizeof h), free(p);
}

u32 license_used(Module *m) {
  return use(m), lc.unlock ? CRYPT_AEAD | CRYPT_CURVE | CRYPT_VERIFY : lc.open ? CRYPT_AEAD : 0;
}

void license_text(Module *m, const Subst *common, Buf *out) {
  if (!license_used(m)) return;
  const Key *k = guard_held(m);
  Vec(Subst) s = {0};
  for (; common->name; common++) vpush(s, *common);
  static const Subst word[] = {
    {"GD_SAY_LOCKED", "this part of the program needs a license\n"},
    {"GD_W_TITLE", "secrec license"}, {"GD_W_NAME", "name "}, {"GD_W_ISSUED", "issued "}, {"GD_W_EXPIRES", "expires "},
    {"GD_W_MACHINE", "machine "}, {"GD_W_KEY", "key "}, {"GD_W_SIGN", "sign "},
#ifdef __APPLE__
    {"GD_VOLUME", "/System/Volumes/Data"}, {"GD_MODEL", "hw.model"}, {"GD_BRAND", "machdep.cpu.brand_string"},
    {"GD_MEMORY", "hw.memsize"},
#else
    {"GD_MACHINE", "/etc/machine-id"}, {"GD_NET", "/sys/class/net/"}, {"GD_ADDRESS", "/address"}, {"GD_DEVICE", "/device"},
    {"GD_PRODUCT", "/sys/class/dmi/id/product_name"}, {"GD_BOARD", "/sys/class/dmi/id/board_name"},
    {"GD_TREE", "/sys/firmware/devicetree/base/model"},
#endif
  };
  u32 words = lc.unlock ? LEN(word) : 1;
  vgrow(s, words), guard_strings(m, word, words, s.p + s.n), s.n += words;
  if (lc.unlock) {
#ifndef __APPLE__
    vpush(s, ((Subst){"GD_CLOCK_CALL", CALL_CLOCK}));
    vpush(s, ((Subst){"GD_STATFS", CALL_STATFS}));
    vpush(s, ((Subst){"GD_LIST", CALL_LIST}));
#endif
    vpush(s, ((Subst){"GD_BUILT", xfmt("%lld", (long long)today())}));
  }
  vpush(s, ((Subst){0}));
  Buf text = {0};
  bputs(&text, open_text);
  if (!lc.open) text.n = (u32)(strstr(open_text, "GD_CODE") - open_text), text.p[text.n] = 0;
  guard_text(m, text.p, s.p, out), free(text.p);
  if (lc.unlock) {
    bprintf(out, "static const %s unsigned char %s[32] = {", guard_data(m), guard_name(m, "lc_pub"));
    for (int i = 0; i < 32; i++) bprintf(out, "%u,", k->pub[i]);
    bputs(out, "};\n");
    guard_text(m, machine_text, s.p, out), guard_text(m, unlock_text, s.p, out);
  }
  free(s.p);
}

static void date(Buf *b, const char *word, i64 day) {
  time_t t = (time_t)(day * 86400);
  struct tm g;
  if (!gmtime_r(&t, &g) || g.tm_year + 1900 > 9999) die("the license period is too long");
  bprintf(b, "%s %04d-%02d-%02d\n", word, g.tm_year + 1900, g.tm_mon + 1, g.tm_mday);
}

static bool machine_read(const char *s, u8 out[32]) {
  u8 id[34], h[64];
  if (!hex_read(s, strlen(s), id, 34)) return false;
  crypt_hash(h, PARTS({id, 32})), memcpy(out, id, 32);
  return !memcmp(h, id + 32, 2);
}

int license_main(int argc, char **argv) {
  static const char usage[] = "usage: secrec license key name [days] [machine]\n";
  if (argc < 3 || argc > 5) return fputs(usage, stderr), 2;
  const char *name = argv[2], *days = argc > 3 ? argv[3] : NULL, *lock = argc > 4 ? argv[4] : NULL;
  if (days && !lock && strlen(days) == 68) lock = days, days = NULL;
  u8 machine[32] = {0}, wrap[WRAP], h[64], sig[64], zero[24] = {0};
  char *end = NULL;
  long long period = days ? strtoll(days, &end, 10) : 0;
  if (days && (end == days || *end || period < 0 || period > 3000000)) return fputs(usage, stderr), 2;
  size_t len = strlen(name);
  if (!len || len > 200) die("the name must have 1 to 200 characters");
  for (size_t i = 0; i < len; i++) if ((u8)name[i] < 32 || name[i] == 127) die("the name must be one line of text");
  if (lock && !machine_read(lock, machine)) die("the machine text is mistyped");
  Key k;
  Buf b = {0};
  i64 day = today();
  key_load(&k, argv[1], false);
  bprintf(&b, "secrec license\nname %s\n", name), date(&b, "issued", day);
  if (period) date(&b, "expires", day + period);
  else bputs(&b, "expires never\n");
  bputs(&b, lock ? "machine this\n" : "machine any\n");
  crypt_random(wrap, 32);
  for (int w = 0; w < WAYS; w++) {
    u8 c[33], back[32], *at = wrap + 32 + 48 * w;
    for (int i = 0; i < 32; i++) c[i] = i / 8 == w ? 0 : machine[i];
    c[32] = (u8)w;
    crypt_hash(h, PARTS({k.pub, 32})), crypt_hash(h, PARTS({h, 64}, {wrap, 32}, {c, 33}, {b.p, b.n}));
    crypt_seal(h, zero, NULL, 0, k.content, 32, at, at + 32);
    if (!crypt_open(h, zero, NULL, 0, at, 32, back, at + 32) || memcmp(back, k.content, 32)) die("internal: license key");
    crypt_wipe(back, 32);
  }
  bputs(&b, "key "), hex_put(&b, wrap, WRAP), bputs(&b, "\n");
  crypt_sign(k.sign, b.p, b.n, sig);
  if (!crypt_verify(k.pub, b.p, b.n, sig)) die("internal: license signature");
  bputs(&b, "sign "), hex_put(&b, sig, 64), bputs(&b, "\n");
  crypt_wipe(&k, sizeof k), crypt_wipe(h, sizeof h);
  bool ok = fwrite(b.p, b.n, 1, stdout) == 1 && !fflush(stdout);
  free(b.p);
  if (!ok) die("cannot write the license");
  return 0;
}
