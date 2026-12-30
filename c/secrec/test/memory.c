#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef struct { int id; char name[12]; union { double d; uint64_t u; uint16_t h[4]; } as; struct { short lo, hi; } pair; } Item;
typedef struct Tree { struct Tree *kid[2]; int key; unsigned weight; } Tree;
typedef struct { unsigned char *p; size_t n, cap; } Bytes;

static const uint32_t sbox[8] = {0x243f6a88, 0x85a308d3, 0x13198a2e, 0x03707344, 0xa4093822, 0x299f31d0, 0x082efa98, 0xec4e6c89};
static uint32_t state[8];
static Item items[6], *chosen = items + 2;
static char text[64];
static int cube[3][4][5], shown[4] = {4, 3, 2, 1};
static uint32_t *cursor = state;
static struct { int depth; Item inner[2]; } nested = {3, {{.id = 8}, {.as.u = 77}}};

static void stir(uint32_t *a, uint32_t *b, int n) {
  for (int i = 0; i < n; i++) {
    *a += *b ^ sbox[i & 7], *b = *a << 5 | *a >> 27;
    if (i % 3 == 0) b = a, a = state + (i & 7);
  }
}

static void aliases(int n) {
  for (int i = 0; i < 8; i++) state[i] = sbox[7 - i] * (uint32_t)n;
  stir(state, state + 1, 50), stir(cursor, cursor, 9), stir(cursor + 3, state + 3, 10);
  uint32_t **pp = &cursor, *kept = *pp + 2;
  *pp = kept, cursor[-1] ^= 5, kept[1]++, *(cursor + 1) += (uint32_t)(cursor - state);
  uint32_t copy[8];
  memcpy(copy, state, sizeof copy), copy[n & 7] ^= state[1];
  for (int i = 0; i < 8; i++) printf("%08x ", copy[i] ^ state[7 - i]);
  puts("");
}

static void puns(int n) {
  float f = (float)n / 3;
  uint32_t u;
  memcpy(&u, &f, 4), u ^= 0x80000000u, memcpy(&f, &u, 4);
  union { uint64_t w; uint8_t b[8]; float f[2]; } v = {.w = 0x0102030405060708ull * (unsigned)n};
  v.b[3] ^= 0xff, v.f[1] = f;
  unsigned char raw[24];
  memset(raw, 7, sizeof raw), memcpy(raw + 5, &v, 8), memmove(raw + 9, raw + 4, 12);
  uint64_t whole;
  memcpy(&whole, raw + 11, 8);
  printf("%a %016llx %016llx %d\n", (double)f, (unsigned long long)v.w, (unsigned long long)whole, memcmp(raw, raw + 1, 4));
  chosen->as.d = n * 1.5, chosen->as.h[0] ^= 0x1234;
  printf("%016llx %d\n", (unsigned long long)items[2].as.u, ((unsigned char *)&items[2].as)[6]);
}

static void records(int n) {
  for (int i = 0; i < 6; i++) items[i] = (Item){.id = i * n, .pair = {(short)i, (short)-i}}, snprintf(items[i].name, sizeof items[i].name, "item%d", i * n);
  Item spare = items[1], *q = &spare;
  items[1] = items[4], items[4] = *q, q = items + 5, q[-1].pair.hi = 99, nested.inner[1] = *chosen, nested.inner[0].pair = items[4].pair;
  strcat(items[0].name, "+"), memset(&items[3].as, 0x11, sizeof items[3].as);
  for (int i = 0; i < 6; i++) printf("%d %s %d %d %llx; ", items[i].id, items[i].name, items[i].pair.lo, items[i].pair.hi, (unsigned long long)items[i].as.u);
  printf("%d %d %d %s\n", nested.depth, nested.inner[0].pair.hi, nested.inner[0].id, nested.inner[1].name);
}

static int by_id(const void *a, const void *b) { return ((const Item *)b)->id - ((const Item *)a)->id; }

static void escapes(int n) {
  int out[2];
  char line[32] = "";
  qsort(items, 6, sizeof *items, by_id);
  Item key = {.id = 4 * n}, *found = bsearch(&key, items, 6, sizeof *items, by_id);
  printf("%s %d\n", found ? found->name : "none", items[0].id);
  if (pipe(out)) exit(9);
  strcpy(text, "through a pipe"), shown[1] = n;
  if (write(out[1], text, 15) != 15 || read(out[0], line, sizeof line) != 15) exit(9);
  if (write(out[1], shown, sizeof shown) < 0 || read(out[0], cube[1][2], sizeof shown) < 0) exit(9);
  close(out[0]), close(out[1]);
  printf("%s %d %d\n", line, cube[1][2][1], sscanf("12 34", "%d %d", &cube[2][3][4], &shown[0]));
  printf("%d %d\n", cube[2][3][4] + shown[0], shown[3]);
}

static void append(Bytes *b, const void *p, size_t n) {
  if (b->n + n > b->cap) b->p = realloc(b->p, b->cap = 2 * b->cap + n);
  memcpy(b->p + b->n, p, n), b->n += n;
}

static void heap(int n) {
  Bytes b = {0};
  unsigned h = 5381;
  for (int i = 0; i < 200; i++) append(&b, &i, (size_t)(1 + i % 4)), append(&b, "tail", 2);
  for (size_t i = 0; i < b.n; i++) h = h * 33 + b.p[i];
  int *zero = calloc(40, sizeof *zero), sum = 0;
  for (int i = 0; i < 40; i++) sum += zero[i], zero[i] = i * n;
  zero = realloc(zero, 10 * sizeof *zero);
  for (int round = 0; round < 50; round++) {
    double *d = malloc(64);
    long *l = NULL;
    for (int i = 0; i < 8; i++) d[i] = round * i;
    sum += (int)d[7], free(d), l = malloc(64);
    for (int i = 0; i < 8; i++) l[i] = i - round;
    sum += (int)l[3], free(l);
  }
  char *dup = strdup("duplicated by libc"), *middle = strchr(dup, 'b');
  *middle = 'B';
  printf("%zu %u %d %d %s\n", b.n, h, sum, zero[9], dup);
  free(dup), free(zero), free(b.p);
}

static Tree *insert(Tree *t, int key) {
  if (!t) return t = calloc(1, sizeof *t), t->key = key, t->weight = 1, t;
  Tree **at = &t->kid[key > t->key];
  return *at = insert(*at, key), t->weight++, t;
}

static long walk(Tree *t, long h) {
  if (!t) return h;
  h = walk(t->kid[0], h) * 31 % 1000003 + t->key * (long)t->weight;
  h = walk(t->kid[1], h);
  return free(t), h;
}

static void locals(int n) {
  int board[8][8] = {{0}}, *row = board[3], total = 0;
  char digits[] = "0123456789abcdef", hex[17];
  for (int i = 0; i < 64; i++) board[i / 8][i % 8] = i * n % 17;
  for (int i = -3; i < 4; i++) row[i] ^= row[i + 1];
  for (int i = 0; i < 8; i++) for (int j = 0; j < 8; j++) total = (total * 7 + board[j][i]) % 100003;
  unsigned long v = 0xfeedfacecafebeeful * (unsigned)n;
  for (int i = 0; i < 16; i++) hex[i] = digits[v >> 4 * i & 15];
  hex[16] = 0;
  printf("%d %s %zu\n", total, hex, strspn(hex, digits));
}

typedef struct { int from; uint32_t *sum; pthread_mutex_t *lock; } Job;
static uint32_t slots[4];
static void *run(void *arg) {
  Job *j = arg;
  uint32_t own[32];
  for (int i = 0; i < 32; i++) own[i] = (uint32_t)(i * j->from);
  for (int r = 0; r < 300; r++) for (int i = 0; i < 32; i++) own[i] = own[(i + 1) & 31] * 5 + sbox[r & 7];
  slots[j->from] = own[3];
  pthread_mutex_lock(j->lock), *j->sum += own[j->from], pthread_mutex_unlock(j->lock);
  return own[1] & 1 ? arg : NULL;
}

int main(int argc, char **argv) {
  int n = argc > 1 ? atoi(argv[1]) : 13;
  aliases(n), puns(n), records(n), escapes(n), heap(n), locals(n);
  Tree *t = NULL;
  for (int i = 0; i < 60; i++) t = insert(t, i * 37 % 61 * n);
  printf("%u %ld\n", t->weight, walk(t, 1));
  pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
  pthread_t id[4];
  Job job[4];
  uint32_t sum = 0;
  for (int i = 0; i < 4; i++) job[i] = (Job){i, &sum, &lock}, pthread_create(id + i, NULL, run, job + i);
  for (int i = 0; i < 4; i++) pthread_join(id[i], NULL);
  printf("%08x %08x %08x\n", sum, slots[1], slots[3]);
  return 0;
}
