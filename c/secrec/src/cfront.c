#ifdef __APPLE__
#define _DARWIN_C_SOURCE
#else
#define _GNU_SOURCE
#endif
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <spawn.h>
#include <strings.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include "cfront.h"

extern char **environ;

#define vfree(v) (free((v).p), (v).p = 0, (v).n = (v).cap = 0)

typedef struct Blk {
  struct Blk *next;
  size_t n, cap;
} Blk;
typedef struct {
  Blk *b;
} Arena;
static void *zalloc(size_t n) {
  void *r = calloc(1, n ? n : 1);
  if (!r) die("out of memory");
  return r;
}
static void *anew(Arena *a, size_t n) {
  n = (n + 15) & ~(size_t)15;
  if (!a->b || a->b->n + n > a->b->cap) {
    size_t c = MAX(n, a->b ? MIN(a->b->cap * 2, (size_t)1 << 24) : (size_t)1 << 14);
    Blk *b = zalloc(32 + c);
    b->next = a->b, b->cap = c, a->b = b;
  }
  void *p = (char *)a->b + 32 + a->b->n;
  a->b->n += n;
  return p;
}
static void afree(Arena *a) {
  for (Blk *b = a->b, *n; b; b = n) n = b->next, free(b);
  a->b = 0;
}

static u64 hash(const void *p, size_t n, u64 h) {
  const u8 *s = p;
  h ^= n * 0x9E3779B97F4A7C15u;
  for (; n >= 8; n -= 8, s += 8) {
    u64 x;
    memcpy(&x, s, 8);
    h = (h ^ x) * 0xff51afd7ed558ccdu, h ^= h >> 32;
  }
  u64 x = 0;
  if (n) memcpy(&x, s, n);
  h = (h ^ x) * 0xc4ceb9fe1a85ec53u;
  return h ^ h >> 29;
}
Str *cf_str[1 << 12];
static u32 *str_tab, str_mask, str_n;

u32 cf_intern(const char *s, u32 n) {
  u32 h = (u32)hash(s, n, 7), i;
  if (str_n * 2 >= str_mask) {
    u32 cap = str_tab ? (str_mask + 1) * 4 : 1 << 15, *t = zalloc(cap * sizeof *t);
    for (u32 k = 0; k < str_n; k++) {
      for (i = cf_str[k >> 14][k & 16383].h & (cap - 1); t[i]; i = (i + 1) & (cap - 1)) {}
      t[i] = k + 1;
    }
    free(str_tab), str_tab = t, str_mask = cap - 1;
  }
  for (i = h & str_mask; str_tab[i]; i = (i + 1) & str_mask) {
    const Str *q = &cf_str[(str_tab[i] - 1) >> 14][(str_tab[i] - 1) & 16383];
    if (q->h == h && q->n == n && !memcmp(q->s, s, n)) return str_tab[i] - 1;
  }
  if (str_n >> 14 >= LEN(cf_str)) die("too many names");
  if (!(str_n & 16383)) cf_str[str_n >> 14] = zalloc(16384 * sizeof(Str));
  char *d = xalloc(NULL, n + 1);
  memcpy(d, s, n), d[n] = 0;
  cf_str[str_n >> 14][str_n & 16383] = (Str){d, n, h};
  str_tab[i] = ++str_n;
  return str_n - 1;
}
u32 cf_interns(const char *s) { return cf_intern(s, (u32)strlen(s)); }
static void base_init(void) {
  static const char *const fixed[] = {"",
#define X(n) #n,
                                      KEYWORDS(X)
#undef X
#define X(n, s) s,
                                          PUNCTS(X)
#undef X
  };
  for (u32 i = 0; i < LEN(fixed); i++)
    if (cf_interns(fixed[i]) != i) die("intern order");
}
static u8 id_class[256];
static u8 punct_gap[S_FIXED - P_LP][S_FIXED - P_LP];

static u32 punct_at(const char *s, const char *e) {
  static const struct { char s[5]; u8 n; } by_len[] = {{"%:%:", 4}, {"...", 3}, {"<<=", 3}, {">>=", 3}, {"->", 2},
    {"++", 2}, {"--", 2}, {"<<", 2}, {">>", 2}, {"<=", 2}, {">=", 2}, {"==", 2}, {"!=", 2}, {"&&", 2}, {"||", 2},
    {"*=", 2}, {"/=", 2}, {"%=", 2}, {"+=", 2}, {"-=", 2}, {"&=", 2}, {"^=", 2}, {"|=", 2}, {"##", 2}, {"<:", 2},
    {":>", 2}, {"<%", 2}, {"%>", 2}, {"%:", 2}};
  static const char one[] = "()[]{}.&*+-~!/%<>^|?:;=,#";
  if (!strchr(one, *s) || !*s) return 0;
  if (e - s > 1 && strchr(".<>-+=!&|*/%^#:", *s))
    for (u32 i = 0; i < LEN(by_len); i++)
      if (e - s >= by_len[i].n && !memcmp(s, by_len[i].s, by_len[i].n)) return cf_intern(s, by_len[i].n);
  return cf_intern(s, 1);
}
static void lex_init(void) {
  for (int c = 0; c < 256; c++)
    id_class[c] = isalpha(c) || c == '_' || c == '$' || c >= 128 ? 1 : isdigit(c) ? 2 : 0;
  for (u32 a = P_LP; a < P_VA_ARGS; a++)
    for (u32 b = P_LP; b < P_VA_ARGS; b++) {
      char t[16];
      int n = snprintf(t, sizeof t, "%s%s", istr(a), istr(b));
      bool comment = a == P_DIV && (*istr(b) == '/' || *istr(b) == '*');
      punct_gap[a - P_LP][b - P_LP] = comment || (punct_at(t, t + n) != a && a != P_DCOLON) ||
                                      (a == P_DOT && *istr(b) == '.');
    }
}

static const char *splice(const char *s, size_t *n, VecU *cut, VecU *map) {
  bool dirty = !!memchr(s, '\r', *n);
  for (const char *p = s, *e = s + *n; !dirty && p < e && (p = memchr(p, '\\', e - p)); p++)
    dirty = p + 1 < e && isspace((u8)p[1]);
  if (!dirty) return s;
  char *d = xalloc(0, *n + 1);
  size_t k = 0, want = 0;
  for (size_t i = 0; i < *n; i++) {
    if (s[i] == '\r' && i + 1 < *n && s[i + 1] == '\n') continue;
    if (s[i] == '\\') {
      size_t j = i + 1;
      while (j < *n && s[j] != '\n' && isspace((u8)s[j])) j++;
      if (j < *n && s[j] == '\n') {
        vpush(*cut, (u32)k);
        i = j;
        continue;
      }
    }
    if (i != want) vpush(*map, (u32)k), vpush(*map, (u32)i);
    d[k++] = s[i], want = i + 1;
  }
  d[k] = 0;
  *n = k;
  return d;
}
static u32 origin(const VecU *m, u32 *at, size_t k) {
  while (*at + 2 < m->n && m->p[*at + 2] <= k) *at += 2;
  return m->n && m->p[*at] <= k ? (u32)k - m->p[*at] + m->p[*at + 1] : (u32)k;
}

static size_t lex_quoted(const char *s, size_t i, size_t n, char q) {
  for (; i < n && s[i] != '\n'; i++) {
    if (s[i] == '\\' && i + 1 < n && s[i + 1] != '\n') i++;
    else if (s[i] == q) return i + 1;
  }
  return 0;
}

void cf_lex(const char *src, size_t n, Unit *u) {
  VecU cut = {0}, map = {0};
  const char *s = splice(src, &n, &cut, &map);
  size_t i = 0;
  u32 line = 1, nc = 0, tok_line = 1;
  u8 f = F_BOL;
  u32 num = 0, dir = 0, at = 0, off;
  while (i <= n) {
    while (nc < cut.n && cut.p[nc] <= i) nc++, line++;
    if (i == n || s[i] == '\n') {
      if (dir) off = origin(&map, &at, i), vpush(*u, ((Tok){0, line, off, off, TK_NL, 0}));
      if (dir == K_line && u->p[u->n - 2].s != K_line) line = strtoul(istr(num), 0, 10) - 1;
      dir = 0, f |= F_BOL | F_SPACE;
      if (i++ == n) break;
      line++;
      continue;
    }
    u8 c = s[i];
    if (c == ' ' || c == '\t' || c == '\f' || c == '\v' || c == '\r') {
      i++, f |= F_SPACE;
      continue;
    }
    if (c == '/' && i + 1 < n && s[i + 1] == '/') {
      const char *e = memchr(s + i, '\n', n - i);
      i = e ? (size_t)(e - s) : n, f |= F_SPACE;
      continue;
    }
    if (c == '/' && i + 1 < n && s[i + 1] == '*') {
      const char *e = memmem(s + i + 2, n - i - 2, "*/", 2);
      size_t to = e ? (size_t)(e - s) + 2 : n;
      for (; i < to; i++) line += s[i] == '\n';
      f |= F_SPACE;
      continue;
    }
    size_t j = i;
    u8 k = TK_PUNCT;
    u32 id = 0;
    tok_line = line;
    if (dir == K_error || dir == K_warning) {
      const char *e = memchr(s + i, '\n', n - i);
      j = e ? (size_t)(e - s) : n, k = TK_OTHER;
    } else if ((dir == K_include || dir == K_include_next || dir == K_import) && (c == '<' || c == '"')) {
      while (++j < n && s[j] != (c == '<' ? '>' : '"') && s[j] != '\n') {}
      j += j < n && s[j] != '\n', k = TK_HDR;
    } else if (id_class[c] == 1 || (c == '\\' && i + 1 < n && (s[i + 1] | 32) == 'u')) {
      k = TK_ID;
      for (j++; j < n && (id_class[(u8)s[j]] || (s[j] == '\\' && j + 1 < n && (s[j + 1] | 32) == 'u')); j++) {}
      if (j < n && (s[j] == '"' || s[j] == '\'') && j - i <= 3) {
        size_t w = j - i;
        bool raw = s[j] == '"' && s[j - 1] == 'R';
        size_t pw = w - raw;
        bool pre = pw == 0 || (pw == 1 && strchr("LuU", c)) || (pw == 2 && c == 'u' && s[i + 1] == '8');
        if (pre && raw) {
          const char *op = memchr(s + j, '(', MIN(n - j, 18));
          if (op) {
            char end[20];
            int m = snprintf(end, sizeof end, ")%.*s\"", (int)(op - (s + j) - 1), s + j + 1);
            const char *e = memmem(op, s + n - op, end, m);
            if (e) {
              for (const char *q = s + j; q < e; q++) line += *q == '\n';
              j = e - s + m, k = TK_STR;
            }
          }
        } else if (pre) {
          size_t e = lex_quoted(s, j + 1, n, s[j]);
          if (e) k = s[j] == '"' ? TK_STR : TK_CHR, j = e;
        }
      }
    } else if (id_class[c] == 2 || (c == '.' && i + 1 < n && id_class[(u8)s[i + 1]] == 2)) {
      k = TK_NUM;
      for (j++; j < n; j++)
        if (!(id_class[(u8)s[j]] || s[j] == '.' || ((s[j] == '+' || s[j] == '-') && strchr("eEpP", s[j - 1])))) break;
    } else if (c == '"' || c == '\'') {
      j = lex_quoted(s, i + 1, n, c);
      k = c == '"' ? TK_STR : TK_CHR;
      if (!j) {
        const char *e = memchr(s + i, '\n', n - i);
        j = e ? (size_t)(e - s) : n, k = TK_OTHER;
      }
    } else if ((id = punct_at(s + i, s + n))) {
      j = i + ilen(id);
      if ((f & F_BOL) && (id == P_HASH || id == P_D_HASH)) k = TK_DIR, dir = 1, id = P_HASH;
    } else {
      j++, k = TK_OTHER;
    }
    if (!id) id = cf_intern(s + i, j - i);
    off = origin(&map, &at, i);
    vpush(*u, ((Tok){id, tok_line, off, origin(&map, &at, j - 1) + 1, k, f}));
    if (dir == K_line && u->p[u->n - 2].s == K_line) num = id;
    if (dir == 1 && k != TK_DIR) dir = k == TK_ID ? id : 2;
    f = 0, i = j;
  }
  if (s != src) free((char *)s);
  vfree(cut);
  vfree(map);
}

static inline bool id_tail(u32 k) { return k == TK_ID || k == TK_NUM; }
bool cf_space(u32 ka, u32 a, u32 kb, u32 b) {
  if (ka == TK_PUNCT && kb == TK_PUNCT && a < P_VA_ARGS && b < P_VA_ARGS) return punct_gap[a - P_LP][b - P_LP];
  if (ka == TK_ID && kb != TK_PUNCT) {
    if (id_tail(kb)) return id_class[(u8)*istr(b)];
    if (kb == TK_STR || kb == TK_CHR) {
      const char *s = istr(a);
      u32 n = ilen(a);
      if (id_class[(u8)*istr(b)]) return true;
      if (kb == TK_STR && n && s[n - 1] == 'R') n--;
      return n < ilen(a) ? n == 0 || (n == 1 && strchr("LuU", *s)) || (n == 2 && !memcmp(s, "u8", 2))
                         : (n == 1 && strchr("LuU", *s)) || (n == 2 && !memcmp(s, "u8", 2));
    }
    return kb == TK_OTHER;
  }
  if (ka == TK_NUM) {
    char c = *istr(b);
    return id_class[(u8)c] || c == '.' || ((c == '+' || c == '-') && strchr("eEpP", istr(a)[ilen(a) - 1]));
  }
  if (ka == TK_PUNCT && kb == TK_NUM) return a == P_DOT && id_class[(u8)*istr(b)] == 2;
  if ((ka == TK_STR || ka == TK_CHR) && kb == TK_ID) return false;
  return ka == TK_OTHER || kb == TK_OTHER;
}
bool cf_read(const char *path, Buf *out) {
  FILE *f = fopen(path, "rb");
  char t[1 << 14];
  if (!f) return false;
  for (size_t n; (n = fread(t, 1, sizeof t, f));) bput(out, t, n);
  bool ok = !ferror(f);
  return !fclose(f) && ok;
}
int cf_run(char *const *argv, const Buf *in, Buf *out, bool errors) {
  int fd[2], st = 0;
  FILE *f = in ? tmpfile() : NULL;
  pid_t pid;
  if (in && (!f || fwrite(in->p, 1, in->n, f) != in->n || fflush(f) || fseek(f, 0, SEEK_SET)))
    die("cannot write a temporary file");
  if (pipe(fd)) die("cannot create a pipe");
  fcntl(fd[0], F_SETFD, FD_CLOEXEC);
  posix_spawn_file_actions_t fa;
  posix_spawn_file_actions_init(&fa);
  if (f) posix_spawn_file_actions_adddup2(&fa, fileno(f), 0);
  else posix_spawn_file_actions_addopen(&fa, 0, "/dev/null", O_RDONLY, 0);
  posix_spawn_file_actions_adddup2(&fa, fd[1], 1);
  if (errors) posix_spawn_file_actions_adddup2(&fa, fd[1], 2);
  else posix_spawn_file_actions_addopen(&fa, 2, "/dev/null", O_WRONLY, 0);
  if (fd[1] > 2) posix_spawn_file_actions_addclose(&fa, fd[1]);
  int e = posix_spawnp(&pid, argv[0], &fa, NULL, argv, environ);
  posix_spawn_file_actions_destroy(&fa);
  close(fd[1]);
  if (f) fclose(f);
  for (char t[1 << 14]; !e;) {
    ssize_t n = read(fd[0], t, sizeof t);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) break;
    bput(out, t, (size_t)n);
  }
  close(fd[0]);
  if (e) return -1;
  while (waitpid(pid, &st, 0) < 0) if (errno != EINTR) return -1;
  return WIFEXITED(st) ? WEXITSTATUS(st) : -1;
}

static bool under(const char *path, const char *dir) {
  size_t n = strlen(dir);
  while (n > 1 && dir[n - 1] == '/') n--;
  return n && !strncmp(path, dir, n) && (path[n] == '/' || dir[n - 1] == '/');
}
static File *file_make(Env *e, const char *path, const char *s, size_t n, bool ok) {
  File *f = xalloc(0, sizeof *f);
  *f = (File){.path = xfmt("%s", path), .name = cf_interns(path), .id = e->file.n, .ok = ok};
  for (u32 i = 0; i < e->sys.n; i++) f->system |= under(path, e->sys.p[i]);
  for (u32 i = 0; i < e->own.n; i++) if (under(path, e->own.p[i])) f->system = false;
  if (e->file.n >= 65535) die("too many header files");
  vpush(e->file, f);
  cf_lex(s, n, &f->u);
  f->link = zalloc((f->u.n + 1) * sizeof *f->link);
  VecU st = {0};
  const Tok *t = f->u.p;
  for (u32 i = 0; i < f->u.n; i++) {
    if (t[i].k != TK_DIR || i + 1 >= f->u.n) continue;
    u32 d = t[i + 1].s;
    if (d == K_if || d == K_ifdef || d == K_ifndef) {
      vpush(st, i);
    } else if ((d == K_elif || d == K_else || d == K_elifdef || d == K_elifndef || d == K_endif) && st.n) {
      f->link[st.p[st.n - 1]] = i;
      st.p[st.n - 1] = i;
      if (d == K_endif) st.n--, f->link[i] = f->u.n;
    }
  }
  while (st.n) f->link[st.p[--st.n]] = f->u.n;
  if (f->u.n > 6 && t[0].k == TK_DIR && t[1].s == K_ifndef && t[3].k == TK_NL && t[4].k == TK_DIR &&
      t[5].s == K_define &&
      t[6].s == t[2].s) {
    u32 e = f->link[0];
    if (e + 1 < f->u.n && t[e + 1].s == K_endif) {
      while (e < f->u.n && t[e].k != TK_NL) e++;
      if (e + 1 >= f->u.n) f->guard = t[2].s;
    }
  }
  vfree(st);
  return f;
}
File *cf_text(Env *e, const char *name, const char *text) { return file_make(e, name, text, strlen(text), true); }
File *cf_open(Env *e, const char *path) {
  u32 name = cf_interns(path);
  for (u32 i = 0; i < e->file.n; i++)
    if (e->file.p[i]->name == name) return e->file.p[i]->ok ? e->file.p[i] : NULL;
  Buf b = {0};
  struct stat st;
  bool ok = !stat(path, &st) && S_ISREG(st.st_mode) && cf_read(path, &b);
  File *f = file_make(e, path, b.p ? b.p : "", b.n, ok);
  if (ok) f->dev = st.st_dev, f->ino = st.st_ino;
  vfree(b);
  return ok ? f : NULL;
}

static u32 abi_num(const Unit *u, const char *name, u32 dflt) {
  u32 s = cf_interns(name);
  for (u32 i = 0; i + 3 < u->n; i++)
    if (u->p[i].k == TK_DIR && u->p[i + 2].s == s)
      return u->p[i + 3].k == TK_NUM ? strtoul(istr(u->p[i + 3].s), 0, 0) : 1;
  return dflt;
}
static const u16 has_ops[] = {K___has_attribute, K___has_builtin, K___has_feature, K___has_extension,
  K___has_c_attribute, K___has_cpp_attribute, K___has_declspec_attribute, K___has_warning,
  K___has_constexpr_builtin, K___is_identifier, K___is_target_arch, K___is_target_vendor, K___is_target_os,
  K___is_target_environment, K___is_target_variant_os, K___is_target_variant_environment, K___building_module,
  K___has_include, K___has_include_next, K___has_embed};
static int has_index(u32 s) {
  if (s < K___has_include || s > K___has_embed) return -1;
  for (u32 i = 0; i < LEN(has_ops); i++)
    if (has_ops[i] == s) return i;
  return -1;
}
static int env_run(const Env *e, char *const *extra, const Buf *in, Buf *out, bool errors) {
  Vec(char *) v = {0};
  for (u32 i = 0; i < e->narg; i++) vpush(v, e->arg[i]);
  while (*extra) vpush(v, *extra++);
  vpush(v, NULL);
  int r = cf_run(v.p, in, out, errors);
  vfree(v);
  return r;
}
Env *cf_env(const char *cc, char **arg, u32 narg, const char *dir) {
  static const char *const skip[] = {"-c", "-S", "-E", "-MD", "-MMD", "-MP", "-M", "-MM", "-v", "-pipe"};
  static const char *const skip2[] = {"-o", "-MF", "-MT", "-MQ", "-L", "-framework"};
  Env *e = xalloc(0, sizeof *e);
  Vec(char *) v = {0};
  *e = (Env){.dir = xfmt("%s", dir)};
  char *cmd = xfmt("%s", cc), *save = NULL;
  if (!access(cmd, X_OK)) vpush(v, cmd);
  else for (char *q = strtok_r(cmd, " \t", &save); q; q = strtok_r(NULL, " \t", &save)) vpush(v, q);
  if (!v.n) die("no compiler given");
  Buf forced = {0};
  for (u32 i = 0; i < narg; i++) {
    bool no = !strncmp(arg[i], "-l", 2) || !strncmp(arg[i], "-Wl,", 4) || *arg[i] != '-';
    if (!strcmp(arg[i], "-include")) {
      if (++i == narg || strpbrk(arg[i], "\r\n\"")) die("invalid -include path");
      bprintf(&forced, "#include \"%s\"\n", arg[i]);
      continue;
    }
    for (u32 k = 0; k < LEN(skip); k++) no |= !strcmp(arg[i], skip[k]);
    for (u32 k = 0; k < LEN(skip2) && !no; k++) {
      size_t w = strlen(skip2[k]);
      if (!strncmp(arg[i], skip2[k], w)) no = true, i += !arg[i][w];
    }
    if (no) continue;
    vpush(v, arg[i]);
    if (!strncmp(arg[i], "-I", 2) || !strncmp(arg[i], "-iquote", 7)) {
      const char *d = arg[i] + (arg[i][1] == 'I' ? 2 : 7);
      if (*d || i + 1 < narg) vpush(e->own, xfmt("%s", *d ? d : arg[i + 1]));
    }
    static const char *const pair[] = {"-I", "-D", "-U", "-isystem", "-iquote", "-idirafter", "-isysroot", "-F",
                                       "-iframework", "-arch", "-target", "-x", "-Xclang", "--param", "-Xpreprocessor", "-imacros"};
    for (u32 k = 0; k < LEN(pair); k++)
      if (i + 1 < narg && !strcmp(arg[i], pair[k])) {
        vpush(v, arg[++i]);
        break;
      }
  }
  if (forced.n) e->forced = cf_text(e, "<command line>", forced.p), vfree(forced);
  vpush(v, "-D__SECREC__=1");
  e->arg = v.p, e->narg = v.n;
  Buf q = {0}, r = {0};
  for (u32 i = 0; i < LEN(has_ops); i++) {
    const char *s = istr(has_ops[i]);
    bprintf(&q, "#ifdef %s\n#define SECREC%s 1\n#endif\n", s, s);
  }
  if (env_run(e, (char *[]){"-v", "-E", "-dM", "-x", "c", "-", NULL}, &q, &r, true))
    die("%s failed:\n%s", cc, r.p ? r.p : "");
  Buf pre = {0};
  int mode = 0;
  for (char *p = r.p, *nl; p && *p; p = nl) {
    nl = strchr(p, '\n');
    nl = nl ? nl + 1 : p + strlen(p);
    size_t len = nl - p;
    if (!strncmp(p, "#define ", 8)) {
      if (!strncmp(p + 8, "SECREC__", 8)) {
        const char *s = p + 14;
        int k = has_index(cf_intern(s, strcspn(s, " ")));
        if (k >= 0) e->has_def |= 1ull << k;
      } else {
        bput(&pre, p, len);
      }
    } else if (!strncmp(p, "#include \"", 10)) {
      mode = 1;
    } else if (!strncmp(p, "#include <", 10)) {
      mode = 2;
    } else if (!strncmp(p, "End of search", 13)) {
      mode = 0;
    } else if (mode && *p == ' ') {
      char *d = strndup(p + 1, strcspn(p + 1, "\n"));
      char *fw = strstr(d, " (framework directory)");
      if (fw) {
        *fw = 0;
        vpush(e->frame, d);
      } else if (mode == 1) {
        vpush(e->quote, d);
      } else {
        vpush(e->sys, d);
      }
    }
  }
  e->predef = file_make(e, "<predefined>", pre.p ? pre.p : "", pre.n, true);
  const Unit *u = &e->predef->u;
  Abi a = {.char_signed = !abi_num(u, "__CHAR_UNSIGNED__", 0), .wchar_signed = !abi_num(u, "__WCHAR_UNSIGNED__", 0),
           .big_endian = abi_num(u, "__BIG_ENDIAN__", 0), .strict = abi_num(u, "__STRICT_ANSI__", 0),
           .c23 = abi_num(u, "__STDC_VERSION__", 0) >= 202000, .gnu_inline = abi_num(u, "__GNUC_GNU_INLINE__", 0),
           .sz_short = abi_num(u, "__SIZEOF_SHORT__", 2), .sz_int = abi_num(u, "__SIZEOF_INT__", 4),
           .sz_long = abi_num(u, "__SIZEOF_LONG__", 8), .sz_llong = abi_num(u, "__SIZEOF_LONG_LONG__", 8),
           .sz_ptr = abi_num(u, "__SIZEOF_POINTER__", 8), .sz_wchar = abi_num(u, "__SIZEOF_WCHAR_T__", 4),
           .sz_ldouble = abi_num(u, "__SIZEOF_LONG_DOUBLE__", 8)};
  a.al_ldouble = a.sz_ldouble, a.al_llong = a.al_double = 8;
  if (a.sz_ptr != 8 || a.big_endian) die("only 64-bit little-endian targets are supported");
  e->abi = a;
  vfree(q), vfree(r), vfree(pre);
  return e;
}

static u32 has_key(int op, const Tok *t, u32 n) {
  char b[256];
  int k = snprintf(b, sizeof b, "%s(", istr(has_ops[op]));
  for (u32 i = 0; i < n && k < 200; i++) k += snprintf(b + k, sizeof b - k, "%.*s", 60, istr(t[i].s));
  b[k++] = ')', b[k] = 0;
  return cf_intern(b, k);
}
static bool has_known(const Env *e, u32 key, u32 *v) {
  for (u32 i = 0; i < e->ask.n; i++)
    if (e->ask.p[i] == key) return *v = e->ans.p[i], true;
  return false;
}
static void has_collect(const Env *e, const Unit *u, VecU *ask) {
  for (u32 i = 0; i + 3 < u->n; i++) {
    if (u->p[i].k != TK_ID || u->p[i + 1].s != P_LP) continue;
    int op = has_index(u->p[i].s);
    if (op < 0 || op >= (int)LEN(has_ops) - 3 || !(e->has_def >> op & 1)) continue;
    u32 j = i + 2;
    while (j < u->n && u->p[j].s != P_RP && u->p[j].k != TK_NL) j++;
    if (j >= u->n || u->p[j].k == TK_NL || j == i + 2) continue;
    u32 key = has_key(op, u->p + i + 2, j - i - 2), v;
    bool dup = has_known(e, key, &v);
    for (u32 k = 0; k < ask->n && !dup; k++) dup = ask->p[k] == key;
    if (!dup) vpush(*ask, key);
  }
}
static u32 has_query(Env *e, u32 key) {
  u32 r = 0;
  if (!has_known(e, key, &r)) {
    VecU ask = {0};
    vpush(ask, key);
    for (u32 i = 0; i < e->file.n; i++) has_collect(e, &e->file.p[i]->u, &ask);
    Buf q = {0}, o = {0};
    static const char *const vals[] = {"202311L", "202207L", "202202L", "202106L", "202003L", "201910L",
                                       "201907L", "201904L", "201803L", "201603L", "200809L"};
    for (u32 i = 0; i < ask.n; i++) {
      const char *s = istr(ask.p[i]);
      bprintf(&q, "#if !%s\nSECREC %u 0\n", s, i);
      if (!strncmp(s, "__has_c", 7))
        for (u32 k = 0; k < LEN(vals); k++) bprintf(&q, "#elif %s==%s\nSECREC %u %d\n", s, vals[k], i, atoi(vals[k]));
      bprintf(&q, "#else\nSECREC %u 1\n#endif\n", i);
    }
    env_run(e, (char *[]){"-w", "-E", "-x", "c", "-", NULL}, &q, &o, false);
    u32 at = e->ask.n;
    for (u32 i = 0; i < ask.n; i++) {
      vpush(e->ask, ask.p[i]);
      vpush(e->ans, 0);
    }
    for (char *p = o.p; p && (p = strstr(p, "SECREC ")); p++) {
      char *q2;
      u32 i = strtoul(p + 7, &q2, 10), val = strtoul(q2, 0, 10);
      if (i < ask.n) e->ans.p[at + i] = val;
    }
    r = e->ans.p[at];
    vfree(q), vfree(o), vfree(ask);
  }
  return r;
}
typedef struct {
  u32 name, np, nb, first;
  u32 *par;
  const Tok *body;
  u8 *pi;
  u8 fn, var, disabled, builtin, main, config;
} Mac;

typedef struct {
  XTok *t;
  u32 n, i;
  u32 mac;
} Ctx;

typedef struct {
  Env *env;
  File *main;
  Arena a;
  Vec(Mac) m;
  struct { u32 k, v; } *tab;
  u32 tab_mask, tab_n;
  Vec(Ctx) ctx;
  u32 base;
  File *cur;
  u32 pos;
  u32 depth, counter, line;
  bool in_if, sp;
  Vec(XTok) out;
  Vec(File *) once;
  Exp *e;
} Pp;

static void pp_error(Pp *p, const char *what) {
  if (!p->e->errors++) p->e->error = xfmt("%s:%u: %s", p->cur ? p->cur->path : "?", p->line, what);
}
static void config(Pp *p, Mac *m) {
  Buf b = {0};
  m->config = 1;
  if (!p->e->pre.n) return;
  bprintf(&b, "#define %s", istr(m->name));
  for (u32 i = 0; i < m->np; i++) bprintf(&b, "%s%s", i ? "," : "(", m->par[i] == P_VA_ARGS ? "..." : istr(m->par[i]));
  if (m->fn) bputs(&b, m->np ? ")" : "()");
  for (u32 i = 0; i < m->nb; i++) bprintf(&b, "%s%s", !i || m->body[i].f & F_SPACE ? " " : "", istr(m->body[i].s));
  char *last = p->e->pre.p[p->e->pre.n - 1];
  p->e->pre.p[p->e->pre.n - 1] = b.p;
  vpush(p->e->pre, last);
}
static Mac *mac_get(Pp *p, u32 s) {
  for (u32 i = s * 2654435769u & p->tab_mask;; i = (i + 1) & p->tab_mask) {
    if (!p->tab[i].k) return 0;
    if (p->tab[i].k != s + 1) continue;
    Mac *m = p->tab[i].v ? &p->m.p[p->tab[i].v - 1] : 0;
    if (m && m->main && !m->config && p->cur && p->cur->system) config(p, m);
    return m;
  }
}
static void mac_set(Pp *p, u32 s, u32 v) {
  if (p->tab_n * 2 >= p->tab_mask) {
    u32 cap = (p->tab_mask + 1) * 2;
    void *old = p->tab;
    u32 om = p->tab_mask;
    p->tab = zalloc(cap * sizeof *p->tab);
    p->tab_mask = cap - 1;
    struct { u32 k, v; } *o = old;
    for (u32 i = 0; i <= om; i++)
      if (o[i].k) {
        u32 j = (o[i].k - 1) * 2654435769u & p->tab_mask;
        while (p->tab[j].k) j = (j + 1) & p->tab_mask;
        p->tab[j].k = o[i].k, p->tab[j].v = o[i].v;
      }
    free(old);
  }
  u32 i = s * 2654435769u & p->tab_mask;
  while (p->tab[i].k && p->tab[i].k != s + 1) i = (i + 1) & p->tab_mask;
  if (!p->tab[i].k) p->tab_n++;
  p->tab[i].k = s + 1, p->tab[i].v = v;
}
static u32 mac_params(const Tok *t, u32 n, u32 *i, VecU *par, bool *var) {
  u32 k = *i;
  *var = false;
  while (k < n && t[k].s != P_RP) {
    if (t[k].s == P_ELLIPSIS) {
      if (k && t[k - 1].k == TK_ID) *var = true;
      else vpush(*par, P_VA_ARGS), *var = true;
    } else if (t[k].k == TK_ID) {
      vpush(*par, t[k].s);
    }
    k++;
  }
  *i = k + 1;
  return par->n;
}
static void do_define(Pp *p, const Unit *u, u32 i, u32 end, bool is_main) {
  const Tok *t = u->p;
  if (i >= end || t[i].k != TK_ID) {
    pp_error(p, "bad macro name");
    return;
  }
  Mac m = {.name = t[i].s, .main = is_main};
  u32 b = i + 1;
  VecU par = {0};
  if (b < end && t[b].s == P_LP && t[b].k == TK_PUNCT && !(t[b].f & F_SPACE)) {
    bool var;
    b++;
    m.fn = 1;
    m.np = mac_params(t, end, &b, &par, &var);
    m.var = var;
    m.par = anew(&p->a, par.n * sizeof(u32));
    if (par.n) memcpy(m.par, par.p, par.n * sizeof(u32));
  }
  m.body = t + b, m.nb = b < end ? end - b : 0, m.first = b;
  if (m.fn && m.nb) {
    m.pi = anew(&p->a, m.nb);
    for (u32 k = 0; k < m.nb; k++)
      if (m.body[k].k == TK_ID)
        for (u32 q = 0; q < m.np; q++)
          if (m.par[q] == m.body[k].s) m.pi[k] = q + 1;
  }
  vfree(par);
  vpush(p->m, m);
  mac_set(p, m.name, p->m.n);
}

static void push_ctx(Pp *p, XTok *t, u32 n, u32 mac) {
  vpush(p->ctx, ((Ctx){t, n, 0, mac}));
  if (mac != NONE) p->m.p[mac].disabled = 1;
}
static void pop_ctx(Pp *p) {
  Ctx *c = &p->ctx.p[--p->ctx.n];
  if (c->mac != NONE) p->m.p[c->mac].disabled = 0;
}
static bool do_directive(Pp *p);
static bool next(Pp *p, XTok *out);

static bool peek_raw(Pp *p, XTok *o) {
  while (p->ctx.n > p->base) {
    Ctx *c = &p->ctx.p[p->ctx.n - 1];
    if (c->i < c->n) return *o = c->t[c->i], true;
    pop_ctx(p);
  }
  if (p->base) return false;
  for (;;) {
    if (p->pos >= p->cur->u.n) return false;
    const Tok *t = &p->cur->u.p[p->pos];
    if (t->k == TK_NL && p->in_if) return false;
    if (t->k == TK_DIR && !p->in_if) {
      do_directive(p);
      continue;
    }
    bool m = !p->cur->system;
    *o = (XTok){t->s, m ? p->pos : NONE, NONE, t->line, (u16)p->cur->id, t->k,
                (u8)((t->f & (F_SPACE | F_BOL) ? F_SPACE : 0) | (m ? 0 : F_SYS))};
    p->line = t->line;
    return true;
  }
}
static inline void take_raw(Pp *p) {
  if (p->ctx.n > p->base) p->ctx.p[p->ctx.n - 1].i++;
  else p->pos++;
}

typedef struct {
  XTok *t;
  u32 n;
  XTok *x;
  u32 nx;
  bool done, omit;
} Arg;

static u32 stringize(const Arg *a) {
  Buf b = {0};
  bputs(&b, "\"");
  for (u32 i = 0; i < a->n; i++) {
    const XTok *t = &a->t[i];
    if (i && (t->f & F_SPACE)) bputs(&b, " ");
    const char *s = istr(t->s);
    bool q = t->k == TK_STR || t->k == TK_CHR;
    for (u32 k = 0, n = ilen(t->s); k < n; k++) {
      if (q && (s[k] == '"' || s[k] == '\\')) bputs(&b, "\\");
      if (s[k] == '\n') bputs(&b, "\\n");
      else bput(&b, s + k, 1);
    }
  }
  bputs(&b, "\"");
  u32 r = cf_intern(b.p, b.n);
  vfree(b);
  return r;
}
static void arg_expand(Pp *p, Arg *a) {
  if (a->done) return;
  a->done = true;
  u32 base = p->base;
  push_ctx(p, a->t, a->n, NONE);
  p->base = p->ctx.n - 1;
  bool file_level = !p->base;
  if (file_level) {
    push_ctx(p, 0, 0, NONE);
    Ctx c = p->ctx.p[0];
    p->ctx.p[0] = p->ctx.p[1], p->ctx.p[1] = c;
    p->base = 1;
  }
  Vec(XTok) o = {0};
  XTok t;
  while (next(p, &t)) vpush(o, t);
  while (p->ctx.n > p->base) pop_ctx(p);
  if (file_level) pop_ctx(p);
  p->base = base;
  a->x = anew(&p->a, o.n * sizeof *o.p);
  if (o.n) memcpy(a->x, o.p, o.n * sizeof *o.p);
  a->nx = o.n;
  vfree(o);
}

static void paste(Pp *p, XTok *l, const XTok *r) {
  Buf b = {0};
  bput(&b, istr(l->s), ilen(l->s));
  bput(&b, istr(r->s), ilen(r->s));
  Unit u = {0};
  cf_lex(b.p, b.n, &u);
  if (u.n == 1) l->s = u.p[0].s, l->k = u.p[0].k == TK_DIR ? TK_PUNCT : u.p[0].k;
  else pp_error(p, "pasting does not give a token"), l->s = cf_intern(b.p, b.n), l->k = TK_OTHER;
  l->f = (l->f & (F_SPACE | F_SYS)) | F_PASTE;
  l->src = NONE;
  vfree(u), vfree(b);
}

typedef Vec(XTok) VecX;

static u32 va_opt_end(const Mac *m, u32 i) {
  u32 d = 0;
  for (; i < m->nb; i++) {
    if (m->body[i].s == P_LP) d++;
    else if (m->body[i].s == P_RP && !--d) return i;
  }
  return m->nb;
}

static inline bool is_op(const Tok *t, u32 s, u32 digraph) {
  return t->k == TK_PUNCT && (t->s == s || t->s == digraph);
}
#define IS_HASH(t) is_op(t, P_HASH, P_D_HASH)
#define IS_PASTE(t) is_op(t, P_PASTE, P_D_PASTE)
static void subst(Pp *p, u32 mi, Arg *arg, u32 from, u32 to, const XTok *name, u32 outer, VecX *o) {
  bool glue = false;
  for (u32 i = from; i < to; i++) {
    Mac *m = &p->m.p[mi];
    const Tok *b = &m->body[i];
    u32 src = m->main ? m->first + i : NONE;
    u8 sysf = m->main ? 0 : F_SYS, sp = (i ? b->f : name->f) & F_SPACE;
    if (m->fn && m->var && IS_HASH(b) && i + 2 < to && m->body[i + 1].s == P_VA_OPT) {
      u32 e = va_opt_end(m, i + 2);
      Arg *va = &arg[m->np - 1], q = {0};
      VecX w = {0};
      arg_expand(p, va);
      if (va->nx) subst(p, mi, arg, i + 3, e, name, outer, &w);
      for (u32 k = 0; k < w.n; k++)
        if (w.p[k].k != TK_EOF) w.p[q.n++] = w.p[k];
      q.t = w.p;
      XTok t = {stringize(&q), NONE, outer, name->line, name->file, TK_STR,
                (u8)(sp | sysf | F_STRZ)};
      vfree(w);
      if (glue && o->n) paste(p, &o->p[o->n - 1], &t);
      else vpush(*o, t);
      glue = false, i = e;
      continue;
    }
    if (m->fn && IS_HASH(b) && i + 1 < to && m->pi[i + 1]) {
      XTok t = {stringize(&arg[m->pi[i + 1] - 1]), NONE, outer, name->line, name->file, TK_STR,
                (u8)(sp | sysf | F_STRZ)};
      if (glue && o->n) paste(p, &o->p[o->n - 1], &t);
      else vpush(*o, t);
      glue = false;
      i++;
      continue;
    }
    if (IS_PASTE(b) && i > from && i + 1 < to) {
      glue = true;
      continue;
    }
    if (b->s == P_VA_OPT && m->var && i + 1 < to && m->body[i + 1].s == P_LP) {
      u32 e = va_opt_end(m, i + 1);
      Arg *va = &arg[m->np - 1];
      arg_expand(p, va);
      u32 at = o->n;
      if (va->nx) {
        subst(p, mi, arg, i + 2, e, name, outer, o);
        if (at < o->n) o->p[at].f |= sp;
        if (glue && at && at < o->n) {
          paste(p, &o->p[at - 1], &o->p[at]);
          memmove(o->p + at, o->p + at + 1, (o->n - at - 1) * sizeof *o->p);
          o->n--;
        }
      }
      if (o->n == at && !glue && e + 2 < to && IS_PASTE(&m->body[e + 1]))
        vpush(*o, ((XTok){0, NONE, outer, name->line, name->file, TK_EOF, sp}));
      glue = false;
      i = e;
      continue;
    }
    u32 q = m->fn && m->pi ? m->pi[i] : 0;
    if (q) {
      Arg *a = &arg[q - 1];
      bool next_glue = i + 1 < to && IS_PASTE(&m->body[i + 1]) && i + 2 < to;
      bool va = m->var && q == m->np;
      if (glue && va && o->n && o->p[o->n - 1].s == P_COMMA && i >= 2 && m->body[i - 2].s == P_COMMA) {
        if (a->omit) o->n--;
        for (u32 k = 0; k < a->n; k++) vpush(*o, a->t[k]);
        glue = false;
        continue;
      }
      const XTok *t = a->t;
      u32 n = a->n;
      if (!glue && !next_glue) arg_expand(p, a), t = a->x, n = a->nx;
      u32 at = o->n, k = 0;
      if (glue && n && at) {
        if (o->p[at - 1].k == TK_EOF)
          sp = o->p[at - 1].f & F_SPACE, o->p[at - 1] = t[0], o->p[at - 1].f = (t[0].f & ~F_SPACE) | sp;
        else paste(p, &o->p[at - 1], &t[0]);
        k = 1;
      }
      for (; k < n; k++) {
        XTok y = t[k];
        if (!k) y.f = (y.f & ~F_SPACE) | sp;
        y.f |= F_ARG;
        vpush(*o, y);
      }
      if (!n && next_glue && !glue) vpush(*o, ((XTok){0, NONE, outer, name->line, name->file, TK_EOF, sp}));
      else if (!n && !glue && sp) vpush(*o, ((XTok){0, NONE, outer, name->line, name->file, TK_EOF, sp}));
      glue = false;
      continue;
    }
    XTok t = {b->s, src, outer, name->line, name->file, b->k, (u8)(sp | sysf)};
    if (glue && o->n) {
      if (o->p[o->n - 1].k == TK_EOF) t.f |= o->p[o->n - 1].f, o->p[o->n - 1] = t;
      else paste(p, &o->p[o->n - 1], &t);
    } else {
      vpush(*o, t);
    }
    glue = false;
  }
}

static void quoted(Buf *b, const char *s) {
  bputs(b, "\"");
  for (; *s; s++) {
    if (*s == '"' || *s == '\\') bputs(b, "\\");
    bput(b, s, 1);
  }
  bputs(b, "\"");
}
static bool expand_builtin(Pp *p, XTok *t) {
  Buf b = {0};
  u32 s = t->s;
  u8 k = TK_STR, f = (t->f & (F_SPACE | F_SYS)) | F_LOC;
  u32 outer = t->mac != NONE ? t->mac : t->src;
  char d[32];
  time_t now = time(NULL);
  struct tm tm;
  switch (s) {
  case K___LINE__: k = TK_NUM, bprintf(&b, "%u", t->line); break;
  case K___COUNTER__: k = TK_NUM, bprintf(&b, "%u", p->counter++); break;
  case K___INCLUDE_LEVEL__: k = TK_NUM, bprintf(&b, "%u", p->depth); break;
  case K___FILE__: quoted(&b, p->cur->path); break;
  case K___BASE_FILE__: quoted(&b, p->main->path); break;
  default:
    localtime_r(&now, &tm);
    strftime(d, sizeof d, s == K___TIME__ ? "%H:%M:%S" : s == K___DATE__ ? "%b %e %Y" : "%a %b %e %H:%M:%S %Y", &tm);
    quoted(&b, d);
  }
  XTok *o = anew(&p->a, sizeof *o);
  *o = (XTok){cf_intern(b.p, b.n), NONE, outer, t->line, t->file, k, f};
  vfree(b);
  push_ctx(p, o, 1, NONE);
  return true;
}

static bool expand(Pp *p, Mac *m, XTok *t) {
  if (m->builtin) return expand_builtin(p, t);
  u32 mi = m - p->m.p;
  u32 outer = t->mac != NONE ? t->mac : t->src;
  Arg *arg = 0;
  if (m->fn) {
    XTok x;
    u32 at = p->out.n;
    if (!peek_raw(p, &x) || x.s != P_LP || x.k != TK_PUNCT) {
      if (p->out.n > at) {
        vpush(p->out, *t);
        memmove(p->out.p + at + 1, p->out.p + at, (p->out.n - at - 1) * sizeof *t);
        p->out.p[at] = *t;
        return true;
      }
      return false;
    }
    take_raw(p);
    m = &p->m.p[mi];
    u32 np = m->np, na = 0, depth = 0;
    bool var = m->var;
    VecX all = {0};
    VecU cut = {0};
    for (;;) {
      if (!peek_raw(p, &x)) {
        pp_error(p, "unterminated macro call");
        break;
      }
      take_raw(p);
      if (x.s == P_RP && x.k == TK_PUNCT && !depth) break;
      if (x.s == P_COMMA && x.k == TK_PUNCT && !depth && !(var && na + 1 >= np)) {
        vpush(cut, all.n);
        na++;
        continue;
      }
      if (x.k == TK_PUNCT) depth += x.s == P_LP, depth -= x.s == P_RP;
      if (x.mac == NONE) x.mac = outer;
      if (x.k == TK_ID) {
        Mac *d = mac_get(p, x.s);
        if (d && d->disabled) x.f |= F_NOEXP;
      }
      vpush(all, x);
    }
    na++;
    if (np != na && !(np == 0 && na == 1 && !all.n) && !(var && na + 1 == np))
      pp_error(p, "wrong number of macro arguments");
    u32 slots = MAX(np, na) + 1;
    arg = anew(&p->a, slots * sizeof *arg);
    XTok *store = anew(&p->a, all.n * sizeof *store + 1);
    if (all.n) memcpy(store, all.p, all.n * sizeof *store);
    for (u32 i = 0; i < na; i++) {
      u32 b = i ? cut.p[i - 1] : 0, e = i < cut.n ? cut.p[i] : all.n;
      arg[i].t = store + b, arg[i].n = e - b;
    }
    if (var) arg[np - 1].omit = na + 1 == np || (np == 1 && !all.n);
    vfree(all), vfree(cut);
  }
  VecX o = {0};
  subst(p, mi, arg, 0, p->m.p[mi].nb, t, outer, &o);
  u32 n = 0;
  u8 sp = 0;
  XTok *x = anew(&p->a, o.n * sizeof *x + 1);
  for (u32 i = 0; i < o.n; i++) {
    if (o.p[i].k == TK_EOF) sp |= o.p[i].f & F_SPACE;
    else x[n] = o.p[i], x[n++].f |= sp, sp = 0;
  }
  p->sp |= sp || (!n && t->f & F_SPACE);
  vfree(o);
  push_ctx(p, x, n, mi);
  return true;
}

static bool next(Pp *p, XTok *o) {
  for (;;) {
    if (!peek_raw(p, o)) return false;
    take_raw(p);
    if (p->sp) o->f |= F_SPACE, p->sp = false;
    if (o->k != TK_ID || (o->f & F_NOEXP)) return true;
    Mac *m = mac_get(p, o->s);
    if (!m) return true;
    if (m->disabled) {
      o->f |= F_NOEXP;
      return true;
    }
    if (!expand(p, m, o)) return true;
  }
}

static char *path_dir(const char *path) {
  const char *s = strrchr(path, '/');
  return s ? xfmt("%.*s", (int)MAX(s - path, 1), path) : xfmt(".");
}
static File *find_in(Env *e, const char *dir, const char *name) {
  char b[4096];
  snprintf(b, sizeof b, "%s/%s", dir, name);
  return cf_open(e, b);
}
static File *find_include(Pp *p, const char *name, bool quote, bool next_dir) {
  Env *e = p->env;
  if (*name == '/') return cf_open(e, name);
  File *f;
  char *cur = path_dir(p->cur->path);
  if (quote && !next_dir) {
    if ((f = find_in(e, cur, name))) return f->system |= p->cur->system, free(cur), f;
    for (u32 i = 0; i < e->quote.n; i++)
      if ((f = find_in(e, e->quote.p[i], name))) return free(cur), f;
  }
  u32 i = 0;
  if (next_dir) {
    size_t best = 0;
    for (u32 k = 0; k < e->sys.n; k++) {
      size_t n = strlen(e->sys.p[k]);
      if (n > best && !strncmp(p->cur->path, e->sys.p[k], n) && p->cur->path[n] == '/') best = n, i = k + 1;
    }
  }
  free(cur);
  for (; i < e->sys.n; i++)
    if ((f = find_in(e, e->sys.p[i], name))) return f;
  const char *s = strchr(name, '/');
  for (u32 k = 0; s && k < e->frame.n; k++) {
    char b[4096];
    snprintf(b, sizeof b, "%s/%.*s.framework/Headers%s", e->frame.p[k], (int)(s - name), name, s);
    if ((f = cf_open(e, b))) return f->system = true, f;
  }
  return 0;
}

typedef struct {
  u64 v;
  bool uns, err;
} IfVal;
typedef struct {
  XTok *t;
  u32 n, i;
  bool err, sgn;
} IfP;

static bool num_value(const char *s, u32 n, u64 *v, bool *uns, u8 *rank) {
  u64 r = 0;
  u32 i = 0, base = 10;
  if (n > 1 && s[0] == '0') {
    if ((s[1] | 32) == 'x') base = 16, i = 2;
    else if ((s[1] | 32) == 'b') base = 2, i = 2;
    else base = 8, i = 1;
  }
  bool over = false;
  u32 d0 = i;
  for (; i < n; i++) {
    int c = s[i], d = isdigit(c) ? c - '0' : base == 16 && isxdigit(c) ? (c | 32) - 'a' + 10 : 99;
    if (d >= (int)base) break;
    over |= r > (UINT64_MAX - d) / base;
    r = r * base + d;
  }
  if (i == d0 && base != 8) return false;
  *uns = false;
  *rank = 0;
  for (; i < n; i++) {
    int c = s[i] | 32;
    if (c == 'u' && !*uns) *uns = true;
    else if (c == 'l' && *rank < 2) ++*rank;
    else return false;
  }
  *v = r;
  return !over;
}
static bool pp_chr(const char *s, u32 n, bool sgn, i64 *v) {
  static const char from[] = "ntrabfv\"\\'?e", to[] = "\n\t\r\a\b\f\v\"\\'?\033";
  u32 i = strcspn(s, "'"), cnt = 0;
  bool wide = i == 1, u8c = i == 2;
  u64 r = 0;
  for (n--, i++; i < n; cnt++) {
    u64 c = (u8)s[i++];
    const char *q;
    if (c == '\\') {
      if (s[i] != 'x' && !(s[i] >= '0' && s[i] < '8')) {
        if (!s[i] || !(q = strchr(from, s[i++]))) return false;
        c = to[q - from];
      } else {
        u32 b = s[i] == 'x' ? 16 : 8, k = 0;
        for (c = 0, i += b == 16;
             i < n && (b == 16 ? isxdigit((u8)s[i]) : k < 3 && s[i] >= '0' && s[i] < '8'); i++, k++)
          c = c * b + (isdigit((u8)s[i]) ? s[i] - '0' : (s[i] | 32) - 'a' + 10);
      }
    } else if (c >= 128 && (wide || u8c)) {
      return false;
    }
    if (!wide && c > 255) return false;
    r = wide || u8c ? c : r << 8 | c;
  }
  if (!cnt || (cnt > 1 && (wide || u8c))) return false;
  *v = wide || u8c ? (i64)r : cnt > 1 ? (i32)r : sgn ? (int8_t)r : (i64)r;
  return true;
}
static IfVal if_expr(IfP *p, int min, bool live);
static IfVal if_unary(IfP *p, bool live) {
  IfVal r = {0};
  if (p->i >= p->n) return p->err = true, r;
  XTok t = p->t[p->i++];
  switch (t.k == TK_PUNCT ? t.s : 0) {
  case P_LP:
    r = if_expr(p, 0, live);
    if (p->i < p->n && p->t[p->i].s == P_RP) p->i++;
    else p->err = true;
    return r;
  case P_NOT: r = if_unary(p, live), r.v = !r.v, r.uns = false; return r;
  case P_TILDE: r = if_unary(p, live), r.v = ~r.v; return r;
  case P_MINUS: r = if_unary(p, live), r.v = 0 - r.v; return r;
  case P_PLUS: return if_unary(p, live);
  }
  if (t.k == TK_NUM) {
    u8 rank;
    if (!num_value(istr(t.s), ilen(t.s), &r.v, &r.uns, &rank)) p->err = true;
    if (r.v >> 63) r.uns = true;
  } else if (t.k == TK_CHR) {
    i64 v = 0;
    if (!pp_chr(istr(t.s), ilen(t.s), p->sgn, &v)) p->err = true;
    r.v = v;
  } else if (t.k != TK_ID) {
    p->err = true;
  } else if (p->i < p->n && p->t[p->i].s == P_LP) {
    p->err = true;
  }
  return r;
}
static int if_prec(u32 s) {
  static const u8 pr[] = {[P_LOR - P_LP] = 2, [P_LAND - P_LP] = 3, [P_OR - P_LP] = 4, [P_XOR - P_LP] = 5,
                          [P_AMP - P_LP] = 6,
    [P_EQ - P_LP] = 7, [P_NE - P_LP] = 7, [P_LT - P_LP] = 8, [P_GT - P_LP] = 8, [P_LE - P_LP] = 8, [P_GE - P_LP] = 8,
    [P_SHL - P_LP] = 9, [P_SHR - P_LP] = 9, [P_PLUS - P_LP] = 10, [P_MINUS - P_LP] = 10, [P_STAR - P_LP] = 11,
    [P_DIV - P_LP] = 11, [P_MOD - P_LP] = 11, [P_Q - P_LP] = 1};
  return s >= P_LP && s - P_LP < LEN(pr) ? pr[s - P_LP] : 0;
}
static IfVal if_expr(IfP *p, int min, bool live) {
  IfVal a = if_unary(p, live);
  while (p->i < p->n && !p->err) {
    u32 op = p->t[p->i].k == TK_PUNCT ? p->t[p->i].s : 0;
    int pr = if_prec(op);
    if (!pr || pr < min) break;
    p->i++;
    if (op == P_Q) {
      IfVal b = if_expr(p, 0, live && a.v);
      if (p->i >= p->n || p->t[p->i++].s != P_COLON) p->err = true;
      IfVal c = if_expr(p, 1, live && !a.v);
      bool u = b.uns || c.uns;
      a = a.v ? b : c, a.uns = u;
      continue;
    }
    IfVal b = if_expr(p, pr + 1, live && (op == P_LAND ? !!a.v : op == P_LOR ? !a.v : true));
    bool u = a.uns || b.uns;
    i64 x = (i64)a.v, y = (i64)b.v;
    IfVal r = {.uns = u};
    switch (op) {
    case P_LOR: r.v = a.v || b.v, r.uns = false; break;
    case P_LAND: r.v = a.v && b.v, r.uns = false; break;
    case P_OR: r.v = a.v | b.v; break;
    case P_XOR: r.v = a.v ^ b.v; break;
    case P_AMP: r.v = a.v & b.v; break;
    case P_EQ: r.v = a.v == b.v, r.uns = false; break;
    case P_NE: r.v = a.v != b.v, r.uns = false; break;
    case P_LT: r.v = u ? a.v < b.v : x < y, r.uns = false; break;
    case P_GT: r.v = u ? a.v > b.v : x > y, r.uns = false; break;
    case P_LE: r.v = u ? a.v <= b.v : x <= y, r.uns = false; break;
    case P_GE: r.v = u ? a.v >= b.v : x >= y, r.uns = false; break;
    case P_SHL: r.v = b.v < 64 ? a.v << b.v : 0, r.uns = a.uns; break;
    case P_SHR: r.v = b.v < 64 ? (a.uns ? a.v >> b.v : (u64)(x >> b.v)) : 0, r.uns = a.uns; break;
    case P_PLUS: r.v = a.v + b.v; break;
    case P_MINUS: r.v = a.v - b.v; break;
    case P_STAR: r.v = a.v * b.v; break;
    default:
      if (!b.v) p->err |= live;
      else if (u) r.v = op == P_DIV ? a.v / b.v : a.v % b.v;
      else if (y == -1) r.v = op == P_DIV ? 0 - a.v : 0;
      else r.v = op == P_DIV ? x / y : x % y;
    }
    a = r;
  }
  return a;
}

static bool macro_known(Pp *p, u32 s) {
  int h = has_index(s);
  return mac_get(p, s) || (h >= 0 && (p->env->has_def >> h & 1));
}
static bool has_op(Pp *p, u32 op, u32 *v) {
  int h = has_index(op);
  XTok y;
  if (h < 0 || !(p->env->has_def >> h & 1) || !peek_raw(p, &y) || y.s != P_LP) return false;
  take_raw(p);
  bool inc = op == K___has_include || op == K___has_include_next,
       raw = inc && peek_raw(p, &y) && (y.s == P_LT || y.k == TK_STR);
  Unit t = {0};
  Buf b = {0};
  for (u32 d = 0; raw ? peek_raw(p, &y) && (take_raw(p), true) : next(p, &y);) {
    if (y.s == P_LP) d++;
    else if (y.s == P_RP && !d--) break;
    if (b.n && y.f & F_SPACE && inc) bputs(&b, " ");
    bput(&b, istr(y.s), ilen(y.s));
    vpush(t, ((Tok){y.s, 0, 0, 0, y.k, y.f}));
  }
  *v = 0;
  if (inc && b.n > 2) b.p[b.n - 1] = 0, *v = !!find_include(p, b.p + 1, *b.p == '"', op == K___has_include_next);
  else if (!inc && t.n && op != K___has_embed) *v = has_query(p->env, has_key(h, t.p, t.n));
  vfree(t), vfree(b);
  return true;
}
static bool if_eval(Pp *p, u32 i, u32 end) {
  VecX o = {0};
  u32 save = p->pos;
  p->pos = i, p->in_if = true;
  for (;;) {
    XTok x;
    if (p->pos >= end && p->ctx.n == p->base) break;
    if (!next(p, &x)) break;
    if (x.k == TK_ID && x.s == K_defined) {
      XTok y;
      bool par = peek_raw(p, &y) && y.s == P_LP;
      if (par) take_raw(p), peek_raw(p, &y);
      take_raw(p);
      vpush(o, ((XTok){cf_interns(macro_known(p, y.s) ? "1" : "0"), NONE, NONE, 0, 0, TK_NUM, 0}));
      if (par && peek_raw(p, &y)) take_raw(p);
      continue;
    }
    u32 v;
    if (x.k == TK_ID && has_op(p, x.s, &v)) {
      char b[16];
      snprintf(b, sizeof b, "%u", v);
      vpush(o, ((XTok){cf_interns(b), NONE, NONE, 0, 0, TK_NUM, 0}));
      continue;
    }
    vpush(o, x);
  }
  while (p->ctx.n > p->base) pop_ctx(p);
  p->pos = save, p->in_if = false;
  IfP q = {o.p, o.n, 0, false, p->env->abi.char_signed};
  IfVal v = if_expr(&q, 0, true);
  if (q.err || q.i < q.n) pp_error(p, "cannot evaluate this condition");
  bool r = v.v && !q.err;
  vfree(o);
  return r;
}
static void add_macros_of(Pp *p, const File *f) {
  const Tok *t = f->u.p;
  for (u32 i = 0; i + 2 < f->u.n; i++)
    if (t[i].k == TK_DIR) {
      u32 e = i;
      while (t[e].k != TK_NL) e++;
      if (t[i + 1].s == K_define) do_define(p, &f->u, i + 2, e, false);
      i = e;
    }
}
static void opaque(Pp *p, const char *text, u32 src, u8 f) {
  vpush(p->out, ((XTok){cf_interns(text), src, NONE, p->line, (u16)p->cur->id, TK_PRAGMA, f}));
}

static void run_file(Pp *p, File *f);

static void do_include(Pp *p, u32 i, u32 end, bool nextd) {
  const Tok *t = p->cur->u.p;
  char b[2048];
  bool quote;
  if (i < end && t[i].k == TK_HDR) {
    snprintf(b, sizeof b, "%s", istr(t[i].s));
  } else {
    int k = 0;
    u32 save = p->pos;
    p->pos = i, p->in_if = true, *b = 0;
    XTok x;
    while ((p->ctx.n > p->base || p->pos < end) && next(p, &x) && k < 2000)
      k += snprintf(b + k, sizeof b - k, "%s%s", k && (x.f & F_SPACE) && *b != '<' ? " " : "", istr(x.s));
    p->pos = save, p->in_if = false;
  }
  size_t n = strlen(b);
  quote = *b == '"';
  File *f = 0;
  if (n > 2) b[n - 1] = 0, f = find_include(p, b + 1, quote, nextd);
  if (!f) {
    pp_error(p, "include file not found");
    if (p->e->errors == 1 && n > 2) {
      char *msg = p->e->error;
      p->e->error = xfmt("%s: %s", msg, b + 1), free(msg);
    }
    return;
  }
  if (p->depth > 180) {
    pp_error(p, "includes nest too deeply");
    return;
  }
  if (f->guard && mac_get(p, f->guard)) return;
  for (u32 k = 0; k < p->once.n; k++)
    if (p->once.p[k]->ino == f->ino && p->once.p[k]->dev == f->dev) return;
  if (t[i - 1].s == K_import) vpush(p->once, f);
  if (!p->cur->system && f->system)
    vpush(p->e->pre, xfmt("#include%s %s%c", nextd ? "_next" : "", b, quote ? '"' : '>'));
  run_file(p, f);
}

static u32 cond_branch(Pp *p, u32 i) {
  const File *f = p->cur;
  const Tok *t = f->u.p;
  for (;;) {
    u32 d = i < f->u.n && i + 1 < f->u.n ? t[i + 1].s : K_endif, e = i;
    if (d == K_endif) return i;
    while (t[e].k != TK_NL) e++;
    bool take;
    if (d == K_else) take = true;
    else if (d == K_if || d == K_elif) take = if_eval(p, i + 2, e);
    else {
      Mac *m = i + 2 < e ? mac_get(p, t[i + 2].s) : 0;
      int h = i + 2 < e ? has_index(t[i + 2].s) : -1;
      bool def = m || (h >= 0 && (p->env->has_def >> h & 1));
      take = def == (d == K_ifdef || d == K_elifdef);
    }
    if (take) return e + 1;
    i = f->link[i];
  }
}
static u32 cond_end(const File *f, u32 i) {
  while (i + 1 < f->u.n && f->u.p[i + 1].s != K_endif) i = f->link[i];
  return i;
}

static bool macro_stack(Pp *p, u32 op, u32 str) {
  bool push = op == cf_interns("push_macro");
  if ((!push && op != cf_interns("pop_macro")) || ilen(str) < 3) return false;
  char b[256];
  u32 name = cf_intern(istr(str) + 1, ilen(str) - 2);
  snprintf(b, sizeof b, "\001push:%.200s", istr(name));
  u32 key = cf_interns(b);
  Mac *m = mac_get(p, push ? name : key);
  mac_set(p, push ? key : name, m ? (u32)(m - p->m.p) + 1 : 0);
  return true;
}
static bool do_directive(Pp *p) {
  File *f = p->cur;
  const Tok *t = f->u.p;
  u32 i = p->pos, e = i;
  while (t[e].k != TK_NL) e++;
  p->pos = e + 1, p->line = t[i].line;
  u32 d = t[i + 1].k == TK_NL ? 0 : t[i + 1].s;
  bool main = !f->system;
  switch (d) {
  case K_define: do_define(p, &f->u, i + 2, e, main); break;
  case K_undef:
    if (i + 2 < e && mac_get(p, t[i + 2].s)) mac_set(p, t[i + 2].s, 0);
    break;
  case K_include: case K_include_next: case K_import: do_include(p, i + 2, e, d == K_include_next); break;
  case K_if: case K_ifdef: case K_ifndef: {
    u32 to = cond_branch(p, i);
    if (to < f->u.n && t[to].k == TK_DIR && to + 1 < f->u.n && t[to + 1].s == K_endif)
      while (to < f->u.n && t[to++].k != TK_NL) {}
    p->pos = to;
    break;
  }
  case K_elif: case K_else: case K_elifdef: case K_elifndef: {
    u32 to = cond_end(f, i);
    while (to < f->u.n && t[to++].k != TK_NL) {}
    p->pos = MIN(to, f->u.n);
    break;
  }
  case K_error:
    pp_error(p, "#error");
    break;
  case K_pragma: {
    if (i + 2 < e && t[i + 2].s == K_once) {
      vpush(p->once, f);
      break;
    }
    if (i + 4 < e && macro_stack(p, t[i + 2].s, t[i + 4].s)) break;
    Buf b = {0};
    bputs(&b, "#pragma");
    for (u32 k = i + 2; k < e; k++) bprintf(&b, " %s", istr(t[k].s));
    opaque(p, b.p, i, main ? 0 : F_SYS);
    vfree(b);
    break;
  }
  default: break;
  }
  return true;
}
static void do_pragma_op(Pp *p, const XTok *t) {
  XTok x;
  if (!peek_raw(p, &x) || x.s != P_LP) {
    pp_error(p, "bad _Pragma");
    return;
  }
  take_raw(p);
  Buf b = {0};
  bputs(&b, "#pragma");
  while (next(p, &x) && x.s != P_RP) {
    if (x.k != TK_STR) continue;
    const char *s = istr(x.s);
    Buf q = {0};
    u32 from = strcspn(s, "\"") + 1;
    for (u32 i = from; i + 1 < ilen(x.s); i++) {
      if (s[i] == '\\' && (s[i + 1] == '"' || s[i + 1] == '\\')) i++;
      bput(&q, s + i, 1);
    }
    Unit u = {0};
    cf_lex(q.p ? q.p : "", q.n, &u);
    if (u.n > 2 && macro_stack(p, u.p[0].s, u.p[2].s)) b.n = 0;
    for (u32 k = 0; b.n && k < u.n; k++) bprintf(&b, " %s", istr(u.p[k].s));
    vfree(u), vfree(q);
  }
  if (b.n) opaque(p, b.p, t->src, t->f & F_SYS);
  vfree(b);
}

static void run_file(Pp *p, File *f) {
  File *c = p->cur;
  u32 pos = p->pos;
  if (c) p->depth++;
  p->cur = f, p->pos = 0;
  XTok x;
  for (;;) {
    if (p->pos < f->u.n && p->ctx.n == p->base && f->u.p[p->pos].k == TK_DIR) {
      do_directive(p);
      continue;
    }
    if (!next(p, &x)) break;
    if (x.k == TK_ID && x.s == K__Pragma) {
      do_pragma_op(p, &x);
      continue;
    }
    vpush(p->out, x);
  }
  p->cur = c, p->pos = pos;
  if (c) p->depth--;
}

Exp *cf_preprocess(Env *env, File *main) {
  Exp *e = zalloc(sizeof *e);
  Pp p = {.env = env, .main = main, .e = e, .tab_mask = 4095};
  p.tab = zalloc((p.tab_mask + 1) * sizeof *p.tab);
  vgrow(p.m, 4096);
  vgrow(p.out, 1 << 16);
  static const u16 bi[] = {K___LINE__, K___FILE__, K___COUNTER__, K___DATE__, K___TIME__, K___TIMESTAMP__,
                           K___INCLUDE_LEVEL__, K___BASE_FILE__};
  for (u32 i = 0; i < LEN(bi); i++) {
    vpush(p.m, ((Mac){.name = bi[i], .builtin = 1}));
    mac_set(&p, bi[i], p.m.n);
  }
  add_macros_of(&p, env->predef);
  if (env->forced && *main->path != '<') run_file(&p, env->forced), e->forced = p.out.n;
  run_file(&p, main);
  for (u32 i = 0; i <= p.tab_mask; i++)
    if (p.tab[i].v && *istr(p.tab[i].k - 1) != 1) vpush(e->macro, p.tab[i].k - 1);
  e->x = p.out.p, e->n = p.out.n;
  free(p.tab);
  vfree(p.m), vfree(p.ctx), vfree(p.once);
  afree(&p.a);
  return e;
}

enum { PS_ID = S_FIXED, PS_NUM, PS_CHR, PS_STR, PS_OTHER, PS_END };
enum { PS_DEPTH = 2000, PS_LEVELS = 32 };

typedef struct {
  u32 ord, tag, lab, ext;
  u16 w, at;
} PsName;
typedef struct {
  u32 *p, old;
} PsUndo;
typedef struct {
  u32 var, ptr;
} PsTx;
typedef struct {
  u32 tag, name, sym;
} PsMem;
typedef struct {
  Abi abi;
  u32 *th, tmask;
  Vec(PsTx) tx;
  PsMem *mh;
  u32 mmask, mn;
} PsPriv;
typedef struct {
  u32 pos, val;
} PsPack;
typedef struct {
  u32 head, tail;
} PsL;
typedef struct {
  Ast *a;
  PsPriv *v;
  const XTok *x;
  u32 *at, *mate;
  u16 *tk;
  u32 n, i;
  PsName *nm;
  u32 nn;
  u32 sc, vis, fn, fsc;
  int depth;
  char *lim;
  u32 szt;
  Vec(PsUndo) log, lab;
  VecU tmp, pend;
  PsL vla;
  Vec(PsPack) pack;
  Buf buf;
} PS;
typedef struct {
  u32 align, vec, mode;
  u8 vk, packed, pin, ovl, mark;
  u16 fl;
} PsAt;
typedef struct {
  u32 t;
  u8 fl, sto;
  bool td, autot, tag;
  PsAt at;
} PsSpec;
typedef struct {
  u32 name, type;
  u32 fsc, slo, shi, par;
  bool kr;
} PsDecl;
typedef struct {
  u32 sc, vis, log, nsc, nsy;
} PsSave;

#define PS_T (p->tk[p->i])
#define PS_T1 (p->tk[p->i + 1])
#define PS_N(k) (p->a->nd.p[k])
#define PS_Y(k) (p->a->sy.p[k])
#define PS_TY(k) (p->a->ty.p[k])

enum { CL_0, CL_QUAL, CL_NOP, CL_STO, CL_TD, CL_AUTO, CL_AT, CL_INT, CL_BASE, CL_LONG, CL_SHORT, CL_SIGN,
       CL_CPLX, CL_FLT, CL_ATTR, CL_TAG, CL_TYPEOF, CL_VAL, CL_BIT };
static const u8 ps_cls[PS_END] = {
    [K_const] = CL_QUAL, [K___const] = CL_QUAL, [K___const__] = CL_QUAL, [K_volatile] = CL_QUAL,
    [K___volatile] = CL_QUAL, [K___volatile__] = CL_QUAL, [K_restrict] = CL_QUAL, [K___restrict] = CL_QUAL,
    [K___restrict__] = CL_QUAL, [K__Atomic] = CL_QUAL, [K___extension__] = CL_NOP, [K__Noreturn] = CL_NOP,
    [K__Nullable] = CL_NOP, [K__Nonnull] = CL_NOP, [K__Null_unspecified] = CL_NOP,
    [K___unsafe_unretained] = CL_NOP, [K_static] = CL_STO, [K_extern] = CL_STO, [K_register] = CL_STO,
    [K_inline] = CL_STO, [K___inline] = CL_STO, [K___inline__] = CL_STO, [K__Thread_local] = CL_STO,
    [K___thread] = CL_STO, [K_typedef] = CL_TD, [K_auto] = CL_AUTO, [K___auto_type] = CL_AT, [K_int] = CL_INT,
    [K_void] = CL_BASE, [K_char] = CL_BASE, [K_float] = CL_BASE, [K_double] = CL_BASE, [K__Bool] = CL_BASE,
    [K___int128] = CL_BASE, [K_long] = CL_LONG, [K_short] = CL_SHORT, [K_signed] = CL_SIGN,
    [K___signed] = CL_SIGN, [K___signed__] = CL_SIGN, [K_unsigned] = CL_SIGN, [K__Complex] = CL_CPLX,
    [K___complex__] = CL_CPLX, [K__Imaginary] = CL_CPLX, [K___int128_t] = CL_FLT, [K___uint128_t] = CL_FLT,
    [K__Float16] = CL_FLT, [K___fp16] = CL_FLT, [K__Float32] = CL_FLT, [K__Float64] = CL_FLT,
    [K__Float32x] = CL_FLT, [K__Float64x] = CL_FLT, [K__Float128] = CL_FLT, [K___float128] = CL_FLT,
    [K___bf16] = CL_FLT, [K___attribute] = CL_ATTR, [K___attribute__] = CL_ATTR, [K___declspec] = CL_ATTR,
    [K__Alignas] = CL_ATTR, [K_struct] = CL_TAG, [K_union] = CL_TAG, [K_enum] = CL_TAG,
    [K_typeof] = CL_TYPEOF, [K___typeof] = CL_TYPEOF, [K___typeof__] = CL_TYPEOF,
    [K___builtin_va_list] = CL_VAL, [K__BitInt] = CL_BIT};
static const u8 ps_arg[PS_END] = {
    [K_const] = Q_CONST, [K___const] = Q_CONST, [K___const__] = Q_CONST, [K_volatile] = Q_VOLATILE,
    [K___volatile] = Q_VOLATILE, [K___volatile__] = Q_VOLATILE, [K_restrict] = Q_RESTRICT,
    [K___restrict] = Q_RESTRICT, [K___restrict__] = Q_RESTRICT, [K__Atomic] = Q_ATOMIC,
    [K_static] = SF_STATIC, [K_extern] = SF_EXTERN, [K_register] = SF_REGISTER, [K_inline] = SF_INLINE,
    [K___inline] = SF_INLINE, [K___inline__] = SF_INLINE, [K__Thread_local] = SF_THREAD,
    [K___thread] = SF_THREAD, [K_void] = TY_VOID, [K_char] = TY_CHAR, [K_float] = TY_FLOAT,
    [K_double] = TY_DOUBLE, [K__Bool] = TY_BOOL, [K___int128] = TY_INT128, [K_signed] = 1, [K___signed] = 1,
    [K___signed__] = 1, [K_unsigned] = 2, [K___int128_t] = TY_INT128, [K___uint128_t] = TY_UINT128,
    [K__Float16] = TY_FLOAT16, [K___fp16] = TY_FLOAT16, [K__Float32] = TY_FLOAT, [K__Float64] = TY_DOUBLE,
    [K__Float32x] = TY_DOUBLE, [K__Float64x] = TY_LDOUBLE};
static const u8 ps_prec[PS_END] = {
    [P_LOR] = 1, [P_LAND] = 2, [P_OR] = 3, [P_XOR] = 4, [P_AMP] = 5, [P_EQ] = 6, [P_NE] = 6, [P_LT] = 7,
    [P_GT] = 7, [P_LE] = 7, [P_GE] = 7, [P_SHL] = 8, [P_SHR] = 8, [P_PLUS] = 9, [P_MINUS] = 9, [P_STAR] = 10,
    [P_DIV] = 10, [P_MOD] = 10};
static const u8 ps_op[PS_END] = {
    [P_LOR] = E_LOR, [P_LAND] = E_LAND, [P_OR] = E_OR, [P_XOR] = E_XOR, [P_AMP] = E_AND, [P_EQ] = E_EQ,
    [P_NE] = E_NE, [P_LT] = E_LT, [P_GT] = E_GT, [P_LE] = E_LE, [P_GE] = E_GE, [P_SHL] = E_SHL,
    [P_SHR] = E_SHR, [P_PLUS] = E_ADD, [P_MINUS] = E_SUB, [P_STAR] = E_MUL, [P_DIV] = E_DIV, [P_MOD] = E_MOD,
    [P_ASSIGN] = E_ASSIGN, [P_MULA] = E_MULA, [P_DIVA] = E_DIVA, [P_MODA] = E_MODA, [P_ADDA] = E_ADDA,
    [P_SUBA] = E_SUBA, [P_SHLA] = E_SHLA, [P_SHRA] = E_SHRA, [P_ANDA] = E_ANDA, [P_XORA] = E_XORA,
    [P_ORA] = E_ORA};
static const u8 ps_stop[PS_END] = {[S_EMPTY] = 1, [P_COMMA] = 1, [P_SEMI] = 1, [P_RP] = 1,
                                   [P_RB] = 1,    [P_RC] = 1,    [P_COLON] = 1};

enum { W_0, W_BOOL, W_TRUE, W_FALSE, W_NULLPTR, W_SASSERT, W_THREAD, W_ALIGNAS, W_ALIGNOF, W_CONSTEXPR,
       W_UNQUAL, W_NOP, W_NOPCALL, W_REAL, W_CPLX, W_AVAIL, W_OPQ, W_LD80, W_BI = 64 };
static const struct {
  const char *s;
  u8 w, size;
} ps_words[] = {
    {"bool", W_BOOL, 0}, {"true", W_TRUE, 0}, {"false", W_FALSE, 0}, {"nullptr", W_NULLPTR, 0},
    {"static_assert", W_SASSERT, 0}, {"thread_local", W_THREAD, 0}, {"alignas", W_ALIGNAS, 0},
    {"alignof", W_ALIGNOF, 0}, {"constexpr", W_CONSTEXPR, 0}, {"typeof_unqual", W_UNQUAL, 0},
    {"__typeof_unqual", W_UNQUAL, 0}, {"__typeof_unqual__", W_UNQUAL, 0}, {"__nullable", W_NOP, 0},
    {"__nonnull", W_NOP, 0}, {"__null_unspecified", W_NOP, 0}, {"_Nullable_result", W_NOP, 0},
    {"__private_extern__", W_NOP, 0}, {"__forceinline", W_NOP, 0}, {"__cdecl", W_NOP, 0},
    {"__stdcall", W_NOP, 0}, {"__fastcall", W_NOP, 0}, {"__thiscall", W_NOP, 0}, {"__vectorcall", W_NOP, 0},
    {"__ptr32", W_NOP, 0}, {"__ptr64", W_NOP, 0}, {"__w64", W_NOP, 0}, {"__kindof", W_NOP, 0},
    {"__strong", W_NOP, 0}, {"__weak", W_NOP, 0}, {"__block", W_NOP, 0}, {"__module_private__", W_NOP, 0},
    {"__ptrauth", W_NOPCALL, 0}, {"__real", W_REAL, 0}, {"__imag", W_REAL, 0}, {"__complex", W_CPLX, 0},
    {"__builtin_available", W_AVAIL, 0}, {"_Decimal32", W_OPQ, 4}, {"_Decimal64", W_OPQ, 8},
    {"_Decimal128", W_OPQ, 16}, {"__ibm128", W_OPQ, 16}, {"__mfp8", W_OPQ, 1}, {"__float80", W_LD80, 0}};
static const struct {
  const char *s;
  char r;
  u8 fl;
} ps_bi[] = {
    {"expect", 'l', 3}, {"expect_with_probability", 'l', 3}, {"constant_p", 'i', 5}, {"bswap16", 'h', 1},
    {"bswap32", 'u', 1}, {"bswap64", 'M', 1}, {"clz", 'i', 1}, {"clzl", 'i', 1}, {"clzll", 'i', 1},
    {"ctz", 'i', 1}, {"ctzl", 'i', 1}, {"ctzll", 'i', 1}, {"popcount", 'i', 1}, {"popcountl", 'i', 1},
    {"popcountll", 'i', 1}, {"parity", 'i', 1}, {"parityl", 'i', 1}, {"parityll", 'i', 1}, {"ffs", 'i', 1},
    {"ffsl", 'i', 1}, {"ffsll", 'i', 1}, {"clrsb", 'i', 1}, {"clrsbl", 'i', 1}, {"clrsbll", 'i', 1},
    {"clzg", 'i', 1}, {"ctzg", 'i', 1}, {"popcountg", 'i', 1}, {"abs", 'i', 1}, {"labs", 'l', 1},
    {"llabs", 'L', 1}, {"object_size", 's', 1}, {"dynamic_object_size", 's', 1}, {"inf", 'd', 1},
    {"inff", 'f', 1}, {"infl", 'D', 1}, {"huge_val", 'd', 1}, {"huge_valf", 'f', 1}, {"huge_vall", 'D', 1},
    {"nan", 'd', 1}, {"nanf", 'f', 1}, {"nanl", 'D', 1}, {"nans", 'd', 1}, {"nansf", 'f', 1},
    {"nansl", 'D', 1},
    {"fabs", 'd', 1}, {"fabsf", 'f', 1}, {"fabsl", 'D', 1}, {"copysign", 'd', 1}, {"copysignf", 'f', 1},
    {"copysignl", 'D', 1}, {"sqrt", 'd', 0}, {"sqrtf", 'f', 0}, {"isnan", 'i', 1}, {"isinf", 'i', 1},
    {"isinf_sign", 'i', 1}, {"isfinite", 'i', 1}, {"isnormal", 'i', 1}, {"signbit", 'i', 1},
    {"signbitf", 'i', 1}, {"signbitl", 'i', 1}, {"fpclassify", 'i', 1}, {"isgreater", 'i', 1},
    {"isgreaterequal", 'i', 1}, {"isless", 'i', 1}, {"islessequal", 'i', 1}, {"islessgreater", 'i', 1},
    {"isunordered", 'i', 1}, {"add_overflow", 'b', 0}, {"sub_overflow", 'b', 0}, {"mul_overflow", 'b', 0},
    {"add_overflow_p", 'b', 1}, {"sub_overflow_p", 'b', 1}, {"mul_overflow_p", 'b', 1},
    {"unreachable", 'v', 0},
    {"trap", 'v', 0}, {"abort", 'v', 0}, {"exit", 'v', 0}, {"assume", 'v', 0}, {"prefetch", 'v', 0},
    {"va_start", 'v', 0}, {"va_end", 'v', 0}, {"va_copy", 'v', 0}, {"assume_aligned", 'p', 1},
    {"alloca", 'p', 0}, {"alloca_with_align", 'p', 0}, {"frame_address", 'p', 0}, {"return_address", 'p', 0},
    {"extract_return_addr", 'p', 0}, {"malloc", 'p', 0}, {"calloc", 'p', 0}, {"realloc", 'p', 0},
    {"free", 'v', 0}, {"memcpy", 'p', 0}, {"memmove", 'p', 0}, {"memset", 'p', 0}, {"mempcpy", 'p', 0},
    {"memchr", 'p', 0}, {"memcmp", 'i', 0}, {"bcmp", 'i', 0}, {"strcmp", 'i', 0}, {"strncmp", 'i', 0},
    {"strlen", 's', 0}, {"strchr", 'P', 0}, {"strrchr", 'P', 0}, {"strstr", 'P', 0}, {"strcpy", 'P', 0},
    {"strncpy", 'P', 0}, {"strcat", 'P', 0}, {"strncat", 'P', 0}, {"stpcpy", 'P', 0}, {"printf", 'i', 0},
    {"puts", 'i', 0}, {"putchar", 'i', 0}, {"__memcpy_chk", 'p', 0}, {"__memmove_chk", 'p', 0},
    {"__memset_chk", 'p', 0}, {"__mempcpy_chk", 'p', 0}, {"__strcpy_chk", 'P', 0}, {"__strncpy_chk", 'P', 0},
    {"__strcat_chk", 'P', 0}, {"__strncat_chk", 'P', 0}, {"__stpcpy_chk", 'P', 0}, {"__stpncpy_chk", 'P', 0},
    {"__strlcpy_chk", 's', 0}, {"__strlcat_chk", 's', 0}, {"__sprintf_chk", 'i', 0},
    {"__snprintf_chk", 'i', 0},
    {"__vsprintf_chk", 'i', 0}, {"__vsnprintf_chk", 'i', 0}, {"is_constant_evaluated", 'b', 1},
    {"cpu_supports", 'i', 0}, {"cpu_init", 'v', 0}, {"speculation_safe_value", '1', 0},
    {"shufflevector", '#', 1}, {"shuffle", '1', 1}, {"elementwise_abs", '1', 1}, {"elementwise_max", '1', 1},
    {"elementwise_min", '1', 1}, {"nondeterministic_value", '1', 0}, {"readcyclecounter", 'M', 0}};
enum { AT_0, AT_SKIP, AT_ALIGNED, AT_PACKED, AT_VEC, AT_EXTVEC, AT_MODE, AT_ALIAS, AT_SECTION, AT_EXPR,
       AT_CLEANUP, AT_COUNTED, AT_OVL, AT_NORETURN, AT_NOINLINE, AT_INLINE, AT_WEAK };
static const struct {
  const char *s;
  u8 k;
} ps_attr_names[] = {
    {"aligned", AT_ALIGNED}, {"align", AT_ALIGNED}, {"packed", AT_PACKED}, {"vector_size", AT_VEC},
    {"ext_vector_type", AT_EXTVEC}, {"neon_vector_type", AT_EXTVEC}, {"neon_polyvector_type", AT_EXTVEC},
    {"mode", AT_MODE}, {"alias", AT_ALIAS}, {"ifunc", AT_ALIAS}, {"weakref", AT_ALIAS},
    {"weak_import", AT_SKIP}, {"weak", AT_WEAK},
    {"section", AT_SECTION}, {"segment", AT_SECTION}, {"cleanup", AT_CLEANUP}, {"malloc", AT_EXPR},
    {"enable_if", AT_EXPR}, {"diagnose_if", AT_EXPR}, {"assume", AT_EXPR}, {"assume_aligned", AT_EXPR},
    {"guarded_by", AT_COUNTED}, {"pt_guarded_by", AT_COUNTED}, {"counted_by", AT_COUNTED},
    {"counted_by_or_null", AT_COUNTED}, {"sized_by", AT_COUNTED}, {"sized_by_or_null", AT_COUNTED},
    {"ended_by", AT_COUNTED}, {"overloadable", AT_OVL}, {"availability", AT_SKIP}, {"deprecated", AT_SKIP},
    {"unavailable", AT_SKIP}, {"format", AT_SKIP}, {"format_arg", AT_SKIP}, {"visibility", AT_SKIP},
    {"enum_extensibility", AT_SKIP}, {"flag_enum", AT_SKIP}, {"swift_name", AT_SKIP}, {"swift_attr", AT_SKIP},
    {"nonnull", AT_SKIP}, {"nothrow", AT_SKIP}, {"noreturn", AT_NORETURN}, {"noinline", AT_NOINLINE},
    {"always_inline", AT_INLINE}, {"const", AT_SKIP}, {"pure", AT_SKIP},
    {"alloc_size", AT_SKIP}, {"alloc_align", AT_SKIP}, {"access", AT_SKIP}, {"optimize", AT_SKIP},
    {"target", AT_SKIP}, {"tls_model", AT_SKIP}, {"warn_unused_result", AT_SKIP}, {"sentinel", AT_SKIP},
    {"objc_bridge", AT_SKIP}, {"diagnose_as_builtin", AT_SKIP}, {"error", AT_SKIP}, {"warning", AT_SKIP},
    {"no_sanitize", AT_SKIP}, {"ptrauth_struct", AT_SKIP}};

static u32 ps_word_id[LEN(ps_words)], ps_bi_id[LEN(ps_bi)], ps_attr_id[LEN(ps_attr_names)][2];
static void ps_init_ids(void) {
  char t[96];
  for (u32 i = 0; i < LEN(ps_words); i++) ps_word_id[i] = cf_interns(ps_words[i].s);
  for (u32 i = 0; i < LEN(ps_bi); i++)
    ps_bi_id[i] = cf_intern(t, snprintf(t, sizeof t, "__builtin_%s", ps_bi[i].s));
  for (u32 i = 0; i < LEN(ps_attr_names); i++) {
    ps_attr_id[i][0] = cf_interns(ps_attr_names[i].s);
    ps_attr_id[i][1] = cf_intern(t, snprintf(t, sizeof t, "__%s__", ps_attr_names[i].s));
  }
}

static bool ps_rec(u8 k) { return k == TY_STRUCT || k == TY_UNION; }
static bool ps_x86(const Abi *b) { return b->char_signed && b->sz_ldouble > 8; }
static u64 ps_mix(u64 h, u64 x) { return h = (h ^ x) * 0xff51afd7ed558ccdu, h ^ h >> 32; }
static u32 ps_thash(const Ast *a, const Type *t) {
  u64 h = ps_mix(t->k | t->q << 8 | t->variadic << 16 | (u32)t->oldstyle << 24, (u64)t->sym << 32 | t->base);
  h = ps_mix(h, t->n);
  if (t->k == TY_FUNC)
    for (u32 i = 0; i < t->npar; i++) h = ps_mix(h, a->list.p[t->par + i]);
  return (u32)h;
}
static bool ps_tsame(const Ast *a, const Type *t, const Type *u) {
  if (t->k != u->k || t->q != u->q || t->variadic != u->variadic || t->oldstyle != u->oldstyle ||
      t->sym != u->sym || t->vla != u->vla || t->base != u->base || t->n != u->n || t->align != u->align)
    return false;
  if (t->k == TY_UNKNOWN) return t->size == u->size;
  if (t->k != TY_FUNC || (!t->npar && !u->npar)) return true;
  return t->npar == u->npar && !memcmp(a->list.p + t->par, a->list.p + u->par, t->npar * sizeof(u32));
}
static void ps_basic(const Abi *b, u32 k, Type *t) {
  u32 s = 0, al = 0;
  switch (k) {
  case TY_VOID: s = al = 1; break;
  case TY_BOOL: case TY_CHAR: case TY_SCHAR: case TY_UCHAR: s = 1; break;
  case TY_SHORT: case TY_USHORT: s = b->sz_short; break;
  case TY_INT: case TY_UINT: s = b->sz_int; break;
  case TY_LONG: case TY_ULONG: s = b->sz_long; break;
  case TY_LLONG: case TY_ULLONG: s = b->sz_llong, al = b->al_llong; break;
  case TY_INT128: case TY_UINT128: s = 16; break;
  case TY_FLOAT16: s = 2; break;
  case TY_FLOAT: s = 4; break;
  case TY_DOUBLE: s = 8, al = b->al_double; break;
  case TY_LDOUBLE: s = b->sz_ldouble, al = b->al_ldouble; break;
  }
  t->size = s, t->complete = k != TY_VOID;
  if (!t->align) t->align = al ? al : s;
}
u32 ty_make(Ast *a, Type t) {
  PsPriv *v = a->priv;
  const Abi *b = a->abi;
  u32 canon = 0;
  if (t.k == TY_ARRAY && t.q) t.base = ty_qual(a, t.base, t.q), t.q = 0;
  Type e = a->ty.n ? a->ty.p[t.base] : (Type){0};
  switch (t.k) {
  case TY_UNKNOWN:
    if (!t.size) return 0;
    t.complete = 1;
    break;
  case TY_COMPLEX:
    t.size = 2 * e.size, t.complete = e.complete, t.align = t.align ? t.align : e.align;
    break;
  case TY_PTR:
    t.size = b->sz_ptr, t.complete = 1, t.align = t.align ? t.align : b->sz_ptr;
    break;
  case TY_ARRAY:
    t.complete = t.n != ~0ull && e.complete && !__builtin_mul_overflow(t.n, e.size, &t.size);
    if (!t.complete) t.size = 0;
    t.align = t.align ? t.align : e.align;
    break;
  case TY_FUNC: t.size = t.align = 1, t.complete = t.q = 0; break;
  case TY_VECTOR: {
    u64 s = 1;
    while (s < t.n * e.size && s < 1u << 20) s *= 2;
    t.size = s, t.complete = e.complete;
    t.align = t.align ? t.align : MIN(s, ps_x86(b) ? 64u : 16u);
    break;
  }
  case TY_ENUM: case TY_STRUCT: case TY_UNION:
    if ((canon = a->sy.p[t.sym].type)) {
      Type c = a->ty.p[canon];
      t.base = 0, t.n = 0, t.variadic = t.oldstyle = 0;
      t.size = c.size, t.par = c.par, t.npar = c.npar, t.complete = c.complete;
      t.align = t.align ? t.align : c.align;
    }
    break;
  default: ps_basic(b, t.k, &t);
  }
  Type key = t;
  if (t.k == TY_ENUM) key.base = 0;
  u32 h = ps_thash(a, &key), i;
  for (i = h & v->tmask; v->th[i]; i = (i + 1) & v->tmask) {
    Type c = a->ty.p[v->th[i] - 1];
    if (c.k == TY_ENUM) c.base = 0;
    if (ps_tsame(a, &c, &key)) return v->th[i] - 1;
  }
  u32 r = a->ty.n;
  if (t.k == TY_ENUM && canon) t.base = a->ty.p[canon].base;
  vpush(a->ty, t);
  vpush(v->tx, ((PsTx){canon ? v->tx.p[canon].var : 0, 0}));
  if (canon) v->tx.p[canon].var = r;
  v->th[i] = r + 1;
  if (a->ty.n * 2 > v->tmask) {
    u32 m = v->tmask * 2 + 1, *th = xalloc(0, (m + 1) * sizeof *th);
    memset(th, 0, (m + 1) * sizeof *th);
    for (u32 k = 0; k < a->ty.n; k++) {
      Type c = a->ty.p[k];
      if (c.k == TY_ENUM) c.base = 0;
      for (i = ps_thash(a, &c) & m; th[i]; i = (i + 1) & m) {}
      th[i] = k + 1;
    }
    free(v->th), v->th = th, v->tmask = m;
  }
  return r;
}
u32 ty_ptr(Ast *a, u32 t) {
  PsPriv *v = a->priv;
  if (!v->tx.p[t].ptr) {
    u32 r = ty_make(a, (Type){.k = TY_PTR, .base = t});
    v->tx.p[t].ptr = r;
  }
  return v->tx.p[t].ptr;
}
u32 ty_qual(Ast *a, u32 t, u32 q) {
  Type c = a->ty.p[t];
  if (!t || (c.q & q) == q || c.k == TY_FUNC) return t;
  if (c.k == TY_ARRAY) c.base = ty_qual(a, c.base, q);
  else c.q |= q;
  return ty_make(a, c);
}
u32 ty_unq(Ast *a, u32 t) {
  Type c = a->ty.p[t];
  if (!c.q) return t;
  if (ps_rec(c.k) || c.k == TY_ENUM) return a->sy.p[c.sym].type;
  c.q = 0;
  return ty_make(a, c);
}
u32 ty_decay(Ast *a, u32 t) {
  u8 k = a->ty.p[t].k;
  return k == TY_ARRAY ? ty_ptr(a, a->ty.p[t].base) : k == TY_FUNC ? ty_ptr(a, t) : ty_unq(a, t);
}
static void ps_complete(Ast *a, u32 tag, const Type *f) {
  PsPriv *v = a->priv;
  for (u32 t = a->sy.p[tag].type; t; t = v->tx.p[t].var) {
    Type *u = &a->ty.p[t];
    u->size = f->size, u->base = f->base, u->par = f->par, u->npar = f->npar, u->complete = f->complete;
    if (!u->align) u->align = f->align;
  }
  a->sy.p[tag].flags |= SF_DEFINED;
}
bool ty_int(const Ast *a, u32 t) {
  u8 k = a->ty.p[t].k;
  return (k >= TY_BOOL && k <= TY_UINT128) || k == TY_ENUM;
}
bool ty_signed(const Ast *a, u32 t) {
  u8 k = a->ty.p[t].k;
  if (k == TY_ENUM) k = a->ty.p[a->ty.p[t].base].k;
  return k == TY_CHAR ? a->abi->char_signed : k == TY_SCHAR || (k >= TY_SHORT && k <= TY_INT128 && !(k & 1));
}
u32 ty_promote(const Ast *a, u32 t) {
  u32 k = a->ty.p[t].k;
  if (k == TY_ENUM) k = a->ty.p[a->ty.p[t].base].k;
  if (k == TY_USHORT && a->abi->sz_short == a->abi->sz_int) return TY_UINT;
  if (k >= TY_BOOL && k <= TY_USHORT) return TY_INT;
  return k >= TY_INT && k <= TY_LDOUBLE ? k : t;
}
u32 ty_usual(Ast *a, u32 t, u32 u) {
  u8 kt = a->ty.p[t].k, ku = a->ty.p[u].k;
  if (kt == TY_VECTOR || ku == TY_VECTOR) return kt && ku ? ty_unq(a, kt == TY_VECTOR ? t : u) : 0;
  if (kt == TY_COMPLEX || ku == TY_COMPLEX) {
    u32 b = ty_usual(a, kt == TY_COMPLEX ? a->ty.p[t].base : t, ku == TY_COMPLEX ? a->ty.p[u].base : u);
    return b ? ty_make(a, (Type){.k = TY_COMPLEX, .base = b}) : 0;
  }
  t = ty_promote(a, t), u = ty_promote(a, u);
  if (t < TY_INT || u < TY_INT || t > TY_LDOUBLE || u > TY_LDOUBLE) return 0;
  if (t == u) return t;
  if (t >= TY_FLOAT16 || u >= TY_FLOAT16 || !((t ^ u) & 1)) return MAX(t, u);
  u32 un = t & 1 ? t : u, si = t & 1 ? u : t;
  if (un >> 1 >= si >> 1) return un;
  return a->ty.p[si].size > a->ty.p[un].size ? si : si | 1;
}
static bool ps_compat(const Ast *a, u32 t, u32 u) {
  if (t == u) return true;
  const Type *x = &a->ty.p[t], *y = &a->ty.p[u];
  if (!x->k && !y->k) return x->size && x->size == y->size && x->n == y->n && x->q == y->q;
  if (x->k != y->k) {
    if (x->q != y->q) return false;
    if (x->k == TY_ENUM) return a->ty.p[x->base].k == y->k;
    return y->k == TY_ENUM && a->ty.p[y->base].k == x->k;
  }
  if (x->q != y->q) return false;
  switch (x->k) {
  case TY_PTR: case TY_COMPLEX: return ps_compat(a, x->base, y->base);
  case TY_VECTOR: return x->n == y->n && ps_compat(a, x->base, y->base);
  case TY_ARRAY: return (x->n == y->n || !~x->n || !~y->n) && ps_compat(a, x->base, y->base);
  case TY_ENUM: case TY_STRUCT: case TY_UNION: return x->sym == y->sym;
  case TY_FUNC:
    if (!ps_compat(a, x->base, y->base)) return false;
    if (x->oldstyle || y->oldstyle) return true;
    if (x->npar != y->npar || x->variadic != y->variadic) return false;
    for (u32 i = 0; i < x->npar; i++)
      if (!ps_compat(a, a->list.p[x->par + i], a->list.p[y->par + i])) return false;
  }
  return true;
}

u32 cf_strip(const Ast *a, u32 n) {
  while (a->nd.p[n].op == E_PAREN) n = a->nd.p[n].a;
  return n;
}
static u64 ps_cut(const Ast *a, u32 t, u64 v) {
  const Type *y = &a->ty.p[t];
  if (y->k == TY_BOOL) return !!v;
  if (y->size >= 8 || !y->size) return v;
  u32 s = 64 - 8 * (u32)y->size;
  return ty_signed(a, t) ? (u64)((i64)(v << s) >> s) : v << s >> s;
}
static bool ps_moff(const Ast *a, u32 rec, u32 sym, u64 *off, int depth) {
  const Type *t = &a->ty.p[rec];
  if (!ps_rec(t->k) || !t->complete || depth > 64) return false;
  for (u32 i = 0; i < t->npar; i++) {
    const CSym *s = &a->sy.p[a->list.p[t->par + i]];
    if (a->list.p[t->par + i] == sym) return *off += s->off, true;
    u64 o = *off + s->off;
    if (!s->name && !s->bits && ps_moff(a, s->type, sym, &o, depth + 1)) return *off = o, true;
  }
  return false;
}
static bool ps_flo(const Ast *a, u32 t) { return a->ty.p[t].k >= TY_FLOAT16 && a->ty.p[t].k <= TY_LDOUBLE; }
static bool ps_ev(Ast *a, u32 n, u64 *v, int d);
static bool ps_evf(Ast *a, u32 n, double *v, int d) {
  Node x = a->nd.p[n];
  double l, r;
  u64 u;
  if (d > 500) return false;
  if (!ps_flo(a, x.type)) {
    if (!ty_int(a, x.type) || !ps_ev(a, n, &u, d + 1)) return false;
    *v = ty_signed(a, x.type) ? (double)(i64)u : (double)u;
    return true;
  }
  switch (x.op) {
  case E_NUM: memcpy(v, &x.v, 8); return true;
  case E_PAREN: case E_PLUS: return ps_evf(a, x.a, v, d + 1);
  case E_NEG: return ps_evf(a, x.a, &l, d + 1) && (*v = -l, true);
  case E_CAST: break;
  case E_ADD: case E_SUB: case E_MUL: case E_DIV:
    if (!ps_evf(a, x.a, &l, d + 1) || !ps_evf(a, x.b, &r, d + 1) || (x.op == E_DIV && r == 0)) return false;
    *v = x.op == E_ADD ? l + r : x.op == E_SUB ? l - r : x.op == E_MUL ? l * r : l / r;
    if (a->ty.p[x.type].k == TY_FLOAT) *v = (float)*v;
    return true;
  default: return false;
  }
  if (!ps_evf(a, x.a, &l, d + 1)) return false;
  *v = a->ty.p[x.type].k == TY_FLOAT ? (double)(float)l : l;
  return true;
}
static bool ps_lv(Ast *a, u32 n, u64 *v, int d) {
  Node x = a->nd.p[n];
  u64 o = 0, i;
  if (d > 500) return false;
  switch (x.op) {
  case E_PAREN: return ps_lv(a, x.a, v, d + 1);
  case E_DEREF: return ps_ev(a, x.a, v, d + 1);
  case E_DOT: case E_ARROW: {
    if (x.sym == NONE) return false;
    u32 t = a->nd.p[x.a].type;
    if (x.op == E_ARROW) t = a->ty.p[t].base;
    if (!(x.op == E_DOT ? ps_lv : ps_ev)(a, x.a, v, d + 1) || !ps_moff(a, t, x.sym, &o, 0)) return false;
    return *v += o / 8, true;
  }
  case E_INDEX:
    if (!a->ty.p[x.type].complete || !ps_ev(a, x.a, v, d + 1) || !ps_ev(a, x.b, &i, d + 1)) return false;
    return *v += i * a->ty.p[x.type].size, true;
  }
  return false;
}
static u64 ps_step(const Ast *a, u32 ptr) {
  const Type *t = &a->ty.p[a->ty.p[ptr].base];
  return t->complete ? t->size : t->k == TY_VOID || t->k == TY_FUNC;
}
static bool ps_ev2(Ast *a, const Node *x, u64 *v, int d) {
  u32 tl = a->nd.p[x->a].type, tr = a->nd.p[x->b].type, t = x->type;
  bool pl = a->ty.p[tl].k == TY_PTR || a->ty.p[tl].k == TY_ARRAY;
  bool pr = a->ty.p[tr].k == TY_PTR || a->ty.p[tr].k == TY_ARRAY;
  u64 l, r;
  if ((ps_flo(a, tl) || ps_flo(a, tr)) && x->op >= E_LT && x->op <= E_NE) {
    double f, g;
    if (!ps_evf(a, x->a, &f, d + 1) || !ps_evf(a, x->b, &g, d + 1)) return false;
    *v = x->op == E_LT ? f < g : x->op == E_GT ? f > g : x->op == E_LE ? f <= g : x->op == E_GE ? f >= g
         : x->op == E_EQ ? f == g : f != g;
    return true;
  }
  if (!ps_ev(a, x->a, &l, d + 1) || !ps_ev(a, x->b, &r, d + 1)) return false;
  if (pl || pr) {
    u64 s = ps_step(a, pl ? tl : tr);
    if (x->op == E_ADD || (x->op == E_SUB && !pr)) {
      if (!s) return false;
      *v = ps_cut(a, t, pl ? (x->op == E_ADD ? l + r * s : l - r * s) : r + l * s);
      return true;
    }
    if (x->op == E_SUB) return s && (*v = (u64)((i64)(l - r) / (i64)s), true);
    if (x->op < E_LT || x->op > E_NE) return false;
  } else {
    bool sh = x->op == E_SHL || x->op == E_SHR;
    u32 c = sh ? ty_promote(a, tl) : ty_usual(a, tl, tr);
    if (!c || !ty_int(a, c) || a->ty.p[c].size > 8) return false;
    l = ps_cut(a, c, l);
    if (!sh) r = ps_cut(a, c, r);
    else if (r >= a->ty.p[c].size * 8) return false;
    if (ty_signed(a, c)) {
      i64 m = (i64)l, n = (i64)r;
      switch (x->op) {
      case E_DIV: if (!n) return false; *v = n == -1 ? ps_cut(a, c, -l) : (u64)(m / n); return true;
      case E_MOD: if (!n) return false; *v = n == -1 ? 0 : (u64)(m % n); return true;
      case E_SHR: *v = (u64)(m >> r); return true;
      case E_LT: *v = m < n; return true;
      case E_GT: *v = m > n; return true;
      case E_LE: *v = m <= n; return true;
      case E_GE: *v = m >= n; return true;
      }
    }
  }
  switch (x->op) {
  case E_MUL: l *= r; break;
  case E_DIV: if (!r) return false; l /= r; break;
  case E_MOD: if (!r) return false; l %= r; break;
  case E_ADD: l += r; break;
  case E_SUB: l -= r; break;
  case E_SHL: l <<= r; break;
  case E_SHR: l >>= r; break;
  case E_AND: l &= r; break;
  case E_XOR: l ^= r; break;
  case E_OR: l |= r; break;
  case E_LT: l = l < r; break;
  case E_GT: l = l > r; break;
  case E_LE: l = l <= r; break;
  case E_GE: l = l >= r; break;
  case E_EQ: l = l == r; break;
  case E_NE: l = l != r; break;
  default: return false;
  }
  *v = ps_cut(a, t, l);
  return true;
}
static bool ps_truth(Ast *a, u32 n, u64 *v, int d) {
  double f;
  if (!ps_flo(a, a->nd.p[n].type)) return ps_ev(a, n, v, d);
  return ps_evf(a, n, &f, d) && (*v = f != 0, true);
}
static bool ps_ev(Ast *a, u32 n, u64 *v, int d) {
  Node x = a->nd.p[n];
  u8 k = a->ty.p[x.type].k;
  u64 l;
  if (d > 500 || !n) return false;
  switch (x.op) {
  case E_NUM: return *v = x.v, !ps_flo(a, x.type) && k != TY_COMPLEX;
  case E_PAREN: return ps_ev(a, x.a, v, d + 1);
  case E_ID:
    if (x.sym == NONE || a->sy.p[x.sym].kind != SY_ENUMCONST || !x.type) return false;
    return *v = a->sy.p[x.sym].off, true;
  case E_SIZEOF: case E_ALIGNOF: case E_OFFSETOF: return *v = x.v, x.v != ~0ull;
  case E_CAST: {
    u32 f = a->nd.p[x.a].type;
    if (!ty_int(a, x.type) && k != TY_PTR) return false;
    if (ps_flo(a, f)) {
      double g;
      if (!ps_evf(a, x.a, &g, d + 1)) return false;
      if (k == TY_BOOL) return *v = g != 0, true;
      if (!(g > -9.2e18 && g < 1.8e19)) return false;
      return *v = ps_cut(a, x.type, g < 9.2e18 ? (u64)(i64)g : (u64)g), true;
    }
    if (!ps_ev(a, x.a, &l, d + 1)) return false;
    if (a->ty.p[x.type].size > 8 && (i64)l < 0) return false;
    return *v = ps_cut(a, x.type, l), true;
  }
  case E_ADDR: return ps_lv(a, x.a, v, d + 1);
  case E_DOT: case E_ARROW: case E_INDEX: case E_DEREF: return k == TY_ARRAY && ps_lv(a, n, v, d + 1);
  case E_PLUS: case E_NEG: case E_COMPL:
    if (!ty_int(a, x.type) || a->ty.p[x.type].size > 8 || !ps_ev(a, x.a, &l, d + 1)) return false;
    return *v = ps_cut(a, x.type, x.op == E_NEG ? 0 - l : x.op == E_COMPL ? ~l : l), true;
  case E_NOT: return ps_truth(a, x.a, &l, d + 1) && (*v = !l, true);
  case E_LAND: case E_LOR:
    if (!ps_truth(a, x.a, &l, d + 1)) return false;
    if (!l == (x.op == E_LAND)) return *v = !!l, true;
    return ps_truth(a, x.b, &l, d + 1) && (*v = !!l, true);
  case E_COND:
    if (!ps_truth(a, x.a, &l, d + 1)) return false;
    if (!x.b && l && ps_flo(a, a->nd.p[x.a].type)) return false;
    if (!ps_ev(a, l ? x.b ? x.b : x.a : x.c, v, d + 1)) return false;
    return *v = ps_cut(a, x.type, *v), true;
  case E_GENERIC: return x.c && ps_ev(a, x.c, v, d + 1);
  case E_CALL:
    if (x.flags & 2) return ps_ev(a, x.b, v, d + 1);
    return (x.flags & 4) && ps_truth(a, x.b, &l, d + 1) && (*v = 1, true);
  }
  return x.op >= E_MUL && x.op <= E_OR && ps_ev2(a, &x, v, d);
}
bool cf_const(Ast *a, u32 n, i64 *v) {
  u64 u;
  return ps_ev(a, n, &u, 0) && (*v = (i64)u, true);
}
static bool ps_effect(const Ast *a, u32 n, int d) {
  if (!n) return false;
  const Node *x = &a->nd.p[n];
  if (d > 500) return true;
  switch (x->op) {
  case E_NUM: case E_STR: case E_LABELADDR: case E_ALIGNOF: case E_OFFSETOF: return false;
  case E_SIZEOF: return x->v == ~0ull;
  case E_ID: case E_DOT: case E_ARROW: case E_INDEX: case E_DEREF:
    if (!x->type || a->ty.p[x->type].q & (Q_VOLATILE | Q_ATOMIC)) return true;
    return ps_effect(a, x->a, d + 1) || ps_effect(a, x->b, d + 1);
  case E_ADDR: {
    u32 k = cf_strip(a, x->a);
    while (a->nd.p[k].op == E_DOT) k = cf_strip(a, a->nd.p[k].a);
    const Node *y = &a->nd.p[k];
    return y->op != E_ID && (ps_effect(a, y->a, d + 1) || ps_effect(a, y->b, d + 1) || y->op == E_OPAQUE);
  }
  case E_CALL:
    if (!(x->flags & 1)) return true;
    for (u32 k = x->b; k; k = a->nd.p[k].next)
      if (ps_effect(a, k, d + 1)) return true;
    return false;
  case E_INIT:
    for (u32 k = x->a; k; k = a->nd.p[k].next)
      if (ps_effect(a, k, d + 1)) return true;
    return false;
  case E_COMPOUND: case E_CAST: return ps_effect(a, x->a, d + 1);
  case E_DESIG: return ps_effect(a, x->b, d + 1);
  case E_GENERIC: return !x->c || ps_effect(a, x->c, d + 1);
  case E_PAREN: case E_PLUS: case E_NEG: case E_COMPL: case E_NOT: case E_COND: case E_COMMA: break;
  default:
    if (x->op < E_MUL || x->op > E_LOR) return true;
  }
  return ps_effect(a, x->a, d + 1) || ps_effect(a, x->b, d + 1) || ps_effect(a, x->c, d + 1);
}
bool cf_effect(const Ast *a, u32 n) { return ps_effect(a, n, 0); }

static u32 ps_te(const PS *p) { return p->i ? p->at[p->i - 1] + 1 : 0; }
static u32 ps_type(const PS *p, u32 n) { return p->a->nd.p[n].type; }
static u32 ps_new(PS *p, int op, u32 tb, u32 type, u32 a, u32 b) {
  u32 te = ps_te(p);
  Node n = {.op = (u8)op, .type = type, .tb = tb, .te = MAX(te, tb), .a = a, .b = b, .sym = NONE};
  vpush(p->a->nd, n);
  return p->a->nd.n - 1;
}
static void ps_add(PS *p, PsL *l, u32 n) {
  if (!n) return;
  if (l->tail) PS_N(l->tail).next = n;
  else l->head = n;
  l->tail = n;
}
static bool ps_deep(const PS *p) {
  return p->depth > PS_DEPTH || (char *)__builtin_frame_address(0) < p->lim;
}
static u32 ps_name(const PS *p, u32 pos) { return p->x[p->at[pos]].s; }
static void ps_bind(PS *p, u32 pos, u32 sym) { p->a->bind[p->at[pos]] = sym; }
static void ps_skip1(PS *p) {
  u32 m = p->mate[p->i];
  if (p->tk[p->i]) p->i = m > p->i ? m + 1 : p->i + 1;
}
static void ps_bad(PS *p, u32 b) { vpush(p->a->bad, p->at[b]); }
static void ps_close(PS *p, u32 open) {
  u32 m = p->mate[open], c = p->tk[open], w = c == P_LP ? P_RP : c == P_LB ? P_RB : P_RC;
  if (p->i < m) ps_bad(p, p->i), p->i = m;
  if (m ? p->i == m : PS_T == w) p->i++;
  else ps_bad(p, p->i);
}
static u32 ps_opaque(PS *p, u32 b) {
  while (!ps_stop[PS_T]) ps_skip1(p);
  ps_bad(p, b);
  return ps_new(p, E_OPAQUE, p->at[b], 0, 0, 0);
}
static void ps_sync(PS *p, bool file) {
  while (PS_T && PS_T != P_SEMI) {
    bool brace = PS_T == P_LC;
    if (PS_T == P_RC) {
      p->i += file;
      return;
    }
    ps_skip1(p);
    if (brace && file) break;
  }
  if (PS_T == P_SEMI) p->i++;
}

static void ps_set(PS *p, u32 *slot, u32 v) {
  if (p->vis) vpush(p->log, ((PsUndo){slot, *slot}));
  *slot = v;
}
static PsSave ps_enter(PS *p, int kind) {
  PsSave s = {p->sc, p->vis, p->log.n, p->a->sc.n, p->a->sy.n};
  vpush(p->a->sc, ((CScope){p->sc, p->at[p->i], p->at[p->i], (u8)kind}));
  p->sc = s.nsc;
  if (kind != SC_REC) p->vis = s.nsc;
  return s;
}
static void ps_leave(PS *p, PsSave s) {
  p->a->sc.p[p->sc].te = MAX(ps_te(p), p->a->sc.p[p->sc].tb);
  while (p->vis != s.vis && p->log.n > s.log) p->log.n--, *p->log.p[p->log.n].p = p->log.p[p->log.n].old;
  p->sc = s.sc, p->vis = s.vis;
}
static void ps_leave_implicit(PS *p, PsSave s) {
  ps_leave(p, s);
  if (p->a->sc.n == s.nsc + 1 && p->a->sy.n == s.nsy) p->a->sc.n--;
}

static u32 ps_sym(PS *p, u32 pos, u32 name, int kind, u32 type, u32 scope, u32 owner) {
  vpush(p->a->sy, ((CSym){.name = name, .kind = (u8)kind, .type = type, .tok = p->at[pos], .scope = scope,
                         .owner = owner, .node = NONE}));
  return p->a->sy.n - 1;
}
static u32 ps_merge(Ast *a, u32 old, u32 t, bool def) {
  const Type *o = &a->ty.p[old], *n = &a->ty.p[t];
  if (!old || !t) return old ? old : t;
  if (o->k == TY_FUNC && n->k == TY_FUNC && o->oldstyle != n->oldstyle) return o->oldstyle ? t : old;
  if (o->k == TY_ARRAY && n->k == TY_ARRAY && o->complete != n->complete) return o->complete ? old : t;
  return def ? t : old;
}
static u32 ps_declare(PS *p, u32 pos, int kind, u32 type, int link, u8 fl, bool def) {
  u32 name = ps_name(p, pos), s;
  PsName *nm = &p->nm[name];
  if (link && nm->ext) s = nm->ext - 1;
  else if (!link && nm->ord && PS_Y(nm->ord - 1).scope == p->vis && PS_Y(nm->ord - 1).kind == kind)
    s = nm->ord - 1;
  else {
    s = ps_sym(p, pos, name, kind, type, p->vis, link ? NONE : p->fn);
    PS_Y(s).link = (u8)link;
    if (link) nm->ext = s + 1;
  }
  CSym *y = &PS_Y(s);
  if (!p->vis && y->scope) y->scope = 0, y->tok = p->at[pos];
  if (link == LK_INTERNAL) y->link = LK_INTERNAL;
  y->type = ps_merge(p->a, y->type, type, def);
  y->flags |= fl | (def ? SF_DEFINED : 0);
  if (nm->ord != s + 1) ps_set(p, &nm->ord, s + 1);
  ps_bind(p, pos, s);
  return s;
}

static u32 ps_mslot(const PsPriv *v, u32 tag, u32 name) {
  u32 i = (u32)ps_mix(tag, name) & v->mmask;
  while (v->mh[i].sym && (v->mh[i].tag != tag || v->mh[i].name != name)) i = (i + 1) & v->mmask;
  return i;
}
static void ps_madd(PsPriv *v, u32 tag, u32 name, u32 sym) {
  u32 i = ps_mslot(v, tag, name);
  if (v->mh[i].sym) return;
  v->mh[i] = (PsMem){tag, name, sym + 1};
  if (++v->mn * 2 <= v->mmask) return;
  PsMem *o = v->mh;
  u32 m = v->mmask;
  v->mmask = m * 2 + 1, v->mh = xalloc(0, (v->mmask + 1) * sizeof *o);
  memset(v->mh, 0, (v->mmask + 1) * sizeof *o);
  for (u32 k = 0; k <= m; k++)
    if (o[k].sym) v->mh[ps_mslot(v, o[k].tag, o[k].name)] = o[k];
  free(o);
}
static void ps_anon(PS *p, u32 tag, u32 rec, int depth) {
  Type t = PS_TY(rec);
  for (u32 i = 0; ps_rec(t.k) && i < t.npar && depth < 64; i++) {
    u32 s = p->a->list.p[t.par + i];
    if (PS_Y(s).name) ps_madd(p->v, tag, PS_Y(s).name, s);
    else if (!PS_Y(s).bits) ps_anon(p, tag, PS_Y(s).type, depth + 1);
  }
}
static u32 ps_member(PS *p, u32 rec, u32 pos) {
  Type *t = &PS_TY(rec);
  u32 name = ps_name(p, pos), s = ps_rec(t->k) ? p->v->mh[ps_mslot(p->v, t->sym, name)].sym : 0;
  if (!s) return NONE;
  ps_bind(p, pos, s - 1);
  return s - 1;
}

static u32 ps_opqty(Ast *a, u32 id, u32 size, u32 align) {
  return ty_make(a, (Type){.k = TY_UNKNOWN, .n = id, .size = size, .align = align});
}
static u32 ps_dig(u8 c) {
  if (c >= '0' && c <= '9') return (u32)c - '0';
  return (c | 32) >= 'a' && (c | 32) <= 'f' ? (u32)(c | 32) - 'a' + 10 : 99;
}
static u32 ps_float_type(PS *p, const char *s) {
  static const struct {
    const char *s;
    u8 k;
  } t[] = {{"", TY_DOUBLE}, {"f", TY_FLOAT}, {"l", TY_LDOUBLE}, {"f16", TY_FLOAT16}, {"f32", TY_FLOAT},
           {"f64", TY_DOUBLE}, {"f32x", TY_DOUBLE}, {"f64x", TY_LDOUBLE}, {"d", TY_DOUBLE}};
  for (u32 i = 0; i < LEN(t); i++)
    if (!strcasecmp(s, t[i].s)) return t[i].k;
  if (!strcasecmp(s, "bf16")) return ps_opqty(p->a, K___bf16, 2, 2);
  if (!strcasecmp(s, "f128") || !strcasecmp(s, "q")) return ps_opqty(p->a, K__Float128, 16, 16);
  return 0;
}
static u32 ps_num(PS *p) {
  u32 s = ps_name(p, p->i), n = ilen(s), tb = p->at[p->i++], base = 10, i = 0, r;
  const char *z = istr(s);
  char t[128];
  if (n == 1) {
    r = ps_new(p, E_NUM, tb, TY_INT, 0, 0);
    return PS_N(r).v = ps_dig(*z) & 15, r;
  }
  if (memchr(z, '\'', n) && n < sizeof t) {
    u32 k = 0;
    for (u32 j = 0; j < n; j++)
      if (z[j] != '\'') t[k++] = z[j];
    t[k] = 0, z = t;
  }
  if (z[0] == '0') {
    if ((z[1] | 32) == 'x') base = 16, i = 2;
    else if ((z[1] | 32) == 'b') base = 2, i = 2;
    else base = 8;
  }
  u64 v = 0;
  for (u32 d; (d = ps_dig(z[i])) < MAX(base, 10); i++) v = v * base + d;
  const char *e = z + i;
  u32 ty = 0;
  bool fl = *e == '.' || (*e | 32) == (base == 16 ? 'p' : 'e');
  if (fl) {
    char *q;
    double f = strtod(z, &q);
    ty = ps_float_type(p, e = q);
    if (ty == TY_FLOAT) f = (double)strtof(z, 0);
    memcpy(&v, &f, 8);
  } else {
    bool un = false;
    u32 l = 0;
    for (; *e; e++) {
      if ((*e | 32) == 'u' && !un) un = true;
      else if ((*e | 32) == 'l' && l < 2) l++;
      else break;
    }
    const Abi *b = p->a->abi;
    const u8 sz[] = {b->sz_int, b->sz_long, b->sz_llong};
    for (u32 k = l; !*e && !ty && k < 3; k++) {
      u32 bits = sz[k] * 8u;
      if (!un && !(v >> (bits - 1))) ty = TY_INT + 2 * k;
      else if ((un || base != 10) && (bits >= 64 || !(v >> bits))) ty = TY_UINT + 2 * k;
    }
    if (!ty && !*e) ty = TY_ULLONG;
  }
  if (!ty || !PS_TY(ty).k) {
    u32 l = (u32)strlen(e);
    if (l && (strchr("ijIJ", e[l - 1]) || strchr("ijIJ", e[0])))
      ty = ty_make(p->a, (Type){.k = TY_COMPLEX,
                                .base = strpbrk(e, "fF") ? TY_FLOAT : fl ? TY_DOUBLE : TY_INT});
    return ps_new(p, E_OPAQUE, tb, ty, 0, 0);
  }
  r = ps_new(p, E_NUM, tb, ty, 0, 0);
  PS_N(r).v = v;
  return r;
}
static u32 ps_esc(const char **s, const char *e, bool *raw) {
  u8 c = (u8) * (*s)++;
  u32 v = 0, n = 0;
  *raw = true;
  switch (c) {
  case 'n': return 10;
  case 't': return 9;
  case 'r': return 13;
  case 'a': return 7;
  case 'b': return 8;
  case 'f': return 12;
  case 'v': return 11;
  case 'e': case 'E': return 27;
  case 'x':
    while (*s < e && (n = ps_dig((u8) **s)) < 16) v = v << 4 | n, (*s)++;
    return v;
  case 'u': case 'U':
    *raw = false;
    if (*s < e && **s == '{') {
      for (++*s; *s < e && (n = ps_dig((u8) **s)) < 16; ++*s) v = v << 4 | n;
      *s += *s < e;
      return v;
    }
    for (u32 k = c == 'u' ? 4 : 8; k-- && *s < e && (n = ps_dig((u8) **s)) < 16; ++*s) v = v << 4 | n;
    return v;
  }
  if (c < '0' || c > '7') return c;
  v = c - '0';
  for (int k = 0; k < 2 && *s < e && **s >= '0' && **s <= '7'; k++) v = v * 8 + (u32)(*(*s)++ - '0');
  return v;
}
static void ps_unit(PS *p, u32 v, u32 size) {
  char t[4];
  for (u32 k = 0; k < size; k++) t[p->a->abi->big_endian ? size - 1 - k : k] = (char)(v >> 8 * k);
  bput(&p->buf, t, size);
}
static void ps_point(PS *p, u32 c, u32 size) {
  if (size == 4) return ps_unit(p, c, 4);
  if (size == 2) {
    if (c > 0xffff) ps_unit(p, 0xd800 + ((c - 0x10000) >> 10 & 1023), 2), c = 0xdc00 + ((c - 0x10000) & 1023);
    return ps_unit(p, c, 2);
  }
  char t[4];
  u32 n = c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4;
  for (u32 k = n - 1; k; k--, c >>= 6) t[k] = (char)(0x80 | (c & 63));
  t[0] = (char)(n == 1 ? c : (0xf00u >> n & 0xff) | c);
  bput(&p->buf, t, n);
}
static u32 ps_prefix(const char *s, char *k) {
  *k = 0;
  if (*s == 'u' && s[1] == '8') return *k = '8', 2;
  if (*s == 'u' || *s == 'U' || *s == 'L') return *k = *s, 1;
  return 0;
}
static u32 ps_elem(const PS *p, char k) {
  const Abi *b = p->a->abi;
  if (k == 'u' || (k == 'L' && b->sz_wchar == 2)) return TY_USHORT;
  return k == 'U' ? TY_UINT : k == 'L' ? b->wchar_signed ? TY_INT : TY_UINT : TY_CHAR;
}
static void ps_text(PS *p, u32 str, u32 size) {
  char k;
  const char *s = istr(str), *e = s + ilen(str);
  bool raw;
  s += ps_prefix(s, &k);
  if (*s == 'R' && s[1] == '"') {
    const char *o = memchr(s, '(', (size_t)(e - s));
    size_t d = o ? (size_t)(o - s) : 0;
    if (!o || (size_t)(e - o) < d + 1) return;
    if (size == 1) return bput(&p->buf, o + 1, (size_t)(e - o) - d - 1);
    for (o++; o < e - d; o++) ps_unit(p, (u8)*o, size);
    return;
  }
  if (e - s < 2) return;
  s++, e--;
  if (!memchr(s, '\\', (size_t)(e - s)) && size == 1) return bput(&p->buf, s, (size_t)(e - s));
  while (s < e) {
    u8 c = (u8)*s++;
    if (c == '\\' && s < e) {
      u32 v = ps_esc(&s, e, &raw);
      if (raw) ps_unit(p, v, size);
      else ps_point(p, v, size);
    } else if (c < 0xc0 || size == 1) ps_unit(p, c, size);
    else {
      u32 n = c >= 0xf0 ? 3 : c >= 0xe0 ? 2 : 1, v = c & (0x3fu >> n);
      for (; n-- && s < e; s++) v = v << 6 | ((u8)*s & 63);
      ps_point(p, v, size);
    }
  }
}
static u32 ps_str(PS *p) {
  u32 b = p->i, el = TY_CHAR;
  char k;
  for (; PS_T == PS_STR; p->i++)
    if (ps_prefix(istr(ps_name(p, p->i)), &k) && ps_elem(p, k) != TY_CHAR) el = ps_elem(p, k);
  u32 size = (u32)PS_TY(el).size;
  p->buf.n = 0;
  for (u32 i = b; i < p->i; i++) ps_text(p, ps_name(p, i), size);
  ps_unit(p, 0, size);
  u32 t = ty_make(p->a, (Type){.k = TY_ARRAY, .base = el, .n = p->buf.n / size});
  u32 r = ps_new(p, E_STR, p->at[b], t, cf_intern(p->buf.p, p->buf.n), 0);
  return PS_N(r).v = p->buf.n, r;
}
static u32 ps_chr(PS *p) {
  char k;
  const char *s = istr(ps_name(p, p->i));
  u32 el = (ps_prefix(s, &k), ps_elem(p, k)), size = (u32)PS_TY(el).size, tb = p->at[p->i], v = 0;
  p->buf.n = 0;
  ps_text(p, ps_name(p, p->i++), size);
  const u8 *u = (const u8 *)p->buf.p;
  u32 n = p->buf.n;
  if (size == 1)
    for (u32 i = 0; i < n; i++) v = v << 8 | u[i];
  else if (n >= size)
    for (u32 i = 0; i < size; i++) v = v << 8 | u[n - size + (p->a->abi->big_endian ? i : size - 1 - i)];
  u32 t = k == '8' ? TY_UCHAR : size > 1 ? el : TY_INT;
  u32 r = ps_new(p, E_NUM, tb, t, 0, 0);
  PS_N(r).v = ps_cut(p->a, size > 1 || n > 1 ? t : k == '8' ? TY_UCHAR : TY_CHAR, v);
  return r;
}
static u32 ps_assign(PS *p);
static u32 ps_expr(PS *p);
static u32 ps_cond(PS *p);
static u32 ps_unary(PS *p);
static u32 ps_block(PS *p, bool scope);
static u32 ps_init(PS *p, u32 t);
static u32 ps_initializer(PS *p, u32 t);
static u32 ps_typename(PS *p);
static u32 ps_decl(PS *p, bool file);
static bool ps_tystart(const PS *p, u32 i);
enum { CX_FILE, CX_BLOCK, CX_MEMBER, CX_PARAM, CX_TYPE };
static bool ps_spec(PS *p, PsSpec *s, int cx);

static u32 ps_word(const PS *p, u32 i) {
  const PsName *n = &p->nm[p->tk[i] == PS_ID ? ps_name(p, i) : 0];
  return n->ord ? 0 : n->w;
}
static void ps_attr1(PS *p, PsAt *at) {
  u32 b = p->i++, k = p->nm[ps_name(p, b)].at, open = p->i, m = p->mate[open];
  at->mark |= cf_mark(ps_name(p, b));
  i64 v = 0;
  bool args = PS_T == P_LP;
  switch (k) {
  case AT_ALIGNED: case AT_VEC: case AT_EXTVEC:
    if (args) {
      p->i++;
      if (!cf_const(p->a, ps_assign(p), &v) || v < 0 || v > 1 << 28) v = 0;
    } else v = k == AT_ALIGNED ? 16 : 0;
    if (k == AT_ALIGNED) at->align = MAX(at->align, (u32)v);
    else at->vec = (u32)v, at->vk = k == AT_EXTVEC;
    break;
  case AT_PACKED: at->packed = 1; break;
  case AT_MODE: at->mode = args ? ps_name(p, open + 1) : 0; break;
  case AT_ALIAS: at->pin = 1; break;
  case AT_SECTION: at->pin = 1; break;
  case AT_OVL: at->ovl = 1; break;
  case AT_CLEANUP: at->fl |= SF_CLEANUP;
    __attribute__((fallthrough));
  case AT_EXPR:
    if (args)
      for (p->i++; p->i < m; p->i++) {
        ps_assign(p);
        if (PS_T != P_COMMA) break;
      }
    break;
  case AT_COUNTED:
    for (u32 i = open + 1; args && i < m; i++)
      if (p->tk[i] == PS_ID) vpush(p->pend, i);
    break;
  case AT_NORETURN: at->fl |= SF_NORETURN; break;
  case AT_NOINLINE: at->fl |= SF_NOINLINE; break;
  case AT_INLINE: at->fl |= SF_INLINED; break;
  case AT_WEAK: at->fl |= SF_WEAK; break;
  }
  if (!args) return;
  if (m) p->i = m + 1;
  else if (p->i == open) p->i++;
}
static bool ps_isattr(const PS *p, u32 i) {
  return ps_cls[p->tk[i]] == CL_ATTR || (p->tk[i] == P_LB && p->tk[i + 1] == P_LB) ||
         ps_word(p, i) == W_ALIGNAS;
}
static void ps_attrs(PS *p, PsAt *at) {
  while (ps_isattr(p, p->i)) {
    u32 c = PS_T, open = p->i + (c != P_LB), in = open;
    if (p->tk[open] != P_LP && c != P_LB) {
      p->i++;
      continue;
    }
    p->i = open + 1;
    if (c == K__Alignas || c == PS_ID) {
      i64 v = 0;
      if (ps_tystart(p, p->i)) {
        u32 t = ps_type(p, ps_typename(p));
        v = PS_TY(t).align;
      } else if (!cf_const(p->a, ps_assign(p), &v) || v < 0 || v > 1 << 28) v = 0;
      at->align = MAX(at->align, (u32)v);
    } else {
      if (c != K___declspec && (PS_T == P_LP || PS_T == P_LB)) in = p->i++;
      while (PS_T && PS_T != P_RP && PS_T != P_RB) {
        if (PS_T == PS_ID || is_kw(PS_T)) {
          if (PS_T1 == P_DCOLON) p->i += 2;
          else if (PS_T1 == P_COLON && p->tk[p->i + 2] == P_COLON) p->i += 3;
          else ps_attr1(p, at);
        } else ps_skip1(p);
      }
      if (in != open) ps_close(p, in);
    }
    ps_close(p, open);
  }
}
static bool ps_annot(const PS *p, u32 i) {
  const char *s = istr(ps_name(p, i));
  if (p->nm[ps_name(p, i)].ord) return false;
  if (s[0] == '_' && s[1] == '_') return true;
  for (; *s; s++)
    if (islower((u8)*s)) return false;
  return true;
}
static void ps_tail(PS *p, PsAt *at, bool kr) {
  for (;;) {
    u32 c = PS_T;
    if (c == K_asm || c == K___asm || c == K___asm__) {
      p->i++;
      at->pin |= 2;
      if (PS_T == P_LP) ps_skip1(p);
    } else if (ps_isattr(p, p->i)) ps_attrs(p, at);
    else if (c == PS_ID && !kr) {
      u32 b = p->i++;
      if (PS_T == P_LP) ps_skip1(p);
      if (!ps_word(p, b)) ps_bad(p, b);
    } else return;
  }
}

static u32 ps_mode(PS *p, u32 t, const char *s) {
  const Abi *b = p->a->abi;
  bool un = ty_int(p->a, t) && !ty_signed(p->a, t);
  u32 n = 0;
  while (*s == '_') s++;
  if (*s == 'V') {
    while (*++s >= '0' && *s <= '9') n = n * 10 + (u32)(*s - '0');
    return n > 0 && n < 4096 ? ty_make(p->a, (Type){.k = TY_VECTOR, .base = ps_mode(p, t, s), .n = n}) : t;
  }
  if (s[1] == 'C') {
    char f[3] = {*s, 'F', 0};
    return ty_make(p->a, (Type){.k = TY_COMPLEX, .base = ps_mode(p, t, f)});
  }
  if (s[1] == 'F')
    switch (*s) {
    case 'H': return TY_FLOAT16;
    case 'S': return TY_FLOAT;
    case 'D': return TY_DOUBLE;
    case 'T': if (ps_x86(b)) return ps_opqty(p->a, K__Float128, 16, 16);
      __attribute__((fallthrough));
    case 'X': return TY_LDOUBLE;
    }
  if (s[1] == 'I') n = *s == 'Q' ? 1 : *s == 'H' ? 2 : *s == 'S' ? 4 : *s == 'D' ? 8 : *s == 'T' ? 16 : 0;
  else if (!strncmp(s, "byte", 4)) n = 1;
  else if (!strncmp(s, "word", 4) || !strncmp(s, "pointer", 7) || strstr(s, "word")) n = b->sz_ptr;
  u32 k = n == 1 ? TY_SCHAR : n == b->sz_short ? TY_SHORT : n == b->sz_int ? TY_INT : n == b->sz_long
          ? TY_LONG : n == b->sz_llong ? TY_LLONG : n == 16 ? TY_INT128 : 0;
  return k ? k + un : t;
}
static u32 ps_apply(PS *p, u32 t, const PsAt *at) {
  Type c = PS_TY(t);
  if (!at->vec && !at->mode) return t;
  if (c.k == TY_PTR || c.k == TY_ARRAY || c.k == TY_FUNC) {
    c.base = ps_apply(p, c.base, at);
    if (c.k == TY_ARRAY) c.align = 0;
    return ty_make(p->a, c);
  }
  if (at->mode) t = ty_qual(p->a, ps_mode(p, t, istr(at->mode)), c.q);
  u32 e = ty_unq(p->a, t);
  u64 es = PS_TY(e).size;
  if (!at->vec || !es || !PS_TY(e).k) return t;
  u64 n = at->vk ? at->vec : at->vec / es;
  return n ? ty_make(p->a, (Type){.k = TY_VECTOR, .q = c.q, .base = e, .n = n}) : 0;
}
static u32 ps_aligned(PS *p, u32 t, u32 al) {
  Type c = PS_TY(t);
  if (!al || !t || c.k == TY_FUNC) return t;
  c.align = al;
  return ty_make(p->a, c);
}

static u32 ps_tag(PS *p, u32 pos, u32 kw, int kind, bool def) {
  u32 s = 0, name = pos == NONE ? 0 : ps_name(p, pos);
  if (name && (s = p->nm[name].tag)) {
    const CSym *y = &PS_Y(s - 1);
    if ((def && y->scope != p->vis) || PS_TY(y->type).k != kind) s = 0;
  }
  if (!s) {
    s = ps_sym(p, pos == NONE ? kw : pos, name, SY_TAG, 0, p->vis, p->fn) + 1;
    u32 t = ty_make(p->a, (Type){.k = (u8)kind, .sym = s - 1, .base = kind == TY_ENUM ? TY_UINT : 0});
    PS_Y(s - 1).type = t;
    if (name) ps_set(p, &p->nm[name].tag, s);
  }
  if (name) ps_bind(p, pos, s - 1);
  return s - 1;
}
static u32 ps_tag_name(PS *p) {
  if (PS_T != PS_ID) return NONE;
  if (PS_T1 == PS_ID && (p->tk[p->i + 2] == P_LC || ps_annot(p, p->i)) && !p->nm[ps_name(p, p->i)].tag)
    p->i++;
  return p->i++;
}
static u32 ps_packat(const PS *p, u32 pos) {
  u32 lo = 0, hi = p->pack.n;
  while (lo < hi) {
    u32 m = (lo + hi) / 2;
    if (p->pack.p[m].pos <= pos) lo = m + 1;
    else hi = m;
  }
  return lo ? p->pack.p[lo - 1].val : 0;
}
static void ps_layout(PS *p, u32 tag, bool un, u32 mark, const PsAt *at, u32 pack) {
  const Abi *b = p->a->abi;
  bool aapcs = !b->char_signed && b->sz_ptr == 8, known = true;
  u64 pos = 0, end = 0;
  u32 al = 1, lp = p->a->list.n;
  for (u32 i = mark; i < p->tmp.n; i += 2) {
    CSym *y = &PS_Y(p->tmp.p[i]);
    Type t = PS_TY(y->type);
    u32 ex = p->tmp.p[i + 1] & ~(1u << 31), ma = MAX(t.align, 1u);
    bool pk = at->packed || p->tmp.p[i + 1] >> 31;
    bool flex = t.k == TY_ARRAY && t.n == ~0ull;
    if (!t.complete && !flex) known = false;
    if (flex && !PS_TY(t.base).complete) known = false;
    vpush(p->a->list, p->tmp.p[i]);
    if (y->bits) {
      u32 w = y->bits - 1;
      u64 o = un ? 0 : pos, s = t.size * 8;
      if (!w) {
        if (!un) o = (o + ma * 8 - 1) / (ma * 8) * (ma * 8);
      } else {
        if (pk) ma = 1;
        if (pack) ma = MIN(ma, pack);
        if (!pk && !pack && o % (ma * 8) + w > s) o = (o + ma * 8 - 1) / (ma * 8) * (ma * 8);
      }
      if (ex) {
        ex = pack ? MIN(ex, pack) : ex;
        o = (o + ex * 8ull - 1) / (ex * 8ull) * (ex * 8ull), ma = MAX(ma, ex);
      }
      y->off = o, pos = o + w;
      if (y->name || aapcs) al = MAX(al, ma);
    } else {
      if (pk) ma = 1;
      ma = MAX(ma, ex);
      if (pack) ma = MIN(ma, pack);
      u64 o = un ? 0 : (pos + ma * 8ull - 1) / (ma * 8ull) * (ma * 8ull);
      y->off = o, pos = o + t.size * 8;
      al = MAX(al, ma);
    }
    end = MAX(end, pos);
  }
  al = MAX(al, at->align);
  end = (end + 7) / 8;
  Type f = {.align = al, .size = (end + al - 1) / al * al,
            .complete = known, .par = lp, .npar = p->a->list.n - lp};
  if (!known) f.size = 0;
  ps_complete(p->a, tag, &f);
}
static u32 ps_declr(PS *p, u32 t, int mode, PsDecl *d, PsAt *at);
static void ps_members(PS *p, u32 tag, bool redef) {
  PsSpec s;
  u32 b = p->i;
  if (PS_T == P_SEMI) {
    p->i++;
    return;
  }
  if (PS_T == K__Static_assert || ps_word(p, p->i) == W_SASSERT) {
    p->i++;
    u32 open = p->i;
    if (PS_T == P_LP) p->i++, ps_assign(p), p->i = MAX(p->i, p->mate[open]), ps_close(p, open);
    return;
  }
  if (!ps_spec(p, &s, CX_MEMBER)) {
    ps_sync(p, false);
    ps_bad(p, b);
    return;
  }
  for (;;) {
    PsDecl d = {.name = NONE, .type = s.t};
    PsAt at = s.at;
    u32 bits = 0;
    if (PS_T != P_SEMI && PS_T != P_COLON) d.type = ps_declr(p, s.t, 0, &d, &at);
    else if (PS_T == P_SEMI) {
      Type t = PS_TY(s.t);
      if (!s.tag || !ps_rec(t.k) || PS_Y(t.sym).name) break;
    }
    if (PS_T == P_COLON) {
      i64 w = 0;
      p->i++;
      if (!cf_const(p->a, ps_cond(p), &w) || w < 0 || w > 1 << 24) w = 0;
      bits = (u32)w + 1;
    }
    ps_tail(p, &at, false);
    u32 ty = ps_apply(p, d.type, &at), name = d.name == NONE ? 0 : ps_name(p, d.name);
    u32 old = name ? p->v->mh[ps_mslot(p->v, tag, name)].sym : 0;
    if (redef && old) ps_bind(p, d.name, old - 1);
    else if (!redef) {
      u32 sym = ps_sym(p, name ? d.name : b, name, SY_MEMBER, ty, p->sc, tag);
      PS_Y(sym).bits = bits;
      if (at.pin) PS_Y(sym).flags |= SF_PIN;
      if (name) ps_madd(p->v, tag, name, sym), ps_bind(p, d.name, sym);
      else if (!bits) ps_anon(p, tag, ty, 0);
      if (name || bits || ps_rec(PS_TY(ty).k)) {
        vpush(p->tmp, sym);
        vpush(p->tmp, at.align | (u32)at.packed << 31);
      }
    }
    if (PS_T != P_COMMA) break;
    p->i++;
    ps_attrs(p, &s.at);
  }
  if (PS_T == P_SEMI) p->i++;
  else if (PS_T != P_RC) b = p->i, ps_sync(p, false), ps_bad(p, b);
}
static u32 ps_record(PS *p) {
  u32 kw = p->i++, kind = p->tk[kw] == K_struct ? TY_STRUCT : TY_UNION, open;
  PsAt at = {0};
  ps_attrs(p, &at);
  u32 pos = ps_tag_name(p);
  ps_attrs(p, &at);
  u32 tag = ps_tag(p, pos, kw, (int)kind, PS_T == P_LC || (PS_T == P_SEMI && pos != NONE));
  if (PS_T != P_LC) return PS_Y(tag).type;
  bool redef = PS_Y(tag).flags & SF_DEFINED;
  u32 mark = p->tmp.n, pend = p->pend.n, pack = ps_packat(p, open = p->i);
  PsSave sv = ps_enter(p, SC_REC);
  p->i++;
  while (PS_T && PS_T != P_RC) {
    u32 b = p->i;
    ps_members(p, tag, redef);
    if (p->i == b) ps_bad(p, b), ps_skip1(p);
  }
  ps_close(p, open);
  ps_leave(p, sv);
  if (ps_isattr(p, p->i)) ps_attrs(p, &at);
  u32 t = PS_Y(tag).type;
  if (!redef) ps_layout(p, tag, kind == TY_UNION, mark, &at, pack);
  for (u32 i = pend; i < p->pend.n; i++) ps_member(p, t, p->pend.p[i]);
  p->pend.n = pend, p->tmp.n = mark;
  return t;
}
static u32 ps_enum(PS *p) {
  u32 kw = p->i++, fixed = 0;
  PsAt at = {0};
  PsSpec s;
  ps_attrs(p, &at);
  u32 pos = ps_tag_name(p);
  if (PS_T == P_COLON && ps_tystart(p, p->i + 1)) {
    p->i++;
    if (ps_spec(p, &s, CX_TYPE)) fixed = ty_unq(p->a, s.t);
  }
  u32 tag = ps_tag(p, pos, kw, TY_ENUM, PS_T == P_LC || (PS_T == P_SEMI && pos != NONE));
  u32 et = PS_Y(tag).type, open = p->i, mark = p->tmp.n;
  bool neg = false, known = true, big = false;
  u64 v = 0, max = 0, min = 0;
  if (PS_T == P_LC) {
    p->i++;
    while (PS_T == PS_ID) {
      u32 id = p->i++;
      PsAt ea = {0};
      ps_attrs(p, &ea);
      if (PS_T == P_ASSIGN) {
        p->i++;
        u32 e = ps_cond(p);
        i64 c;
        known = cf_const(p->a, e, &c);
        v = known ? (u64)c : 0, big = known && c < 0 && !ty_signed(p->a, PS_N(e).type);
      }
      u32 y = ps_declare(p, id, SY_ENUMCONST, known ? TY_INT : 0, LK_NONE, SF_DEFINED, false);
      PS_Y(y).off = v;
      vpush(p->tmp, y);
      if ((i64)v < 0 && !big) neg = true, min = MAX(min, ~v);
      else max = MAX(max, v);
      if (++v >> 63 && !neg) big = true;
      if (PS_T != P_COMMA) break;
      p->i++;
    }
    ps_close(p, open);
    ps_attrs(p, &at);
  } else if (!fixed) return et;
  u32 base = fixed;
  const u8 ks[] = {TY_SCHAR, TY_SHORT, TY_INT, TY_LONG, TY_LLONG};
  for (u32 i = at.packed ? 0 : 2; !base && i < LEN(ks); i++) {
    u32 bits = (u32)PS_TY(ks[i]).size * 8 - neg;
    if ((bits >= 64 || !(max >> bits)) && !(min >> (PS_TY(ks[i]).size * 8 - 1))) base = ks[i] + !neg;
  }
  if (!base) base = TY_LLONG;
  Type f = PS_TY(base);
  if (!(PS_Y(tag).flags & SF_DEFINED))
    ps_complete(p->a, tag, &(Type){.base = base, .size = f.size, .align = MAX(f.align, at.align),
                                   .complete = f.complete});
  if (open >= p->i) PS_Y(tag).flags &= (u8)~SF_DEFINED;
  for (u32 i = mark; i < p->tmp.n; i++) {
    CSym *y = &PS_Y(p->tmp.p[i]);
    i64 c = (i64)y->off;
    if (y->type && fixed) y->type = et;
    else if (y->type && (c > INT32_MAX || c < INT32_MIN || (c < 0 && !neg))) y->type = base;
  }
  p->tmp.n = mark;
  return et;
}

static u32 ps_valist(PS *p) {
  const Abi *b = p->a->abi;
  if (b->sz_ptr == 8 && ps_x86(b))
    return ty_make(p->a, (Type){.k = TY_ARRAY, .base = ps_opqty(p->a, K___builtin_va_list, 24, 8), .n = 1});
  if (b->sz_ptr == 8 && b->sz_ldouble == 16) return ps_opqty(p->a, K___builtin_va_list, 32, 8);
  return ty_ptr(p->a, TY_CHAR);
}
static u32 ps_bitint(PS *p, bool un) {
  u32 open = p->i;
  i64 v = 0;
  if (PS_T != P_LP) return 0;
  p->i++;
  bool ok = cf_const(p->a, ps_assign(p), &v) && v > 0 && v < 1 << 23;
  ps_close(p, open);
  if (!ok) return 0;
  u32 al = v <= 8 ? 1 : v <= 16 ? 2 : v <= 32 ? 4 : v <= 64 || ps_x86(p->a->abi) ? 8 : 16;
  return ps_opqty(p->a, S_FIXED + (u32)v * 2 + un, ((u32)v + al * 8 - 1) / (al * 8) * al, al);
}
static u32 ps_neon(PS *p, u32 i) {
  static const struct {
    const char *s;
    u8 k[4];
  } t[] = {{"Int", {TY_SCHAR, TY_SHORT, TY_INT, TY_LONG}},
           {"Uint", {TY_UCHAR, TY_USHORT, TY_UINT, TY_ULONG}},
           {"Poly", {TY_UCHAR, TY_USHORT, 0, TY_ULONG}},
           {"Float", {0, TY_FLOAT16, TY_FLOAT, TY_DOUBLE}}};
  const char *s = istr(ps_name(p, i));
  if (s[0] != '_' || s[1] != '_' || !isupper((u8)s[2])) return 0;
  for (u32 j = 0; j < LEN(t); j++) {
    size_t l = strlen(t[j].s);
    char *e;
    if (strncmp(s + 2, t[j].s, l) || !isdigit((u8)s[2 + l])) continue;
    unsigned long b = strtoul(s + 2 + l, &e, 10), n;
    if (*e != 'x' || !isdigit((u8)e[1])) return 0;
    n = strtoul(e + 1, &e, 10);
    u32 k = b == 8 ? t[j].k[0] : b == 16 ? t[j].k[1] : b == 32 ? t[j].k[2] : b == 64 ? t[j].k[3] : 0;
    if (!k || !n || n > 64 || strcmp(e, "_t")) return 0;
    return ty_make(p->a, (Type){.k = TY_VECTOR, .base = k, .n = n});
  }
  return 0;
}
static u32 ps_flt(PS *p, u32 c) {
  if (c == K__Float128 || c == K___float128) return ps_opqty(p->a, K__Float128, 16, 16);
  return c == K___bf16 ? ps_opqty(p->a, c, 2, 2) : ps_arg[c];
}
static bool ps_typedef(const PS *p, u32 i) {
  u32 s = p->nm[ps_name(p, i)].ord;
  return s && p->a->sy.p[s - 1].kind == SY_TYPEDEF;
}
static bool ps_tystart(const PS *p, u32 i) {
  for (; p->tk[i] == K___extension__; i++) {}
  u32 c = p->tk[i];
  if (c != PS_ID) return ps_cls[c];
  const PsName *n = &p->nm[ps_name(p, i)];
  if (n->ord) return p->a->sy.p[n->ord - 1].kind == SY_TYPEDEF;
  switch (n->w) {
  case W_BOOL: case W_UNQUAL: case W_CONSTEXPR: case W_THREAD: case W_ALIGNAS: case W_OPQ: case W_LD80:
  case W_NOP: case W_CPLX: return true;
  }
  return false;
}
enum { G_TYPE, G_ANNOT, G_NAME };
static int ps_guess(const PS *p, int cx, bool any) {
  u32 i = p->i + 1, c = p->tk[i];
  if (c == P_LP) {
    u32 e = p->mate[i], k = p->tk[i + 1];
    if (cx == CX_PARAM || cx == CX_TYPE || k == P_STAR || k == P_XOR) return G_TYPE;
    if (any || !e) return G_NAME;
    if (p->tk[e + 1] == P_LC) return G_NAME;
    if (ps_tystart(p, e + 1) || (p->tk[e + 1] == PS_ID && cx == CX_FILE)) {
      for (i = e + 1; p->tk[i] && p->tk[i] != P_LC;) i++;
      return p->tk[i] == P_LC && p->tk[i - 1] == P_SEMI ? G_NAME : G_ANNOT;
    }
    return cx == CX_FILE ? G_ANNOT : G_TYPE;
  }
  while (ps_cls[c] == CL_QUAL || ps_cls[c] == CL_NOP || ps_cls[c] == CL_ATTR) {
    i++;
    if (ps_cls[c] == CL_ATTR && p->mate[i]) i = p->mate[i] + 1;
    c = p->tk[i];
  }
  if (ps_tystart(p, i))
    return c != PS_ID || p->tk[i + 1] == PS_ID || p->tk[i + 1] == P_STAR ? G_ANNOT : G_TYPE;
  if (c == PS_ID) return p->tk[i + 1] == PS_ID || p->tk[i + 1] == P_STAR ? G_ANNOT : G_TYPE;
  if (cx == CX_PARAM || cx == CX_TYPE || cx == CX_MEMBER || c == P_STAR || c == P_XOR) return G_TYPE;
  return G_NAME;
}
static u32 ps_typeof(PS *p, bool unq) {
  u32 open = ++p->i, t;
  if (PS_T != P_LP) return 0;
  p->i++;
  if (ps_tystart(p, p->i)) t = ps_type(p, ps_typename(p));
  else t = ps_type(p, ps_expr(p));
  ps_close(p, open);
  return unq ? ty_unq(p->a, t) : t;
}
static bool ps_spec(PS *p, PsSpec *s, int cx) {
  u32 b = p->i, base = 0, q = 0, nl = 0, sg = 0;
  bool seen = false, sh = false, cplx = false, any = false, au = false, in = false;
  *s = (PsSpec){0};
  if (ps_deep(p)) return false;
  p->depth++;
  for (;; any = true) {
    u32 c = PS_T;
    switch (ps_cls[c]) {
    case CL_QUAL:
      if (c == K__Atomic && PS_T1 == P_LP) {
        if (seen) goto done;
        base = ty_qual(p->a, ps_typeof(p, false), Q_ATOMIC), seen = true;
        continue;
      }
      q |= ps_arg[c];
      break;
    case CL_NOP: break;
    case CL_STO:
      s->fl |= ps_arg[c];
      if (c == K_static || c == K_extern || c == K_register) s->sto = (u8)c;
      break;
    case CL_TD: s->td = true, s->sto = K_typedef; break;
    case CL_AUTO: au = true, s->sto = K_auto; break;
    case CL_AT: s->autot = seen = true; break;
    case CL_INT: in = seen = true; break;
    case CL_BASE: base = ps_arg[c], seen = true; break;
    case CL_LONG: nl++, seen = true; break;
    case CL_SHORT: sh = seen = true; break;
    case CL_SIGN: sg = ps_arg[c], seen = true; break;
    case CL_CPLX: cplx = seen = true; break;
    case CL_FLT:
      if (base || (seen && !cplx && !sg)) goto done;
      if (p->nm[ps_name(p, p->i)].ord) {
        u32 y = p->nm[ps_name(p, p->i)].ord - 1;
        ps_bind(p, p->i, y), base = PS_Y(y).type;
      } else base = ps_flt(p, c);
      seen = true;
      break;
    case CL_ATTR: ps_attrs(p, &s->at); continue;
    case CL_TAG:
      if (seen) goto done;
      base = c == K_enum ? ps_enum(p) : ps_record(p), seen = s->tag = true;
      continue;
    case CL_TYPEOF:
      if (seen) goto done;
      base = ps_typeof(p, false), seen = true;
      continue;
    case CL_VAL: base = ps_valist(p), seen = true; break;
    case CL_BIT: p->i++, base = ps_bitint(p, sg == 2), seen = true; continue;
    default: {
      if (c == P_LB && PS_T1 == P_LB) {
        ps_attrs(p, &s->at);
        continue;
      }
      if (c != PS_ID) goto done;
      u32 name = ps_name(p, p->i), y = p->nm[name].ord;
      if (y) {
        if (seen || PS_Y(y - 1).kind != SY_TYPEDEF) goto done;
        ps_bind(p, p->i, y - 1);
        base = PS_Y(y - 1).type, seen = true;
        break;
      }
      switch (p->nm[name].w) {
      case W_BOOL: if (seen) goto done; base = TY_BOOL, seen = true, p->i++; continue;
      case W_THREAD: s->fl |= SF_THREAD, p->i++; continue;
      case W_CONSTEXPR: q |= Q_CONST, p->i++; continue;
      case W_ALIGNAS: if (PS_T1 != P_LP) goto done; ps_attrs(p, &s->at); continue;
      case W_UNQUAL: if (seen) goto done; base = ps_typeof(p, true), seen = true; continue;
      case W_NOP: p->i++; continue;
      case W_NOPCALL: p->i++; if (PS_T == P_LP) ps_skip1(p); continue;
      case W_CPLX: cplx = seen = true, p->i++; continue;
      case W_LD80: if (seen) goto done; base = TY_LDOUBLE, seen = true, p->i++; continue;
      case W_OPQ:
        if (seen) goto done;
        for (u32 i = 0; i < LEN(ps_words); i++)
          if (ps_word_id[i] == name) base = ps_opqty(p->a, i + 1, ps_words[i].size, ps_words[i].size);
        seen = true, p->i++;
        continue;
      }
      if (seen) {
        if ((PS_T1 != PS_ID && PS_T1 != P_STAR) || !ps_annot(p, p->i)) goto done;
        break;
      }
      if ((base = ps_neon(p, p->i))) {
        seen = true;
        break;
      }
      if (au && PS_T1 == P_ASSIGN) goto done;
      int g = ps_guess(p, cx, any);
      if (g == G_NAME) goto done;
      if (g == G_TYPE) seen = true;
      else if (PS_T1 == P_LP) p->i++, ps_skip1(p), p->i--;
      ps_bad(p, p->i);
    }
    }
    p->i++;
  }
done:
  p->depth--;
  if (au && !seen && PS_T == PS_ID && PS_T1 == P_ASSIGN) s->autot = seen = true;
  if (!seen && !any && !(cx == CX_FILE && PS_T == PS_ID)) {
    p->i = b;
    return false;
  }
  if (sh) base = sg == 2 ? TY_USHORT : TY_SHORT;
  else if (nl && base == TY_DOUBLE) base = TY_LDOUBLE;
  else if (nl) base = (nl > 1 ? TY_LLONG : TY_LONG) + (sg == 2);
  else if (base == TY_CHAR && sg) base = TY_CHAR + sg;
  else if (base == TY_INT128 && sg == 2) base = TY_UINT128;
  else if (!base && cplx && !sg) base = TY_DOUBLE;
  else if (!base && !s->autot && (sg || in || !seen)) base = sg == 2 ? TY_UINT : TY_INT;
  if (cplx && base) base = ty_make(p->a, (Type){.k = TY_COMPLEX, .base = base});
  s->t = ps_apply(p, ty_qual(p->a, base, q), &s->at);
  s->at.vec = s->at.mode = 0;
  return true;
}

static bool ps_krlist(const PS *p, u32 i) {
  u32 e = p->mate[i];
  if (!e || e == i + 1) return false;
  for (u32 k = i + 1; k < e; k++)
    if (p->tk[k] != ((k - i) & 1 ? PS_ID : P_COMMA) || ((k - i) & 1 && ps_typedef(p, k))) return false;
  if (p->tk[e + 1] == PS_ID && !ps_typedef(p, e + 1) && p->tk[e + 2] != PS_ID &&
      p->tk[e + 2] != P_STAR)
    return false;
  u32 c = p->tk[e + 1];
  return p->tk[e - 1] == PS_ID && (c == P_LC || c == PS_ID || (ps_cls[c] != CL_ATTR && ps_tystart(p, e + 1)));
}
static u32 ps_adjust(PS *p, u32 t) {
  u8 k = PS_TY(t).k;
  return k == TY_ARRAY || k == TY_FUNC ? ty_decay(p->a, t) : t;
}
static void ps_param(PS *p, bool nodes, PsL *l) {
  u32 b = p->i, sym = NONE, ty = 0;
  PsSpec s;
  PsL sv = p->vla;
  p->vla = (PsL){0};
  if (ps_spec(p, &s, CX_PARAM)) {
    PsDecl d;
    PsAt at = s.at;
    ty = ps_declr(p, s.t, 1, &d, &at);
    ps_tail(p, &at, false);
    ty = ps_adjust(p, ps_apply(p, ty, &at));
    if (d.name != NONE) {
      sym = ps_declare(p, d.name, SY_PARAM, ty, LK_NONE, s.fl, true);
      PS_Y(sym).storage = s.sto;
    }
  }
  if (!ps_stop[PS_T] || p->i == b) {
    u32 k = p->i;
    while (!ps_stop[PS_T]) ps_skip1(p);
    ps_bad(p, k);
  }
  vpush(p->tmp, ty_unq(p->a, ty));
  if (nodes) {
    u32 n = ps_new(p, N_PARAM, p->at[b], ty, 0, p->vla.head);
    PS_N(n).sym = sym;
    ps_add(p, l, n);
  }
  p->vla = sv;
}
static void ps_params(PS *p, PsDecl *d, Type *f) {
  u32 open = p->i, mark = p->tmp.n, e = p->mate[open], slo = p->a->sy.n, after = p->tk[e + 1];
  bool nodes = d && after != P_SEMI && after != P_COMMA && after != P_RP;
  bool kr = d && ps_krlist(p, open);
  PsL l = {0};
  PsSave sv = ps_enter(p, SC_PROTO);
  u32 sc = p->sc;
  p->i++;
  if (PS_T == P_RP) f->oldstyle = 1;
  else if (PS_T == K_void && PS_T1 == P_RP) p->i++;
  else if (kr) {
    f->oldstyle = 1;
    for (; PS_T == PS_ID; p->i += PS_T == P_COMMA) {
      u32 y = ps_declare(p, p->i, SY_PARAM, TY_INT, LK_NONE, 0, true);
      p->i++;
      u32 n = ps_new(p, N_PARAM, p->at[p->i - 1], TY_INT, 0, 0);
      PS_N(n).sym = y;
      ps_add(p, &l, n);
    }
  } else
    while (PS_T && PS_T != P_RP && !(e && p->i >= e)) {
      u32 b = p->i;
      if (PS_T == P_ELLIPSIS) {
        f->variadic = 1, p->i++;
        break;
      }
      ps_param(p, nodes, &l);
      if (PS_T == P_SEMI) p->tmp.n = mark, l = (PsL){0};
      if (PS_T == P_COMMA || PS_T == P_SEMI) p->i++;
      else if (p->i == b || PS_T != P_RP) break;
    }
  ps_close(p, open);
  ps_leave(p, sv);
  if (d) d->fsc = sc, d->slo = slo, d->shi = p->a->sy.n, d->par = l.head, d->kr = kr;
}
static u32 ps_suffix(PS *p, u32 t, PsDecl *d) {
  u32 open = p->i, mark = p->tmp.n;
  if (ps_deep(p)) return 0;
  if (PS_T == P_LP) {
    Type f = {.k = TY_FUNC};
    p->depth++;
    ps_params(p, d, &f);
    f.base = ps_suffix(p, t, 0);
    p->depth--;
    f.par = p->a->list.n, f.npar = p->tmp.n - mark;
    for (u32 i = mark; i < p->tmp.n; i++) vpush(p->a->list, p->tmp.p[i]);
    p->tmp.n = mark;
    u32 r = ty_make(p->a, f);
    if (PS_TY(r).par != f.par) p->a->list.n = f.par;
    return r;
  }
  if (PS_T != P_LB || PS_T1 == P_LB) return t;
  Type y = {.k = TY_ARRAY, .n = ~0ull};
  i64 v = -1;
  p->i++, p->depth++;
  while (ps_cls[PS_T] == CL_QUAL || PS_T == K_static) p->i++;
  if (PS_T == P_STAR && PS_T1 == P_RB) p->i++, y.oldstyle = 1;
  else if (PS_T != P_RB) {
    u32 e = ps_assign(p);
    if (cf_const(p->a, e, &v) && v >= 0) y.n = (u64)v;
    else y.oldstyle = 1, y.vla = e, ps_add(p, &p->vla, e);
  }
  ps_close(p, open);
  y.base = ps_suffix(p, t, 0);
  p->depth--;
  return ty_make(p->a, y);
}
static bool ps_nested(const PS *p, int mode) {
  u32 i = p->i + 1, c = p->tk[i];
  if (!p->mate[p->i] || c == P_RP) return false;
  if (!mode || c == P_STAR || c == P_XOR || c == P_LP || c == P_LB || ps_cls[c] == CL_ATTR) return true;
  if (c != PS_ID || ps_typedef(p, i)) return false;
  return p->tk[i + 1] == P_STAR || p->tk[i + 1] == P_XOR || (mode == 1 && !ps_tystart(p, i));
}
static u32 ps_declr1(PS *p, u32 t, int mode, PsDecl *d, PsAt *at) {
  for (;; p->i++) {
    u32 c = PS_T;
    if (c == P_STAR || c == P_XOR) t = ty_ptr(p->a, t);
    else if (ps_cls[c] == CL_QUAL) t = ty_qual(p->a, t, ps_arg[c]);
    else if (ps_isattr(p, p->i)) ps_attrs(p, at), p->i--;
    else if (c == PS_ID && (ps_word(p, p->i) == W_NOP || ps_word(p, p->i) == W_NOPCALL)) {
      if (PS_T1 == P_LP && ps_word(p, p->i) == W_NOPCALL) p->i++, ps_skip1(p), p->i--;
    } else if (c == PS_ID && !p->nm[ps_name(p, p->i)].ord &&
               (PS_T1 == P_STAR || (PS_T1 == PS_ID && ps_annot(p, p->i)))) ps_bad(p, p->i);
    else if (ps_cls[c] != CL_NOP) break;
  }
  if (mode < 2 && (PS_T == PS_ID || ps_cls[PS_T] == CL_FLT)) {
    d->name = p->i++;
    if (ps_isattr(p, p->i)) ps_attrs(p, at);
    return ps_suffix(p, t, d);
  }
  if (PS_T == P_LP && ps_nested(p, mode)) {
    u32 open = p->i;
    PsDecl o = {.name = NONE, .fsc = NONE};
    p->i = p->mate[open] + 1;
    u32 u = ps_suffix(p, t, &o), end = p->i;
    p->i = open + 1;
    t = ps_declr(p, u, mode, d, at);
    ps_close(p, open);
    p->i = end;
    if (d->fsc == NONE && t == u)
      d->fsc = o.fsc, d->slo = o.slo, d->shi = o.shi, d->par = o.par, d->kr = o.kr;
    return t;
  }
  return mode ? ps_suffix(p, t, d) : t;
}
static u32 ps_declr(PS *p, u32 t, int mode, PsDecl *d, PsAt *at) {
  *d = (PsDecl){.name = NONE, .fsc = NONE};
  if (ps_deep(p)) return 0;
  p->depth++;
  d->type = ps_declr1(p, t, mode, d, at);
  p->depth--;
  return d->type;
}
static u32 ps_typename(PS *p) {
  u32 tb = p->at[p->i], t = 0;
  PsSpec s;
  PsL sv = p->vla;
  p->vla = (PsL){0};
  if (ps_spec(p, &s, CX_TYPE)) {
    PsDecl d;
    PsAt at = {0};
    t = ps_declr(p, ps_aligned(p, s.t, s.at.align), 2, &d, &at);
    t = ps_apply(p, t, &at);
  }
  u32 r = ps_new(p, N_TYPE, tb, t, 0, p->vla.head);
  p->vla = sv;
  return r;
}

static u32 ps_val(PS *p, u32 n) {
  u32 t = ty_decay(p->a, PS_N(n).type), k = cf_strip(p->a, n);
  const Node *x = &PS_N(k);
  if ((x->op == E_DOT || x->op == E_ARROW) && x->sym != NONE && PS_Y(x->sym).bits && ty_int(p->a, t)) {
    u32 w = PS_Y(x->sym).bits - 1, i = p->a->abi->sz_int * 8u;
    if (w < i) return TY_INT;
    if (w == i) return ty_signed(p->a, t) ? TY_INT : TY_UINT;
  }
  return t;
}
u32 cf_val(Ast *a, u32 n) { return ps_val(&(PS){.a = a}, n); }
bool cf_same(Ast *a, u32 t, u32 u) { return ps_compat(a, t, u); }
static bool ps_null(PS *p, u32 n) {
  i64 v;
  Type t = PS_TY(PS_N(n).type);
  if (!ty_int(p->a, PS_N(n).type) && !(t.k == TY_PTR && t.base == TY_VOID)) return false;
  return cf_const(p->a, n, &v) && !v;
}
static u32 ps_cmp_type(PS *p, u32 t, u32 u) {
  Type v = PS_TY(PS_TY(t).k == TY_VECTOR ? t : u);
  if (v.k != TY_VECTOR) return TY_INT;
  u64 s = PS_TY(v.base).size;
  u32 e = s == 1 ? TY_SCHAR : s == 2 ? TY_SHORT : s == 4 ? TY_INT
          : p->a->abi->sz_long == 8 ? TY_LONG : TY_LLONG;
  return ty_make(p->a, (Type){.k = TY_VECTOR, .base = e, .n = v.n});
}
static u32 ps_bin_type(PS *p, int op, u32 l, u32 r) {
  u32 t = ps_val(p, l), u = ps_val(p, r);
  bool pt = PS_TY(t).k == TY_PTR, pu = PS_TY(u).k == TY_PTR;
  switch (op) {
  case E_ADD: if (pt || pu) return pt ? t : u; break;
  case E_SUB: if (pt) return pu ? p->szt - 1 : ty_int(p->a, u) ? t : 0; break;
  case E_SHL: case E_SHR: return PS_TY(t).k == TY_VECTOR || PS_TY(u).k != TY_VECTOR ? ty_promote(p->a, t) : u;
  case E_LT: case E_GT: case E_LE: case E_GE: case E_EQ: case E_NE: case E_LAND: case E_LOR:
    return ps_cmp_type(p, t, u);
  }
  return ty_usual(p->a, t, u);
}
static u32 ps_cond_type(PS *p, u32 b, u32 c) {
  u32 t = ps_val(p, b), u = ps_val(p, c);
  Type x = PS_TY(t), y = PS_TY(u);
  if (t == u) return ty_promote(p->a, t);
  if (!x.k || !y.k) return 0;
  if (x.k == TY_VOID || y.k == TY_VOID) return TY_VOID;
  if (x.k == TY_PTR && y.k == TY_PTR) {
    u32 bt = ty_unq(p->a, x.base), bu = ty_unq(p->a, y.base), q = PS_TY(x.base).q | PS_TY(y.base).q;
    if (bt == TY_VOID && !PS_TY(x.base).q && ps_null(p, b)) return u;
    if (bu == TY_VOID && !PS_TY(y.base).q && ps_null(p, c)) return t;
    if (bt != TY_VOID && bu != TY_VOID && ps_compat(p->a, bt, bu))
      return ty_ptr(p->a, ty_qual(p->a, x.base, q));
    return ty_ptr(p->a, ty_qual(p->a, TY_VOID, q));
  }
  if (x.k == TY_PTR || y.k == TY_PTR) return x.k == TY_PTR ? t : u;
  return ps_rec(x.k) || ps_rec(y.k) ? 0 : ty_usual(p->a, t, u);
}
static void ps_addr(PS *p, u32 n) {
  for (;;) {
    const Node *x = &PS_N(n = cf_strip(p->a, n));
    if ((x->op == E_ID || x->op == E_DOT || x->op == E_ARROW) && x->sym != NONE)
      PS_Y(x->sym).flags |= SF_ADDR;
    if (x->op != E_DOT && !(x->op == E_INDEX && PS_TY(PS_N(x->a).type).k == TY_ARRAY)) return;
    n = x->a;
  }
}
static u32 ps_ident(PS *p) {
  u32 pos = p->i++, tb = p->at[pos], name = ps_name(p, pos), r;
  PsName *nm = &p->nm[name];
  if (nm->ord) {
    u32 s = nm->ord - 1;
    CSym *y = &PS_Y(s);
    ps_bind(p, pos, s);
    if (y->kind == SY_TYPEDEF) return ps_new(p, E_OPAQUE, tb, 0, 0, 0);
    if (!y->link && y->owner != NONE && y->owner != p->fn) y->flags |= SF_ADDR;
    r = ps_new(p, E_ID, tb, y->type, 0, 0);
    return PS_N(r).sym = s, r;
  }
  switch (nm->w) {
  case W_TRUE: case W_FALSE: case W_NULLPTR:
    r = ps_new(p, E_NUM, tb, nm->w == W_NULLPTR ? ty_ptr(p->a, TY_VOID) : TY_BOOL, 0, 0);
    return PS_N(r).v = nm->w == W_TRUE, r;
  }
  return ps_new(p, E_ID, tb, 0, 0, 0);
}
static u32 ps_ret(PS *p, char c, u32 args) {
  static const char k[] = "vbhiulULMfdD";
  static const u8 t[] = {TY_VOID, TY_BOOL, TY_USHORT, TY_INT, TY_UINT, TY_LONG, TY_ULONG, TY_LLONG, TY_ULLONG,
                         TY_FLOAT, TY_DOUBLE, TY_LDOUBLE};
  const char *q = strchr(k, c);
  if (q) return t[q - k];
  if (c == 's') return p->szt;
  if (c == 'p' || c == 'P') return ty_ptr(p->a, c == 'p' ? TY_VOID : TY_CHAR);
  if (!args) return 0;
  u32 f = ty_decay(p->a, PS_N(args).type), n = 0;
  if (c == '1') return f;
  if (c == '*') return PS_TY(f).k == TY_PTR ? ty_unq(p->a, PS_TY(f).base) : 0;
  for (u32 i = args; i; i = PS_N(i).next) n++;
  if (PS_TY(f).k != TY_VECTOR || n < 3) return 0;
  return ty_make(p->a, (Type){.k = TY_VECTOR, .base = PS_TY(f).base, .n = n - 2});
}
static char ps_atomic(const char *s) {
  static const struct {
    const char *s;
    char r;
  } t[] = {{"lock_test", '*'}, {"bool", 'b'}, {"compare_exchange", 'b'}, {"test_and_set", 'b'},
           {"lock_free", 'b'}, {"fence", 'v'}, {"store", 'v'}, {"clear", 'v'}, {"release", 'v'},
           {"synchronize", 'v'}, {"init", 'v'}};
  if (strncmp(s, "__c11_atomic_", 13) && strncmp(s, "__sync_", 7) && strncmp(s, "__atomic_", 9)) return 0;
  for (u32 i = 0; i < LEN(t); i++)
    if (strstr(s, t[i].s)) return t[i].r;
  return !strcmp(s, "__atomic_load") || !strcmp(s, "__atomic_exchange") ? 'v' : '*';
}
static u32 ps_call(PS *p, u32 f) {
  u32 open = p->i++, t = ty_decay(p->a, PS_N(f).type), fl = 0;
  PsL l = {0};
  while (PS_T && PS_T != P_RP) {
    u32 b = p->i;
    ps_add(p, &l, ps_tystart(p, b) ? ps_typename(p) : ps_assign(p));
    if (PS_T == P_COMMA) p->i++;
    else if (PS_T != P_RP || p->i == b) break;
  }
  ps_close(p, open);
  if (PS_TY(t).k == TY_PTR) t = PS_TY(t).base;
  t = PS_TY(t).k == TY_FUNC ? ty_unq(p->a, PS_TY(t).base) : 0;
  Node g = PS_N(cf_strip(p->a, f));
  if (g.op == E_ID && g.sym == NONE) {
    u32 name = p->x[g.tb].s, w = p->nm[name].w;
    if (w >= W_BI) t = ps_ret(p, ps_bi[w - W_BI].r, l.head), fl = ps_bi[w - W_BI].fl;
    else {
      char c = ps_atomic(istr(name));
      if (c) t = ps_ret(p, c, l.head);
    }
  }
  u32 r = ps_new(p, E_CALL, PS_N(f).tb, t, f, l.head);
  PS_N(r).flags = (u8)fl;
  return r;
}
static u32 ps_swizzle(PS *p, u32 vec, u32 pos) {
  const char *s = istr(ps_name(p, pos));
  Type v = PS_TY(vec);
  u64 n = strlen(s) - (*s == 's' || *s == 'S');
  if (!strcmp(s, "lo") || !strcmp(s, "hi") || !strcmp(s, "even") || !strcmp(s, "odd")) n = (v.n + 1) / 2;
  return n == 1 ? v.base : n ? ty_make(p->a, (Type){.k = TY_VECTOR, .base = v.base, .n = n}) : 0;
}
static u32 ps_field(PS *p, u32 e, bool arrow) {
  u32 t = PS_N(e).type, ty = 0, sym = NONE, tb = PS_N(e).tb;
  p->i++;
  if (PS_T != PS_ID && ps_cls[PS_T] != CL_FLT) return ps_opaque(p, p->i);
  if (arrow) t = ty_decay(p->a, t), t = PS_TY(t).k == TY_PTR ? PS_TY(t).base : 0;
  if (PS_TY(t).k == TY_VECTOR) ty = ps_swizzle(p, t, p->i);
  else if ((sym = ps_member(p, t, p->i)) != NONE)
    ty = ty_qual(p->a, PS_Y(sym).type, PS_TY(t).q & (Q_CONST | Q_VOLATILE));
  p->i++;
  u32 r = ps_new(p, arrow ? E_ARROW : E_DOT, tb, ty, e, 0);
  return PS_N(r).sym = sym, r;
}
static u32 ps_postfix(PS *p, u32 e) {
  for (;;) {
    u32 tb = PS_N(e).tb, c = PS_T;
    if (c == P_LP) e = ps_call(p, e);
    else if (c == P_LB) {
      u32 open = p->i++, k = ps_expr(p), y = 0;
      u32 t = ty_decay(p->a, PS_N(e).type), u = ty_decay(p->a, PS_N(k).type);
      ps_close(p, open);
      if (PS_TY(t).k == TY_PTR) y = PS_TY(t).base;
      else if (PS_TY(t).k == TY_VECTOR) y = ty_qual(p->a, PS_TY(t).base, PS_TY(PS_N(e).type).q);
      else if (PS_TY(u).k == TY_PTR) y = PS_TY(u).base;
      e = ps_new(p, E_INDEX, tb, y, e, k);
    } else if (c == P_DOT || c == P_ARROW) e = ps_field(p, e, c == P_ARROW);
    else if (c == P_INC || c == P_DEC) {
      p->i++;
      e = ps_new(p, c == P_INC ? E_POSTINC : E_POSTDEC, tb, ty_unq(p->a, PS_N(e).type), e, 0);
    } else return e;
  }
}
static u32 ps_generic(PS *p) {
  u32 b = p->i++, open = p->i, ctl, dflt = 0, hit = 0;
  bool sure = true;
  PsL l = {0};
  if (PS_T != P_LP) return ps_opaque(p, b);
  p->i++;
  if (ps_tystart(p, p->i)) ctl = ps_typename(p);
  else ctl = ps_assign(p);
  u32 ct = PS_N(ctl).op == N_TYPE ? PS_N(ctl).type : ty_decay(p->a, PS_N(ctl).type);
  while (PS_T == P_COMMA) {
    u32 s = ++p->i, ty = 0;
    if (PS_T == K_default) p->i++;
    else ty = ps_typename(p);
    if (PS_T != P_COLON) break;
    p->i++;
    u32 v = ps_assign(p), n = ps_new(p, E_ASSOC, p->at[s], PS_N(v).type, ty, v);
    ps_add(p, &l, n);
    if (!ty) dflt = v;
    else if (!PS_N(ty).type) sure = false;
    else if (!hit && ct && sure && ps_compat(p->a, PS_N(ty).type, ct)) hit = v;
  }
  ps_close(p, open);
  if (!hit && ct && sure) hit = dflt;
  u32 r = ps_new(p, E_GENERIC, p->at[b], hit ? PS_N(hit).type : 0, ctl, l.head);
  return PS_N(r).c = hit, r;
}
static u32 ps_offsetof(PS *p, u32 b) {
  u32 t = ps_type(p, ps_typename(p));
  u64 off = 0;
  bool ok = true;
  if (PS_T == P_COMMA) p->i++;
  for (bool dot = true;; dot = false) {
    if (dot || PS_T == P_DOT) {
      p->i += !dot;
      if (PS_T != PS_ID) break;
      u32 s = ps_member(p, t, p->i++);
      ok = ok && s != NONE && ps_moff(p->a, t, s, &off, 0);
      t = s == NONE ? 0 : PS_Y(s).type;
    } else if (PS_T == P_LB) {
      u32 open = p->i++;
      i64 v = 0;
      if (!cf_const(p->a, ps_expr(p), &v)) ok = false;
      ps_close(p, open);
      t = PS_TY(t).k == TY_ARRAY ? PS_TY(t).base : 0;
      off += (u64)v * PS_TY(t).size * 8;
    } else break;
  }
  u32 r = ps_new(p, E_OFFSETOF, p->at[b], p->szt, 0, 0);
  return PS_N(r).v = ok ? off / 8 : ~0ull, r;
}
static u32 ps_special(PS *p) {
  u32 b = p->i++, c = p->tk[b], open = p->i, r = 0, e, f;
  i64 v;
  if (PS_T != P_LP) return ps_opaque(p, b);
  p->i++;
  switch (c) {
  case K___builtin_offsetof: r = ps_offsetof(p, b); break;
  case K___builtin_va_arg:
    e = ps_assign(p), p->i += PS_T == P_COMMA, f = ps_typename(p);
    r = ps_new(p, E_VAARG, p->at[b], PS_N(f).type, e, f);
    break;
  case K___builtin_convertvector:
    e = ps_assign(p), p->i += PS_T == P_COMMA, f = ps_typename(p);
    r = ps_new(p, E_OPAQUE, p->at[b], PS_N(f).type, e, f);
    break;
  case K___builtin_bit_cast:
    f = ps_typename(p), p->i += PS_T == P_COMMA, e = ps_assign(p);
    r = ps_new(p, E_OPAQUE, p->at[b], PS_N(f).type, e, f);
    break;
  case K___builtin_types_compatible_p: {
    u32 t = ty_unq(p->a, ps_type(p, ps_typename(p)));
    p->i += PS_T == P_COMMA;
    u32 u = ty_unq(p->a, ps_type(p, ps_typename(p)));
    r = ps_new(p, t && u ? E_NUM : E_OPAQUE, p->at[b], TY_INT, 0, 0);
    PS_N(r).v = t && u && ps_compat(p->a, t, u);
    break;
  }
  case K___builtin_choose_expr: {
    u32 s = ps_assign(p);
    p->i += PS_T == P_COMMA, e = ps_assign(p);
    p->i += PS_T == P_COMMA, f = ps_assign(p);
    if (cf_const(p->a, s, &v)) r = ps_new(p, E_PAREN, p->at[b], PS_N(v ? e : f).type, v ? e : f, 0);
    else r = ps_new(p, E_OPAQUE, p->at[b], 0, 0, 0);
  }
  }
  ps_close(p, open);
  PS_N(r).te = ps_te(p);
  return r;
}
static u32 ps_primary(PS *p) {
  u32 b = p->i, tb = p->at[b], r, k;
  switch (PS_T) {
  case PS_ID: return ps_word(p, b) == W_AVAIL && PS_T1 == P_LP
                         ? (p->i++, ps_skip1(p), ps_new(p, E_OPAQUE, tb, TY_INT, 0, 0)) : ps_ident(p);
  case PS_NUM: return ps_num(p);
  case PS_CHR: return ps_chr(p);
  case PS_STR: return ps_str(p);
  case P_LP:
    p->i++;
    if (PS_T == P_LC) {
      k = ps_block(p, true);
      u32 l = PS_N(k).d, t = TY_VOID;
      while (l && (PS_N(l).op == S_LABEL || PS_N(l).op == S_CASE || PS_N(l).op == S_DEFAULT)) l = PS_N(l).b;
      if (l && PS_N(l).op == S_EXPR) t = ty_decay(p->a, PS_N(PS_N(l).a).type);
      else if (l && PS_N(l).op == S_OPAQUE) t = 0;
      ps_close(p, b);
      return ps_new(p, E_STMT, tb, t, k, 0);
    }
    k = ps_expr(p);
    ps_close(p, b);
    return ps_new(p, E_PAREN, tb, PS_N(k).type, k, 0);
  case K__Generic: return ps_generic(p);
  case K___func__: case K___FUNCTION__: case K___PRETTY_FUNCTION__:
    p->i++;
    r = ty_qual(p->a, TY_CHAR, Q_CONST);
    return ps_new(p, E_ID, tb, ty_make(p->a, (Type){.k = TY_ARRAY, .base = r, .n = ~0ull}), 0, 0);
  case K___builtin_va_arg: case K___builtin_offsetof: case K___builtin_types_compatible_p:
  case K___builtin_choose_expr: case K___builtin_convertvector: case K___builtin_bit_cast:
    return ps_special(p);
  }
  if (ps_cls[PS_T] == CL_FLT) return ps_ident(p);
  return ps_opaque(p, b);
}
static bool ps_guess_cast(const PS *p, u32 i) {
  if (p->tk[i + 1] != PS_ID || p->nm[ps_name(p, i + 1)].ord) return false;
  u32 k = i + 2;
  while (p->tk[k] == P_STAR || ps_cls[p->tk[k]] == CL_QUAL) k++;
  if (p->tk[k] != P_RP) return false;
  if (k > i + 2) return true;
  switch (p->tk[k + 1]) {
  case PS_ID: case PS_NUM: case PS_CHR: case PS_STR: case P_TILDE: case P_NOT: case P_LC: case K_sizeof:
    return true;
  }
  return false;
}
static u32 ps_compound(PS *p, u32 b, u32 ty) {
  u32 e = ps_init(p, PS_N(ty).type);
  return ps_new(p, E_COMPOUND, p->at[b], PS_N(e).type, e, ty);
}
static u32 ps_sizeof(PS *p, bool al) {
  u32 b = p->i++, open = p->i, ty = 0, e = 0;
  if (PS_T == P_LP && ps_tystart(p, open + 1)) {
    p->i++;
    ty = ps_typename(p);
    ps_close(p, open);
    if (PS_T == P_LC) e = ps_postfix(p, ps_compound(p, open, ty)), ty = 0;
  } else e = ps_unary(p);
  u32 k = cf_strip(p->a, e);
  Type t = PS_TY(ty ? PS_N(ty).type : PS_N(k).type);
  if (al) t.complete = ty && t.align;
  u32 r = ps_new(p, al ? E_ALIGNOF : E_SIZEOF, p->at[b], p->szt, e, ty);
  PS_N(r).v = t.complete ? al ? t.align : t.size : !al && (t.k == TY_VOID || t.k == TY_FUNC) ? 1 : ~0ull;
  return r;
}
static u32 ps_body(PS *p, const PsDecl *d) {
  Ast *a = p->a;
  PsSave s = {p->sc, p->vis, p->log.n, 0, 0};
  for (u32 i = d->fsc + 1; i < a->sc.n; i++)
    if (a->sc.p[i].parent == p->sc) a->sc.p[i].parent = d->fsc;
  for (u32 i = d->fsc; i-- && a->sc.p[i].tb > a->sc.p[d->fsc].tb;)
    if (a->sc.p[i].parent == p->sc) a->sc.p[i].parent = d->fsc;
  a->sc.p[d->fsc].kind = SC_FUNC, a->sc.p[d->fsc].parent = p->sc;
  p->sc = p->vis = d->fsc;
  for (u32 i = d->slo; i < d->shi; i++)
    if (PS_Y(i).scope == d->fsc && PS_Y(i).name)
      ps_set(p, PS_Y(i).kind == SY_TAG ? &p->nm[PS_Y(i).name].tag : &p->nm[PS_Y(i).name].ord, i + 1);
  while (d->kr && PS_T && PS_T != P_LC) {
    PsSpec sp;
    u32 b = p->i;
    if (ps_spec(p, &sp, CX_BLOCK))
      for (;; p->i++) {
        PsDecl e;
        PsAt at = sp.at;
        u32 t = ps_declr(p, sp.t, 0, &e, &at);
        ps_tail(p, &at, false);
        if (e.name != NONE) {
          u32 y = ps_declare(p, e.name, SY_PARAM, 0, LK_NONE, sp.fl, true);
          PS_Y(y).type = ps_adjust(p, ps_apply(p, t, &at));
        }
        if (PS_T != P_COMMA) break;
      }
    if (PS_T == P_SEMI) p->i++;
    else if (PS_T != P_LC || p->i == b) {
      u32 e = p->i;
      ps_sync(p, false);
      ps_bad(p, e);
      if (p->i == b) break;
    }
  }
  if (d->kr)
    for (u32 n = d->par; n; n = PS_N(n).next)
      if (PS_N(n).sym != NONE) PS_N(n).type = PS_Y(PS_N(n).sym).type;
  u32 r = ps_block(p, false);
  ps_leave(p, s);
  return r;
}
static u32 ps_label(PS *p, u32 pos, bool def) {
  PsName *nm = &p->nm[ps_name(p, pos)];
  u32 s = nm->lab;
  if (!s || (PS_Y(s - 1).owner != p->fn && PS_Y(s - 1).storage != K___label__)) {
    s = ps_sym(p, pos, ps_name(p, pos), SY_LABEL, 0, p->fsc, p->fn) + 1;
    vpush(p->lab, ((PsUndo){&nm->lab, nm->lab}));
    nm->lab = s;
  }
  if (def && !(PS_Y(s - 1).flags & SF_DEFINED)) PS_Y(s - 1).flags |= SF_DEFINED, PS_Y(s - 1).tok = p->at[pos];
  ps_bind(p, pos, s - 1);
  return s - 1;
}
static u32 ps_literal_block(PS *p) {
  u32 b = p->i++, t = 0, body = 0;
  PsDecl d = {.name = NONE, .fsc = NONE};
  PsAt at = {0};
  PsSpec s = {0};
  if (PS_T != P_LC) {
    if (PS_T != P_LP) ps_spec(p, &s, CX_TYPE);
    t = ps_declr(p, s.t, 2, &d, &at);
    ps_tail(p, &at, false);
  }
  if (PS_T != P_LC) return ps_opaque(p, b);
  body = d.fsc == NONE ? ps_block(p, true) : ps_body(p, &d);
  if (PS_TY(t).k != TY_FUNC) t = ty_make(p->a, (Type){.k = TY_FUNC, .base = t});
  return ps_new(p, E_OPAQUE, p->at[b], ty_ptr(p->a, t), body, 0);
}
static u32 ps_paren(PS *p) {
  u32 b = p->i, ty, e;
  if (!ps_tystart(p, b + 1) && !ps_guess_cast(p, b)) return ps_postfix(p, ps_primary(p));
  p->i++;
  ty = ps_typename(p);
  ps_close(p, b);
  if (PS_T == P_LC) return ps_postfix(p, ps_compound(p, b, ty));
  e = ps_unary(p);
  e = ps_new(p, E_CAST, p->at[b], ty_unq(p->a, PS_N(ty).type), e, ty);
  return e;
}
static u32 ps_unary1(PS *p) {
  u32 b = p->i, tb = p->at[b], c = PS_T, e, t, r;
  switch (c) {
  case P_INC: case P_DEC:
    p->i++, e = ps_unary(p);
    return ps_new(p, c == P_INC ? E_PREINC : E_PREDEC, tb, ty_unq(p->a, PS_N(e).type), e, 0);
  case P_AMP:
    p->i++, e = ps_unary(p);
    ps_addr(p, e);
    return ps_new(p, E_ADDR, tb, ty_ptr(p->a, PS_N(e).type), e, 0);
  case P_STAR:
    p->i++, e = ps_unary(p), t = ty_decay(p->a, PS_N(e).type);
    return ps_new(p, E_DEREF, tb, PS_TY(t).k == TY_PTR ? PS_TY(t).base : 0, e, 0);
  case P_PLUS: case P_MINUS: case P_TILDE:
    p->i++, e = ps_unary(p), t = ty_promote(p->a, ps_val(p, e));
    if (PS_TY(t).k == TY_PTR) t = 0;
    return ps_new(p, c == P_PLUS ? E_PLUS : c == P_MINUS ? E_NEG : E_COMPL, tb, t, e, 0);
  case P_NOT:
    p->i++, e = ps_unary(p), t = ps_val(p, e);
    return ps_new(p, E_NOT, tb, ps_cmp_type(p, t, t), e, 0);
  case P_LAND:
    if (PS_T1 != PS_ID) return ps_opaque(p, b);
    p->i += 2, e = ps_label(p, b + 1, false);
    r = ps_new(p, E_LABELADDR, tb, ty_ptr(p->a, TY_VOID), 0, 0);
    return PS_N(r).sym = e, r;
  case P_XOR: return ps_literal_block(p);
  case P_LP: return ps_paren(p);
  case K_sizeof: return ps_sizeof(p, false);
  case K__Alignof: case K___alignof: case K___alignof__: return ps_sizeof(p, true);
  case K___extension__: return p->i++, ps_unary(p);
  case PS_ID:
    if (ps_word(p, b) == W_ALIGNOF && PS_T1 == P_LP) return ps_sizeof(p, true);
    if (ps_word(p, b) != W_REAL) break;
    __attribute__((fallthrough));
  case K___real__: case K___imag__:
    p->i++, e = ps_unary(p), t = ps_val(p, e);
    return ps_new(p, E_OPAQUE, tb, PS_TY(t).k == TY_COMPLEX ? PS_TY(t).base : t, e, 0);
  }
  return ps_postfix(p, ps_primary(p));
}
static u32 ps_unary(PS *p) {
  if (ps_deep(p)) return ps_opaque(p, p->i);
  p->depth++;
  u32 r = ps_unary1(p);
  p->depth--;
  return r;
}
static u32 ps_binary(PS *p, int min) {
  u32 l = ps_unary(p);
  for (int pr; (pr = ps_prec[PS_T]) >= min;) {
    int op = ps_op[PS_T];
    p->i++;
    u32 r = ps_binary(p, pr + 1), t = ps_bin_type(p, op, l, r);
    l = ps_new(p, op, PS_N(l).tb, t, l, r);
  }
  return l;
}
static u32 ps_cond(PS *p) {
  u32 a = ps_binary(p, 1), b = 0, c, q = p->i;
  if (PS_T != P_Q) return a;
  if (ps_deep(p)) return ps_opaque(p, q);
  p->i++, p->depth++;
  if (PS_T != P_COLON) b = ps_expr(p);
  if (PS_T != P_COLON) {
    p->depth--;
    return ps_opaque(p, q);
  }
  p->i++;
  c = ps_cond(p);
  p->depth--;
  u32 t = ps_cond_type(p, b ? b : a, c), r = ps_new(p, E_COND, PS_N(a).tb, t, a, b);
  return PS_N(r).c = c, r;
}
static u32 ps_assign(PS *p) {
  if (ps_stop[PS_T1] && PS_T >= PS_ID && PS_T <= PS_STR) return ps_primary(p);
  u32 l = ps_cond(p), op = PS_T;
  if (ps_prec[op] || !ps_op[op]) return l;
  if (ps_deep(p)) return ps_opaque(p, p->i);
  p->i++, p->depth++;
  u32 r = ps_assign(p);
  p->depth--;
  return ps_new(p, ps_op[op], PS_N(l).tb, ty_unq(p->a, PS_N(l).type), l, r);
}
static u32 ps_expr(PS *p) {
  u32 l = ps_assign(p);
  while (PS_T == P_COMMA) {
    p->i++;
    u32 r = ps_assign(p);
    l = ps_new(p, E_COMMA, PS_N(l).tb, ty_decay(p->a, PS_N(r).type), l, r);
  }
  return l;
}

typedef struct {
  u32 t;
  u64 i, n;
} PsLvl;
typedef struct {
  PsLvl l[PS_LEVELS];
  int d;
} PsCur;

static bool ps_agg(u8 k) { return k == TY_ARRAY || ps_rec(k); }
static PsLvl ps_lvl(PS *p, u32 t) {
  const Type *y = &PS_TY(t);
  u64 n = y->k == TY_ARRAY || y->k == TY_VECTOR || !y->k ? y->k ? y->n : ~0ull
          : y->k == TY_STRUCT ? y->npar : y->k == TY_UNION ? !!y->npar : y->k == TY_COMPLEX ? 2 : 1;
  return (PsLvl){t, 0, n};
}
static u32 ps_sub(PS *p, PsLvl *l) {
  const Type *y = &PS_TY(l->t);
  if (ps_rec(y->k)) {
    for (; l->i < l->n && l->i < y->npar; l->i++) {
      const CSym *s = &PS_Y(p->a->list.p[y->par + l->i]);
      if (s->name || !s->bits) return s->type;
    }
    return l->i = l->n, 0;
  }
  if (l->i >= l->n) return 0;
  return y->k == TY_ARRAY || y->k == TY_VECTOR || y->k == TY_COMPLEX ? y->base : l->t;
}
static u32 ps_here(PS *p, PsCur *c) {
  for (;;) {
    u32 t = ps_sub(p, &c->l[c->d]);
    if (c->l[c->d].i < c->l[c->d].n || !c->d) return t;
    c->l[--c->d].i++;
  }
}
static bool ps_path(PS *p, PsCur *c, u32 sym) {
  int d = c->d;
  Type t = PS_TY(c->l[d].t);
  for (u32 i = 0; ps_rec(t.k) && i < t.npar; i++) {
    u32 s = p->a->list.p[t.par + i];
    const CSym *y = &PS_Y(s);
    if (s != sym) {
      if (y->name || y->bits || d + 1 >= PS_LEVELS) continue;
      c->l[++c->d] = ps_lvl(p, y->type);
      if (!ps_path(p, c, sym)) {
        c->d = d;
        continue;
      }
    }
    c->l[d].i = i;
    if (t.k == TY_UNION) c->l[d].n = i + 1;
    return true;
  }
  return false;
}
static u32 ps_desig(PS *p, PsCur *c, u32 t) {
  PsL l = {0};
  c->d = 0, c->l[0] = ps_lvl(p, t);
  for (bool first = true;; first = false) {
    u32 b = p->i, n;
    bool old = first && PS_T == PS_ID;
    if (!first && PS_T != P_DOT && PS_T != P_LB) break;
    if (!first) {
      u32 u = ps_sub(p, &c->l[c->d]);
      if (c->d + 1 < PS_LEVELS) c->l[++c->d] = ps_lvl(p, u);
      else c->l[c->d] = ps_lvl(p, 0);
    }
    PsLvl *v = &c->l[c->d];
    if (old || PS_T == P_DOT) {
      p->i += !old;
      if (PS_T != PS_ID) return ps_bad(p, b), l.head;
      u32 s = ps_member(p, v->t, p->i++);
      n = ps_new(p, E_DOT, p->at[b], s == NONE ? 0 : PS_Y(s).type, 0, 0);
      PS_N(n).sym = s;
      if (s == NONE || !ps_path(p, c, s)) *v = ps_lvl(p, 0);
      ps_add(p, &l, n);
      if (old) {
        p->i += PS_T == P_COLON;
        return l.head;
      }
    } else {
      i64 x = 0, y = 0;
      p->i++;
      u32 lo = ps_cond(p), hi = 0;
      bool ok = cf_const(p->a, lo, &x);
      y = x;
      if (PS_T == P_ELLIPSIS) p->i++, hi = ps_cond(p), ok = cf_const(p->a, hi, &y) && ok;
      ps_close(p, b);
      u8 k = PS_TY(v->t).k;
      if (!ok || y < 0 || (k != TY_ARRAY && k != TY_VECTOR)) *v = ps_lvl(p, 0);
      else v->i = (u64)y;
      n = ps_new(p, E_INDEX, p->at[b], ps_sub(p, v), 0, lo);
      PS_N(n).c = hi;
      ps_add(p, &l, n);
    }
  }
  if (PS_T == P_ASSIGN) p->i++;
  return l.head;
}
static bool ps_whole(PS *p, u32 e, u32 t) {
  const Node *x = &PS_N(cf_strip(p->a, e));
  Type y = PS_TY(t);
  if (ps_rec(y.k)) return PS_TY(x->type).k == y.k && PS_TY(x->type).sym == y.sym;
  if (x->op == E_STR) return ty_int(p->a, y.base) && PS_TY(y.base).size == PS_TY(PS_TY(x->type).base).size;
  return PS_TY(x->type).k == TY_ARRAY && x->op == E_COMPOUND;
}
static u32 ps_sized(PS *p, u32 t, u64 n) {
  Type y = PS_TY(t);
  if (y.k != TY_ARRAY || ~y.n || y.oldstyle) return t;
  y.n = n, y.align = 0;
  return ty_make(p->a, y);
}
static u32 ps_init1(PS *p, u32 t) {
  u32 open = p->i++, only = 0, r;
  u64 max = 0;
  bool lost = false;
  PsL l = {0};
  PsCur c;
  c.d = 0, c.l[0] = ps_lvl(p, t);
  while (PS_T && PS_T != P_RC) {
    u32 b = p->i, ds = 0, e;
    if (PS_T == P_DOT || PS_T == P_LB || (PS_T == PS_ID && PS_T1 == P_COLON)) ds = ps_desig(p, &c, t);
    lost |= t && !c.l[0].t;
    u32 sub = ps_here(p, &c);
    if (PS_T == P_LC) e = ps_init(p, sub);
    else {
      e = ps_assign(p);
      if (!ds && !l.head && PS_N(cf_strip(p->a, e)).op == E_STR && PS_TY(t).k == TY_ARRAY &&
          ps_whole(p, e, t))
        only = e;
      while (!only && ps_agg(PS_TY(sub).k) && !ps_whole(p, e, sub) && c.d + 1 < PS_LEVELS) {
        c.l[++c.d] = ps_lvl(p, sub);
        sub = ps_sub(p, &c.l[c.d]);
      }
    }
    c.l[c.d].i++;
    ps_here(p, &c);
    max = MAX(max, c.l[0].i + (c.d > 0));
    if (ds) e = ps_new(p, E_DESIG, p->at[b], PS_N(e).type, ds, e);
    ps_add(p, &l, e);
    if (PS_T != P_COMMA) break;
    p->i++;
  }
  ps_close(p, open);
  r = ps_new(p, E_INIT, p->at[open], 0, l.head, 0);
  if (only) max = PS_N(cf_strip(p->a, only)).v / MAX(PS_TY(PS_TY(t).base).size, 1);
  if (!lost) t = ps_sized(p, t, max);
  return PS_N(r).type = t, r;
}
static u32 ps_init(PS *p, u32 t) {
  u32 b = p->i;
  if (ps_deep(p)) return ps_skip1(p), ps_bad(p, b), ps_new(p, E_OPAQUE, p->at[b], 0, 0, 0);
  p->depth++;
  u32 r = ps_init1(p, t);
  p->depth--;
  return r;
}
static u32 ps_initializer(PS *p, u32 t) {
  return PS_T == P_LC ? ps_init(p, t) : ps_assign(p);
}

static u32 ps_stmt(PS *p);
static bool ps_isdecl(const PS *p) {
  u32 i = p->i, c = p->tk[i + 1];
  if (ps_tystart(p, i)) return true;
  if (PS_T != PS_ID || p->nm[ps_name(p, i)].ord || p->nm[ps_name(p, i)].w) return false;
  if (c == PS_ID) return p->tk[i + 2] != P_LP;
  if (c != P_STAR) return false;
  for (i++; p->tk[i] == P_STAR || ps_cls[p->tk[i]] == CL_QUAL; i++) {}
  c = p->tk[i + 1];
  return p->tk[i] == PS_ID && (c == P_SEMI || c == P_ASSIGN || c == P_COMMA || c == P_LB);
}
static u32 ps_block(PS *p, bool scope) {
  u32 open = p->i;
  PsSave s = {0};
  PsL l = {0};
  if (PS_T != P_LC) return ps_opaque(p, open);
  if (scope) s = ps_enter(p, SC_BLOCK);
  u32 sc = p->sc;
  p->i++;
  while (PS_T && PS_T != P_RC) {
    u32 b = p->i, n = ps_stmt(p);
    if (p->i == b) ps_skip1(p), ps_bad(p, b), n = ps_new(p, S_OPAQUE, p->at[b], 0, 0, 0);
    ps_add(p, &l, n);
  }
  ps_close(p, open);
  if (scope) ps_leave(p, s);
  u32 r = ps_new(p, S_BLOCK, p->at[open], 0, l.head, 0);
  PS_N(r).d = l.tail, PS_N(r).v = sc;
  return r;
}
static u32 ps_substmt(PS *p) {
  if (PS_T == P_LC) return ps_stmt(p);
  PsSave s = ps_enter(p, SC_BLOCK);
  u32 r = ps_stmt(p);
  ps_leave_implicit(p, s);
  return r;
}
static u32 ps_head(PS *p) {
  u32 open = p->i;
  if (PS_T != P_LP) return ps_opaque(p, open);
  p->i++;
  u32 e = ps_expr(p);
  ps_close(p, open);
  return e;
}
static bool ps_semi(PS *p, u32 b) {
  if (PS_T == P_SEMI) return p->i++, true;
  if (p->i > b && (PS_T == P_LC || PS_T == PS_ID || (is_kw(PS_T) && PS_T != K_else)))
    return ps_bad(p, b), false;
  u32 k = p->i;
  while (PS_T && PS_T != P_SEMI && PS_T != P_RC) ps_skip1(p);
  ps_bad(p, k);
  if (PS_T == P_SEMI) p->i++;
  return false;
}
static u32 ps_for(PS *p) {
  u32 b = p->i++, open = p->i, init = 0, cond = 0, step = 0;
  if (PS_T != P_LP) return ps_semi(p, open), ps_new(p, S_OPAQUE, p->at[b], 0, 0, 0);
  PsSave s = ps_enter(p, SC_BLOCK);
  u32 sc = p->sc;
  p->i++;
  if (PS_T == P_SEMI) p->i++;
  else if (ps_isdecl(p)) init = ps_decl(p, false);
  else {
    u32 k = p->i, e = ps_expr(p);
    init = ps_new(p, S_EXPR, p->at[k], 0, e, 0);
    p->i += PS_T == P_SEMI;
  }
  if (PS_T != P_SEMI && PS_T != P_RP) cond = ps_expr(p);
  p->i += PS_T == P_SEMI;
  if (PS_T != P_RP) step = ps_expr(p);
  ps_close(p, open);
  u32 body = ps_substmt(p);
  ps_leave_implicit(p, s);
  u32 r = ps_new(p, S_FOR, p->at[b], 0, init, cond);
  PS_N(r).c = step, PS_N(r).d = body, PS_N(r).v = p->a->sc.n > sc ? sc : NONE;
  return r;
}
static u32 ps_asm(PS *p) {
  u32 b = p->i++, open, sect = 0, nout = 0;
  PsL l = {0};
  while (PS_T == K_goto || PS_T == K_inline || PS_T == K___inline__ || ps_cls[PS_T] == CL_QUAL) p->i++;
  open = p->i;
  if (PS_T != P_LP) return ps_semi(p, open), ps_new(p, S_OPAQUE, p->at[b], 0, 0, 0);
  for (p->i++; PS_T && PS_T != P_RP;) {
    u32 k = p->i;
    if (PS_T == P_COLON || PS_T == P_DCOLON) sect += 1 + (PS_T == P_DCOLON), p->i++;
    else if (sect == 0 && PS_T == PS_STR) ps_str(p);
    else if (sect == 3 && PS_T == PS_STR) p->i++;
    else if (sect == 1 || sect == 2) {
      if (PS_T == P_LB) ps_skip1(p);
      const char *c = PS_T == PS_STR ? istr(ps_name(p, p->i)) : "";
      while (PS_T == PS_STR) p->i++;
      if (PS_T == P_LP) {
        u32 e = ps_head(p);
        if (strpbrk(c, "mgoVQX")) ps_addr(p, e);
        ps_add(p, &l, e), nout += sect == 1;
      }
    } else if (sect == 4 && PS_T == PS_ID) ps_label(p, p->i++, false);
    if (PS_T == P_COMMA) p->i++;
    else if (p->i == k) break;
  }
  ps_close(p, open);
  ps_semi(p, open);
  u32 r = ps_new(p, S_ASM, p->at[b], 0, l.head, 0);
  return PS_N(r).d = nout, r;
}
static u32 ps_labeled(PS *p, int op, u32 b) {
  if (PS_T == P_COLON) p->i++;
  else ps_semi(p, p->i);
  u32 s = PS_T == P_RC || !PS_T ? 0 : ps_stmt(p);
  return ps_new(p, op, p->at[b], 0, 0, s);
}
static bool ps_stmt_attr(PS *p) {
  u32 i = p->i;
  while (ps_isattr(p, i)) {
    i += p->tk[i] != P_LB;
    if (!p->mate[i]) return false;
    i = p->mate[i] + 1;
  }
  if (i == p->i || ps_tystart(p, i) || (p->tk[i] == PS_ID && p->tk[i + 1] == PS_ID)) return false;
  PsAt at = {0};
  ps_attrs(p, &at);
  return true;
}
static u32 ps_stmt1(PS *p) {
  u32 b = p->i, tb = p->at[b], r, e = 0, c = 0, d;
  PsSave s;
  switch (PS_T) {
  case P_LC: return ps_block(p, true);
  case P_SEMI: return p->i++, ps_new(p, S_NULL, tb, 0, 0, 0);
  case K_if:
    p->i++, s = ps_enter(p, SC_BLOCK);
    e = ps_head(p), d = ps_substmt(p);
    if (PS_T == K_else) p->i++, c = ps_substmt(p);
    ps_leave_implicit(p, s);
    r = ps_new(p, S_IF, tb, 0, e, d);
    return PS_N(r).c = c, r;
  case K_while: case K_switch:
    c = PS_T, p->i++, s = ps_enter(p, SC_BLOCK);
    e = ps_head(p), d = ps_substmt(p);
    ps_leave_implicit(p, s);
    return ps_new(p, c == K_while ? S_WHILE : S_SWITCH, tb, 0, e, d);
  case K_do:
    p->i++, s = ps_enter(p, SC_BLOCK);
    d = ps_substmt(p);
    if (PS_T == K_while) p->i++, e = ps_head(p);
    else ps_bad(p, b);
    ps_leave_implicit(p, s);
    ps_semi(p, b);
    return ps_new(p, S_DO, tb, 0, e, d);
  case K_for: return ps_for(p);
  case K_case:
    p->i++, e = ps_cond(p);
    if (PS_T == P_ELLIPSIS) p->i++, c = ps_cond(p);
    r = ps_labeled(p, S_CASE, b);
    PS_N(r).a = e, PS_N(r).c = c;
    return r;
  case K_default:
    if (PS_T1 != P_COLON) break;
    return p->i++, ps_labeled(p, S_DEFAULT, b);
  case K_goto:
    p->i++;
    if (PS_T == PS_ID) d = ps_label(p, p->i++, false);
    else if (d = NONE, PS_T == P_STAR) p->i++, e = ps_expr(p);
    ps_semi(p, b);
    r = ps_new(p, S_GOTO, tb, 0, e, 0);
    return PS_N(r).sym = d, r;
  case K_break: case K_continue:
    c = PS_T, p->i++;
    ps_semi(p, b);
    return ps_new(p, c == K_break ? S_BREAK : S_CONTINUE, tb, 0, 0, 0);
  case K_return:
    p->i++;
    if (PS_T != P_SEMI) e = PS_T == P_LC ? ps_initializer(p, 0) : ps_expr(p);
    ps_semi(p, b);
    return ps_new(p, S_RETURN, tb, 0, e, 0);
  case K_asm: case K___asm: case K___asm__: return ps_asm(p);
  case K___label__:
    for (p->i++; PS_T == PS_ID; p->i += PS_T == P_COMMA) {
      u32 y = ps_sym(p, p->i, ps_name(p, p->i), SY_LABEL, 0, p->vis, p->fn);
      PS_Y(y).storage = K___label__;
      ps_set(p, &p->nm[ps_name(p, p->i)].lab, y + 1);
      ps_bind(p, p->i++, y);
    }
    ps_semi(p, b);
    return ps_new(p, S_DECL, tb, 0, 0, 0);
  case PS_ID:
    if (PS_T1 != P_COLON) break;
    d = ps_label(p, p->i++, true);
    r = ps_labeled(p, S_LABEL, b);
    return PS_N(r).sym = d, r;
  case K___extension__:
    if (ps_tystart(p, b) || PS_T1 == P_LP) break;
    return p->i++, ps_stmt(p);
  }
  if (ps_stmt_attr(p)) return ps_stmt(p);
  if (PS_T == K__Static_assert || (ps_word(p, b) == W_SASSERT && PS_T1 == P_LP)) return ps_decl(p, false);
  if (ps_isattr(p, b) || ps_isdecl(p)) return ps_decl(p, false);
  if (PS_T == PS_ID && PS_T1 == PS_ID) {
    p->i++;
    ps_bad(p, b);
    return ps_new(p, S_OPAQUE, tb, 0, 0, 0);
  }
  e = ps_expr(p);
  bool ok = ps_semi(p, b);
  return ps_new(p, ok ? S_EXPR : S_OPAQUE, tb, 0, e, 0);
}
static u32 ps_stmt(PS *p) {
  u32 b = p->i;
  if (ps_deep(p)) {
    ps_sync(p, false);
    ps_bad(p, b);
    return ps_new(p, S_OPAQUE, p->at[b], 0, 0, 0);
  }
  p->depth++;
  u32 r = ps_stmt1(p);
  p->depth--;
  return r;
}

static void ps_flags(PS *p, u32 y, const PsSpec *s, const PsAt *at) {
  CSym *q = &PS_Y(y);
  if (q->kind == SY_FUNC) q->mark |= at->mark;
  if (!q->storage) q->storage = s->sto;
  if ((at->pin & 1) || (at->pin && !(s->fl & SF_REGISTER))) q->flags |= SF_PIN;
  q->flags |= at->fl;
}
static u32 ps_func(PS *p, const PsDecl *d, u32 y, u32 tb) {
  u32 fn = p->fn, fsc = p->fsc, lab = p->lab.n;
  PsL vla = p->vla;
  for (u32 i = d->slo; i < d->shi; i++)
    if (PS_Y(i).scope == d->fsc) PS_Y(i).owner = y;
  p->fn = y, p->fsc = d->fsc, p->vla = (PsL){0};
  u32 body = ps_body(p, d);
  while (p->lab.n > lab) {
    PsUndo u = p->lab.p[--p->lab.n];
    *u.p = u.old;
  }
  p->fn = fn, p->fsc = fsc, p->vla = vla;
  u32 r = ps_new(p, N_FUNC, tb, PS_Y(y).type, body, d->par);
  PS_N(r).sym = y, PS_N(r).v = d->fsc, PS_Y(y).node = r;
  return r;
}
static int ps_linkage(const PsSpec *s, bool file, bool fn, bool def) {
  if (s->td) return LK_NONE;
  if (file) return s->fl & SF_STATIC ? LK_INTERNAL : LK_EXTERNAL;
  return (fn && !def && s->sto != K_auto) || (s->fl & SF_EXTERN) ? LK_EXTERNAL : LK_NONE;
}
static u32 ps_declarator(PS *p, const PsSpec *s, bool file, bool first, u32 tb, bool *fn) {
  u32 b = p->i, y, n, init = 0;
  PsDecl d;
  PsAt at = s->at;
  p->vla = (PsL){0};
  ps_declr(p, s->t, 0, &d, &at);
  if (d.name == NONE) return 0;
  ps_tail(p, &at, d.kr);
  u32 t = ps_apply(p, d.type, &at), vla = p->vla.head;
  if (s->td) t = ps_aligned(p, t, at.align);
  bool isfn = PS_TY(t).k == TY_FUNC && !s->td;
  *fn = first && isfn && d.fsc != NONE &&
        (PS_T == P_LC || (d.kr && PS_T != P_SEMI && PS_T != P_COMMA && PS_T != P_ASSIGN && PS_T));
  if (s->autot && PS_T == P_ASSIGN) {
    p->i++;
    init = ps_initializer(p, 0);
    t = ty_qual(p->a, ty_decay(p->a, PS_N(init).type), PS_TY(s->t).q);
  }
  bool over = at.ovl && p->nm[ps_name(p, d.name)].ext;
  int kind = s->td ? SY_TYPEDEF : isfn ? SY_FUNC : SY_VAR;
  int link = ps_linkage(s, file, isfn, *fn);
  bool def = *fn || PS_T == P_ASSIGN || init || (kind == SY_VAR && !(s->fl & SF_EXTERN));
  y = ps_declare(p, d.name, kind, t, link, s->fl, def);
  if (file && isfn && link == LK_EXTERNAL &&
      (p->a->abi->gnu_inline ? *fn && !(s->fl & SF_EXTERN) : !(s->fl & SF_INLINE) || (s->fl & SF_EXTERN)))
    PS_Y(y).flags |= SF_EXTDEF;
  ps_flags(p, y, s, &at);
  if (over) PS_Y(y).type = 0, PS_Y(y).flags |= SF_PIN;
  if (*fn) return ps_func(p, &d, y, tb);
  for (u32 i = d.slo; d.fsc != NONE && i < d.shi; i++)
    if (PS_Y(i).scope == d.fsc) PS_Y(i).owner = y;
  if (PS_T == P_ASSIGN) {
    p->i++;
    init = ps_initializer(p, t);
    const Node *x = &PS_N(cf_strip(p->a, init));
    Type it = PS_TY(x->type);
    if ((x->op == E_INIT || x->op == E_STR || x->op == E_COMPOUND) && it.k == TY_ARRAY && it.complete)
      t = ps_sized(p, t, it.n), PS_Y(y).type = ps_merge(p->a, PS_Y(y).type, t, true);
  }
  n = ps_new(p, s->td ? N_TYPEDEF : isfn ? N_FUNCDECL : N_VAR, p->at[b], t, init, vla);
  PS_N(n).sym = y;
  if (kind == SY_VAR && def && (PS_Y(y).node == NONE || init)) PS_Y(y).node = n;
  return n;
}
static u32 ps_sassert(PS *p, bool file) {
  u32 b = p->i++, open = p->i;
  if (PS_T == P_LP) {
    p->i++;
    ps_assign(p);
    if (PS_T == P_COMMA) p->i = MAX(p->i, p->mate[open]);
    ps_close(p, open);
  }
  ps_semi(p, b);
  return ps_new(p, file ? N_SASSERT : S_DECL, p->at[b], 0, 0, 0);
}
static u32 ps_decl(PS *p, bool file) {
  u32 b = p->i, tb = p->at[b], bad = p->a->bad.n;
  PsSpec s;
  PsL l = {0}, vla = p->vla;
  bool fn = false;
  if (PS_T == K__Static_assert || (ps_word(p, b) == W_SASSERT && PS_T1 == P_LP)) return ps_sassert(p, file);
  if (!ps_spec(p, &s, file ? CX_FILE : CX_BLOCK)) goto opaque;
  if (PS_T == P_SEMI && s.t) {
    if (s.tag) ps_add(p, &l, ps_new(p, N_TAGDECL, tb, s.t, 0, 0));
  } else {
    for (bool first = true;; first = false) {
      u32 n = PS_T == P_SEMI ? 0 : ps_declarator(p, &s, file, first, tb, &fn);
      p->vla = vla;
      if (fn) return file ? n : ps_new(p, S_DECL, tb, 0, n, 0);
      if (!n) break;
      ps_add(p, &l, n);
      if (PS_T != P_COMMA) break;
      p->i++;
    }
  }
  if (PS_T == P_SEMI) {
    p->i++;
    if (l.head || p->a->bad.n == bad) {
      u32 n = ps_new(p, file ? N_DECL : S_DECL, tb, 0, l.head, 0);
      if (file && p->pack.n) PS_N(n).v = ps_packat(p, b);
      return n;
    }
    return ps_new(p, file ? N_OPAQUE : S_OPAQUE, tb, 0, 0, 0);
  }
opaque:;
  u32 e = p->i;
  ps_sync(p, file);
  if (p->i == b && PS_T) p->i++;
  ps_bad(p, MIN(e, p->i));
  return ps_new(p, file ? N_OPAQUE : S_OPAQUE, tb, 0, l.head, 0);
}
static u32 ps_external(PS *p) {
  u32 b = p->i, tb = p->at[b];
  if (PS_T == P_SEMI) return p->i++, ps_new(p, N_DECL, tb, 0, 0, 0);
  if (PS_T == K_asm || PS_T == K___asm || PS_T == K___asm__) {
    for (p->i++; PS_T && PS_T != P_LP && PS_T != P_SEMI;) p->i++;
    if (PS_T == P_LP) ps_skip1(p);
    ps_semi(p, b);
    return ps_new(p, N_ASMDECL, tb, 0, 0, 0);
  }
  if (PS_T == K_extern && PS_T1 == PS_STR) {
    p->i += 2 + (p->tk[p->i + 2] == P_LC);
    return ps_new(p, N_OPAQUE, tb, 0, 0, 0);
  }
  return ps_decl(p, true);
}

static char *ps_stack_limit(void) {
  static _Thread_local char *lim;
  if (lim) return lim;
#ifdef __APPLE__
  pthread_t t = pthread_self();
  return lim = (char *)pthread_get_stackaddr_np(t) - pthread_get_stacksize_np(t) + (96 << 10);
#else
  pthread_attr_t a;
  void *lo = 0;
  size_t n = 0;
  if (pthread_getattr_np(pthread_self(), &a)) return (char *)__builtin_frame_address(0) - (256 << 10);
  pthread_attr_getstack(&a, &lo, &n);
  pthread_attr_destroy(&a);
  return lim = (char *)lo + (96 << 10);
#endif
}
static const char *ps_pw(const char *s, char *w, u32 cap) {
  u32 n = 0;
  while (*s == ' ' || *s == '\t') s++;
  while ((isalnum((u8)*s) || *s == '_') && n + 1 < cap) w[n++] = *s++;
  if (!n && *s) w[n++] = *s++;
  w[n] = 0;
  return s;
}
static void ps_pragma(PS *p, u32 str, u32 pos, VecU *stk, u32 *cur) {
  char w[64], v[64];
  const char *s = istr(str), *t;
  s = ps_pw(s, w, sizeof w);
  if (*w == '#') s = ps_pw(s, w, sizeof w);
  if (!strcmp(w, "pragma")) s = ps_pw(s, w, sizeof w);
  if (!strcmp(w, "pack") || !strcmp(w, "options")) {
    bool opt_align = *w == 'o';
    for (s = ps_pw(s, v, sizeof v); *v && *v != ')'; s = ps_pw(s, v, sizeof v)) {
      if (!strcmp(v, "push")) vpush(*stk, *cur);
      else if (!strcmp(v, "pop") || !strcmp(v, "reset")) *cur = stk->n ? stk->p[--stk->n] : 0;
      else if (isdigit((u8)*v)) *cur = (u32)strtoul(v, 0, 0);
      else if (opt_align && !strcmp(v, "packed")) vpush(*stk, *cur), *cur = 1;
      else if (opt_align && !strcmp(v, "mac68k")) vpush(*stk, *cur), *cur = 2;
      else if (opt_align && (!strcmp(v, "power") || !strcmp(v, "natural"))) vpush(*stk, *cur), *cur = 0;
      else if (!strcmp(v, "(")) {
        t = ps_pw(s, v, sizeof v);
        if (*v == ')') *cur = 0, s = t - 1;
      }
    }
    vpush(p->pack, ((PsPack){pos, *cur}));
    return;
  }
}
static void ps_tokens(PS *p) {
  static const u16 digraph[] = {P_LB, P_RB, P_LC, P_RC, P_HASH, P_PASTE};
  static const u16 kind[] = {[TK_ID] = PS_ID, [TK_NUM] = PS_NUM, [TK_CHR] = PS_CHR, [TK_STR] = PS_STR,
                             [TK_OTHER] = PS_OTHER, [TK_HDR] = PS_OTHER};
  VecU st = {0}, pk = {0};
  u32 n = 0, nx = p->a->nx, cur = 0;
  bool strict = p->a->abi->strict;
  for (u32 i = 0; i < nx; i++) {
    XTok x = p->x[i];
    u32 c;
    switch (x.k) {
    case TK_EOF: case TK_DIR: case TK_NL: continue;
    case TK_PRAGMA: ps_pragma(p, x.s, n, &pk, &cur); continue;
    case TK_PUNCT:
      c = x.s >= P_D_LB && x.s <= P_D_PASTE ? digraph[x.s - P_D_LB] : x.s < S_FIXED ? x.s : (u32)PS_OTHER;
      break;
    case TK_ID:
      c = is_kw(x.s) ? x.s : (u32)PS_ID;
      if (strict && (c == K_asm || (c == K_typeof && !p->a->abi->c23))) c = PS_ID;
      break;
    default: c = x.k < LEN(kind) && kind[x.k] ? kind[x.k] : (u32)PS_OTHER;
    }
    p->tk[n] = (u16)c, p->at[n] = i;
    if (c == P_LP || c == P_LB || c == P_LC) vpush(st, n);
    else if (c == P_RP || c == P_RB || c == P_RC) {
      u32 o = c == P_RP ? P_LP : c == P_RB ? P_LB : P_LC, k = st.n;
      while (k && p->tk[st.p[k - 1]] != o && (c == P_RC || p->tk[st.p[k - 1]] != P_LC)) k--;
      if (k && p->tk[st.p[k - 1]] == o) p->mate[st.p[k - 1]] = n, st.n = k - 1;
    }
    n++;
  }
  p->n = n, p->at[n] = p->at[n + 1] = nx;
  vfree(st);
  vfree(pk);
}
static void ps_setup(PS *p) {
  Ast *a = p->a;
  PsPriv *v = p->v;
  p->nn = str_n;
  p->nm = zalloc(p->nn * sizeof *p->nm);
  for (u32 i = 0; i < LEN(ps_words); i++) p->nm[ps_word_id[i]].w = ps_words[i].w;
  for (u32 i = 0; i < LEN(ps_bi); i++) p->nm[ps_bi_id[i]].w = (u16)(W_BI + i);
  for (u32 i = 0; i < 2 * LEN(ps_attr_names); i++)
    p->nm[ps_attr_id[i / 2][i & 1]].at = ps_attr_names[i / 2].k;
  a->bind = xalloc(0, a->nx * sizeof(u32));
  if (a->nx) memset(a->bind, 0xff, a->nx * sizeof(u32));
  p->tk = zalloc((a->nx + 4) * sizeof *p->tk);
  p->at = zalloc((a->nx + 4) * sizeof *p->at);
  p->mate = zalloc((a->nx + 4) * sizeof *p->mate);
  v->tmask = 1023, v->th = zalloc((v->tmask + 1) * sizeof *v->th);
  v->mmask = 511, v->mh = zalloc((v->mmask + 1) * sizeof *v->mh);
  (void)vgrow(a->nd, a->nx / 2 + 16);
  (void)vgrow(a->sy, a->nx / 8 + 16);
  vpush(a->nd, (Node){0});
  vpush(a->ty, (Type){0});
  vpush(v->tx, (PsTx){0});
  for (u32 k = TY_VOID; k <= TY_LDOUBLE; k++) ty_make(a, (Type){.k = (u8)k});
  p->szt = a->abi->sz_int == a->abi->sz_ptr ? TY_UINT
           : a->abi->sz_long == a->abi->sz_ptr ? TY_ULONG : TY_ULLONG;
  vpush(a->sc, ((CScope){NONE, 0, a->nx, SC_FILE}));
  p->fn = NONE, p->lim = ps_stack_limit();
}
Ast *cf_parse(const XTok *x, u32 n, const Abi *abi) {
  Ast *a = zalloc(sizeof *a);
  PsPriv *v = zalloc(sizeof *v);
  PS q = {.a = a, .v = v, .x = x}, *p = &q;
  v->abi = *abi;
  a->x = x, a->nx = n, a->abi = &v->abi, a->priv = v;
  ps_setup(p);
  ps_tokens(p);
  PsL l = {0};
  while (p->i < p->n) {
    u32 b = p->i, d = ps_external(p);
    if (p->i == b) p->i++;
    ps_add(p, &l, d);
  }
  a->root = l.head;
  free(p->nm), free(p->tk), free(p->at), free(p->mate);
  vfree(p->log);
  vfree(p->lab);
  vfree(p->tmp);
  vfree(p->pend);
  vfree(p->pack);
  vfree(p->buf);
  return a;
}
void cf_free(Env *e, Exp *x, Ast *a) {
  if (a) {
    PsPriv *v = a->priv;
    vfree(a->nd), vfree(a->ty), vfree(a->sy), vfree(a->sc), vfree(a->list), vfree(a->bad);
    vfree(v->tx), free(v->th), free(v->mh), free(v), free(a->bind), free(a);
  }
  if (x) {
    vfree(x->macro), vfree(x->pre);
    free(x->x), free(x->error), free(x);
  }
  if (!e) return;
  for (u32 i = 0; i < e->file.n; i++) {
    File *f = e->file.p[i];
    vfree(f->u), free(f->path), free(f->link), free(f);
  }
  vfree(e->file), vfree(e->own), vfree(e->quote), vfree(e->sys), vfree(e->frame), vfree(e->ask), vfree(e->ans);
  free(e->dir), free(e->arg), free(e);
}
void cf_init(void) {
  static bool done;
  if (!done) done = true, base_init(), lex_init(), ps_init_ids();
}
