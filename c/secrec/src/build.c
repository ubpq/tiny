#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#ifdef __linux__
#include <stdio_ext.h>
#endif
#include <sys/wait.h>
#include <unistd.h>
#include "../include/secrec.h"
#include "build.h"
#include "cfront.h"
#include "front.h"
#include "strip.h"

void mem_run(Module *m);

void build_init(Build *b) {
  memset(b, 0, sizeof *b);
  for (u32 i = 0; i < PASS_COUNT; i++) b->pass[i] = i != PASS_strip;
  b->opt.level = L_BALANCED, b->opt.cc = getenv("CC") && *getenv("CC") ? getenv("CC") : "cc";
}
bool build_pass(Build *b, const char *names, bool on) {
  static const char *const name[] = {
#define X(n) #n,
    PASSES(X)
#undef X
  };
  while (*names) {
    size_t k = strcspn(names, ",");
    u32 i = 0;
    while (i < PASS_COUNT && (strlen(name[i]) != k || memcmp(name[i], names, k))) i++;
    if (i == PASS_COUNT) return false;
    b->pass[i] = on, names += k + (names[k] == ',');
  }
  return true;
}
void build_seed(Build *b, const char *s) {
  seed_text(&b->opt.seed, s);
  if (strlen(s) != 64 || strspn(s, "0123456789abcdefABCDEF") != 64) warn("a seed that is not 64 hex digits can be guessed");
}

static bool live(const Fn *f) { return f->level != L_NONE && !(f->flags & FN_GONE) && f->blk.n; }
static void check(Module *m, const char *after) {
  for (u32 k = 0; k < m->fn.n; k++) {
    Buf why = {0};
    if (live(m->fn.p + k) && !ir_verify(m, m->fn.p + k, &why)) die("internal: after %s: %.*s", after, (int)why.n, why.p);
  }
}
static void dump(const Build *b, Module *m) {
  for (u32 k = 0; b->dump && k < m->fn.n; k++) {
    Buf t = {0};
    if (!live(m->fn.p + k) || (*b->dump && strcmp(b->dump, m->fn.p[k].name))) continue;
    ir_dump(m, m->fn.p + k, &t), fwrite(t.p, 1, t.n, stderr), free(t.p);
  }
}
static void opt_all(Module *m) {
  for (u32 k = 0; k < m->fn.n; k++) if (live(m->fn.p + k)) opt_run(m, m->fn.p + k);
}

static void syntax(const Build *b);

bool build_run(const Build *b, Module *m, Buf *out) {
  static Key key;
  const bool *on = b->pass;
  syntax(b);
  memset(m, 0, sizeof *m);
  m->opt = b->opt, m->opt.strings = on[PASS_strings] && !b->plain;
  if (b->key) key_load(&key, b->key, true);
  guard_use(m, b->key ? &key : NULL, 0);
  for (u32 i = 0; i < b->nin; i++) front_parse(m, b->in[i], (char **)b->flag, b->nflag);
  front_lower(m, front_main(m), b->keep, b->nkeep);
  check(m, "lowering");
  if (on[PASS_inline]) whole_inline(m), check(m, "inline");
  if (on[PASS_cut]) whole_cut(m), check(m, "cut");
  if (on[PASS_opt]) opt_all(m), check(m, "opt");
  if (on[PASS_mem]) mem_run(m), check(m, "mem");
  if (on[PASS_mem] && on[PASS_opt]) opt_all(m), check(m, "the second opt");
  if (on[PASS_place]) whole_place(m), check(m, "place");
  front_prune(m);
  if (on[PASS_strip]) {
    for (u32 k = 0, n = m->fn.n; k < n; k++) if (live(m->fn.p + k)) strip_nests(m, m->fn.p + k);
    check(m, "strip");
  }
  dump(b, m);
  u32 made = m->fn.n, *was = xalloc(NULL, (made + 1) * sizeof *was);
  for (u32 k = 0; k < made; k++) was[k] = m->fn.p[k].body.n;
  if (on[PASS_vm] && !b->plain) vm_build(m);
  if (on[PASS_hard] && !b->plain) hard_build(m);
  for (u32 k = 0; k < m->fn.n; k++) {
    Fn *f = m->fn.p + k;
    if (!live(f) || f->body.n > (k < made ? was[k] : 0)) continue;
    if (!b->plain && on[PASS_vm] && on[PASS_hard]) die("internal: no code was made for %s", f->src ? f->src : f->name);
    irc_fn(m, f, 0);
  }
  free(was), whole_finish(m);
  bool all = on[PASS_vm] && on[PASS_hard] && on[PASS_guard] && !b->plain, safe = guard_build(m);
  if (all && !safe) die("internal: the protected code does not use the guard");
  front_splice(m, out);
  return safe;
}

static void syntax(const Build *b) {
  Vec(char *) args = {0};
  Buf msg = {0};
  char *cc = xfmt("%s", b->opt.cc), *save = NULL;
  if (!access(cc, X_OK)) vpush(args, cc);
  else for (char *s = strtok_r(cc, " \t", &save); s; s = strtok_r(NULL, " \t", &save)) vpush(args, s);
  if (!args.n) die("no compiler given");
  for (u32 i = 0; i < b->nflag; i++) vpush(args, b->flag[i]);
  vpush(args, "-fsyntax-only"), vpush(args, "-D__SECREC__=1"), vpush(args, "-w");
  vpush(args, "-x"), vpush(args, "c");
  for (u32 i = 0; i < b->nin; i++) vpush(args, b->in[i]);
  vpush(args, NULL);
  int r = cf_run(args.p, NULL, &msg, true);
  if (r && msg.n) die("%s", msg.p);
  if (r) die("%s failed to check %s", b->opt.cc, b->in[0]);
  free(msg.p), free(args.p), free(cc);
}

static void api_exit(void) { fflush(stderr), _exit(1); }

static void send_all(int fd, const char *p, size_t n) {
  while (n) {
    ssize_t k = write(fd, p, n);
    if (k < 0 && errno == EINTR) continue;
    if (k <= 0) die("cannot write generated C: %s", strerror(errno));
    p += k, n -= (size_t)k;
  }
}
static char *read_all(FILE *f) {
  int fd = fileno(f);
  off_t n = lseek(fd, 0, SEEK_END);
  if (n < 0 || (u64)n >= SIZE_MAX) return NULL;
  char *p = malloc((size_t)n + 1);
  if (!p) return NULL;
  for (off_t at = 0; at < n;) {
    ssize_t k = pread(fd, p + at, (size_t)(n - at), at);
    if (k < 0 && errno == EINTR) continue;
    if (k <= 0) return free(p), NULL;
    at += k;
  }
  return p[n] = 0, p;
}
static int api_fail(char **error, const char *why) {
  if (error) *error = strdup(why);
  return 1;
}
int secrec_protect(const SecrecOptions *o, const char *const *files, unsigned nfiles, char **code, char **error) {
  static const Level level[] = {L_BALANCED, L_FAST, L_MAX};
  static const SecrecOptions none;
  if (error) *error = NULL;
  if (!code) return api_fail(error, "secrec: missing code output");
  *code = NULL;
  if (code == error) return 1;
  if (!o) o = &none;
  if (!files || !nfiles) return api_fail(error, "secrec: no input files");
  for (unsigned i = 0; i < nfiles; i++)
    if (!files[i] || !*files[i]) return api_fail(error, "secrec: missing input path");
  if ((unsigned)o->level >= LEN(level)) return api_fail(error, "secrec: invalid level");
  for (unsigned i = 0; i < o->nflags; i++)
    if (!o->flags || !o->flags[i]) return api_fail(error, "secrec: missing compiler flag");

  FILE *text = tmpfile(), *said = text ? tmpfile() : NULL;
  pid_t pid = text && said ? fork() : -1;
  if (!pid) {
    Build b;
    Module m;
    Buf out = {0};
    int fd = fcntl(fileno(text), F_DUPFD_CLOEXEC, 3);
    fclose(text);
    if (dup2(fileno(said), 2) < 0 || atexit(api_exit)) _exit(1);
    if (fileno(said) != 2) fclose(said);
#ifdef __linux__
    __fpurge(stderr);
#else
    fpurge(stderr);
#endif
    clearerr(stderr);
    signal(SIGCHLD, SIG_DFL);
    if (fd < 0) die("cannot open output file");
    build_init(&b);
    b.in = (char *const *)files, b.nin = nfiles, b.flag = o->flags, b.nflag = o->nflags, b.key = o->key;
    b.opt.level = level[o->level], b.opt.small = o->small;
    if (o->cc) b.opt.cc = o->cc;
    if (o->seed) build_seed(&b, o->seed);
    else if (!seed_random(&b.opt.seed)) die("no random numbers");
    build_run(&b, &m, &out);
    send_all(fd, out.p, out.n);
    _exit(close(fd) || fflush(stderr) || ferror(stderr));
  }
  int st;
  pid_t done = -1;
  if (pid > 0) do done = waitpid(pid, &st, 0); while (done < 0 && errno == EINTR);
  int err = errno;
  bool ok = done > 0 && WIFEXITED(st) && !WEXITSTATUS(st);
  char *msg = done > 0 && error ? read_all(said) : NULL;
  if (ok && (!error || msg)) *code = read_all(text);
  if (text) fclose(text);
  if (said) fclose(said);
  if (done < 0) return api_fail(error, strerror(err));
  if (ok && *code && **code) {
    if (error) *error = msg;
    return 0;
  }
  free(*code), *code = NULL;
  if (!WIFSIGNALED(st) && msg && *msg && !ok) return *error = msg, 1;
  free(msg);
  if (WIFSIGNALED(st)) return api_fail(error, strsignal(WTERMSIG(st)));
  return api_fail(error, ok ? "secrec: cannot read generated C" : "secrec: build failed");
}
