#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif
#include "src/build.h"
#include "src/cfront.h"

static const char Usage[] =
  "usage: secrec in.c... -o out [-l fast|balanced|max] [-Os] [-k key] [-g] [-s] [--seed text] [-- cflags]\n"
  "       secrec license key name [days] [machine]\n";
static const char Help[] =
  "Protect a C program: compile, link and sign it, or write C when out ends in .c.\n"
  "  -o OUT     The program, object file or C file to write.\n"
  "  -l LEVEL   How much protection (default balanced).\n"
  "  -Os        Prefer a small program over a fast one.\n"
  "  -k KEY     Key file for sealed functions and licenses, created if missing.\n"
  "  -g         Golf the result with golfc.\n"
  "  -s         Say nothing on success.\n"
  "  --seed T   Repeat a build: 64 hex digits, or other text.\n"
  "  --stats    Report build counts and sizes.\n"
  "Flags after -- go to the compiler. CC names the compiler (default cc).\n"
  "GOLFC selects golfc for -g (default ../golfc/golfc beside secrec, then PATH).\n";

static char Dir[1024];
static char *Tmp_out;
static volatile sig_atomic_t Child;

static void clean(void) {
  static const char *const name[] = {"in.c", "gold.c", "out", "native"};
  char p[sizeof Dir + 16];
  if (Tmp_out) unlink(Tmp_out);
  if (!*Dir) return;
  for (u32 i = 0; i < LEN(name); i++) snprintf(p, sizeof p, "%s/%s", Dir, name[i]), unlink(p);
  rmdir(Dir);
}
static void stopped(int sig) {
  if (Child) kill((pid_t)Child, sig);
  clean(), signal(sig, SIG_DFL), raise(sig);
}
static const char *in_dir(const char *name) {
  if (!*Dir) {
    const char *t = getenv("TMPDIR");
    if (snprintf(Dir, sizeof Dir, "%s/secrec.XXXXXX", t && *t ? t : "/tmp") >= (int)sizeof Dir || !mkdtemp(Dir)) *Dir = 0, die("cannot make a temporary directory");
  }
  return xfmt("%s/%s", Dir, name);
}
static bool ends(const char *s, const char *tail) {
  size_t n = strlen(s), k = strlen(tail);
  return n > k && !strcmp(s + n - k, tail);
}
static void write_file(const char *path, const Buf *b, mode_t mode) {
  Tmp_out = xfmt("%s.XXXXXX", path);
  int fd = mkstemp(Tmp_out);
  if (fd < 0) Tmp_out = NULL, die("cannot write %s: %s", path, strerror(errno));
  for (size_t at = 0; at < b->n;) {
    ssize_t k = write(fd, b->p + at, b->n - at);
    if (k < 0 && errno == EINTR) continue;
    if (k <= 0) die("cannot write %s: %s", path, strerror(errno));
    at += (size_t)k;
  }
  if (fchmod(fd, mode) || close(fd) || rename(Tmp_out, path)) die("cannot write %s: %s", path, strerror(errno));
  free(Tmp_out), Tmp_out = NULL;
}
static mode_t mode_of(void) {
  mode_t m = umask(0);
  return umask(m), 0666 & ~m;
}

typedef Vec(char *) Args;
static void words(Args *a, const char *s) {
  char *t = xfmt("%s", s), *save = NULL;
  if (!access(t, X_OK)) vpush(*a, t);
  else for (char *w = strtok_r(t, " \t", &save); w; w = strtok_r(NULL, " \t", &save)) vpush(*a, w);
}
static void add(Args *a, const char *s) { vpush(*a, (char *)s); }
static int run(Args *a, bool loud) {
  vpush(*a, NULL), a->n--;
  fflush(NULL);
  pid_t pid = fork();
  if (pid < 0) die("cannot run %s: %s", a->p[0], strerror(errno));
  if (!pid) {
    if (!loud) {
      int fd = open("/dev/null", O_WRONLY);
      dup2(fd, 1), dup2(fd, 2);
    }
    execvp(a->p[0], a->p);
    fprintf(stderr, "secrec: cannot run %s: %s\n", a->p[0], strerror(errno)), _exit(127);
  }
  int st = -1;
  Child = pid;
  while (pid > 0 && waitpid(pid, &st, 0) < 0 && errno == EINTR);
  Child = 0;
  return WIFEXITED(st) ? WEXITSTATUS(st) : -1;
}

static const char *home(void) {
  static char p[4096];
#ifdef __APPLE__
  uint32_t n = sizeof p;
  char raw[4096];
  if (_NSGetExecutablePath(raw, &n) || !realpath(raw, p)) *p = 0;
#else
  ssize_t n = readlink("/proc/self/exe", p, sizeof p - 1);
  p[n > 0 ? n : 0] = 0;
#endif
  char *s = strrchr(p, '/');
  return *(s ? s : p) = 0, p;
}

static void compile(const Build *b, Args *const src, const Args *obj, const char *out, bool link, bool strip) {
  Args a = {0};
  words(&a, b->opt.cc);
  add(&a, b->opt.small ? "-Os" : "-O3"), add(&a, "-fomit-frame-pointer");
  add(&a, "-fno-asynchronous-unwind-tables"), add(&a, "-fno-unwind-tables"), add(&a, "-fno-ident");
  if (!link) add(&a, "-c");
  for (u32 i = 0; i < src->n; i++) add(&a, src->p[i]);
  for (u32 i = 0; i < obj->n; i++) add(&a, obj->p[i]);
#ifdef __APPLE__
  if (link) add(&a, "-Wl,-dead_strip");
  if (link && strip) add(&a, "-Wl,-x"), add(&a, "-Wl,-S");
#else
  add(&a, "-ffunction-sections"), add(&a, "-fdata-sections");
  if (link) add(&a, "-Wl,--gc-sections");
  if (link && strip) add(&a, "-s");
#endif
  for (u32 i = 0; i < b->nflag; i++) add(&a, b->flag[i]);
  add(&a, "-w"), add(&a, "-o"), add(&a, out);
  int st = run(&a, true);
  free(a.p);
  if (st) die("%s", strip ? "the protected program did not compile" : "the program does not compile");
}
static void outside(const Args *obj, Args *keep) {
  for (u32 i = 0; i < obj->n; i++) {
    Buf t = {0};
    if (cf_run((char *[]){"nm", "-u", obj->p[i], NULL}, NULL, &t, false)) die("cannot read the symbols of %s", obj->p[i]);
    bput(&t, "", 0);
    char *save = NULL;
    for (char *w = strtok_r(t.p, " \t\n", &save); w; w = strtok_r(NULL, " \t\n", &save)) {
      if (strlen(w) < 2 || ends(w, ":")) continue;
      vpush(*keep, xfmt("%s", w));
      if (*w == '_') vpush(*keep, xfmt("%s", w + 1));
    }
    free(t.p);
  }
}
static u64 size_of(const char *path) {
  struct stat st;
  return stat(path, &st) ? 0 : (u64)st.st_size;
}
static void cc_word(Buf *cc, const char *s) {
  if (cc->n) bputs(cc, " ");
  bputs(cc, "'");
  for (; *s; s++) {
    if (*s == '\'') bputs(cc, "'\\''");
    else vpush(*cc, *s);
  }
  bputs(cc, "'");
}
static void golf(const char *in, const char *out, const Build *b, bool program) {
  const char *tool = getenv("GOLFC");
  if (!tool || !*tool) {
    const char *dir = home(), *near = xfmt("%s/../golfc/golfc", dir);
    tool = *dir && !access(near, X_OK) ? near : "golfc";
  }
  Args a = {0};
  Buf cc = {0};
  if (!access(b->opt.cc, X_OK)) cc_word(&cc, b->opt.cc);
  else bputs(&cc, b->opt.cc);
  for (u32 i = 0; i < b->nflag; i++) {
    const char *f = b->flag[i];
    if (!strcmp(f, "-L") || !strcmp(f, "-l") || !strcmp(f, "-framework")) { i++; continue; }
    if (!strncmp(f, "-l", 2) || !strncmp(f, "-L", 2) || !strncmp(f, "-O", 2) || !strncmp(f, "-Wl,", 4)) continue;
    cc_word(&cc, f);
  }
  add(&a, tool), add(&a, in), add(&a, "-o"), add(&a, out);
  add(&a, "--cc"), add(&a, cc.p), add(&a, "--budget"), add(&a, "60s"), add(&a, "--progress"), add(&a, "none");
  if (program) add(&a, "--whole-program");
  for (u32 i = 0; i < b->nkeep; i++) add(&a, "--keep"), add(&a, b->keep[i]);
  int st = run(&a, false);
  if (st == 127) die("cannot run %s (set GOLFC to its path)", tool);
  if (st) die("%s failed to golf the result (status %d)", tool, st);
  free(a.p), free(cc.p);
}
static int usage(void) { return fputs(Usage, stderr), 2; }

int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], "license")) return license_main(argc - 1, argv + 1);
  Build b;
  Args src = {0}, obj = {0}, flag = {0}, keep = {0};
  const char *out = NULL, *seed = NULL;
  bool golfed = false, silent = false;
  build_init(&b);
  for (int i = 1; i < argc; i++) {
    const char *s = argv[i], *v = i + 1 < argc ? argv[i + 1] : NULL;
#define TAKES(x) (!strcmp(s, x) && (v ? (i++, true) : (exit(usage()), false)))
    if (!strcmp(s, "-h") || !strcmp(s, "--help")) return fputs(Usage, stdout), fputs(Help, stdout), 0;
    if (!strcmp(s, "--")) {
      while (++i < argc) add(&flag, argv[i]);
    } else if (TAKES("-o")) out = v;
    else if (TAKES("-k")) b.key = v;
    else if (TAKES("--seed")) seed = v;
    else if (TAKES("-l")) {
      b.opt.level = !strcmp(v, "fast") ? L_FAST : !strcmp(v, "balanced") ? L_BALANCED : !strcmp(v, "max") ? L_MAX : L_NONE;
      if (b.opt.level == L_NONE) return usage();
    } else if (!strcmp(s, "-Os")) b.opt.small = true;
    else if (!strcmp(s, "-g")) golfed = true;
    else if (!strcmp(s, "-s")) silent = true;
    else if (!strcmp(s, "--stats")) b.opt.stats = true;
    else if (!strcmp(s, "--plain")) b.plain = true;
    else if (!strcmp(s, "--dump-ir")) b.dump = "";
    else if (!strncmp(s, "--dump-ir=", 10)) b.dump = s + 10;
    else if (TAKES("--skip") || TAKES("--with")) {
      if (!build_pass(&b, v, !strcmp(s, "--with"))) return usage();
    } else if (*s == '-') return usage();
    else if (ends(s, ".c")) add(&src, s);
    else if (ends(s, ".o") || ends(s, ".a") || ends(s, ".so") || ends(s, ".dylib")) add(&obj, s);
    else return usage();
#undef TAKES
  }
  if (!src.n || !out) return usage();
  atexit(clean);
  signal(SIGINT, stopped), signal(SIGTERM, stopped), signal(SIGHUP, stopped);
  Args user = flag;
  flag = (Args){0};
  const char *inc = xfmt("%s/include", home());
  if (!access(inc, R_OK)) add(&flag, xfmt("-I%s", inc));
  for (u32 i = 0; i < user.n; i++) add(&flag, user.p[i]);
  outside(&obj, &keep);
  b.in = src.p, b.nin = src.n, b.flag = flag.p, b.nflag = flag.n, b.keep = keep.p, b.nkeep = keep.n;
  if (seed) build_seed(&b, seed);
  else if (!seed_random(&b.opt.seed)) die("the system gives no random numbers");

  Args none = {0}, one = {0};
  Module m;
  Buf code = {0};
  bool safe = build_run(&b, &m, &code);
  bool as_c = ends(out, ".c"), link = !as_c && !ends(out, ".o");
  if (golfed) {
    const char *raw = in_dir("in.c"), *small = in_dir("gold.c");
    write_file(raw, &code, 0600), golf(raw, small, &b, link);
    u32 before = code.n;
    code.n = 0;
    if (!cf_read(small, &code) || !code.n) die("golfc wrote nothing");
    if (b.opt.stats) fprintf(stderr, "secrec: golfc %u -> %u bytes\n", before, code.n);
  }
  if (as_c) return write_file(out, &code, mode_of()), 0;
  const char *text = in_dir("in.c"), *made = in_dir("out");
  write_file(text, &code, 0600), add(&one, text);
  compile(&b, &one, link ? &obj : &none, made, link, true);
  if (link && safe) {
    if (!guard_finish(made, out, NULL)) die("the finished program could not be sealed");
  } else {
    Buf bin = {0};
    if (!cf_read(made, &bin)) die("cannot read %s", made);
    write_file(out, &bin, mode_of() | (link ? (mode_of() & 0444) >> 2 : 0));
  }
  if (b.opt.stats && link) {
    const char *plain = in_dir("native");
    compile(&b, &src, &obj, plain, true, false);
    fprintf(stderr, "secrec: native %llu bytes, protected %llu bytes\n", (unsigned long long)size_of(plain), (unsigned long long)size_of(out));
  }
  if (!silent && isatty(2)) fprintf(stderr, "secrec: wrote %s, %llu bytes\n", out, (unsigned long long)size_of(out));
  return 0;
}
