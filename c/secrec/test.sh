#!/bin/bash
set -u
cd "$(dirname "$0")" || exit 2
SMOKE=
case ${1:-quick} in
smoke) FULL=0 SMOKE=1; shift; PARTS=${*:-programs pi} ;;
quick) FULL=0; shift $(($# > 0)); PARTS=${*:-build programs fuzz hide golf pi} ;;
full) FULL=1; shift; PARTS=${*:-build programs fuzz hide golf cross pi} ;;
*) echo "usage: [FLAGS=options] test.sh [smoke|quick|full] [build|programs|fuzz|hide|golf|cross|pi]..." >&2; exit 2 ;;
esac
JOBS=${JOBS:-$(getconf _NPROCESSORS_ONLN)} CC=${CC:-cc} PI=${PI:-../pi/pi.c} GOLFC=${GOLFC:-../golfc/golfc} LIMIT=${LIMIT:-240} FLAGS=${FLAGS:-}
export CC GOLFC
W=$(mktemp -d "${TMPDIR:-/tmp}/secrec.XXXXXX") || exit 2
S=$W/secrec MAC=
ln -s "$PWD/include" "$W/include" || exit 2
[ "$(uname)" = Darwin ] && MAC=1
GCC=$(ls /opt/homebrew/bin/gcc-[0-9]* /usr/local/bin/gcc-[0-9]* /usr/bin/gcc-[0-9]* 2>/dev/null | sort -t- -k2 -n | tail -1)
CLANG=$(command -v clang) COMPILERS="$CLANG $GCC" SRC="secrec.c src/*.c"
export XDG_CACHE_HOME=$W/cache
mkdir "$W/fail" "$W/skip"
mkfifo "$W/gate" && exec 9<>"$W/gate" && rm "$W/gate"
for ((i = 0; i < JOBS; i++)); do echo >&9; done
finish() { [ -n "${KEEP:-}" ] && echo "kept $W" || rm -rf "$W"; }
trap finish EXIT
trap 'kill $(jobs -p) 2>/dev/null; exit 130' INT TERM

ok() { printf 'ok    %s\n' "$1"; }
no() { printf 'FAIL  %s\n' "$1"; : >"$W/fail/$(echo "$1" | tr -c 'A-Za-z0-9\n' _)"; }
skip() { printf 'SKIP  %s\n' "$1"; }
limit() { perl -e 'alarm shift; exec @ARGV or exit 127' "$@"; }
size() { wc -c <"$1" | tr -d ' '; }
cpu() { perl -e 'open my $o, ">&", \*STDOUT; open STDOUT, ">", "/dev/null"; system @ARGV; my @t = times; printf $o "%.2f", $t[2] + $t[3]' "$@"; }
ratio() { perl -e 'printf "%.2f", $ARGV[0] / ($ARGV[1] || 0.01)' "$1" "$2"; }
below() { perl -e 'exit !($ARGV[0] <= $ARGV[1])' "$1" "$2"; }
check() {
  local n=$1 d; shift; d=$(mktemp -d "$W/job.XXXXXX")
  if (D=$d; "$@") >"$d/log" 2>&1; then ok "$n"; else printf '%s\n%s\n' "$(no "$n")" "$(tail -6 "$d/log" | LC_ALL=C tr -cd '\n\40-\176' | cut -c1-300 | sed 's/^/      /')"; fi
  [ -n "${KEEP:-}" ] || rm -rf "$d"
}
job() { read -r <&9; { check "$@"; echo >&9; } & }
settle() { wait; }

protect() { limit "$LIMIT" "$S" $FLAGS "$@"; }
record() {
  local p=$1 o=$2; shift 2
  limit 120 "$p" "$@" >"$o" 2>"$o.err" </dev/null; echo "exit $?" >>"$o"
}
same() {
  local want=$1 p=$2; shift 2
  record "$p" "$D/got" "$@"; cmp "$want" "$D/got" || { diff "$want" "$D/got" | head -4; cat "$D/got.err"; return 1; }
}
inputs() { case $1 in lang) echo "42 7 1000" ;; loops) echo "1 99" ;; memory) echo "13 40" ;; part) echo "1 x" ;; esac; }
files() { [ "$1" = part ] && echo "test/part_a.c test/part_b.c" || echo "test/$1.c"; }
compare_all() { local a; for a in $(inputs "$1"); do same "$W/want.$1.$a" "$2" "$a" || return 1; done; }
reference() {
  local p a
  for p in lang loops memory part; do
    $CC -w -O1 -ffp-contract=off -pthread $(files $p) -o "$W/native.$p" -lm || return 1
    for a in $(inputs $p); do record "$W/native.$p" "$W/want.$p.$a" "$a"; done
  done
}
finished() { protect $(files "$1") -o "$D/x" $2 --seed "$3" -- -ffp-contract=off && compare_all "$1" "$D/x"; }
source_form() {
  CC=$4 protect $(files "$1") -o "$D/x.c" $2 --seed "$3" -- -ffp-contract=off && $4 -w -ffp-contract=off -pthread $5 "$D/x.c" -o "$D/x" -lm && compare_all "$1" "$D/x"
}
clean_warnings() { CC=$3 protect $(files "$1") -o "$D/x.c" $2 --seed w && $3 -Wall -Wextra -Werror -O2 -c "$D/x.c" -o "$D/x.o"; }
sanitizer() {
  echo 'int main(void){return 0;}' >"$W/empty.c"
  local c; for c in $COMPILERS; do
    $c -fsanitize="$1" "$W/empty.c" -o "$W/empty.$1" 2>/dev/null && limit 20 "$W/empty.$1" >/dev/null 2>&1 && { echo "$c"; return; }
  done
}

part_build() {
  local c
  for c in $COMPILERS; do job "warnings, $(basename "$c")" $c -std=gnu11 -O2 -Wall -Wextra -Werror $SRC -o "$W/w.$(basename "$c")" -lm -pthread; done
  job "C API" api
  job "C frontend" frontend
  job "failed builds preserve the previous output" preserve
  job "sanitized secrec gives the same output" self_check
}
frontend() {
  local a=$D/client.c b=$D/library.c
  printf '#define FRONT_CLIENT\n#include "%s/test/front.c"\n' "$PWD" >"$a" || return 1
  printf '#define FRONT_LIBRARY\n#include "%s/test/front.c"\n' "$PWD" >"$b" || return 1
  protect test/front.c -o "$D/x" --seed 1 && limit 20 "$D/x" &&
    protect "$a" "$b" -o "$D/x" --seed 2 && limit 20 "$D/x" &&
    protect "$b" "$a" -o "$D/x" --seed 3 && limit 20 "$D/x"
}
api() {
  $CC -std=gnu11 -O1 test/api.c src/*.c -o "$D/api" -lm -pthread &&
    limit "$LIMIT" "$D/api" >"$D/x.c" && $CC -w -O1 "$D/x.c" -o "$D/x" -lm -pthread && limit 20 "$D/x"
}
preserve() {
  cp test/part.h "$D/old" || return 1
  GOLFC=/usr/bin/true protect test/part_b.c -g -o "$D/old" --seed 2 && return 1
  cmp test/part.h "$D/old" || return 1
  protect test/part_b.c -o "$D/old" --seed 2 -- -Wl,-secrec-invalid-option && return 1
  cmp test/part.h "$D/old"
}
self_check() {
  local f=undefined p
  [ -n "$ASAN" ] && f=address,undefined
  ${ASAN:-$CC} -std=gnu11 -O1 -g -fsanitize=$f -fno-sanitize-recover=undefined $SRC -o "$D/s" -lm -pthread || return 1
  for p in lang memory; do
    protect test/$p.c -o "$D/a.c" --seed q && ASAN_OPTIONS=detect_leaks=0 limit 900 "$D/s" test/$p.c -o "$D/b.c" --seed q && cmp "$D/a.c" "$D/b.c" || return 1
  done
}

MODES=("" "-Os" "-l fast" "-l max" "-l max -Os")
[ -n "$SMOKE" ] && MODES=("")
part_programs() {
  local p m c s
  job "memory, source form, -O0" source_form memory "" 1 "$CC" -O0
  if [ -n "$SMOKE" ]; then for p in lang loops memory part; do job "$p" finished $p "" 1; done; return; fi
  for p in lang loops memory part; do
    for m in "${MODES[@]}"; do
      job "$p ${m:-default}" finished $p "$m" 1
      [ $FULL = 1 ] && for s in 2 3 4 5; do job "$p ${m:-default}, seed $s" finished $p "$m" $s; done
    done
    for c in $COMPILERS; do
      for m in "" "-l fast" "-l max"; do
        job "$p ${m:-default}, source form, $(basename "$c") -O2" source_form $p "$m" 11 "$c" -O2
        [ $FULL = 1 ] && for s in -O0 -O3 -Os; do job "$p ${m:-default}, source form, $(basename "$c") $s" source_form $p "$m" 12 "$c" $s; done
        [ $FULL = 1 ] && job "$p ${m:-default}, no warnings, $(basename "$c")" clean_warnings $p "$m" "$c"
      done
    done
    job "$p, undefined behaviour sanitizer" source_form $p "" 13 "$CLANG" "-O1 -fsanitize=undefined -fno-sanitize-recover=undefined"
    [ $FULL = 1 ] && job "$p fast, undefined behaviour sanitizer" source_form $p "-l fast" 13 "$CLANG" "-O1 -fsanitize=undefined -fno-sanitize-recover=undefined"
    if [ -n "$ASAN" ]; then job "$p, address sanitizer" source_form $p "" 14 "$ASAN" "-O1 -fsanitize=address"
    elif [ -n "$MAC" ]; then job "$p, guarded malloc" guarded $p; fi
  done
  [ -z "$ASAN" ] && skip "address sanitizer: an empty program does not start under it here"
}
guarded() {
  protect $(files "$1") -o "$D/x" --seed 15 -- -ffp-contract=off || return 1
  export MallocScribble=1 MallocPreScribble=1 MallocGuardEdges=1
  compare_all "$1" "$D/x"
}

part_fuzz() {
  $CC -O1 test/fuzz.c -o "$W/gen" || { no "fuzz generator"; return; }
  local n=6 each=5 i m
  [ $FULL = 1 ] && n=60 each=20
  for ((i = 0; i < n; i++)); do
    m=${MODES[$((i % 5))]}
    job "fuzz $((i * each + 1))..$((i * each + each)) ${m:-default}" fuzz_batch $((i * each + 1)) $each "$m"
  done
}
fuzz_batch() {
  local i bad=0
  for ((i = $1; i < $1 + $2; i++)); do
    "$W/gen" $i >"$D/f.c" && $CC -w -O1 -ffp-contract=off "$D/f.c" -o "$D/native" && record "$D/native" "$D/want" || return 1
    protect "$D/f.c" -o "$D/x" $3 --seed $i -- -ffp-contract=off && same "$D/want" "$D/x" || { echo "program $i"; bad=1; }
  done
  return $bad
}

part_hide() {
  local m
  for m in "" "-Os" "-l max" "-l fast"; do
    job "nothing readable in the program ${m:-default}" unreadable "$m"
    job "deterministic per seed, different between seeds ${m:-default}" seeds "$m"
  done
  for m in $COMPILERS; do for o in -O0 -O2 -O3; do job "no strings, $(basename "$m") $o" no_strings "$m" $o; done; done
  job "nothing left native" nothing_native
  for m in "" "-Os"; do for o in 1 2 3; do job "changed bytes stop the program ${m:-default}, round $o" patched "$m" $o; done; done
  if command -v lldb >/dev/null && limit 100 lldb -b -o run "$W/native.part" 2>&1 </dev/null | grep -q "triangle shape"; then job "stops under a debugger" debugged
  else skip "stops under a debugger: lldb cannot run programs here"; fi
}
TEXTS=("Serial number" "Hidden entrance" "open sesame" "anonymous customer" "triangle shape" "square shape" "%016lx" "%04lx-%04lx")
NAMES="private_digest private_check part_shape part_area part_name part_free part_step part_limit secret_ratio rounds kinds next"
VALUES="428a2f98d728ae22 7137449123ef65cd b5c0fbcfec4d3b2f e9b5dba58189dbbc 51ed270b9f4a7c15 ff51afd7ed558ccd 2545f491 4005bf0a8b145769 400921fb54442d18"
texts_absent() { local t; for t in "${TEXTS[@]}"; do ! LC_ALL=C grep -aqF -- "$t" "$1" || { echo "found: $t"; return 1; }; done; }
unreadable() {
  protect test/part_a.c test/part_b.c -o "$D/x" $1 --seed 21 && protect test/part_a.c test/part_b.c -o "$D/x.c" $1 --seed 21 || return 1
  texts_absent "$D/x" && texts_absent "$D/x.c" || return 1
  local n v bad=0
  for n in $NAMES; do nm "$D/x" 2>/dev/null | grep -qw "_\{0,1\}$n" && { echo "symbol $n"; bad=1; }; done
  [ "$(nm "$D/x" 2>/dev/null | grep -c ' [tTdDbBsS] ')" -le 3 ] || { nm "$D/x" | grep ' [tTdDbBsS] ' | head -5; bad=1; }
  for v in $VALUES; do
    perl -e 'local $/; open F, "<:raw", $ARGV[0]; my $h = $ARGV[1]; my $b = pack(length $h > 8 ? "Q<" : "L<", hex $h); exit(index(<F>, $b) >= 0)' "$D/x" $v || { echo "value $v"; bad=1; }
    perl -e 'no warnings; local $/; open F, $ARGV[0]; my $t = <F>; my $v = hex $ARGV[1]; exit($t =~ /\b(0x0*$ARGV[1]|$v)/i)' "$D/x.c" $v || { echo "value $v in the source form"; bad=1; }
  done
  return $bad
}
seeds() {
  local a
  for a in 1 1 2; do protect test/part_a.c test/part_b.c -o "$D/$a.c" $1 --seed $a || return 1; [ -f "$D/first.c" ] || cp "$D/1.c" "$D/first.c"; done
  cmp "$D/1.c" "$D/first.c" || return 1
  perl -e 'sub words { local $/; open F, $_[0]; my %w; $w{$_}++ for <F> =~ /\b(?:[A-Za-z]\w{5,}|\d{6,})\b/g; %w } my %a = words $ARGV[0]; my %b = words $ARGV[1];
    my $n = grep { $b{$_} } keys %a; printf "%d of %d long tokens in common\n", $n, scalar keys %a; exit($n * 4 > keys %a)' "$D/1.c" "$D/2.c"
}
no_strings() {
  CC=$1 protect test/part_a.c test/part_b.c -o "$D/x.c" --seed 22 && $1 -w $2 "$D/x.c" -o "$D/x" -lm -pthread && compare_all part "$D/x" && texts_absent "$D/x" || return 1
  CC=$1 protect test/lang.c -o "$D/y.c" -l fast --seed 22 && $1 -w $2 "$D/y.c" -o "$D/y" -lm -pthread || return 1
  local t; for t in "Protected Text" "exit handler" "thread text" "before main" "literal \"quoted\""; do ! LC_ALL=C grep -aqF -- "$t" "$D/y" || { echo "found: $t"; return 1; }; done
}
nothing_native() {
  local p f
  for p in loops memory part; do
    protect $(files $p) -o "$D/x.c" --seed "$(printf %064x 23)" 2>"$D/err" || return 1
    [ ! -s "$D/err" ] || { cat "$D/err"; return 1; }
    $CC -E -P -w "$D/x.c" >"$D/out.i" || return 1
    for f in $(files $p); do shared_code "$f" "$D/out.i" || return 1; done
  done
}
shared_code() {
  perl -e 'sub tokens { local $/; open F, $_[0]; my $t = <F>; $t =~ s/^#.*$//mg;
      map { /^[A-Za-z_]/ && !/^(?:if|else|for|while|do|switch|case|return|break|continue|goto)$/ ? "n" : $_ } $t =~ /"(?:\\.|[^"\\])*"|[A-Za-z_]\w*|\d[\w.]*|->|\+\+|--|<<|>>|&&|\|\||[-+*\/%&|^<>=!]=|\S/g }
    sub runs { my $t = shift; map { join " ", @$t[$_ .. $_ + 15] } 0 .. $#$t - 15 }
    sub bodies { my ($d, $last, @b) = (0, ""); for (@_) { if ($d) { push @{$b[-1]}, $_; $d += /^\{$/ ? 1 : /^\}$/ ? -1 : 0 } elsif ($_ eq "{" && $last eq ")") { $d = 1; push @b, [] } $last = $_ } @b }
    my @a = bodies tokens $ARGV[0]; my %b = map { $_ => 1 } map { runs($_) } bodies tokens $ARGV[1]; my @r = map { runs($_) } @a; my $n = grep { $b{$_} } @r;
    printf "%s: %d of %d code fragments also in the output\n", $ARGV[0], $n, scalar @r; exit(!@r || $n * 50 > @r)' "$1" "$2"
}
patched() {
  protect test/part_a.c test/part_b.c -o "$D/x" $1 --seed "p$2" && compare_all part "$D/x" || return 1
  local i r wrong=0 crash=0 stop=0 alive=0 n=8
  [ $FULL = 1 ] && n=30
  for ((i = 0; i < n; i++)); do
    perl -e 'my ($in, $out, $seed) = @ARGV; srand $seed; my @s;
      if (`uname` =~ /Darwin/) { my $t = `otool -l $in`; push @s, [$2, hex $1] while $t =~ /sectname __(?:text|const|data)\n.*\n.*\n\s+size (\S+)\n\s+offset (\d+)/g }
      else { my $t = `readelf -SW $in`; push @s, [hex $1, hex $2] while $t =~ / \.(?:text|rodata|data) +PROGBITS +\S+ +(\S+) +(\S+)/g }
      @s = grep { $_->[0] && $_->[1] > 64 } @s or die "no sections"; my $all = 0; $all += $_->[1] for @s;
      my $k = int rand $all; my $at; for (@s) { if ($k < $_->[1]) { $at = $_->[0] + $k; last } $k -= $_->[1] }
      local $/; open F, "<:raw", $in; my $b = <F>; substr($b, $at, 1) ^= chr(1 << int rand 8);
      open G, ">:raw", $out; print G $b; close G; chmod 0755, $out; print "offset $at\n"' "$D/x" "$D/y" $(($2 * 1000 + i)) || return 1
    [ -n "$MAC" ] && { codesign -f -s - "$D/y" 2>/dev/null || continue; }
    record "$D/y" "$D/out" 1; r=$(tail -1 "$D/out")
    if cmp -s "$D/out" "$W/want.part.1"; then alive=$((alive + 1))
    elif [ "${r#exit }" -ge 128 ]; then crash=$((crash + 1)); echo "round $i: $r"
    elif perl -e 'local $/; open A, $ARGV[0]; open B, $ARGV[1]; my $g = <A>; $g =~ s/exit \d+\n\z//; exit(index(<B>, $g) != 0)' "$D/out" "$W/want.part.1"; then stop=$((stop + 1))
    else wrong=$((wrong + 1)); head -3 "$D/out"; fi
  done
  echo "$stop stopped, $alive unaffected, $crash crashed, $wrong wrong"
  [ $wrong = 0 ] && [ $crash = 0 ] && [ $stop -gt 0 ]
}
debugged() {
  protect test/part_a.c test/part_b.c -o "$D/x" --seed 24 || return 1
  limit 100 lldb -b -o run "$D/x" >"$D/out" 2>&1 </dev/null
  grep -q "launched" "$D/out" && ! grep -q "triangle shape" "$D/out"
}

part_golf() {
  [ -x "$GOLFC" ] || { skip "golfc not found at $GOLFC"; return; }
  local p m
  for p in part memory; do for m in "" "-l fast"; do job "$p ${m:-default} works after golfc -G2" golfed $p "$m"; done; done
  job "golfc -G4 does not recover a protected expression" unrecovered ""
  job "golfc -G4 does not recover a hardened expression" unrecovered "-l fast"
  [ $FULL = 1 ] && job "secrec -g" finished part "-g" 31
}
golfed() {
  protect $(files "$1") -o "$D/x.c" $2 --seed 32 -- -ffp-contract=off && limit 600 "$GOLFC" "$D/x.c" -G2 --budget 10s -o "$D/y.c" || return 1
  echo "$(size "$D/x.c") -> $(size "$D/y.c") bytes"
  $CLANG -w -O2 -ffp-contract=off -pthread "$D/y.c" -o "$D/y" -lm && compare_all "$1" "$D/y" && { [ "$1" != part ] || texts_absent "$D/y"; }
}
unrecovered() {
  printf '%s\n' 'unsigned long f(unsigned long x, unsigned long y) { return ((x ^ y) + 0x5851f42d4c957f2dul) * 9 - (x & y); }' >"$D/f.c"
  protect "$D/f.c" -o "$D/x.c" $1 --seed 33 && limit 600 "$GOLFC" "$D/x.c" -G4 --budget 20s -o "$D/y.c" || return 1
  echo "$(size "$D/x.c") -> $(size "$D/y.c") bytes"
  [ "$(size "$D/y.c")" -gt 400 ] && ! grep -qiE '5851f42d4c957f2d|6364136223846793005' "$D/y.c"
}

part_cross() {
  [ -n "$MAC" ] && [ "$(uname -m)" = arm64 ] || { skip "x86-64 on this machine is the native target or not available"; return; }
  $CC -arch x86_64 "$W/empty.c" -o "$W/empty.x86" 2>/dev/null && "$W/empty.x86" || { skip "x86-64: Rosetta is not available"; return; }
  local p m
  for p in lang loops memory part; do for m in "" "-l fast" "-l max" "-Os"; do job "$p ${m:-default}, x86-64" cross $p "$m"; done; done
  job "pi, x86-64" cross_pi
}
cross() {
  protect $(files "$1") -o "$D/x" $2 --seed 41 -- -arch x86_64 -ffp-contract=off && file "$D/x" | grep -q x86_64 || return 1
  $CC -w -O1 -arch x86_64 -ffp-contract=off $(files "$1") -o "$D/n" -lm || return 1
  local a; for a in $(inputs "$1"); do record "$D/n" "$D/want" "$a"; same "$D/want" "$D/x" "$a" || return 1; done
}
cross_pi() { protect "$PI" -o "$D/pi" --seed 42 -- -arch x86_64 -O3 -pthread && [ "$("$D/pi" 50)" = $PI50 ] && limit 300 "$D/pi" 100k --verify --silent >/dev/null; }

PI50=3.14159265358979323846264338327950288419716939937510
part_pi() {
  [ -f "$PI" ] || { skip "pi.c not found at $PI"; return; }
  $CC -std=c11 -O3 -march=native -pthread "$PI" -o "$W/pi" || { no "pi.c builds"; return; }
  "$W/pi" 100k >"$W/pi.100k"
  [ "$(size "$W/pi.100k")" -gt 100000 ] || { no "pi.c prints 100000 places"; return; }
  local m k=0
  for m in "${MODES[@]}"; do job "pi ${m:-default}" pi_mode "$m" $((k += 1)); done
  settle
  for ((k = 1; k <= ${#MODES[@]}; k++)); do pi_cost $k "${MODES[$((k - 1))]}"; done
}
pi_mode() {
  local p=$W/pi.$2 j
  protect "$PI" -o "$p" $1 --seed "pi$2" -- -std=c11 -O3 -march=native -pthread || return 1
  [ "$("$p" 50)" = $PI50 ] || { echo "pi 50: $("$p" 50 2>&1 | head -2)"; return 1; }
  for j in 1 8; do limit 300 "$p" 100k -j $j >"$D/out" && cmp "$D/out" "$W/pi.100k" || { echo "100k -j $j"; return 1; }; done
  [ -n "$SMOKE" ] && return
  limit 600 "$p" 1M --verify --silent >/dev/null || { echo "1M --verify"; return 1; }
  mkdir "$D/c" "$D/d"
  for j in 1 2; do limit 300 "$p" 100k -c "$D/c" >"$D/out" && cmp "$D/out" "$W/pi.100k" || { echo "checkpoint run $j"; return 1; }; done
  limit 300 "$p" 100k -d "$D/d" >"$D/out" && cmp "$D/out" "$W/pi.100k" || { echo "scratch files"; return 1; }
}
pi_cost() {
  local p=$W/pi.$1 a=0 b=0 i t z
  [ -x "$p" ] || return
  for i in 1 2 3; do
    t=$(cpu "$W/pi" 1M -j 1 --silent) && a=$(perl -e "print $a + $t"); t=$(cpu "$p" 1M -j 1 --silent) && b=$(perl -e "print $b + $t")
  done
  t=$(ratio "$b" "$a") z=$(ratio "$(size "$p")" "$(size "$W/pi")")
  below "$t" 25 && below "$z" 20 && ok "pi ${2:-default}: $(size "$p") bytes, $z times native; CPU time $t times native" || no "pi ${2:-default}: size $z, CPU time $t times native"
}

check "build" $CC -std=gnu11 -O2 $SRC -o "$S" -lm -pthread
[ -x "$S" ] || exit 1
check "reference programs" reference
ASAN=; [ -n "$SMOKE" ] || ASAN=$(sanitizer address)
for p in $PARTS; do
  [ "$(type -t "part_$p")" = function ] || { echo "no part named $p" >&2; exit 2; }
  "part_$p"
done
settle
n=$(ls "$W/fail" | wc -l | tr -d ' ')
[ "$n" = 0 ] && echo "all passed" || echo "$n failed"
[ "$n" = 0 ]
