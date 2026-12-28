#!/bin/sh
# yuta test suite: builds small programs from lib/*.yu + a test file,
# assembles them with cc -nostdlib, runs them and compares stdout.
set -u
cd "$(dirname "$0")/.." || exit 1
YUTA=${YUTA:-./yuta}
GASM=${GASM:-./gasm}
LIB="lib/ccc.yu lib/ccc-x86_64.yu lib/bits.yu lib/bits-x86_64.yu lib/io.yu lib/io-x86_64.yu lib/elaborates.yu"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT INT TERM
PASS=0; FAIL=0

run_prog() { # name source expected_stdout [stdin_file]
  name=$1; src=$2; want=$3; stdin_file=${4:-/dev/null}
  if ! timeout 10 $YUTA $LIB ${EXTRA_LIBS:-} "$src" -o "$TMP/$name.asm" 2>"$TMP/$name.err"; then
    echo "FAIL $name (compile): $(head -1 "$TMP/$name.err")"; FAIL=$((FAIL+1)); return
  fi
  if ! timeout 10 $GASM "$TMP/$name.asm" -o "$TMP/$name" 2>"$TMP/$name.err"; then
    echo "FAIL $name (assemble): $(head -1 "$TMP/$name.err")"; FAIL=$((FAIL+1)); return
  fi
  timeout 5 "$TMP/$name" < "$stdin_file" > "$TMP/$name.out" 2>/dev/null
  rc=$?
  printf '%b' "$want" > "$TMP/$name.want"
  if [ $rc -ne 0 ]; then echo "FAIL $name (exit $rc)"; FAIL=$((FAIL+1)); return; fi
  if cmp -s "$TMP/$name.want" "$TMP/$name.out"; then
    echo "PASS $name"; PASS=$((PASS+1))
  else
    echo "FAIL $name (stdout differs)"; od -c "$TMP/$name.out" | head -3; FAIL=$((FAIL+1))
  fi
}

must_fail() { # name source
  name=$1; src=$2
  if timeout 10 $YUTA $LIB "$src" -o "$TMP/$name.s" 2>"$TMP/$name.err"; then
    echo "FAIL $name (compiled but must be rejected)"; FAIL=$((FAIL+1))
  else
    echo "PASS $name (rejected: $(head -1 "$TMP/$name.err"))"; PASS=$((PASS+1))
  fi
}

printf 'Hello, yuta!' > "$TMP/echo.in"
run_prog hello examples/hello.yu 'Hi!\n'
run_prog echo examples/echo.yu "Hello, yuta!" "$TMP/echo.in"
run_prog rat tests/rat-check.yu "Y"

cat > "$TMP/arith.yu" <<'YUEOF'
theory Arith is
  m1 : 1 -> outlet[stdout] = put ∘ <stdout ∘ tt, badd ∘ <hex|2A|, hex|05|>>;
main is m1
YUEOF
run_prog arith "$TMP/arith.yu" "/"

cat > "$TMP/mixfix.yu" <<'YUEOF'
theory Mix is
  type Nat = bits[8];
  _+_ : Nat -> Nat -> Nat;
  [_] : Nat -> Nat;
  #inc_ : Nat -> Nat;
impl Mix for x86_64 is
  _+_ : bits[8] -> bits[8] -> bits[8] = curry ∘ badd;
  [_] : bits[8] -> bits[8] = id;
  #inc_ : bits[8] -> bits[8] = badd ∘ <id, one8 ∘ unit>;
main is put ∘ <stdout ∘ tt, [ #inc hex|2A| ] + hex|04|>
YUEOF
run_prog mixfix "$TMP/mixfix.yu" "/"
EXTRA_LIBS="lib/nat.yu lib/nat-x86_64.yu"
run_prog nat tests/nat-check.yu "YYYYYYYY"
EXTRA_LIBS=""

cat > "$TMP/recursive.yu" <<'YUEOF'
theory Bad is
  f : bits[8] -> bits[8] = f;
main is f
YUEOF
must_fail recursive "$TMP/recursive.yu"

cat > "$TMP/unknown.yu" <<'YUEOF'
main is nosuchcombinator
YUEOF
must_fail unknown "$TMP/unknown.yu"

cat > "$TMP/mismatch.yu" <<'YUEOF'
theory Bad is
  x : bits[8] = utf-8|AB|;
main is x
YUEOF
must_fail mismatch "$TMP/mismatch.yu"

run_prog el tests/el-check.yu "Y"

cat > "$TMP/el_mismatch.yu" <<'YUEOF'
theory Bad is
  bad : El N -> El M = id;
main is bad
YUEOF
must_fail el_mismatch "$TMP/el_mismatch.yu"

echo "----"
echo "passed: $PASS  failed: $FAIL"
[ $FAIL -eq 0 ]
