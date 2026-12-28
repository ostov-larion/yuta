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

must_fail() { # name source [required diagnostic substring]
  name=$1; src=$2; expected=${3:-}
  if timeout 10 $YUTA $LIB "$src" -o "$TMP/$name.s" 2>"$TMP/$name.err"; then
    echo "FAIL $name (compiled but must be rejected)"; FAIL=$((FAIL+1)); return
  else
    if [ -n "$expected" ] && ! grep -F "$expected" "$TMP/$name.err" >/dev/null 2>&1; then
      echo "FAIL $name (wrong diagnostic: $(head -1 "$TMP/$name.err"))"; FAIL=$((FAIL+1)); return
    fi
    echo "PASS $name (rejected: $(head -1 "$TMP/$name.err"))"; PASS=$((PASS+1))
  fi
}

printf 'Hello, yuta!' > "$TMP/echo.in"
run_prog hello examples/hello.yu 'Hi!\n'
run_prog echo examples/echo.yu "Hello, yuta!" "$TMP/echo.in"
run_prog rat tests/rat-check.yu "Y"
run_prog cubical_example examples/cubical.yu "Oc"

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
run_prog cubical tests/cubical-check.yu "1"
run_prog transport tests/transport-check.yu "1"
run_prog transport_function tests/transport-function-check.yu "1"
run_prog transport_universe tests/transport-universe-check.yu "1"
run_prog transport_curry tests/transport-curry-check.yu "c"
run_prog transport_alias tests/transport-alias-check.yu "1"
run_prog transport_struct_product tests/transport-struct-product-check.yu "BC"
run_prog transport_struct_arrow tests/transport-struct-arrow-check.yu "c"
run_prog transport_struct_sum tests/transport-struct-sum-check.yu "R"
run_prog transport_struct_nested tests/transport-struct-nested-check.yu "9"

cat > "$TMP/path_boundary.yu" <<'YUEOF'
theory Bad is
  p : Path I i0 i0 = <i> id;
main is tt
YUEOF
must_fail path_boundary "$TMP/path_boundary.yu"

cat > "$TMP/universe_refl_missing.yu" <<'YUEOF'
main is refl
YUEOF
must_fail universe_refl_missing "$TMP/universe_refl_missing.yu" "universe_refl_missing.yu:1:9: error: refl without an argument needs an expected Path U A A type"

cat > "$TMP/universe_refl_unequal.yu" <<'YUEOF'
theory Bad is
  p : Path U bits[8] bits[16] = refl;
main is tt
YUEOF
must_fail universe_refl_unequal "$TMP/universe_refl_unequal.yu" "refl requires equal type endpoints"

cat > "$TMP/universe_refl_term_argument.yu" <<'YUEOF'
theory Bad is
  p : Path U bits[8] bits[8] = refl zero8;
main is tt
YUEOF
must_fail universe_refl_term_argument "$TMP/universe_refl_term_argument.yu" "expected Path U bits[8] bits[8]"

cat > "$TMP/universe_refl_distinct_vars.yu" <<'YUEOF'
theory Bad is
  use : Path U A B -> 1 = unit;
  x : 1 = use refl;
main is x
YUEOF
must_fail universe_refl_distinct_vars "$TMP/universe_refl_distinct_vars.yu" "refl requires equal type endpoints"

cat > "$TMP/transport_opaque.yu" <<'YUEOF'
theory TO is
  p : Path U bits[8] bits[8];
  q : bits[8] = apply ∘ <transport ∘ p, zero8>;
impl TO for x86_64 is
  p : Path U bits[8] bits[8] = asm| ret |;
main is put ∘ <stdout ∘ tt, q>;
YUEOF
must_fail transport_opaque "$TMP/transport_opaque.yu" "transport_opaque.yu:3:38: error: transport along a non-reflexive path is not computable"

cat > "$TMP/path_opaque.yu" <<'YUEOF'
theory P is
  p : Path bits[8] zero8 one8;
  q : bits[8];
impl P for x86_64 is
  p : Path bits[8] zero8 one8 = asm| ret |;
  q : bits[8] = p @ i0;
main is q
YUEOF
must_fail path_opaque "$TMP/path_opaque.yu" "path_opaque.yu:6:19: error: cannot eliminate an opaque path at runtime"

cat > "$TMP/struct_endpoint_mismatch.yu" <<'YUEOF'
theory Bad is
  p : Path U (bits[8] * bits[8]) bits[8] = <i> typrod <type(bits[8]), type(bits[16])>;
main is tt
YUEOF
must_fail struct_endpoint_mismatch "$TMP/struct_endpoint_mismatch.yu" "universe path left endpoint"

cat > "$TMP/struct_opaque_leaf.yu" <<'YUEOF'
theory SO is
  q : Path U bits[8] bits[8];
  p : Path U (bits[8] * bits[8]) (bits[8] * bits[8]) = <i> typrod <q @ i, type(bits[8])>;
impl SO for x86_64 is
  q : Path U bits[8] bits[8] = asm| ret |;
main is tt
YUEOF
must_fail struct_opaque_leaf "$TMP/struct_opaque_leaf.yu" "universe path body must compute to a type"

cat > "$TMP/type_former_runtime.yu" <<'YUEOF'
main is typrod <type(bits[8]), type(bits[8])>
YUEOF
must_fail type_former_runtime "$TMP/type_former_runtime.yu" "compile-time only"

cat > "$TMP/type_former_arity.yu" <<'YUEOF'
main is typrod
YUEOF
must_fail type_former_arity "$TMP/type_former_arity.yu" "needs two type values"

cat > "$TMP/type_former_redefined.yu" <<'YUEOF'
theory Bad is
  typrod : bits[8] -> bits[8] = id;
main is tt
YUEOF
must_fail type_former_redefined "$TMP/type_former_redefined.yu" "built-in type former"

cat > "$TMP/universe_value_runtime.yu" <<'YUEOF'
theory UV is
  q : Path U bits[8] bits[8] = refl;
  p : Path U (bits[8] * bits[8]) (bits[8] * bits[8]) = <i> typrod <q @ i, type(bits[8])>;
  u : U = p @ i0;
main is u
YUEOF
must_fail universe_value_runtime "$TMP/universe_value_runtime.yu" "exist only for the checker"

cat > "$TMP/el_mismatch.yu" <<'YUEOF'
theory Bad is
  N : bits[64] = zero64;
  M : bits[64] = one64;
  bad : El (N) -> El (M) = id;
main is bad
YUEOF
must_fail el_mismatch "$TMP/el_mismatch.yu"

cat > "$TMP/el_unknown.yu" <<'YUEOF'
theory Bad is
  bad : El (Missing) -> El (Missing) = id;
main is bad
YUEOF
must_fail el_unknown "$TMP/el_unknown.yu"

echo "----"
echo "passed: $PASS  failed: $FAIL"
[ $FAIL -eq 0 ]
