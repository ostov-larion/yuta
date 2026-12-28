# yuta

Yuta is a small programming language based on the morphisms of a
**bicartesian closed category** (terminal/final object, products,
coproducts, exponentials), augmented for practical computing with:

- `bits[size]` — machine bits with dependent sizes,
- `inlet[tag]` / `outlet[tag]` — affinetyped I/O channels,
- cubical types — path types, interval abstraction/application, universe
  paths with structural type families and `transport` that reduces
  through products, sums and functions,
- dependent indices (`El N`, `forall (n : nat). ...`, `(t : tag) -> ...`,
  `%len`) checked by unification.

The compiler is a single C11 file (`src/yuta.c`, no dependencies beyond
libc). **The compiler knows no combinator names**: `id`, `fst`, `inl`,
`put`, `badd`, the `utf-8`/`hex`/`rat` literal elaborations, all ASM
templates — everything is ordinary library code in `lib/*.yu`, loaded
explicitly on the command line.

## Quick start

```sh
make                                   # builds ./yuta
make test                              # runs tests/run_tests.sh

LIBS="lib/ccc.yu lib/ccc-x86_64.yu lib/bits.yu lib/bits-x86_64.yu lib/io.yu lib/io-x86_64.yu lib/elaborates.yu"
./yuta $LIBS examples/hello.yu -o hello.s
cc -nostdlib -o hello hello.s && ./hello        # prints: Hi!
```

`./yuta [options] lib1.yu lib2.yu ... prog.yu` — all input files are
pooled into one program (one flat namespace). Options: `-o OUT`
(assembly; default stdout), `--exe` (also assemble/link `OUT` via
`cc -nostdlib`), `--arch NAME` (only `x86_64` is implemented).

## Program structure (layers)

A program is a sequence of layers:

```text
theory Name is defs...                 -- signatures:  name : Type = body;
impl Name for Arch is defs...          -- bodies for one architecture
elaborate Tag of Type is defs...       -- how TAG|raw| literals elaborate
header for Arch is <raw asm text>      -- emitted before everything
footer for Arch is <raw asm text>      -- emitted after everything
main is expr                           -- entry point (a morphism 1 -> R)
```

In a theory, a definition without `= body` only declares a signature;
an `impl` for the target architecture must give the body (checked:
every declared-and-used combinator must be implemented for `--arch`).

Definitions form one flat namespace and **may not be recursive**, not
even mutually: the reference graph is checked for cycles. Recursion is
expressed with the `fix` combinator (see `lib/ccc.yu`).

## The point-free surface language

Yuta has **no binders and no λ in the surface syntax**. Every
expression is a *morphism* in an implicit context given by its domain
type, built only from:

| form | meaning |
|---|---|
| `name` | a combinator (definition) used as a morphism |
| `f ∘ g` | composition: first `g`, then `f` |
| `f g` | juxtaposition = composition, right-associative |
| `a + b` | mixfix application (see below): a declared `_+_` pattern |
| `[x]`, `#f x` | wrapped/prefix mixfix forms of declared patterns `[_]`, `#f_` |
| `<f, g>` | pairing: both `f` and `g` applied to the same input |
| `[f, g]` | case analysis on a sum input |
| `utf-8\|...\|`, `hex\|...\|`, `rat\|...\|` | literals (see below) |
| `asm\|...\|` | primitive morphism in assembly (only in `impl`) |

Example: `<snd, fst>` is swap; `put ∘ <stdout ∘ tt, utf-8\|A\|>` prints
`A` (the context `1` flows through `∘` and `<...>`).

**Mixfix combinators.** The parser is *scannerless* (no lexer, no token
stream): it works directly on the source characters. A combinator name
may be a **mixfix pattern** — literal chunks of arbitrary symbols
separated by holes written `_` — declared like any other combinator
(with a `type` alias first if you like):

```
type Nat = bits[8];
_+_ : Nat -> Nat -> Nat;
[_] : Nat -> Nat;
#inc_ : Nat -> Nat;
```

At use sites the pattern is matched literally (whitespace may surround
the chunks) and each hole takes a full sub-expression:
`hex|A| + hex|B|`, `[x]`, `#inc x`-style prefix forms, or longer forms
such as `a if b else c` for a pattern `_if_else_`. A hole is a
maximal `_` run not flanked by identifier characters on both sides, so
plain names like `my_func` are unaffected. Declare a pattern before
using it (libraries do). One chain — `∘`, juxtaposition and mixfix
operators — is a single right-associative sequence (APL-style: no
precedence, the rightmost operator applies first).

Because there are no binders, a closed function used as a *value*
(arguments of `apply`/`curry`/`fix`, branches of `case`/`cases`) is
recognised by type: when a name (or composition) cannot be read as a
morphism on the current context, it is read as a function value. There
is one classic point-free pitfall, also documented in
`examples/echo.yu`: an effectful morphism mentioned twice in a pair is
*evaluated twice*. Share one evaluation with the pairing
"let-binding" `<id, effect>`.

## Types

```text
1, 0                     unit / empty
A * B                    product (right associative)
A + B                    sum
A -> B                   function (morphism) type
bits[n]                  n machine bits, n <= 64 at runtime; n is a
                         dependent nat expression (8, n + 4, n * 8, %len)
inlet[tag], outlet[tag]  affine I/O channels; get/put thread them
I                        the interval (i0, i1 : I)
Path A                   cubical path type (i0/i1/transport in lib CCC)
Path A a b               path between two term endpoints
Path U A B               universe path between two type values
U                        universe of type values (type(T), typrod, ...)
forall (n : nat). T      dependent nat binder
(t : tag) -> T           dependent tag binder     (sugar: forall (t : tag). T)
%t                       "any type" hole, in signatures
```

Types are checked by unification. Size indices unify by affine forms
(`n + 4` vs `m` links `m := n + 4`); `forall`/`(n : nat) ->` binders are
rigid inside the signature. Channel-typed binders are affine: a
channel value may be consumed at most once — thread it (`get`/`put`
return the fresh channel).

### Cubical layer

Paths are first-class values of a path type.  Inside a path abstraction
`<i> t` the interval variable `i : I` is a surface binder (the only
binder in the language); `p @ i` applies a path or an interval function
to a point:

```text
p : Path bits[8] a b = <i> f;      -- f : I -> bits[8], endpoints checked
q : bits[8]          = p @ i0;
r : Path bits[8] a a = refl a;     -- reflexive (term) path
```

A path type whose carrier is `U` is a *universe path*: a family of
types over the interval.  Its body must compute to a type at both
endpoints.  Type values are built from the built-in `type(...)` literal
and the built-in type formers `typrod <A, B>`, `tysum <A, B>`,
`tyarrow <A, B>` (type values of type `U`, taking two type values), so
the family may depend on `i`:

```text
  q : Path U bits[8] bits[8] = refl;
  p : Path U (bits[8] * bits[8]) (bits[8] * bits[8])
    = <i> typrod <q @ i, type(bits[8])>;          -- interval-dependent
  c : Path U (bits[8] * bits[8]) (bits[8] * bits[8])
    = <i> typrod <type(bits[8]), type(bits[8])>;  -- constant family
```

`transport : Path U A B -> A -> B` reduces to a morphism whenever the
path is computable: `refl`, a constant type family (the identity), or a
structural family, in which case transport is built componentwise —
through products (`<tA ∘ fst, tB ∘ snd>`), sums (case on the tag,
re-inject with `inl`/`inr`) and function types (contravariantly in the
domain) — and follows nested universe paths.  Type values are strictly
compile-time: `typrod`/`tysum`/`tyarrow` are language forms, not library
combinators — there is no library declaration, no runtime cell and no
`asm` body for them; they are resolved entirely ahead of time, erased
before code generation, and trying to emit one is an error, never a
silent unit.  The three names are reserved and cannot be
redefined as combinators.

`make test` covers the structural transport paths in
`tests/transport-struct-*-check.yu`.

## Literals: `TAG|raw|` and `asm|...|`

The only general literal is `TAG|raw...|`. Its meaning is entirely
defined by an `elaborate` layer (in libraries, e.g. `lib/elaborates.yu`):

```text
elaborate utf-8 of bits[%len * 8] is
  step : bits[n] * bits[8] -> bits[n + 8] = bcat ∘ <snd, fst>;
```

Elaboration folds the raw bytes: `acc = init` (or the empty `bits[0]`
supplied by the machinery), then `acc = step <acc, chunk byte>` for
each byte (`chunk` maps a raw byte to the step's chunk type; default
identity), then `finish` if present. `%len` in the header type is the
raw byte length. `lib/elaborates.yu` ships `utf-8`, `hex` and `rat`
(e.g. `rat|10/4| : bits[64] * bits[64]`).

`asm|code|` is the system literal: a primitive morphism whose body is
raw assembly for the target architecture. The token `%uuid` inside is
replaced by a fresh number, for generating unique local labels
(`casewrap_%uuid:` etc. in `lib/ccc-x86_64.yu`).

## Libraries (`lib/`)

| file | contents |
|---|---|
| `lib/ccc.yu`, `lib/ccc-x86_64.yu` | bicartesian-closed combinators (`id fst snd inl inr case apply curry fix unit void transport cases` …), theory + ASM implementations |
| `lib/bits.yu`, `lib/bits-x86_64.yu` | `bits[n]` arithmetic, shifts, concat, byte extraction, size-as-value helpers |
| `lib/io.yu`, `lib/io-x86_64.yu` | `get`, `put`, `stdin`, `stdout`, `stderr` on `inlet`/`outlet` |
| `lib/elaborates.yu` | `utf-8`, `hex`, `rat` literal elaborations |

Primitive combinators in an `impl` layer reduce to `asm|...|` strings
(e.g. `inr` builds a `[tag=1, payload]` block). The compiler core only
provides: a scannerless parser, elaborate folding, the point-free
checker, acyclicity/affine/reachability checks, cubical normalisation
(the CCC identities `id`/`fst`/`snd`/`apply`/`curry` and `transport` are
recognised by name so that paths reduce away; type values come from the
built-in forms `type(...)`/`typrod`/`tysum`/`tyarrow` and never reach
the backend), and printing of the architecture-neutral assembly skeleton
between the backend library's `header`/`footer` layers.

**Representation — there is no runtime.** `bits[n]` values are plain
machine integers in registers/stack slots, always masked to n bits
(the `u8`/`u16`/`u32`/`u64` generalisation; the compiler emits the
mask after concrete-size bits operations). The only other values are
16-byte blocks — pairs `[fst][snd]`, sums `[tag][payload]`, closures
`[code][env]` — bump-allocated *inline* (two instructions) from a
static `.bss` arena by generated code and by library ASM alike. There
is no allocator function to call. Operations that need a size at
runtime use specialised combinators (`bcat4`/`bcat8` append a
nibble/byte with constant shifts) or an explicit size-as-value
argument (`bresize`, `bconst`, `bcatS`); the size constants in
`lib/bits.yu` are bootstrapped from `utf-8` bytes so the `hex`
elaborate stays acyclic.

## Examples and tests

- `examples/hello.yu` — prints `Hi!\n`; a `fix` loop over affine
  channel state, dispatch with `cases`/`bsum`, bytes via `bbyte`.
- `examples/echo.yu` — stdin→stdout copier; `get` threaded once
  through a pairing let-binding.
- `examples/cubical.yu` — structural universe paths: transport through a
  product family and through a function family.
- `make test` — builds and runs the examples plus `tests/rat-check.yu`
  (numerator/denominator of `rat|10/4|`), an arithmetic check, and
  negative tests (recursive definition, unknown combinator, type
  mismatch must be rejected).

## Limitations

- Only the `x86_64` backend exists; `bits[size]` values are ≤ 64 bits
  in a machine word. Values are kept masked to their size; masking is
  emitted where the size is statically concrete (inside generic
  definitions with symbolic sizes, producers must stay in range —
  `bits[64]` arithmetic wraps naturally).
- Dependent application is limited to nat/tag binders; dependent
  function *values* cannot be composed freely.
- Cubical support covers path types, path abstraction/application,
  universe paths with structural type families (products, sums, function
  types, nested paths) and transport along them.  The interval has no
  algebraic structure (no `~`, `∧`, `∨`), there is no composition/filling
  (`hcomp`) and no univalence.  Transport along an opaque path is a
  compile-time error, and every remaining opaque cubical value is
  rejected instead of being silently emitted as unit.
- Because type values cannot mention terms, a computable type family is
  definitionally constant, so transport is homotopically trivial: it
  computes the structural map, which is the identity on the runtime
  representation.
- Affine checking applies to channel-headed binders; the threading
  discipline (`get`/`put` return fresh channels) is the intended use.
- `header`/`footer` asm text is emitted verbatim (plus `%uuid`).

## License

GPL (see `LICENSE`).
