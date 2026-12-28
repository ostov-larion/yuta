# Plan: full cubical types (dependent on terms)

Status: Stages A–C are implemented; Stage D is implemented for erasure and
deferred to future work for imports/overloading. Stage C now covers
*structural* universe paths: type families are built compositionally
(`typrod`/`tysum`/`tyarrow`) and `transport` reduces through products, sums
and function types, including nested paths. Every stage keeps `make test`
green and adds its own tests under `tests/`.

## What exists today (src/yuta.c)

- Types include `TY_UNIVERSE`, `TY_TERM`, term-indexed `TY_EL`, and
  `TY_PATH` with optional term endpoints or universe type endpoints.
- Dependency includes nat/tag indices as well as closed Core terms.
  Ordinary unification infers metavariables; `typesDefEq` provides
  non-linking definitional equality for path/reflexivity checks.
- Core includes `C_COMP`, `C_PATHLAM`, `C_PATHAPP`, `C_REFL`, `C_TYPE`
  and the structural type values `C_TYPROD`, `C_TYSUM`, `C_TYARROW` in
  addition to the ordinary point-free/core forms.
- Closed point-free normalisation handles composition, application,
  pairs, `id`, `fst`/`snd`, `apply`, `curry` and path constructors.
  The type-value forms `typrod <a, b>` etc. desugar directly to
  `C_TYPROD`/`C_TYSUM`/`C_TYARROW` cores (they are syntax, not names
  looked up in a library).
- Cubical reduction runs in two deterministic passes: first every
  `transport` application is reduced against the type families *as
  written* (so an interval-dependent family is still interval-dependent
  and the structural transport is built), then the families themselves
  are reduced (`p @ i0` of a universe path becomes the type value it
  denotes).

## Stage A: types indexed by terms

Implemented and tested:

- `El (term)` and the legacy `El N` spelling.
- Unknown index-name diagnostics.
- Normal-form and alpha-aware comparison of closed index terms.
- Acceptance of definitionally equal indices and rejection of mismatches.

Remaining work: broader dependent-type constructors and their
normalisation rules.

## Stage B: interval and path terms

Implemented and tested:

- `i0`, `i1 : I` and interval functions.
- Path abstraction `<i> t`, path application `p @ i`, and boundary checks.
- Term-level `refl a` and computable path application/reduction.
- Opaque path elimination is rejected rather than silently erased.

Remaining work: an interval algebra (`~i`, `i ∧ j`, `i ∨ j`) and with it a
path library (`sym`, `trans`, connections).  Neither is expressible yet:
the surface language has no binders, so a definition cannot name the path
it receives in order to rebuild it at `~i`.

## Stage C: transport and computation

Implemented and tested:

- `transport : Path U A B -> A -> B` in all library layers.
- Reduction along universe `refl`, including function-valued transport.
- Constant structural universe paths such as `<i> type(bits[8])`.
- Path aliases that normalise through `id`, plus higher-order `apply` and
  `curry` compositions.
- Argument-free `refl` requires an expected `Path U A A`; endpoints must be
  definitionally equal, and term-level `refl` cannot drive universe
  transport.
- **Structural type values**: the built-in forms `typrod <A, B>`,
  `tysum <A, B>` and `tyarrow <A, B>` build type values compositionally,
  so a universe path body can mention its interval variable:
  `<i> typrod <q @ i, type(bits[8])>`.  They are language forms (like
  `type(...)`), *not* library combinators: no theory declares them, no
  `impl` gives them an `asm` body, and no runtime cell exists for them.
  A path body must compute to a type at both endpoints (checked with
  `typeValueOfCore`), and the computed endpoints are unified with the
  declared ones.
- **Structural transport**: `transport` along a computable path becomes a
  morphism built by recursion over the family:
  - `type(T)` — the identity (a closed type cannot depend on the interval);
  - `typrod` — `<tA ∘ fst, tB ∘ snd>`;
  - `tysum` — case on the tag, transport the payload, re-inject `inl`/`inr`;
  - `tyarrow` — `g y = tB (f (tA⁻¹ y))`, i.e. the domain is transported
    backwards (the recursion carries a direction);
  - `p @ i` — transport along the nested universe path `p` itself.
- Type values are compile-time only: `C_TYPROD`/`C_TYSUM`/`C_TYARROW` and
  `C_TYPE` have no runtime representation and are rejected during code
  generation, never emitted as unit.

Tests: `tests/transport-struct-product-check.yu`,
`tests/transport-struct-arrow-check.yu`,
`tests/transport-struct-sum-check.yu`,
`tests/transport-struct-nested-check.yu`, plus negative tests in
`tests/run_tests.sh` (endpoint mismatch, opaque leaf in a structural
family, type former or type value at run time).

Remaining work: composition/filling (`hcomp`, `coe`), transport along
opaque paths (needs an axiom or a Kan operation), and univalence.  Note
that a computable type family is *definitionally constant* in this
calculus — type values cannot mention terms — so structural transport is
the identity on the runtime representation even though the compiler
builds and runs the structural map.

## Stage D: erasure, imports, overloading

Implemented safely so far:

- Computable path data is reduced before code generation.
- Any remaining opaque cubical Core node, type value or type former is
  rejected instead of being emitted as unit.

Remaining work: a complete erasure strategy for all path-only values,
imports, overloading by type, and polymorphism with monomorphisation.

## Risks

- Normalisation of point-free terms must terminate; recursion is already
  forbidden (`fix` only), which helps.
- Transport reduction must never use unification to turn distinct
  endpoints into equal ones: endpoint checks go through `typeValueOfCore`
  and ordinary `unifyOrDie`, never through `typesDefEq` links.
- The two cubical passes must stay ordered: reducing path bodies first
  would make every family look constant and silently skip the structural
  transport (the result would agree, but the structural code would become
  dead and untested).
- Every stage changes the checker core; keep the diff per stage small
  and test after each.
