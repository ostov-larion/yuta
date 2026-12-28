# Plan: full cubical types (dependent on terms)

Status: Stages A–C have partial implementations. Stage A closed-term
indices, Stage B interval/path forms, and Stage C reflexive/constant
universe transport are covered by regression tests. General structural
transport and full cubical semantics remain open. Every stage must keep
`make test` green and add its own tests under `tests/`.

## What exists today (src/yuta.c)

- Types include `TY_UNIVERSE`, `TY_TERM`, term-indexed `TY_EL`, and
  `TY_PATH` with optional term endpoints or universe type endpoints.
- Dependency includes nat/tag indices as well as closed Core terms.
  Ordinary unification infers metavariables; `typesDefEq` provides
  non-linking definitional equality for path/reflexivity checks.
- Core includes `C_COMP`, `C_PATHLAM`, `C_PATHAPP`, `C_REFL`, and
  `C_TYPE` in addition to the ordinary point-free/core forms.
- Closed point-free normalisation handles composition, application,
  pairs, `id`, `fst`/`snd`, `apply`, `curry`, and path constructors.
  Atomic constants and assembly remain opaque.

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

Remaining work: a larger interval/path library and more general path
constructors.

## Stage C: transport and computation

Implemented and tested:

- `transport : Path U A B -> A -> B` in all library layers.
- Reduction along universe `refl`, including function-valued transport.
- Constant structural universe paths such as `<i> type(bits[8])`.
- Path aliases that normalise through `id`, plus higher-order `apply` and
  `curry` compositions.
- Argument-free `refl` requires an expected `Path U A A`; endpoints must
  be definitionally equal, and term-level `refl` cannot drive universe
  transport.

Remaining work: general transport along non-reflexive structural paths,
including products, sums, functions, and nested paths. Opaque or
non-computable transport is rejected at compile time.

## Stage D: erasure, imports, overloading

Implemented safely so far:

- Computable path data is reduced before code generation.
- Any remaining opaque cubical Core node is rejected instead of being
  emitted as unit.

Remaining work: a complete erasure strategy for all path-only values,
imports, overloading by type, and polymorphism with monomorphisation.

## Risks

- Normalisation of point-free terms must terminate; recursion is already
  forbidden (`fix` only), which helps.
- Transport reduction must never use unification to turn distinct
  endpoints into equal ones.
- Every stage changes the checker core; keep the diff per stage small
  and test after each.
