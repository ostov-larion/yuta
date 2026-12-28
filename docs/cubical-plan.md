# Plan: full cubical types (dependent on terms)

Status: Stage A, step 1 done (named-constant index `El N`, tests
`el`, `el_mismatch`). Term-level normalisation and unknown-name checks
are still open. Each stage must keep
`make test` green and add its own test under `tests/`.

## What exists today (src/yuta.c)

- Types: `Ty` with kinds `TY_VAR, TY_UNIT, TY_EMPTY, TY_INTERVAL,
  TY_PROD, TY_SUM, TY_ARROW, TY_BITS, TY_INLET, TY_OUTLET, TY_PATH,
  TY_PI, TY_NATSORT, TY_TAGSORT`.
- Dependency is only on `nat` (`NatExpr`) and `tag` (`TagExpr`)
  indices. Unification is over these index expressions and type
  variables (`unifyTyInner`, `unifyNat`, `unifyTag`).
- `TY_PATH` carries only the carrier type `A`; endpoints are not part
  of the type. `TY_INTERVAL` exists but there are no `i0`/`i1`,
  path abstraction or application.
- Terms: `Core` tree with kinds `C_VAR, C_CONST, C_ASM, C_BITSCONST,
  C_LAM, C_APP, C_PAIR, C_CASE, C_UNIT`; every node has `Ty *type`.
- No normalisation of `Core` terms exists; equality is only syntactic
  on types.

## Stage A: types indexed by terms

Done (step 1): `TY_EL` with a constant name as index; `El N` in
signatures; unify/pretty/occurs/shareable/schemeVarsEq handle it.
Not yet: the name is not checked to be a declared Nat constant; the
index is compared by name, not by normal form.

Goal: `Ty` may depend on a closed `Core` term, e.g. `El (N)` where
`N : Nat`, so that `Vec A n` and `a ≡ b` are expressible.

1. Add `TY_TERM` (a term used as an index) and `TY_EL` (a type
   indexed by a term), with a `Core *term` field.
2. Add a normaliser for closed point-free `Core` terms: associativity
   of composition, units, `fst`/`snd` on pairs, `curry`/`apply`,
   beta for `C_APP` on `C_LAM`. Atomic `C_CONST` and `C_ASM` are opaque.
3. `unifyTyInner` compares `TY_EL` indices by comparing normal forms
   (structural equality of normalised `Core`).
4. Test: a type indexed by a value, accepted when the index
   normalises equal and rejected otherwise.

## Stage B: interval and path terms

1. `i0`, `i1 : I`.
2. Path abstraction `<i> t : Path A` where `t : I -> A`; check the
   boundary conditions `t[i0] = a`, `t[i1] = b`, which needs Stage A
   equality.
3. Application `p @ i`.
4. Path type gets endpoints: `Path A a b` (replacing `Path A`).
5. Test: reflexivity `refl a : Path A a a`.

## Stage C: transport and computation

1. `transport : Path U A B -> A -> B`, reducing on the structure of
   `A`: products, sums, functions, paths.
2. Equalities between morphisms become `Path` values; test the
   commutativity of `nadd` as a path.

## Stage D: erasure, imports, overloading

1. Path terms and types are erased before code generation; the
   backend never sees them. Generation stays per-backend as before.
2. Import (`protecting`/`extending`/`including`), overloading by
   type, polymorphism with monomorphisation (see discussion).

## Risks

- Normalisation of point-free terms must terminate; recursion is
  already forbidden (`fix` only), which helps.
- Every stage changes the checker core; keep the diff per stage
  small and test after each.
