# `yuta` Standard Library Architecture

Modelled on the layered standard library design of systems languages such as
Rust (`core` → `alloc` → `std` + PAL):

1. **Core layer (freestanding, no OS, no heap, no machine word widths)**
   - `ccc.yu` — bicartesian closed core (`id`, `fst`, `snd`, `inl`, `inr`, `case`, `apply`, `curry`, `unit`, `void`, `fix`, `transport`).
   - `cubical.yu` — compile-only (mode `0`) equational/cubical types (`eqRefl`, `sym`, `compPath`, `cong`, `castRefl`).
   - `nat.yu` — arbitrary-precision natural numbers (`theory NAT`).
   - `bits.yu` — bit-vector theory and operations.
   - `data.yu` — architecture-independent algebraic data types (`Bool`, `NatPlus`, `Int`, `IntPlus`, `Rat`, `Irrat`, `Complex`, abstract `Char`, dependent `Vec` / `String` / `Matrix`).
   - `recursion.yu` — recursion schemes defined via `fix` (`cata`, `ana`, `hylo`, `para`, `apo`, `histo`, `futu`, `zygo`).
   - `optics.yu` — lenses and prisms (`view`, `set`, `over`, `preview`, `review`, `lensFst`, `lensSnd`, `prismInl`, `prismInr`).
   - `parser.yu` — stream-abstract parser combinators (`pPure`, `pFail`, `pBind`, `pAlt`, `pSatisfy`, `pToken`, `pMany`, `pSepBy`).
   - `elaborates.yu` — literal elaboration layers (`utf-8`, `hex`, `rat`).

2. **System / Conduit IO layer (`std`, OS-facing)**
   - `io.yu` — basic affine conduit channels (`inlet[tag]` / `outlet[tag]`, `get`, `put`, `stdin`, `stdout`, `stderr`).
   - `sys-io.yu` — conduit-based system IO (`await`, `yield`, `fuse`, `source`, `sink`, files, process, sockets).

3. **Platform / Architecture implementations (ELF64 `x86_64`)**
   - `ccc-x86_64.yu`
   - `bits-x86_64.yu`
   - `io-x86_64.yu`
   - `nat-x86_64.yu`

Machine word widths (`bits[64]`, `bits[8]`, raw pointers) belong exclusively in
architecture implementation layers (`*-x86_64.yu`), never in abstract theories.
