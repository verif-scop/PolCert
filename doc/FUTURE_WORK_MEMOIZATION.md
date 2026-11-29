# Future work: reusing repeated polyhedral computations

Status as of 2026-11-29. This note records what was considered; only the first item below is implemented. None of the three options is planned for the current release. Speed is not a claim of PolCert; the note exists so that the design space is not lost.

## What is in the tree

An oracle-only cache of `PedraQOracles.add` (the untrusted VPL step). A hit returns the answer the oracle gave earlier to the same question (same polyhedron object, same certificates, equal constraint lists compared structurally); every verified check of the frontend (`ConsSet.Cs.isContrad`, `ExactCs.checkCs`, `check_no_new_vars`, ...) still runs on each call, so a wrong cache entry would be caught and the proof confidence is unchanged. Switch: `POLCERT_ORACLE_CACHE` (unset: at most 100000 entries, all dropped when full; an integer n: at most n entries; 0 or `off`: no cache; see [Environment](../ENVIRONMENT.md)). In profiles of the slowest inputs most of the time was spent in this oracle, and most of its calls were answered by the cache.

## What remains after it

The remaining time is in the verified code, not in VPL:
- profile of code generation: `split_polys`/`separate_polys` take the largest share, followed by `Projection.project` and `polyloop_simplify`, dominated by rebuilding polyhedra in `fromCs_unchecked`; garbage collection is a significant part;
- many `canonize` calls repeat an input that was already seen, mostly in the validators and, to a smaller extent, in generation;
- the cost per cached call is small, so what grows is the number of calls: on unroll-and-jam candidates the same distinct `add` question is asked many times.

## Options

1. **Algorithmic reuse inside the validator** (hoisting the first `poly_inter` out of the `ge` loop, pruning pairs whose schedule rows coincide, skipping statement pairs without a same-array write/read pair). Verified source change with new proofs (for the first one, reproving `validate_two_accesses_helper_correct`); in prototypes the validators became several times faster. No table, no keys, no state.
2. **Memoizing pure functions above the checks** (`canonize`, `isBottom`, `PPI.project`, `separate_polys`, a suffix cache in `fromCs_unchecked`). In a prototype all outputs were byte-identical to the uncached build and the CPU time dropped by a large factor, at the price of memory that grows without a limit. Soundness rests on determinism and a complete key, an argument outside Coq: the cache code becomes trusted, and a wrong hit is not caught by a later check. Only acceptable as an opt-in switch that is documented as outside the proofs.
3. **A memoization monad in Coq.** The development is parametric in `FullImpureMonad` (`VPL/coq/Impure.v`, which already contains a state-monad instance), and the specifications have the form `WHEN r <- f p THEN P p r`, which depends on the input only. A memoizing monad instance with a table whose invariant says that every entry satisfies the specification would let the validators and generators run unchanged and keep the cache inside the proofs. Expected obstacles: inserting an entry needs the proof that the value was produced by `f p`, which the abstract `bind` does not carry (a bind with provenance would have to be added to the Impure interface); the polyhedra at the `add` level are abstract objects without structural keys, so only functions on concrete constraint lists (such as `canonize`) can be keyed in Coq; the top-level instance changes the extracted code of the whole pipeline; extracted persistent maps are slower than a hash table. Not attempted. (This reading is from the interface and instances of `Impure.v`, not from its proofs.)

## Why it is not done

PolCert's results do not depend on speed, and the oracle cache already removes most of the cost. A change of the verified source (the first and third option) needs new proofs.
