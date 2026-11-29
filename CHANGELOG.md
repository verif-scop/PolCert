# Changelog

All notable changes to PolCert are listed here, newest first. The previous
state of `main` is commit `ca1ae319` (2026-09-07). The version is recorded in
[`VERSION`](VERSION).

## Unreleased (2026.12-rc1)

### Changed

- `polopt --parallel` is strict by default. Every loop Pluto proposes must be
  certified as proposed; otherwise `polopt` exits with status 1 and prints
  `[parallel-validation] status=rejected`, with no other coordinate tried and
  no hint dropped. If Pluto proposes no parallel loop, the result is
  sequential and compilation succeeds. `--parallel-strict` stays accepted as a
  synonym. Scripts that relied on the earlier fallback to sequential code, or
  on the search over other schedule coordinates, must pass `--parallel-search`
  (see Added). See [POLOPT.md](POLOPT.md).
- `polcert before.scop after.scop` in the affine two-input mode exits with
  status 0 only for the refinement selected by `--require` (see Added). The
  default is `refines`. Earlier, either direction was enough, so a schedule
  refined only by its source (`[LT]`) was accepted.
- The pinned fixed Pluto is `verif-scop/pluto` at `8f180ce` (was `9fce0fc`) in
  the `Dockerfile` and `tools/ci/pluto-baseline.env`. It projects out
  existentially quantified variables that isl reintroduces in dependence
  polytopes instead of aborting. Rebuild the development image after updating.
- The timing manifest runs the Pluto baseline with `--parallel`, the same
  configuration (tiling plus parallelization) as the PolCert run it is
  compared with.

### Added

- `polopt --parallel-search`: with `--parallel`, a hint that cannot be
  certified makes polopt try other schedule coordinates and fall back to
  sequential code. It is not part of the verified claims and is slower. It
  requires `--parallel` and cannot be combined with `--parallel-strict`.
- `polcert --require refines|equiv|refined-by` selects which affine
  refinement result exits with status 0 (`refines`: `[GT]` or `[EQ]`, the
  target-to-source direction that `polopt` checks; `equiv`: `[EQ]`;
  `refined-by`: `[LT]` or `[EQ]`). Tiling and the multi-file modes support
  only `refines`. See [POLCERT.md](POLCERT.md).
- `POLCERT_ORACLE_CACHE` sets the size of an answer cache for the VPL `add`
  oracle (default 100000 entries; `0` or `off` disables it). Every verified
  check still runs on each call and the output does not change. See
  [ENVIRONMENT.md](ENVIRONMENT.md) and
  [doc/FUTURE_WORK_MEMOIZATION.md](doc/FUTURE_WORK_MEMOIZATION.md).
- Proofs: acceptance by the parallel validator now also implies that distinct
  iterations along the certified coordinate have no conflicting accesses
  (Bernstein's conditions on the cells actually read and written):
  `checked_parallelize_current_disjoint` in `src/ParallelValidator.v`, lifted
  to the generated parallel loops by `src/ParallelCodegenDisjoint.v`
  (`annotated_codegen_many_raw_par_siblings_disjoint`). The checker is
  unchanged. See [doc/VERIFIED_PIPELINE.md](doc/VERIFIED_PIPELINE.md).
- Regression targets `make test-parallel-strict`, `make test-polcert-require`
  and `make test-negative-stride-export`, and round-trip cases in
  `tests/openscop-parser`. `test-parallel-strict` is part of
  `make test-pluto-bugs`; `test-polcert-require` is part of `make check-smoke`
  and the CI base shard. See [doc/TESTING.md](doc/TESTING.md).
- Evaluation: the additional ISS cohort includes Pluto's periodic ISS
  stencils (in phase form) and `2d-bidirec`, each under the five ISS
  configurations, with a phase-form review and a source-values review of
  directly converted inputs. `tools/iss/run_periodic_iss_suite.py` audits the
  periodic inputs against an already-built tree (see
  [tests/iss-native](tests/iss-native/README.md)).
- `POLCERT_PARALLEL_DEBUG=1` also reports Pluto's hinted coordinates, the
  number of hints without a schedule coordinate, and whether Pluto proposed no
  parallel loop.

### Fixed

- The OpenScop printer parenthesizes statement bodies by precedence. Bodies
  with conditionals, comparisons, or right-nested sums used to change shape
  across a print/read round trip, which made the identity-tiling route reject
  proposals and made Pluto regroup arithmetic.
- Loops with a stride other than 1 (for example `range(N-1,-1,-1)` or
  `range(0,N,2)`) are exported to OpenScop over the domain iterators, so Pluto
  sees the loop that was written instead of an ascending unit-stride loop.
  This part of the export is outside the trusted base: the proposal is still
  validated against the original program.
- The ISS bridge-recovery check reads Pluto debug dumps that contain non-UTF-8
  bytes. Previously the check exited and the route silently fell back to no ISS.
- The driver also looks for its helper files next to the executable, so an
  installation outside `/polcert` works.

### Performance

- `Debugging.trace` is inlined in the extracted code, which removes debug
  strings that callers built and dropped. No Rocq definition or proof changes.
- The VPL `add` oracle answers are cached (see `POLCERT_ORACLE_CACHE`).

### Documentation

- [THIRD_PARTY.md](THIRD_PARTY.md) lists the PolyGen verified code generator,
  the affine schedule validator of Li, Liang, and Feng (TASE 2024),
  LibTactics, and sflib as reused code.
- The user guide, flag guide, testing guide, pipeline guide, and proof reading
  guide describe the changes above.
- New: [doc/FUTURE_WORK_MEMOIZATION.md](doc/FUTURE_WORK_MEMOIZATION.md).
- Evaluation identifiers changed: the two additional cohorts are now
  `iss-additional` and `diamond-additional` (manifests, result directories, and
  the `iss_additional_pairs` key of `evaluation/manifests/plan.json`), and
  `summarize_paired_retention.py` takes `--additional-review` for its extra
  review files. Result directories of earlier runs keep their old names.
