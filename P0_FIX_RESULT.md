# Sunflower 665 · P0 backfill

**Local verification passed** on 2026-12-30 using `python3 -I -B ci/verify.py`
with Lean 4.37.1 (macOS arm64) and Python 3.14.8. The working tree is based on
`c8e87a6f6271ed12f302e3c9e8834b38bc2ebe9e`. The original four proofs,
generator, JSON and report matched the audited nested copy byte for byte.
Only this checkout was updated. No push or hosted run was performed.

## Findings and evidence

| Audit item | Change and local check |
| --- | --- |
| Bounds rounded inward | Widen nearest-even Decimal logs and exponentials by an adjacent value. Use directed arithmetic for derived bounds and integer powers for strict tails. Independent rational series replay verifies every accepted margin. The natural-log upper bound is **9.5939220220**. |
| Missing range proof | `SunflowerC665FiniteK.ranges_partition` proves adjacency, nonempty rows, a single unbounded endpoint and uniform parameter bounds. `finite_coverage` supplies a checked block for every r ≥ 2 and 121 ≤ k ≤ 1999. |
| Tail and crossover | `ktail_coverage` and `ktail_rd_bound` prove bounds for the actual q and integer round count for k ≥ 2000. `erdos_rado_strict` handles 2 ≤ k ≤ 120. `SunflowerC665Contract.coverage` dispatches the full domain including r = 1. |
| Different certificates | Compare the freshly compiled Lean witness export and the fresh Decimal stdout byte for byte to separate checked-in inputs. Replay the arithmetic of each independently. Both use 133/20 and identical k boundaries. |
| Failure propagation and unsafe output | The generator emits deterministic stdout only. No elapsed time or sibling writes. It requires all intervals and both additional tails. Incomplete cases and optimized Python terminate unsuccessfully. |
| Adaptive sampling and integer threshold | [REPORT.md](REPORT.md) proves spread conditional on the sampled union, resampling, the contraction and the disjoint-petal reduction. For k ≥ 121 the rational replay also checks C − 10⁻⁸ to absorb the integer rounding increment. |

## Local acceptance

The [template-based gate](ci/verify.py) checks the entire checkout before
and after execution. The Lean pin and [workflow](.github/workflows/lean-and-companion-ci.yml)
are copied unchanged. The gate adds exact witness comparisons and reviewed
source digests. I inspected the standalone probes, theorem statements,
definitions and dependencies before recording [the contract](ci/contract.json).
The contract is static and CI never refreshes it.

| Module | Exact theorem records including generated and private entries |
| --- | ---: |
| Core | 93 |
| Tails | 54 |
| KTail | 72 |
| FiniteK | 108 |
| Contract | 12 |
| **Total** | **339** |

Of these records, 181 have no axiom dependencies, 9 use only `propext`,
29 use `propext` and `Classical.choice`, and 120 also use `Quot.sound`.
The build used `-DwarningAsError=true -DautoImplicit=false`.

- **Decimal** covered 119 factorial cases, 2,550 finite intervals, 199 main
  tails and both bonus tails. The least finite margin was at r = 178,
  q = 194, k = 136…150, m = 10, with lower bound 0.0000087105503287 bits.
  The least main tail margin was 0.0004340303161939 bits at r = q = 2.
- **Lean** covered nine factorial intervals, 384 finite blocks across 24
  r ranges and six half-alpha tails. The replay rechecks the log exponents,
  power bounds, strict inequalities and both coordinate partitions.
- **Rejection tests** covered 13 certificate corruptions and two optimized
  companion invocations. In an isolated copy the gate rejected an unlisted
  file, optimized gate execution and rehashed changes to the coefficient,
  Lean witness file and Python verdict. Both companions rejected extra arguments.

| Checked file | SHA-256 |
| --- | --- |
| `cert_c_pure_decimal.json` | `191fb77f701d15fd2dbd55b62f2e723adfbb1ef59e42fc306adf864d5daf7193` |
| `ci/lean_witnesses.json` | `fd9bc0b9ad742b7a72f400efb20dfa49f2deb11616bb3d9ab2e88fcdf97c26a4` |
| `ci/contract.json` | `2ee6b95367dd5e638e0d92c4f367e5e94dc9f44a8020628462d746728e7093cb` |

## Reading the evidence

Python rows give the inclusive r endpoints (null means unbounded), q as
an integer or a ceiling multiplier pair, finite tuples
`[kLo,kHi,m,alphaNum,marginLower]` with denominator 10¹² and a tail tuple
`[alphaPercent,mMin,marginLower]`. Lean rows use the field order in
[finiteRow and tailRow](SunflowerC665Contract.lean) and zero for infinity.
Lean finite alpha has denominator 100000. The proof modules remain
independent of the Decimal search.

The sunflower conclusion still uses the [paper argument](REPORT.md) for
finite probability and real analysis. The machine checks cover the stated
algebraic and arithmetic obligations. The bonus constants rely on Python
and rational replay. This is local evidence only, with no claim about
a remote revision, Linux runner or branch protection.
