> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# Explicit Universal Constant `C <= 6.65` for the Improved Sunflower Lemma

Author: `@staccoverflow`

## Theorem

For all integers `r >= 1` and `k >= 2`, every family of at least
`(6.65 * r * log2(k))^k` finite sets, each of size at most `k`, contains an
`r`-petaled sunflower.

- Base-2 log constant: **`C <= 6.65`** (`9.624x` smaller than M. Stoeckl's
  May 2022 explicit constant `C <= 64`, base-2 log).
- Natural log equivalent: **`C_ln <= 9.5940`** (`6.65 / ln(2) <= 9.5939220219`).
- Certified large-`k` corollaries (also zero-`float`, 60-digit directed-rounding `Decimal`):
  - For all `r >= 200, k >= 10^10`: **`C <= 5.0`** (margin `+0.0092196176`).
  - For all `r >= 500, k >= 10^25`: **`C <= 4.5`** (margin `+0.0070627290`).

## Contents

- `SunflowerC665Core.lean` (`631L`, standalone zero-import Lean `4.37.1`,
  `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`): formalizes all
  core entropy, concavity, weighted Jensen, exact-slope, Lemma 7 convexity,
  Bernoulli, exp, and `q`-partition pigeonhole lemmas.
  - **7/9 theorems depend on ZERO axioms**: `LogExpField.exact_slope_identity`,
    `kl_binary_nonneg`, `hb_tangent_upper`, `jensen_binary_entropy`,
    `stoeckl_lemma7_forces_alpha_lt`, `bernoulli`, `delta_exp_upper`.
  - `LogExpField.delta_bernoulli_lower`: `[propext]`.
  - `q_partition_pigeonhole`: `[propext, Classical.choice, Quot.sound]`.
  - Header nit: line 28 comment mentions `delta_bernoulli_upper`, which is not
    defined separately in the file.
- `SunflowerC665Tails.lean` (`222L`, standalone zero-import Lean `4.37.1`,
  `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`): pure-`Nat`
  proof of ALL `k = 2..120` Erdos-Rado base cases (`9` intervals verifying
  `k! <= (6.65 * log2(k))^k`), `subcase_2d_alpha_pow_bound` (`0` axioms),
  `subcase_2d_lemma5_margin` (`k >= 2000`), and `bernoulli_upper_ratio_nat`.
  (Comment nits: L24-25 mentions `m >= 23*k/20 - 1` while the theorem proves
  `k` directly; L17/L205-209 say `bernoulli_upper_ratio` for
  `bernoulli_upper_ratio_nat`.)
- `SunflowerC665KTail.lean` (`363L`, standalone zero-import Lean `4.37.1`,
  `0` errors, `0` `sorry`, `0` `native_decide`; `1` harmless
  `exponentiation.threshold` warning on `2^274` at L116): pure-`Nat` proof
  covering the ENTIRE `Case 2 inf-k` half-plane (`ALL r >= 2, ALL k >= 2000`)
  at `alpha = 1/2` via `6` uniform blocks (`r=2, r=3, 4..5, 6..15, 16..29,
  >=30`), `19/23` theorems depend on ZERO axioms (`log2_2000_lb` and
  `alpha_half_margin_from_pow`: `[propext]`; `bernoulli_d_hi_mono` and
  `ktail_all_r_ge_2`: std-3).
- `SunflowerC665FiniteK.lean` (`749L`, standalone zero-import Lean `4.37.1`,
  `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`): pure-`Nat`
  proof covering the ENTIRE `Case 2 finite-k` box (`ALL r >= 2, ALL 121 <= k <= 1999`)
  via `384` contiguous blocks across `24` `r`-ranges (`[2,3]..[160,199], [200,inf)`),
  using 5-term rational `atanh` bounds (`ln2_bounds_from_atanh4`: `0` axioms;
  `all_24_ranges_cover_121_to_1999`: `[propext, Classical.choice]`).
  (Minor naming nit: `atanh4LB`/`atanh4UB` implement 5-term `atanh` `z..z^9`.)
- `certify_c_pure_decimal.py`: zero-dependency, **zero-`float`** Python stdlib
  `decimal` certificate (60-digit precision, explicit `ROUND_FLOOR` /
  `ROUND_CEILING` directed rounding) covering all integers `r >= 1, k >= 2`
  with zero gaps (`~40s` runtime).
- `cert_c_pure_decimal.json`: certified output JSON (`ok: true`, `float_free: true`).
- `REPORT.md`: full derivation of the 4 exact sharpenings of Stoeckl (2022) and
  block-certification summary.
- `ASSUMPTIONS.md`: verified 1960 to 2026 prior-art table (`ER60`, `ALWZ20`,
  `Rao20`, `Tao20`, `BCW21`, `Hu21`, `Stoeckl22`, `MNWSZ22/25`, `Rao25`, `OAI26`).
  Note: `[OAI26]` (`openai/math`, `3344da59`, Nov 24, 2026) proves the fixed-`r`
  bound `exists C(r), Sun(r, k) <= C(r)^k` with a non-explicit existential `C(r)`
  (solving Erdos #20 asymptotically in `k` for fixed `r`); this repo provides a
  complementary explicit, uniform-in-`(r, k)` bound `(6.65 * r * log2 k)^k`.
- `SHA256SUMS.txt`: checksums for all files.

## Reproducing

```bash
# Lean 4.37.1 core proof (zero Mathlib, zero Std)
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false SunflowerC665Core.lean

# Zero-float 60-digit directed-rounding Decimal certificate (~40s)
python3 certify_c_pure_decimal.py

# Verify checksums
shasum -a 256 -c SHA256SUMS.txt
```

## License

MIT License (c) 2026 `@staccoverflow`.
