# Explicit Universal Constant `C <= 6.65` for the Improved Sunflower Lemma

Author: `@staccoverflow`
Date: 2026-12-29

## Result

> **Theorem.** For all integers `r >= 1` and `k >= 2`, every family of at least
> `(6.65 * r * log2(k))^k` finite sets, each of size at most `k`, contains an
> `r`-petaled sunflower.

Equivalently, using natural logarithms, `Sun(r, k) <= (9.5940 * r * ln(k))^k`
for all `r >= 1, k >= 2` (since `6.65 / ln(2) <= 9.5939220219`).

Compared to the best prior explicit universal constant we found in the
literature (M. Stoeckl, May 2022 lecture notes, `C <= 64`, base-2 log), this
reduces `C` by a factor of **`9.624x`** (`9.624^k` smaller set-family bound).

Large-`k` certified corollaries (also zero-`float`, 60-digit directed-rounding `Decimal`):
- For all integers `r >= 200` and `k >= 10^10`: `C <= 5.0` (base-2 log, margin `+0.0092196176`).
- For all integers `r >= 500` and `k >= 10^25`: `C <= 4.5` (base-2 log, margin `+0.0070627290`).
(Informally, the same inequality approaches `C(log2) -> 3.9955` / `C(ln) -> 5.7643`
as `r, k -> inf`; that limit is heuristic and not individually certified in JSON.)

## Prior Art Checked

See [ASSUMPTIONS.md](file:///Users/stacc/.gemini/antigravity/scratch/helium_sunflower_c/ASSUMPTIONS.md)
for the full 1960 to 2026 table (`ER60`, `ALWZ20`, `Rao20`, `Tao20`, `BCW21`,
`Hu21`, `Stoeckl22`, `MNWSZ22/25`, `Rao25`, `OAI26`). Among explicit universal
uniform-in-`(r, k)` constants in `Sun(r, k) <= (C * r * log2 k)^k`, only
Stoeckl (2022) states an explicit bound (`C <= 64`, base-2 log). Note that
`[OAI26]` (`openai/math`, commit `3344da59`, Nov 24, 2026,
`OAI.Combinatorics.Sunflower.FixedBase::erdosRadoSunflower`) proves the
stronger asymptotic fixed-`r` form `forall r >= 3, exists C(r) >= 1, forall k, Sun(r, k) <= C(r)^k`
with a non-explicit existential `C(r)`; our result is complementary, giving a
small explicit universal constant `C <= 6.65` valid uniformly for all `r >= 1, k >= 2`.

## Four Exact Sharpenings of Stoeckl (2022)

1. **Binary-entropy bound on `H(A cap A' | A)` in Lemma 7.**
   Stoeckl bounds `H(A cap A' | A) <= E|A|` (Lemma 10).
   For any finite set `S` with `|S| > 0`, subadditivity and concavity of `H_b`
   give `H(A cap A' | A = S) <= |S| * H_b(E[|A cap A'| | A = S] / |S|)`.
   Applying Jensen's inequality with weights `Pr[A = S] * |S| / E|A|` yields
   (for `E|A| > 0`, setting `alpha = E|A cap A'| / E|A|`):
   `H(A cap A' | A) <= E|A| * H_b(alpha)`.

2. **Exact slope in Lemma 13 (`H(W cup A)`).**
   For `0 < delta <= 1/2`, Stoeckl relaxes `log2((1 - delta)/delta) <= log2(1/delta)`.
   Keeping the exact slope combines with `H_b(delta)` from Lemma 14 via
   `H_b(delta) + log2(1 - delta) = delta * log2((1 - delta)/delta)`.
   Together with (1), Lemma 7 becomes:
   `alpha * log2(R * delta) - H_b(alpha) <= delta * log2((1 - delta)/delta)`.
   Because `g(x) = x * log2(R * delta) - H_b(x)` is convex on `[0, 1]` with
   `g'(x) = log2(R * delta) - log2((1 - x)/x)`, verifying `alpha_0 >= 1 / (1 + R * delta)`
   and `g(alpha_0) > delta * log2((1 - delta)/delta)` forces `alpha < alpha_0` strictly.

3. **Exact `E|A' \ W| = (1 - delta) * E|A cap A'|` (Stoeckl Footnote 1).**
   Since `A' subseteq A cup W` and `(A, W) indep (A', W') | U` where `U = A cup W`,
   for every `x in u`:
   `Pr[x in A, x not in W | U = u] = (1 - delta) * Pr[x in A | U = u]`.
   Multiplying by `Pr[x in A' | U = u]` and summing over `u, x` gives
   `E|A' \ W| = (1 - delta) * E|A cap A'|`.
   Over `m` steps with `1 - p = (1 - delta)^m`, this gives `E|A_m \ V| <= (1 - p) * alpha_0^m * k`.

4. **`q`-partition reduction in Lemma 5 (`q >= r` instead of `2r`).**
   Partitioning the universe uniformly at random into `q >= r` disjoint sets
   gives each `V_i` marginal inclusion probability `p = 1/q`. Since the count
   of sets `V_i` containing a member of the family is an integer,
   `E|A_m \ V| < (q - r + 1) / q` implies `q * Pr[A_m subseteq V] > r - 1`,
   so some partition yields at least `r` disjoint petals.

## Elementary `delta` Bounds Used in the Certificate

For `delta = 1 - (1 - 1/q)^{1/m}` (`q >= 2, m >= 1`):
- Lower bound (Bernoulli): `(1 - delta)^m = 1 - 1/q >= 1 - m * delta`, so `delta >= 1 / (q * m)`.
- Upper bound 1 (Bernoulli): `(1 + 1/((q - 1) m))^m >= q / (q - 1)`, so `delta <= 1 / ((q - 1) m + 1)`.
- Upper bound 2 (`exp(-x) >= 1 - x`): `delta = 1 - exp(ln(1 - 1/q) / m) <= ln(q / (q - 1)) / m`.
- Monotonicity: on `(0, 0.2]`, `x -> x * log2((1 - x) / x)` is strictly increasing.

## Zero-Gap Pure-Decimal Certification (`cert_c_pure_decimal.json`)

Verified by [certify_c_pure_decimal.py](file:///Users/stacc/.gemini/antigravity/scratch/helium_sunflower_c/certify_c_pure_decimal.py)
using Python stdlib `decimal` at 60-digit precision with explicit directed
rounding (`ROUND_FLOOR` / `ROUND_CEILING`), **zero IEEE-754 `float` anywhere**
in the file, and exact 2D block coverage over all integers `r >= 1, k >= 2`:

| Case | Range of `(r, k)` | Method | Worst Margin |
| --- | --- | --- | --- |
| Case 0 | `r = 1, k >= 2` | Trivial (`(6.65 * log2 k)^k >= 1`) | exact |
| Case 1 | `r >= 2, 2 <= k <= 120` | Erdos-Rado (1960): `(k!)^{1/k}/log2(k) <= 6.5704589327 < 6.65` | `k = 120` |
| Case 2 finite-`k` | `r >= 2, 121 <= k <= 1999` | `2,550` bisected `Decimal` blocks (`r=2..199` individual + `[200, inf)`) | `+0.0000087105` at `(178, 178, q=194, [136,150])` |
| Case 2 inf-`k` | `r >= 2, k >= 2000` | Uniform `k`-tail per `r` / block `[200, inf)` | `+0.0004340303` at `(r=2, q=2, alpha=0.50)` |

Note: [certify_c_fast.py](file:///Users/stacc/.gemini/antigravity/scratch/helium_sunflower_c/certify_c_fast.py)
(docstring updated to `C = 6.65`) is retained as an auxiliary cross-check, but
`certify_c_pure_decimal.py` is the canonical zero-`float` certificate.

## Honest Caveat

The analytic reduction (items 1 to 4 above) is self-contained and standard
Shannon-entropy calculus, and the numerical/tail inequalities for every
`(r, k)` are certified in 60-digit directed-rounding `decimal` arithmetic.
A standalone zero-Mathlib Lean 4.37.1 formalization of the real-entropy
lemmas was not completed in this turn; independent verification should check
both the 4-step entropy derivation and replay `python3 certify_c_fast.py`.
