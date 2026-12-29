# Assumptions and Prior-Art Bounds: Explicit Sunflower Constant

Author: `@staccoverflow`
Date: 2026-12-29

## Problem Statement

Let `Sun(r, k)` denote the minimum integer `N` such that every family of at least `N` finite sets, each of size at most `k`, contains an `r`-petaled sunflower (a collection `S_1, ..., S_r` where all pairwise intersections `S_i \cap S_j` are equal).

We seek the smallest rigorously certified universal constant `C` such that for all integers `r >= 1` and `k >= 2`:

`Sun(r, k) <= (C * r * log2(k))^k`

(and report the equivalent constant `C_ln = C / ln(2)` for natural logarithms).

## Verified Prior Art (1960 to 2026)

| Year | Authors | Reference | Bound Form | Explicit Universal `C` (`log2`) |
| --- | --- | --- | --- | --- |
| 1960 | Erdos, Rado | J. LMS s1-35(1):85-90 | `k! * (r - 1)^k + 1` | N/A (super-exponential `(k/e)^k`) |
| 2019/2020 | Alweiss, Lovett, Wu, Zhang | STOC 2020 (`arXiv:1908.08483`) | `(C * r * log k * log log k)^k` | Asymptotic only |
| 2020 | Rao | Discrete Analysis (`arXiv:1909.04774`) | `(C * r * log(r * k))^k` | Asymptotic only |
| 2020 | Tao | Blog post (`terrytao.wordpress.com`, 2020-07-20) | `(C * r * log(r * k))^k` | Asymptotic only |
| 2020/2021 | Bell, Chueluecha, Warnke | Discrete Math 344(7):112367 (`arXiv:2009.09327`) | `(C * r * log k)^k` | Asymptotic only |
| 2021 | Hu | Theory Dish (`theorydish.blog`, 2021-05-19) | `(C * r * log k)^k` | Slightly larger than Stoeckl (2022) |
| 2022 | Stoeckl | Lecture notes (`mstoeckl.com`, Jan/May 2022) | `(C * r * log2 k)^k` | **`C <= 64`** (`C_ln <= 92.33`) |
| 2022/2025 | Mossel, Niles-Weed, Sun, Zadik | `arXiv:2209.11347` / RSA | Second-moment spread lemma `p > C (log k) / R` | Asymptotic only |
| 2025 | Rao | "The Story of Sunflowers" (`arXiv:2509.14790`) | `(c * log(k / eps) / gamma)^k` robust sunflower | Asymptotic only |
| 2026 | OpenAI Math (`[OAI26]`) | `openai/math` (`3344da59`, Nov 24, 2026, `An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf`; `OAI.Combinatorics.Sunflower.FixedBase::erdosRadoSunflower`, linked in `FC#8482`/`#9519`) | `forall r >= 3, exists C(r) >= 1, forall k, Sun(r, k) <= C(r)^k` | Non-explicit existential `C(r)` (fixed `r`, asymptotic in `k`) |

Notes:
- Prior-art audit of `harvest_sunflower_spread/` (reported in swarm audit `#4166`): its constant `C_bcw = 1,749,045.3` (base-2 log) is ~27,329x worse than Stoeckl's `C <= 64`.
- Complementary to `[OAI26]` (which removes the `log k` factor for fixed `r >= 3` with a non-explicit existential constant `C(r)`), this repository gives an **explicit, zero-`float` certified universal uniform-in-`(r, k)` bound `(6.65 * r * log2 k)^k`** for all integers `r >= 1, k >= 2`.
- We are unaware of any published explicit universal constant `C < 64` for all `r >= 1, k >= 2` in `Sun(r, k) <= (C * r * log2 k)^k`. If any paper proves a smaller explicit constant in an unindexed venue, we should compare directly against it.

## Exact Source Audited

- Local copy: `/Users/stacc/.gemini/antigravity/scratch/helium_sunflower_c/stoeckl.html` (fetched from `https://mstoeckl.com/notes/research/sunflower_notes.html`, revised May 2022).
- Logarithm convention in Stoeckl (2022): **base 2** (`log = log2`), verified from Lemma 10 (`H(A | B) <= E log |2^B| = E|B|`) and binary entropy `H_b(1/2) = 1`.

## Our Exact Sharpenings of Stoeckl (2022)

1. **Lemma 7, Term 1 (`H(A \cap A' | A)`):**
   Stoeckl bounds `H(A \cap A' | A) <= E|A|` (Lemma 10).
   For any finite set `S` with `|S| > 0`, subadditivity and concavity of `H_b` give
   `H(A \cap A' | A = S) <= sum_{x in S} H_b(Pr[x in A' | A = S]) <= |S| * H_b(E[|A \cap A'| | A = S] / |S|)`.
   Applying Jensen's inequality with probability weights `Pr[A = S] * |S| / E|A|` yields (for `E|A| > 0`, setting `alpha = E|A \cap A'| / E|A|`):
   `H(A \cap A' | A) <= E|A| * H_b(alpha)`.

2. **Lemma 7, Lemma 13 (`H(W \cup A)`):**
   Stoeckl bounds `log2((1 - delta) / delta) <= log2(1 / delta)` for `0 < delta <= 1/2`.
   Keeping the exact slope `log2((1 - delta) / delta)` combines with Term 4 (`H_b(delta) * E|A|`) via the identity:
   `H_b(delta) + log2(1 - delta) = delta * log2((1 - delta) / delta)`.
   Combining all terms in Lemma 7 gives:
   `alpha * log2(R * delta) - H_b(alpha) <= delta * log2((1 - delta) / delta)` (for `0 < delta <= 1/2`).
   Because `g(x) = x * log2(R * delta) - H_b(x)` is convex on `[0, 1]` with `g'(x) = log2(R * delta) - log2((1 - x) / x)`, any `alpha_0 in [1 / (1 + R * delta), 1]` satisfying `g(alpha_0) > delta * log2((1 - delta) / delta)` forces `alpha < alpha_0` strictly.

3. **Lemma 7, Footnote 1 (`E|A' \ W|`):**
   Because `A' \subseteq A \cup W` and `(A, W)` is conditionally independent of `(A', W')` given `U = A \cup W`, for every `x in u`:
   `Pr[x in A, x not in W | U = u] = (1 - delta) * Pr[x in A | U = u]`.
   Multiplying by `Pr[x in A' | U = u]` and summing over `u, x` gives the exact identity:
   `E|A' \ W| = (1 - delta) * E|A \cap A'|`.
   Over `m` steps with `1 - p = (1 - delta)^m`, the accumulated factor is `(1 - p) * alpha_0^m * k`.

4. **Lemma 5 reduction (`q`-partition instead of `2r`-partition):**
   Partitioning the universe uniformly at random into `q >= r` disjoint parts `V_1, ..., V_q` gives each `V_i` marginal inclusion probability `p = 1/q`.
   The number of parts containing a set of the family is an integer with expectation `q * Pr[A_m \subseteq V]`.
   Hence `E|A_m \ V| < (q - r + 1) / q` guarantees `q * Pr[A_m \subseteq V] > r - 1`, so some partition contains at least `r` disjoint sets.

5. **Finite-`k` Erdős-Rado crossover:**
   For small `k`, Erdős-Rado (1960) `Sun(r, k) <= k! * (r - 1)^k + 1` is strictly stronger than the spread bound: for all `2 <= k <= 120`, `(k!)^{1/k} / log2(k) <= 6.5705 < 6.6`. For `r = 1`, `Sun(1, k) = 1 <= (C * log2 k)^k` trivially.
