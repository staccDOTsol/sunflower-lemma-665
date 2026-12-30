# Assumptions and prior bounds for the sunflower constant

By `@staccoverflow`

## Conventions

`Sun(r,k)` is the least integer `N` for which every family of at least
`N` **distinct** finite sets of size at most `k` contains `r` distinct
members with the same intersection for every unordered pair. A single
member always qualifies for `r = 1`. The common intersection may be empty.
We take `r,k` to be integers, `r ≥ 1`, `k ≥ 2`.

The target is `Sun(r,k) ≤ (C r log₂ k)^k` for `C = 133/20`. The natural-log
coefficient is `C/ln 2`. The family implication at a real threshold `x`
alone would give `Sun(r,k) ≤ ceil(x)`. The [proof](REPORT.md) accounts
for integer rounding separately. All ranges include their finite endpoints.
The checks find sufficient parameters and give no claim of optimality.

## What the argument uses

- Private padding reduces bounded rank to uniform families. The spread
  reduction uses a score maximizer with an empty-set tie rule, ensuring
  the petals selected from different color classes are nonempty.
- The refinement uses finite probability spaces, Shannon entropy in bits,
  the chain rule, subadditivity, nonnegativity of relative entropy and the
  continuous extension `0 log 0 = 0`. The fresh samples are independent.
  Resampled members can depend on earlier samples. The spread condition is
  proved after conditioning on the union of earlier samples. See
  [the iteration](REPORT.md#iterating-with-adaptive-resampling).
- Each color class has the required product marginal. Independence between
  classes is unnecessary. The probability that a class contains **some**
  member is at least the probability that it contains the coupled member.
- All logarithms in numerical tests have positive arguments. The binary
  entropy at a witness uses `0 < a < 1`. The strict margin and strict
  residual threshold are both essential. For an unbounded interval, the
  proof controls the chosen integer round count on the entire interval.

## Boundary of the machine checks

| Evidence | Scope |
| --- | --- |
| [Core](SunflowerC665Core.lean) | Finite counting and conditional algebra in `LogExpField`. A value of that structure supplies the stated field, order, logarithm, exponential and power laws as hypotheses. |
| [Small k](SunflowerC665Tails.lean) | Natural-number factorial and power comparisons. Taking positive roots, the real logarithm inference and the sunflower induction are in the paper proof. |
| [Finite strip](SunflowerC665FiniteK.lean) | Range coverage and exact rational tests with explicit logarithm witnesses. The analytic series remainder is justified in [the report](REPORT.md#enclosures-and-integer-rounding). |
| [Infinite strip](SunflowerC665KTail.lean) | Integer parameter bounds and power comparisons at `a = 1/2`. Monotonicity of real powers and logarithms connects them to the entropy test. |
| [Python](certify_c_pure_decimal.py) | Independent finite and infinite witnesses, including the two large-`k` corollaries. The Python partition differs from the Lean partition. |
| [Rational replay](replay_certificate.py) | Independently checks the Python output and the [exported Lean data](ci/lean_witnesses.json). |
| [Local gate](ci/verify.py) | Checks the compiled declarations against [the contract](ci/contract.json), runs the companion checks and verifies the manifest. |

The set-family argument, conditional sampling law and its iteration,
specialization to real analysis, and interpretation of the numerical
bounds are supplied in [REPORT.md](REPORT.md). There is no end-to-end
Lean theorem over set families in this repository.

## Prior art recorded in the original study

The comparison is with [Stoeckl's May 2022 revision](https://mstoeckl.com/notes/research/sunflower_notes.html),
Theorem 3. The entropy convention there gives `log₂ 2 = 1`. The ratio of
the two stated coefficients is `64 / 6.65 > 9.624`. The historical table
below is background only. The gate does not assess publication
priority or run external builds.

| Year | Authors | Reference | Bound Form | Explicit Universal `C` (`log2`) |
| --- | --- | --- | --- | --- |
| 1960 | Erdos, Rado | J. LMS s1-35(1):85-90 | `k! * (r - 1)^k + 1` | N/A (super-exponential `(k/e)^k`) |
| 2019/2020 | Alweiss, Lovett, Wu, Zhang | STOC 2020 (`arXiv:1908.08483`) | `(C * r * log k * log log k)^k` | Asymptotic only |
| 2020 | Rao | Discrete Analysis (`arXiv:1909.04774`) | `(C * r * log(r * k))^k` | Asymptotic only |
| 2020 | Tao | Blog post (`terrytao.wordpress.com`, 2020-07-20) | `(C * r * log(r * k))^k` | Asymptotic only |
| 2020/2021 | Bell, Chueluecha, Warnke | Discrete Math 344(7):112367 (`arXiv:2009.09327`) | `(C * r * log k)^k` | Asymptotic only |
| 2021 | Hu | Theory Dish (`theorydish.blog`, 2021-05-19) | `(C * r * log k)^k` | Slightly larger than Stoeckl (2022) |
| 2022 | Stoeckl | [Lecture notes](https://mstoeckl.com/notes/research/sunflower_notes.html), Jan/May 2022 | `(C * r * log2 k)^k` | **`C <= 64`** (`C_ln <= 92.34`) |
| 2022/2025 | Mossel, Niles-Weed, Sun, Zadik | `arXiv:2209.11347` / RSA | Second-moment spread lemma `p > C (log k) / R` | Asymptotic only |
| 2025 | Rao | "The Story of Sunflowers" (`arXiv:2509.14790`) | `(c * log(k / eps) / gamma)^k` robust sunflower | Asymptotic only |
| 2026 | OpenAI Math (`[OAI26]`) | `openai/math` (`3344da59`, Nov 24, 2026, `An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf`, `OAI.Combinatorics.Sunflower.FixedBase::erdosRadoSunflower`, linked in `FC#8482`/`#9519`) | `forall r >= 3, exists C(r) >= 1, forall k, Sun(r, k) <= C(r)^k` | Non-explicit existential `C(r)` (fixed `r`, asymptotic in `k`) |
