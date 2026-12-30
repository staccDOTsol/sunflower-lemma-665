> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# An explicit sunflower bound with C = 6.65

Author: `@staccoverflow`

For integers **r ≥ 1 and k ≥ 2**, every family of at least
**(6.65 r log₂ k)ᵏ** distinct sets of size at most k contains an
r-petaled sunflower. Equivalently one can use the natural-log coefficient
`6.65 / ln 2 ≤ 9.5939220220 < 9.5940`. The ratio to the explicit
base-two coefficient 64 in [Stoeckl's notes](https://mstoeckl.com/notes/research/sunflower_notes.html)
is greater than 9.624.

The [proof](REPORT.md) combines a probability argument with machine-checked
arithmetic. Lean proves coverage and conditional lemmas. The passage from
families to spread distributions, adaptive sampling, and interpretation of
the real logarithm bounds are paper arguments. See [assumptions](ASSUMPTIONS.md)
for the exact scope, including rounding of the integer threshold.

| Base-two coefficient | Domain | Evidence |
| ---: | --- | --- |
| 133/20 | r ≥ 1, k ≥ 2 | Lean and independent Python certificates |
| 5 | r ≥ 200, k ≥ 10¹⁰ | Python tail, margin ≥ 0.0092196176595049 bits |
| 9/2 | r ≥ 500, k ≥ 10²⁵ | Python tail, margin ≥ 0.0070627290978799 bits |

## Verify locally

Use Lean 4.37.1 via the checked-in `lean-toolchain`, Python 3.10 or later
(standard library), and `shasum`. From a clean checkout run

```sh
python3 -I -B ci/verify.py
```

The [gate](ci/verify.py) checks the complete manifest before and after the run,
builds all five modules in a fresh directory with warnings fatal and
`autoImplicit=false`, and compares all 339 compiled theorem records and their
exact transitive axiom sets against the [reviewed contract](ci/contract.json).
The contract also pins the sources and both witness files. Changes to these
inputs require separate review of their mathematical meaning and the contract.

### What is replayed

| Integers with r ≥ 2 | Lean | Python |
| --- | --- | --- |
| 2 ≤ k ≤ 120 | [Nine factorial intervals](SunflowerC665Tails.lean) | All 119 factorial comparisons |
| 121 ≤ k ≤ 1999 | [384 blocks in 24 consecutive r ranges](SunflowerC665FiniteK.lean) | 2,550 blocks in 199 r ranges |
| k ≥ 2000 | [Six ranges at α = 1/2](SunflowerC665KTail.lean) | 199 tails, plus both large-k bounds above |

[SunflowerC665Contract.coverage](SunflowerC665Contract.lean) dispatches every
input, including r = 1. The module also checks the signatures of the main
[conditional entropy and counting lemmas](SunflowerC665Core.lean). CI exports
the finite and tail parameters from the freshly compiled definitions and
compares every byte to [the Lean witness file](ci/lean_witnesses.json).

The [60-digit Decimal search](certify_c_pure_decimal.py) emits the complete
[Python certificate](cert_c_pure_decimal.json) on stdout and writes no files.
CI compares those bytes exactly and runs the [independent rational check](replay_certificate.py)
on both witness files. It checks the strict inequalities and the entire
partition, including the unbounded endpoints. [Regression tests](ci/test_replay.py)
exercise outward rounding, exact powers, failed bonuses and corrupted covers.

## License

MIT License (c) 2026 `@staccoverflow`.
