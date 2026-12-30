# An explicit sunflower bound of 6.65

By `@staccoverflow`

## Claim and evidence

For integers `r ≥ 1` and `k ≥ 2`, every family of at least
`(6.65 r log₂ k)^k` distinct sets of size at most `k` contains an
`r`-petaled sunflower. The natural-log coefficient satisfies
`6.65 / ln 2 ≤ 9.5939220220 < 9.5940`. The base-two coefficient drops to
`5.0` for `r ≥ 200, k ≥ 10^10` and `4.5` for `r ≥ 500, k ≥ 10^25`.

The proof below connects set systems and finite probability to the arithmetic
certificates. It develops the refinement argument in
[Stoeckl's notes, Lemmas 5 and 7](https://mstoeckl.com/notes/research/sunflower_notes.html).
Lean checks the algebraic and discrete results identified below. The probability
argument, real logarithm estimates and their application to sunflower families
are paper proofs. The two large-`k` improvements use the Python certificate.
See [ASSUMPTIONS.md](ASSUMPTIONS.md) for definitions and proof boundaries.

Throughout, `log` means base two. For the coefficient `C` under consideration,
write `R = C r log k`. Binary entropy in bits is
`h(x) = −x log x − (1−x) log(1−x)`, with `h(0) = h(1) = 0`.

## From a family to a spread distribution

One member suffices when `r = 1`. Otherwise take a finite subfamily meeting the
threshold and pad each of its members to size exactly `k` with fresh elements
used only by that member. This keeps the map injective and preserves every
pairwise intersection. A sunflower in the padded family therefore projects
to a sunflower in the given family.

For `2 ≤ k ≤ 120`, the [Erdős–Rado bound](https://doi.org/10.1112/jlms/s1-35.1.85)
is `k! (r−1)^k + 1`. Indeed, in a sunflower-free uniform family, the union of
a maximal disjoint subfamily has at most `k(r−1)` elements and meets every
member. For each element, deleting it from the members containing it gives
a sunflower-free family of rank `k−1`. Induction from at most one empty set
gives the claimed bound. The nine intervals in
[`erdos_rado_base_k_le_120`](SunflowerC665Tails.lean) give `a,b` with `b ≥ 1`,
`2^a ≤ k^b` and `k! (20 b)^k ≤ (133 a)^k`, hence `k! ≤ (6.65 log k)^k`.
Since `r^k − (r−1)^k ≥ 1`, the bound including the extra one is at most
`(6.65 r log k)^k`. The Decimal calculation separately bounds
`(k!)^(1/k) / log k` by `6.5704589328` over these 119 integers.

Now take `k ≥ 121`. Write `n(T)` for the number of padded members containing
`T`. Maximize `n(T) R^|T|`, choosing the empty set if it ties for first.
The empty set scores at least `R^k`. Any `k`-set scores at most `R^k` by
distinctness, and larger sets score zero. Thus the maximizer `T` has
`|T| < k` and `n(T) > 0`. Delete `T` from the members containing it. This gives
a family of **nonempty** sets. Its uniform random member `A₀` is `R`-spread,
meaning `Pr[S ⊆ A₀] ≤ R^(−|S|)` for every fixed `S`. For `S` disjoint from `T`
this follows by comparing the scores of `T ∪ S` and `T`. Otherwise the
probability vanishes. It suffices to find `r` disjoint members of this family,
since restoring `T` makes their pairwise intersections identical.

## A single refinement

Let `A` have any `R`-spread distribution. Independently draw a product set
`W`, including each element of the finite universe with probability
`δ ∈ (0,1/2]`. Given `U = A ∪ W`, draw `(A′, W′)` independently from the conditional
law of `(A,W)` given `U`. In particular `A′ ∪ W′ = U` and the two pairs have
identical marginal laws. Write `E = 𝔼|A|`, `B = A ∩ A′`, `s = log((1−δ)/δ)`.
If `E = 0` then `A′` is empty almost surely. Otherwise set `α = 𝔼|B| / E`.

For an `L`-spread random set `X` and any random subset `Y ⊆ X`, we have
`H(X | Y) ≤ H(X) − (log L) 𝔼|Y|`. To see this, condition on `Y = y` of
positive probability. Its conditional law for `X` is supported on the event
`y ⊆ X`. The divergence of this law from the original law is the divergence
from the original law restricted and normalized on that event, plus
`−log Pr[y ⊆ X]`. The first term is nonnegative by the log inequality,
and the second is at least `|y| log L`. Average to get the mutual information
bound. This argument allows arbitrary dependence between `Y` and `X`.

The entropy `J = H(A,W,A′,W′)` equals `2 H(A) + 2 H(W) − H(U)` by the
chain rule and the conditional sampling rule. For each coordinate `x`,
`Pr[x ∈ U] = δ + (1−δ) Pr[x ∈ A]`. The tangent bound for `h` at `δ`, summed
over coordinates, gives `H(U) ≤ H(W) + s E`, using `s ≥ 0`. Hence
`J ≥ 2 H(A) + H(W) − s E`.

For the upper bound apply the chain rule in the order `A,B,A′,W,W′`. The
additional variable `B` is determined by the other variables.

1. `H(B | A) ≤ E h(α)`. Given `A = S`, sum the indicator entropies for
   `x ∈ S` with probabilities `Pr[x ∈ A′ | A = S]`. Over pairs `(S,x)` the
   weights `Pr[A = S]` sum to `E` and the weighted probabilities sum to
   `𝔼|B|`. Apply concavity, with endpoints by continuity.
2. `H(A′ | A,B) ≤ H(A′ | B) ≤ H(A) − α E log R` by spread.
3. `A′ ∖ A ⊆ W`, and `W` is `1/δ`-spread. Thus
   `H(W | A,B,A′) ≤ H(W | A′ ∖ A) ≤ H(W) − (1−α) E log(1/δ)`.
4. `W′ = U ∖ (A′ ∖ W′)`, so
   `H(W′ | A,B,A′,W) ≤ H(A′ ∖ W′ | A′) = E h(δ)`.
   The equality uses independence of `A′` and `W′` in their marginal law.

Combining the bounds and dividing by `E` gives

```text
α log(R δ) − h(α) ≤ h(δ) + log(1−δ) = δ log((1−δ)/δ).
```

Choose `a ∈ (0,1)` with `a (1 + R δ) ≥ 1` and
`a log(R δ) − h(a) > δ log((1−δ)/δ)`. The function on the left has
nonnegative derivative at `a` and is convex, so `α < a`. This argument
includes `α = 0,1` by continuity. The interior algebraic steps correspond
to `exact_slope_identity`, `jensen_binary_entropy` and
`stoeckl_lemma7_forces_alpha_lt` in [the core](SunflowerC665Core.lean).

We also need an exact factor. For `x ∈ u`,
`Pr[x ∉ W | U = u] = (1−δ) Pr[x ∈ A | U = u]`.
Indeed, absence from `W` then forces membership in `A`, and once `x ∈ A`
the condition on the union imposes no constraint on the independent coin
`x ∈ W`. Multiply by `Pr[x ∈ A′ | U = u]` using conditional independence,
then sum over `x ∈ u` and average over `u`. This yields

```text
𝔼|A′ ∖ W| = (1−δ) 𝔼|A ∩ A′| ≤ (1−δ) a 𝔼|A|.
```

## Iterating with adaptive resampling

Fix the witnesses `q ≥ r`, `m ≥ 1` (integers) and `a` for this pair `(r,k)`
**before** sampling. Put `p = 1/q`, `δ = 1 − (1−p)^(1/m)`. Draw independent
product sets `W₁,…,Wₘ` with parameter `δ` independently of `A₀` and use fresh
independent randomness for each resampling. Let `Vᵢ = W₁ ∪ … ∪ Wᵢ`, with
`V₀ = ∅`. Maintain that `Aᵢ` has the law of `A₀`, is constructed without
future samples, and satisfies `Aᵢ ⊆ A₀ ∪ Vᵢ` pointwise.

Condition on `Vᵢ = v` of positive probability. The residual `X = Aᵢ ∖ v` is
`R`-spread because `X ⊆ A₀` and `A₀` is independent of `Vᵢ`. Also `Wᵢ₊₁` is
still fresh. Given `v` and `U = X ∪ Wᵢ₊₁`, draw a new pair
`(Aᵢ₊₁, W′)` independently from the conditional law of `(Aᵢ,Wᵢ₊₁)` given
these two observations. Averaging over the observations preserves the
marginal law of the full member. Moreover
`Aᵢ₊₁ ∖ v ⊆ X ∪ Wᵢ₊₁`, so the inclusion invariant propagates.

The projected pair `(Aᵢ₊₁ ∖ v, W′)` is precisely the conditional copy needed
in the single refinement for `X`. Its estimate holds for each such `v`,
including an identically empty residual. Averaging and iterating gives

```text
𝔼|Aᵢ₊₁ ∖ Vᵢ₊₁| ≤ (1−δ) a 𝔼|Aᵢ ∖ Vᵢ|,
𝔼|Aₘ ∖ Vₘ| ≤ (1−p) a^m k.
```

This uses spread conditional on the sampled union. Conditioning on an
entire realized history could reveal `A₀` and invalidate that step.

The certificate requires `(1−p) a^m k < (q−r+1)/q`. Since the residual size
is a nonnegative integer, `Pr[Aₘ ⊆ Vₘ] > (r−1)/q`. The product set `Vₘ`
has parameter `p`. Independently assigning each point a uniform color in
`1,…,q` gives each color class this same marginal distribution. Each class
therefore contains some member with probability at least `Pr[Aₘ ⊆ Vₘ]`.
Linearity of expectation gives more than `r−1` occupied classes on average,
so some coloring has at least `r` (the counting step of
`q_partition_pigeonhole`). Nonempty members in different classes are
distinct and disjoint. This finishes the reduction.

## Uniform arithmetic bounds

Write `ε = (q−r+1)/q`. A block supplies `2 ≤ Q ≤ q`, `u ≥ q/r`, `0 < e ≤ ε` and
`w ≥ (q−1)/q`, with all denominators positive. Bernoulli's inequality on
`1−δ` and its reciprocal, and `exp(−x) ≥ 1−x`, give

```text
1/(q m) ≤ δ ≤ min(1/((q−1)m+1), ln(q/(q−1))/m).
```

Both upper bounds decrease with `q,m`. For any upper bound `d ≤ 1/5` on
`δ`, we may bound the right side of the entropy test by
`d log((1−d)/d)`. Indeed, the derivative times `ln 2` on this interval is
`ln((1−x)/x) − 1/(1−x) ≥ ln 4 − 5/4 > 0`. For a finite interval `[L,H]`,
put `D = C log L / (u m) ≤ R δ`. It suffices to verify

```text
w a^m H < e,    D > 1,    a(1+D) ≥ 1,
a log D − h(a) > d log((1−d)/d).
```

For all `k ≥ L`, let `b = log(1/a) > 0`, `z = log(1/e)` and take
`m = floor((log k + z)/b) + 1`. This gives `k a^m < e` even at exact
powers. A lower bound on `(log L + z)/b` suffices for `mMin`, and

```text
m / log k ≤ 1/b + (z/b + 1) / log L.
```

Use an upper bound `M` for this right side to take `D = C/(u M)` and use
`Q,mMin` to bound `δ`. The same entropy test proves the whole infinite tail.

## Two independent covers at 133/20

### Lean witnesses

The [finite certificate](SunflowerC665FiniteK.lean) uses 384
blocks with `a = aNum/100000`. Its 24 consecutive ranges start at `r = 2`
and end with an unbounded interval. For the first 22 ranges `[l,h]`,
put `t = Q−l` and `q = r+t`. Then `q/r ≤ (l+t)/l`,
`ε ≥ (t+1)/(h+t)` and `(q−1)/q ≤ (h+t−1)/(h+t)`. For `160…199` and
`r ≥ 200`, use `q = ceil(23r/20)`. This gives `e = 3/23`, `w = 1`,
`Q = ceil(23l/20)` and `u = 23/20 + 1/l`. For each range the first
`k` is 121, each next start is one past the previous end, and the final
end is 1999. The theorem `finite_coverage` combines `ranges_partition`
and `checkCoverFrom_sound` to supply an applicable checked block and
valid parameter bounds for every integer pair in the finite strip.

The [six tail blocks](SunflowerC665KTail.lean) take `L = 2000` and `a = 1/2`.
For `r = 2, 3, 4…5, 6…15, 16…29` use `q = r` and the range's upper endpoint
as `invEps = 1/e`. For `r ≥ 30` use `q = ceil(11r/10)`, `u = 17/15` and
`invEps = 11`. Then `m = floor(log(k invEps)) + 1`. In `ktail_coverage`,
`2^(m mDen) ≤ k^mNum` gives `m/log k ≤ mNum/mDen`. The check
`q (dDen−dNum)^m ≤ (q−1) dDen^m` gives `(1−d)^m ≤ (1−δ)^m` and
thus `δ ≤ d = dNum/dDen`. The entropy left side
becomes `log(D/4)/2`. The stored integer powers certify lower and upper
rational bounds for `log(D/4)` and `log((1−d)/d)` respectively. Cross
multiplication gives the strict gap. The separate `subcase_2d` estimates
in the small-`k` module are unnecessary here.

### Python witnesses

The [Decimal search](certify_c_pure_decimal.py) treats each
`r = 2,…,199` individually, testing integers `q = r,…,ceil(5r/4)+2` and
`a = 0.46,…,0.50` in steps of 0.01 for `k ≥ 2000`. The selected `q`
also serves the finite strip. Here `Q = q`, `u = q/r`, `e = ε` and
`w = (q−1)/q` before outward rounding. For `r ≥ 200`, use `q = ceil(1.15r)` and
tail `a = 0.48`. The two further tails use `a = 0.48` with
`q = ceil(1.06r)` for `C = 5.0` and `q = ceil(1.04r)` for `C = 4.5`.
For `q = ceil(vr)` on `r ≥ l`, take `Q = ceil(vl)`, `u = v + 1/l` and
`e = 1−1/v`, `w = 1`. The finite search tries `m = 7,…,18` and computes
`a = (floor(10^12 (e/(w H))^(1/m)) − 1)/10^12` by integer bisection.
On failure it splits `[L,H]` into `[L,j]` and `[j+1,H]` at
`j = floor((L+H)/2)`. These partition the parent and shrink strictly for
`L < H`. Failure at a singleton rejects the result. The restricted search
only needs one sufficient witness per interval. The [certificate](cert_c_pure_decimal.json)
records the resulting 2,550 intervals and 199 main tails separately from
the Lean witnesses. For each tail the integer loop finds the largest
`j` with `(1/a)^j ≤ L/e` by cross multiplication. Thus `mMin = j`
is conservative, including at an exact power.

The minimum certified lower bounds on `a log D − h(a) − d log((1−d)/d)`
in bits at the stated coefficients are as follows.

| Coefficient | Integers covered | Minimum lower bound |
| ---: | --- | ---: |
| 6.65 | `r ≥ 2, 121 ≤ k ≤ 1999` | 0.0000087105503287 |
| 6.65 | `r ≥ 2, k ≥ 2000` | 0.0004340303161939 |
| 5.0 | `r ≥ 200, k ≥ 10^10` | 0.0092196176595049 |
| 4.5 | `r ≥ 500, k ≥ 10^25` | 0.0070627290978799 |

### Enclosures and integer rounding

The [Decimal search](certify_c_pure_decimal.py) uses 60 significant digits,
explicit floor and ceiling operations, and exact integer powers.
Python's [Decimal documentation](https://docs.python.org/3/library/decimal.html#decimal.Decimal.ln)
specifies nearest-even rounding for `ln` and [`exp`](https://docs.python.org/3/library/decimal.html#decimal.Decimal.exp).
Adjacent representable values bracket a correctly rounded result. For
monotone functions use the appropriate input endpoint first. In dividing
by `ln 2`, a negative numerator reverses the choice of denominator endpoint.
An upper bound on `h(a)` uses lower bounds on the two nonpositive logs.
The finite proposal must pass the strict power test independently of
how closely it approximates a root. Upper bounds round up for display
and lower bounds round down.

For rational replay, write `x ≥ 1` as `x = 2^j y`, `1 ≤ y < 2`, and take
`z = (y−1)/(y+1)`. Integrating the geometric series for `2/(1−z²)`
gives the enclosure

```text
S = 2 Σ_{i=0}^{n−1} z^(2i+1)/(2i+1),
S ≤ ln y ≤ S + 2 z^(2n+1)/((2n+1)(1−z²)).
```

The same formula at `z = 1/3` brackets `ln 2`. Multiply by `j ≥ 0`, then
add the enclosure of `ln y`. For Python's witnesses the
[independent replay](replay_certificate.py) uses 32 terms, rounding
the nonnegative odd powers and summands outward to multiples of
`10^(−32)` by integer division. After `z^63`, the upper bound for the
remaining series uses `1/(1−z²) ≤ 9/8`. For the separate
[Lean witnesses](ci/lean_witnesses.json), the finite blocks use five
terms, with `0.693145 ≤ ln 2 ≤ 0.693148`, and the
one-term upper formula at `z = 1/(2Q−1)` for `ln(Q/(Q−1))`. Their margin
uses the equivalent natural-log expression
`a ln(Da) − (1−a) ln(1/(1−a)) − d ln((1−d)/d)`.

Finally, let `Sun(r,k)` be the **least integer** forcing a sunflower.
For `k ≥ 121` the independent rational check also verifies the Python
witnesses with `C′ = C − 10^(−8)`, including the two additional tails.
Set `R′ = C′ r log k`. Then `R′ > 2` and

```text
R^k − (R′)^k ≥ (R−R′) (R′)^(k−1) > 10^(−8) 2^120 > 1.
```

Thus `Sun(r,k) ≤ ceil((R′)^k) ≤ R^k`. The small-`k` argument above already
includes the integer increment. This proves the stated real bound on the
integer threshold as well as the implication for families.
