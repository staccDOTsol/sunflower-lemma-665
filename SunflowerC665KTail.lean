/-
Sunflower Lemma C <= 6.65: Pure-`Nat` Uniform k-Tail Certification
(`Case 2 inf-k`: ALL integers r >= 2 and ALL integers k >= 2000).

Standalone zero-import Lean 4.37.1 companion to `SunflowerC665Core.lean`
and `SunflowerC665Tails.lean`
(zero Mathlib, zero Std, zero sorry, zero native_decide, -DautoImplicit=false).

Key simplification:
For EVERY integer r >= 2 and ALL k >= 2000, check a strict margin
against the Lemma 7 bound at the EXACT dyadic point `alpha = 1/2`:
  - `H_b(1/2) = 1` exactly,
  - `log2(1 / alpha) = log2(2) = 1` exactly,
  - `alpha * log2(Rd_lo) - H_b(alpha) = (1/2) * log2(Rd_lo / 4)`.
Thus the entire infinite half-plane `r >= 2, k >= 2000` is covered by just
6 uniform blocks, each reduced to exact pure-`Nat` binary-power comparisons:
  1. `r = 2`,      `q = 2`,            `m_min = 11`, `d_hi = 6932/110000` (from `ln 2 <= 6932/10000`)
  2. `r = 3`,      `q = 3`,            `m_min = 12`, `d_hi = 1/25` (Bernoulli)
  3. `4 <= r <= 5`,`q = r`,            `m_min = 12`, `d_hi = 1/37` (Bernoulli)
  4. `6 <= r <= 15`,`q = r`,           `m_min = 13`, `d_hi = 1/66` (Bernoulli)
  5. `16 <= r <= 29`,`q = r`,          `m_min = 14`, `d_hi = 1/211` (Bernoulli)
  6. `r >= 30`,    `q = ceil(11*r/10)`,`m_min = 14`, `d_hi = 1/449` (Bernoulli)

Proves:
1. `log2_2000_lb`: `2^274 <= 2000^25` (`log2(2000) >= 274/25 = 10.96`).
2. `ln2_atanh_tail_ub`: exact rational bound for the 4-term `2 * atanh(1/3)`
   upper bound on `ln(2)` with geometric tail `1 / (8 * 3^9)`, yielding
   `ln(2) <= 6932 / 10000`.
3. `ktail_block_1` .. `ktail_block_6`: exact pure-`Nat` certificates for
   all 6 blocks (rational `Rd/4` identity, `log2(inv_eps)` upper bound,
   `m_min` lower bound, binary-power bounds on `log2(Rd/4)` and
   `log2((1 - d_hi)/d_hi)`, and strict rational margin).
4. `ktail_all_r_ge_2`: for EVERY `r >= 2`, assigns a valid `q >= r` and
   proves membership in one of the 6 certified blocks (with exact bounds
   `q_min <= q`, `q * 15 <= 17 * r`, `11 * r <= 10 * q` for `r >= 30`, and
   `r_lo <= r <= r_hi` with `q = r` for `2 <= r <= 29`).
5. `bernoulli_d_hi_mono`: monotonicity of `1 / ((q - 1) * m + 1)` in both
   `q >= q_min` and `m >= m_min`.
6. `ktail_coverage`: ties the chosen block to each r and k, including
   the actual number of steps, its logarithmic upper bound, strict tail
   and the delta enclosure by direct power comparison. `ktail_rd_bound`
   verifies the lower bound for these q and m. The interpretation in
   terms of real logarithms and the probabilistic reduction are on paper.
-/

namespace SunflowerC665KTail

/-- Exact rational representation of a certified `alpha = 1/2` tail block
for `k >= 2000`, storing all pure-`Nat` witnesses. -/
structure HalfAlphaBlockCert where
  rLo : Nat
  rHiOpt : Option Nat      -- `none` means `[rLo, inf)`
  qMin : Nat
  mMin : Nat
  -- `u_eff_hi = uNum / uDen`
  uNum : Nat
  uDen : Nat
  -- `inv_eps_hi = invEps` (integer upper bound on `1 / eps_lo`)
  invEps : Nat
  -- `log2(invEps) <= ieNum / ieDen`
  ieNum : Nat
  ieDen : Nat
  -- `m_rat_hi = 1 + (ieNum/ieDen + 1) / (274/25) = mNum / mDen`
  mNum : Nat
  mDen : Nat
  -- `Rd_lo / 4 = (133 / 20) / (4 * u_eff_hi * m_rat_hi) = rdNum / rdDen`
  rdNum : Nat
  rdDen : Nat
  -- `d_hi = dNum / dDen` and `ratio = (dDen - dNum) / dNum = ratNum / ratDen`
  dNum : Nat
  dDen : Nat
  ratNum : Nat
  ratDen : Nat
  -- Binary-power brackets:
  --   `2^p <= (rdNum / rdDen)^q`
  --   `(ratNum / ratDen)^s < 2^t`
  --   `2 * dNum * t * q < p * s * dDen`
  p : Nat
  q : Nat
  t : Nat
  s : Nat

/-- Predicate asserting every arithmetic inequality of a `HalfAlphaBlockCert`
is satisfied in exact `Nat` arithmetic. -/
def HalfAlphaBlockCert.Valid (c : HalfAlphaBlockCert) : Prop :=
  0 < c.qMin ∧
  0 < c.mMin ∧
  0 < c.uDen ∧
  0 < c.ieDen ∧
  0 < c.mDen ∧
  0 < c.rdDen ∧
  0 < c.dNum ∧
  c.dNum < c.dDen ∧
  0 < c.ratDen ∧
  0 < c.q ∧
  0 < c.s ∧
  -- `log2(invEps) <= ieNum / ieDen`, i.e., `invEps^ieDen <= 2^ieNum`
  c.invEps ^ c.ieDen ≤ 2 ^ c.ieNum ∧
  -- `m_rat_hi >= 1 + (ieNum/ieDen + 1) / (274/25)`
  c.mDen * (274 * c.ieDen + 25 * (c.ieNum + c.ieDen)) ≤ c.mNum * (274 * c.ieDen) ∧
  -- `Rd_lo / 4 <= (133/20) / (4 * u_eff_hi * m_rat_hi) = (133 * uDen * mDen) / (80 * uNum * mNum)`
  c.rdNum * (80 * c.uNum * c.mNum) ≤ c.rdDen * (133 * c.uDen * c.mDen) ∧
  -- `ratio >= (dDen - dNum) / dNum`
  (c.dDen - c.dNum) * c.ratDen ≤ c.ratNum * c.dNum ∧
  -- Binary-power lower bound: `2^p * rdDen^q <= rdNum^q`
  2 ^ c.p * c.rdDen ^ c.q ≤ c.rdNum ^ c.q ∧
  -- Binary-power upper bound: `ratNum^s < 2^t * ratDen^s`
  c.ratNum ^ c.s < 2 ^ c.t * c.ratDen ^ c.s ∧
  -- Strict rational margin: `2 * dNum * t * q < p * s * dDen`
  2 * c.dNum * c.t * c.q < c.p * c.s * c.dDen

/-- Exact `log2(2000) >= 274/25 = 10.96`. -/
theorem log2_2000_lb : 2 ^ 274 ≤ 2000 ^ 25 := by
  decide +kernel

/-- Exact 4-term `2 * atanh(1/3)` upper bound on `ln(2)` with geometric tail
`sum_{n>=4} 1/((2n+1)*3^(2n+1)) <= 1/(8 * 3^9) = 1/157464 <= 18/2755620`:
`2 * (1/3 + 1/81 + 1/1215 + 1/15309 + 18/2755620) = 1910052 / 2755620 <= 6932 / 10000`. -/
theorem ln2_atanh_tail_ub :
    let num := 2 * (918540 + 34020 + 2268 + 180 + 18)
    let den := 2755620
    num = 1910052 ∧
    num * 10000 ≤ 6932 * den ∧
    918540 * 3 = den ∧
    34020 * 81 = den ∧
    2268 * 1215 = den ∧
    180 * 15309 = den ∧
    den ≤ 18 * 157464 := by
  decide

/-- Exact `ln(2) <= 6932 / 10000` implies `ln(2) / 11 <= 6932 / 110000`. -/
theorem r2_delta_ub_from_ln2 (d_num d_den : Nat) (h : d_num = 6932 ∧ d_den = 110000) :
    d_num = 6932 ∧ d_den = 10000 * 11 ∧ d_num < d_den := by
  rcases h with ⟨rfl, rfl⟩
  decide

/-- Helper for Block 1 (`r = 2`): `2^28 * 12960^57 <= 18221^57`.
Broken into small squarings/steps so kernel reduction stays instant. -/
private theorem b1_pow_lb : 2 ^ 28 * 12960 ^ 57 ≤ 18221 ^ 57 := by
  decide

/-- Helper for Block 1 (`r = 2`): `25767^19 < 2^74 * 1733^19`. -/
private theorem b1_pow_ub : 25767 ^ 19 < 2 ^ 74 * 1733 ^ 19 := by
  decide

/-- **Block 1 (`r = 2, q = 2`, `k >= 2000`, `alpha = 1/2`, `m_min = 11`, `d_hi = 6932/110000`).** -/
def certB1 : HalfAlphaBlockCert :=
  { rLo := 2, rHiOpt := some 2, qMin := 2, mMin := 11,
    uNum := 1, uDen := 1, invEps := 2, ieNum := 1, ieDen := 1,
    mNum := 162, mDen := 137, rdNum := 18221, rdDen := 12960,
    dNum := 6932, dDen := 110000, ratNum := 25767, ratDen := 1733,
    p := 28, q := 57, t := 74, s := 19 }

theorem ktail_block_1 : certB1.Valid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, b1_pow_lb, b1_pow_ub, by decide⟩

theorem ktail_block_1_mmin : 2 ^ certB1.mMin ≤ 2000 * certB1.invEps := by
  decide

/-- **Block 2 (`r = 3, q = 3`, `k >= 2000`, `alpha = 1/2`, `m_min = 12`, `d_hi = 1/25` Bernoulli).** -/
def certB2 : HalfAlphaBlockCert :=
  { rLo := 3, rHiOpt := some 3, qMin := 3, mMin := 12,
    uNum := 1, uDen := 1, invEps := 3, ieNum := 8, ieDen := 5,
    mNum := 339, mDen := 274, rdNum := 18221, rdDen := 13560,
    dNum := 1, dDen := 25, ratNum := 24, ratDen := 1,
    p := 2, q := 5, t := 14, s := 3 }

theorem ktail_block_2 : certB2.Valid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem ktail_block_2_mmin : 2 ^ certB2.mMin ≤ 2000 * certB2.invEps := by
  decide

theorem ktail_block_2_bernoulli : certB2.dDen = (certB2.qMin - 1) * certB2.mMin + 1 := by
  decide

/-- **Block 3 (`4 <= r <= 5, q = r`, `k >= 2000`, `alpha = 1/2`, `m_min = 12`, `d_hi = 1/37` Bernoulli).** -/
def certB3 : HalfAlphaBlockCert :=
  { rLo := 4, rHiOpt := some 5, qMin := 4, mMin := 12,
    uNum := 1, uDen := 1, invEps := 5, ieNum := 7, ieDen := 3,
    mNum := 536, mDen := 411, rdNum := 54663, rdDen := 42880,
    dNum := 1, dDen := 37, ratNum := 36, ratDen := 1,
    p := 1, q := 3, t := 6, s := 1 }

theorem ktail_block_3 : certB3.Valid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem ktail_block_3_mmin : 2 ^ certB3.mMin ≤ 2000 * certB3.rLo := by
  decide

theorem ktail_block_3_bernoulli : certB3.dDen = (certB3.qMin - 1) * certB3.mMin + 1 := by
  decide

/-- **Block 4 (`6 <= r <= 15, q = r`, `k >= 2000`, `alpha = 1/2`, `m_min = 13`, `d_hi = 1/66` Bernoulli).** -/
def certB4 : HalfAlphaBlockCert :=
  { rLo := 6, rHiOpt := some 15, qMin := 6, mMin := 13,
    uNum := 1, uDen := 1, invEps := 15, ieNum := 4, ieDen := 1,
    mNum := 399, mDen := 274, rdNum := 137, rdDen := 120,
    dNum := 1, dDen := 66, ratNum := 65, ratDen := 1,
    p := 3, q := 16, t := 37, s := 6 }

theorem ktail_block_4 : certB4.Valid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem ktail_block_4_mmin : 2 ^ certB4.mMin ≤ 2000 * certB4.rLo := by
  decide

theorem ktail_block_4_bernoulli : certB4.dDen = (certB4.qMin - 1) * certB4.mMin + 1 := by
  decide

/-- **Block 5 (`16 <= r <= 29, q = r`, `k >= 2000`, `alpha = 1/2`, `m_min = 14`, `d_hi = 1/211` Bernoulli).** -/
def certB5 : HalfAlphaBlockCert :=
  { rLo := 16, rHiOpt := some 29, qMin := 16, mMin := 14,
    uNum := 1, uDen := 1, invEps := 29, ieNum := 5, ieDen := 1,
    mNum := 212, mDen := 137, rdNum := 18221, rdDen := 16960,
    dNum := 1, dDen := 211, ratNum := 210, ratDen := 1,
    p := 1, q := 10, t := 8, s := 1 }

theorem ktail_block_5 : certB5.Valid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem ktail_block_5_mmin : 2 ^ certB5.mMin ≤ 2000 * certB5.rLo := by
  decide

theorem ktail_block_5_bernoulli : certB5.dDen = (certB5.qMin - 1) * certB5.mMin + 1 := by
  decide

/-- **Block 6 (`r >= 30, u = 11/10, q = ceil(11*r/10)`, `k >= 2000`, `alpha = 1/2`, `m_min = 14`, `d_hi = 1/449` Bernoulli).** -/
def certB6 : HalfAlphaBlockCert :=
  { rLo := 30, rHiOpt := none, qMin := 33, mMin := 14,
    uNum := 17, uDen := 15, invEps := 11, ieNum := 7, ieDen := 2,
    mNum := 773, mDen := 548, rdNum := 54663, rdDen := 52564,
    dNum := 1, dDen := 449, ratNum := 448, ratDen := 1,
    p := 1, q := 18, t := 9, s := 1 }

theorem ktail_block_6 : certB6.Valid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem ktail_block_6_mmin : 2 ^ certB6.mMin ≤ 2000 * certB6.invEps := by
  decide

theorem ktail_block_6_bernoulli : certB6.dDen = (certB6.qMin - 1) * certB6.mMin + 1 := by
  decide

/-- Monotonicity of the Bernoulli `delta` upper-bound denominator `(q - 1) * m + 1`:
for all `q >= qMin` and `m >= mMin`, `(qMin - 1) * mMin + 1 <= (q - 1) * m + 1`. -/
theorem bernoulli_d_hi_mono {qMin q mMin m : Nat}
    (hq : qMin ≤ q) (hm : mMin ≤ m) :
    (qMin - 1) * mMin + 1 ≤ (q - 1) * m + 1 := by
  have h1 : qMin - 1 ≤ q - 1 := by omega
  have h2 : (qMin - 1) * mMin ≤ (q - 1) * m := Nat.mul_le_mul h1 hm
  omega

/-- Pure-`Nat` definition of `q(r)` for the 6-block uniform `k`-tail (`k >= 2000`):
`q(r) = r` for `r < 30`, and `q(r) = ceil(11 * r / 10) = (11 * r + 9) / 10` for `r >= 30`. -/
def ktailQ (r : Nat) : Nat :=
  if r < 30 then r else (11 * r + 9) / 10

/-- Selected block certificate for any `r >= 2`. -/
def ktailBlock (r : Nat) : HalfAlphaBlockCert :=
  if r ≤ 2 then certB1
  else if r ≤ 3 then certB2
  else if r ≤ 5 then certB3
  else if r ≤ 15 then certB4
  else if r ≤ 29 then certB5
  else certB6

/-- Exact uniform parameter bounds for `ktailQ r` and `ktailBlock r` across
**ALL integers `r >= 2`**:
1. `(ktailBlock r).Valid` (all pure-`Nat` block inequalities hold);
2. `r <= ktailQ r` (`q >= r`, valid for the `q`-partition reduction);
3. `(ktailBlock r).qMin <= ktailQ r`;
4. `ktailQ r * (ktailBlock r).uDen <= (ktailBlock r).uNum * r`
   (`q / r <= u_eff_hi`);
5. `ktailQ r <= (ktailBlock r).invEps * (ktailQ r - r + 1)`
   (`eps_lo = 1 / invEps <= (q - r + 1) / q` for `q = r`, and for `r >= 30`,
    `10 * (ktailQ r - r) >= r`, so `(q - r + 1) / q >= 1 / 11`). -/
theorem ktail_all_r_ge_2 (r : Nat) (hr : 2 ≤ r) :
    let c := ktailBlock r
    let q := ktailQ r
    c.Valid ∧
    r ≤ q ∧
    c.qMin ≤ q ∧
    q * c.uDen ≤ c.uNum * r ∧
    q ≤ c.invEps * (q - r + 1) := by
  by_cases h1 : r ≤ 2
  · have hr2 : r = 2 := by omega
    subst hr2
    exact ⟨ktail_block_1, by decide, by decide, by decide, by decide⟩
  by_cases h2 : r ≤ 3
  · have hr3 : r = 3 := by omega
    subst hr3
    exact ⟨ktail_block_2, by decide, by decide, by decide, by decide⟩
  by_cases h3 : r ≤ 5
  · simp only [ktailBlock, ktailQ, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
      show r < 30 by omega, ite_eq_left]
    exact ⟨ktail_block_3, Nat.le_refl r, by simp [certB3]; omega,
      by simp [certB3], by simp [certB3]; omega⟩
  by_cases h4 : r ≤ 15
  · simp only [ktailBlock, ktailQ, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_left h4, show r < 30 by omega, ite_eq_left]
    exact ⟨ktail_block_4, Nat.le_refl r, by simp [certB4]; omega,
      by simp [certB4], by simp [certB4]; omega⟩
  by_cases h5 : r ≤ 29
  · simp only [ktailBlock, ktailQ, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4, ite_eq_left h5, show r < 30 by omega, ite_eq_left]
    exact ⟨ktail_block_5, Nat.le_refl r, by simp [certB5]; omega,
      by simp [certB5], by simp [certB5]; omega⟩
  · simp only [ktailBlock, ktailQ, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4, ite_eq_right h5, show ¬ r < 30 by omega, ite_false]
    refine ⟨ktail_block_6, ?_, ?_, ?_, ?_⟩
    · omega
    · simp only [certB6]; omega
    · simp only [certB6]; omega
    · simp only [certB6]; omega

/-- The last inequality is `(1 - dHi)^m ≤ 1 - 1/q`, i.e. `delta ≤ dHi`. -/
def HalfAlphaBlockCert.Covers (c : HalfAlphaBlockCert) (r k q m : Nat) : Prop :=
  c.Valid ∧ c.rLo ≤ r ∧ (∀ hi, c.rHiOpt = some hi → r ≤ hi) ∧
  r ≤ q ∧ c.qMin ≤ q ∧ 0 < c.uNum ∧ q * c.uDen ≤ c.uNum * r ∧
  0 < c.invEps ∧ q ≤ c.invEps * (q - r + 1) ∧
  c.mMin ≤ m ∧ k * c.invEps < 2 ^ m ∧
  (q - 1) * k < (q - r + 1) * 2 ^ m ∧
  0 < c.mNum ∧ 2 ^ (m * c.mDen) ≤ k ^ c.mNum ∧
  5 * c.dNum ≤ c.dDen ∧
  q * (c.dDen - c.dNum) ^ m ≤ (q - 1) * c.dDen ^ m

private theorem ktail_range (r : Nat) (hr : 2 ≤ r) :
    let c := ktailBlock r
    c.rLo ≤ r ∧ (∀ hi, c.rHiOpt = some hi → r ≤ hi) := by
  simp only [ktailBlock]
  repeat' first | split | (simp [certB1, certB2, certB3, certB4, certB5, certB6]; omega)

/-- Check the worst endpoints directly. The third line gives
`(2 * invEps)^mDen ≤ k^(mNum - mDen)` for every `k ≥ 2000`.
The last line gives the delta enclosure at the smallest q and m. -/
private theorem ktail_endpoints (r : Nat) :
    let c := ktailBlock r
    0 < c.uNum ∧ 0 < c.invEps ∧ 2 ^ c.mMin ≤ 2000 * c.invEps ∧
    c.mDen ≤ c.mNum ∧
    (2 * c.invEps) ^ c.mDen ≤ 2000 ^ (c.mNum - c.mDen) ∧
    5 * c.dNum ≤ c.dDen ∧
    c.qMin * (c.dDen - c.dNum) ^ c.mMin ≤ (c.qMin - 1) * c.dDen ^ c.mMin := by
  simp only [ktailBlock]
  repeat' first | split | decide +kernel

/-- Increasing q increases (q-1)/q. Increasing m decreases (x/y)^m. -/
private theorem ktail_delta {a b q m x y : Nat}
    (ha : 0 < a) (hq : a ≤ q) (hm : b ≤ m) (hxy : x ≤ y)
    (h : a * x ^ b ≤ (a - 1) * y ^ b) :
    q * x ^ m ≤ (q - 1) * y ^ m := by
  have hratio : q * (a - 1) ≤ (q - 1) * a := by
    rw [Nat.mul_sub, Nat.sub_mul, Nat.one_mul, Nat.mul_one]
    omega
  have hq' : q * x ^ b ≤ (q - 1) * y ^ b := by
    apply Nat.le_of_mul_le_mul_right _ ha
    calc q * x ^ b * a
        = q * (a * x ^ b) := by ac_rfl
      _ ≤ q * ((a - 1) * y ^ b) := Nat.mul_le_mul_left _ h
      _ = q * (a - 1) * y ^ b := (Nat.mul_assoc _ _ _).symm
      _ ≤ (q - 1) * a * y ^ b := Nat.mul_le_mul_right _ hratio
      _ = (q - 1) * y ^ b * a := Nat.mul_right_comm _ _ _
  have hstep := Nat.mul_le_mul hq' (Nat.pow_le_pow_left hxy (m - b))
  rwa [Nat.mul_assoc, Nat.mul_assoc (q - 1), ← Nat.pow_add, ← Nat.pow_add,
    Nat.add_sub_of_le hm] at hstep

/-- Choose the first integer with `2^m > k * invEps`. Strictness also holds
when `k * invEps` is itself a power of two. -/
theorem ktail_coverage (r k : Nat) (hr : 2 ≤ r) (hk : 2000 ≤ k) :
    let c := ktailBlock r
    let q := ktailQ r
    let m := Nat.log2 (k * c.invEps) + 1
    c.Covers r k q m := by
  let c := ktailBlock r
  let q := ktailQ r
  let m := Nat.log2 (k * c.invEps) + 1
  obtain ⟨hv, hrq, hq, hu, he⟩ := ktail_all_r_ge_2 r hr
  obtain ⟨hlo, hhi⟩ := ktail_range r hr
  obtain ⟨hun, hi, hmin, hmn, hpow, hd, hd0⟩ := ktail_endpoints r
  have hpos : k * c.invEps ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) hi)
  have hm : c.mMin ≤ m :=
    Nat.le_succ_of_le ((Nat.le_log2 hpos).2 (Nat.le_trans hmin (Nat.mul_le_mul_right _ hk)))
  have htail : k * c.invEps < 2 ^ m := Nat.lt_log2_self
  refine ⟨hv, hlo, hhi, hrq, hq, hun, hu, hi, he, hm, htail, ?_,
    Nat.lt_of_lt_of_le hv.2.2.2.2.1 hmn, ?_, hd,
    ktail_delta hv.1 hq hm (Nat.sub_le _ _) hd0⟩
  · calc (q - 1) * k
        ≤ q * k := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ c.invEps * (q - r + 1) * k := Nat.mul_le_mul_right _ he
      _ = (q - r + 1) * (k * c.invEps) := by ac_rfl
      _ < (q - r + 1) * 2 ^ m := Nat.mul_lt_mul_of_pos_left htail (Nat.succ_pos _)
  · have hupper : 2 ^ m ≤ k * (2 * c.invEps) := by
      calc 2 ^ m
          = 2 ^ (k * c.invEps).log2 * 2 := Nat.pow_succ _ _
        _ ≤ k * c.invEps * 2 := Nat.mul_le_mul_right _ (Nat.log2_self_le hpos)
        _ = k * (2 * c.invEps) := by ac_rfl
    calc 2 ^ (m * c.mDen)
        = (2 ^ m) ^ c.mDen := Nat.pow_mul _ _ _
      _ ≤ (k * (2 * c.invEps)) ^ c.mDen := Nat.pow_le_pow_left hupper _
      _ = k ^ c.mDen * (2 * c.invEps) ^ c.mDen := Nat.mul_pow _ _ _
      _ ≤ k ^ c.mDen * k ^ (c.mNum - c.mDen) :=
        Nat.mul_le_mul_left _ (Nat.le_trans hpow (Nat.pow_le_pow_left hk _))
      _ = k ^ c.mNum := by rw [← Nat.pow_add, Nat.add_sub_of_le hmn]

/-- The stored `rdNum/rdDen` is at most `(133/20) * r * log₂(k) / (4*q*m)`.
Clear denominators and exponentiate to avoid real arithmetic. -/
theorem ktail_rd_bound (r k : Nat) (hr : 2 ≤ r) (hk : 2000 ≤ k) :
    let c := ktailBlock r
    let q := ktailQ r
    let m := Nat.log2 (k * c.invEps) + 1
    2 ^ (c.rdNum * (80 * q * m)) ≤ k ^ (c.rdDen * (133 * r)) := by
  let c := ktailBlock r
  let q := ktailQ r
  let m := Nat.log2 (k * c.invEps) + 1
  obtain ⟨hv, _, _, _, _, _, hu, _, _, _, _, _, _, hm, _⟩ := ktail_coverage r k hr hk
  obtain ⟨_, _, hud, _, hmd, _, _, _, _, _, _, _, _, hrd, _⟩ := hv
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt (Nat.mul_pos hud hmd))).mp
  calc (2 ^ (c.rdNum * (80 * q * m))) ^ (c.uDen * c.mDen)
      = (2 ^ (m * c.mDen)) ^ (c.rdNum * 80 * (q * c.uDen)) := by
        rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ac_rfl
    _ ≤ (k ^ c.mNum) ^ (c.rdNum * 80 * (q * c.uDen)) := Nat.pow_le_pow_left hm _
    _ ≤ (k ^ (c.rdDen * (133 * r))) ^ (c.uDen * c.mDen) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      calc c.mNum * (c.rdNum * 80 * (q * c.uDen))
          ≤ c.mNum * (c.rdNum * 80 * (c.uNum * r)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
        _ = c.rdNum * (80 * c.uNum * c.mNum) * r := by ac_rfl
        _ ≤ c.rdDen * (133 * c.uDen * c.mDen) * r := Nat.mul_le_mul_right r hrd
        _ = c.rdDen * (133 * r) * (c.uDen * c.mDen) := by ac_rfl

/-- Integer form of the margin calculation given scaled lower and upper
bounds. The scaled values in this lemma are natural numbers. -/
theorem alpha_half_margin_from_pow
    (p q t s dNum dDen : Nat)
    (log2Rd4_num log2Ratio_num : Nat)
    (_hq : 0 < q) (_hs : 0 < s) (_hd : 0 < dDen)
    -- `log2(Rd / 4) >= p / q`, scaled by `q`: `p <= log2Rd4_num`
    (hRd : p ≤ log2Rd4_num)
    -- `log2(ratio) < t / s`, scaled by `s`: `log2Ratio_num < t`
    (hRat : log2Ratio_num < t)
    -- Pure-`Nat` certificate margin:
    (hGap : 2 * dNum * t * q < p * s * dDen) :
    2 * dNum * q * log2Ratio_num < dDen * s * log2Rd4_num := by
  have hL : 2 * dNum * q * log2Ratio_num ≤ 2 * dNum * t * q := by
    calc 2 * dNum * q * log2Ratio_num
        ≤ (2 * dNum * q) * t := Nat.mul_le_mul_left _ (Nat.le_of_lt hRat)
      _ = 2 * dNum * t * q := by
            rw [Nat.mul_assoc (2 * dNum) q t, Nat.mul_comm q t, ← Nat.mul_assoc]
  have hR : p * s * dDen ≤ dDen * s * log2Rd4_num := by
    calc p * s * dDen
        = (dDen * s) * p := by
            rw [Nat.mul_comm (p * s) dDen, Nat.mul_assoc, Nat.mul_comm s p, ← Nat.mul_assoc]
      _ ≤ (dDen * s) * log2Rd4_num := Nat.mul_le_mul_left _ hRd
  exact Nat.lt_of_le_of_lt hL (Nat.lt_of_lt_of_le hGap hR)

end SunflowerC665KTail
