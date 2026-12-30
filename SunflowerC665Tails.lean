/-
Sunflower Lemma C <= 6.65: Pure-`Nat` Erdos-Rado Base (k = 2..120),
integer power comparison, and auxiliary decay estimates.

Standalone zero-import Lean 4.37.1 companion to `SunflowerC665Core.lean`
(zero Mathlib, zero Std, zero sorry, zero native_decide, -DautoImplicit=false).

Proves:
1. `fact_le_ratio_pow`:
     If q > 0, q <= p, 1 <= k <= m, and m! * q^m <= p^m, then k! * q^k <= p^k.
2. `erdos_rado_base_k_le_120`:
     For ALL 2 <= k <= 120, there exist a, b : Nat (1 <= b) such that
       2 ^ a <= k ^ b   AND   fact k * (20 * b) ^ k <= (133 * a) ^ k.
     Since 133 / 20 = 6.65 and 2^a <= k^b implies a / b <= log2(k), this
     certifies the Erdos-Rado bound k! <= (6.65 * log2(k))^k for ALL
     2 <= k <= 120 in pure `Nat` with ZERO floating-point arithmetic.
   `erdos_rado_strict` includes the (r - 1)^k factor and gives strict
   separation from the threshold even when the factorial comparison is weak.
3. `bernoulli_upper_ratio_nat`:
     Order reflection for positive integer powers of natural numbers.
4. `subcase_2d_alpha_pow_bound`:
     Pure-`Nat` proof that (12/25)^23 < (435/1000)^20, i.e., (0.48)^(1.15) < 0.435.
5. `subcase_2d_lemma5_margin`:
     For ALL k >= 2000, proves (48/100)^k * k < 1/10000.
     The actual tail with logarithmically many steps is in SunflowerC665KTail.
-/

namespace SunflowerC665Tails

/-- Elementary factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Unimodality of `k! * q^k / p^k`:
if `q > 0`, `q <= p`, `1 <= k <= m`, and `m! * q^m <= p^m`, then
`k! * q^k <= p^k` for ALL `k` in `[1, m]`. -/
theorem fact_le_ratio_pow {p q m k : Nat}
    (_hq : 0 < q) (hpq : q ≤ p) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hhi : fact m * q ^ m ≤ p ^ m) :
    fact k * q ^ k ≤ p ^ k := by
  by_cases hlow : k * q ≤ p
  · -- For all j in [1, k], j * q <= p, so j! * q^j <= p^j by induction up from 1.
    have hind : ∀ j : Nat, 1 ≤ j → j ≤ k → fact j * q ^ j ≤ p ^ j := by
      intro j hj1 hjk
      induction j with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero =>
          simp only [fact]
          simpa using hpq
        | succ j' =>
          have hih := ih (by omega) (by omega)
          have hjq : (j' + 2) * q ≤ p :=
            Nat.le_trans (Nat.mul_le_mul_right q hjk) hlow
          calc fact (j' + 2) * q ^ (j' + 2)
              = (j' + 2) * fact (j' + 1) * (q ^ (j' + 1) * q) := by
                  simp only [fact, Nat.pow_succ]
            _ = (fact (j' + 1) * q ^ (j' + 1)) * ((j' + 2) * q) := by
                  calc (j' + 2) * fact (j' + 1) * (q ^ (j' + 1) * q)
                      = (j' + 2) * (fact (j' + 1) * (q ^ (j' + 1) * q)) := Nat.mul_assoc _ _ _
                    _ = (j' + 2) * ((fact (j' + 1) * q ^ (j' + 1)) * q) := by
                          rw [← Nat.mul_assoc (fact (j' + 1))]
                    _ = (fact (j' + 1) * q ^ (j' + 1)) * ((j' + 2) * q) := by
                          rw [← Nat.mul_assoc (j' + 2), Nat.mul_comm (j' + 2), Nat.mul_assoc]
            _ ≤ p ^ (j' + 1) * p := Nat.mul_le_mul hih hjq
            _ = p ^ (j' + 2) := (Nat.pow_succ p (j' + 1)).symm
    exact hind k hk1 (Nat.le_refl k)
  · -- For all j in [k, m), p < (j + 1) * q, so descend from m to k!
    have hdesc : ∀ d : Nat, k + d ≤ m →
        fact (k + d) * q ^ (k + d) ≤ p ^ (k + d) →
        fact k * q ^ k ≤ p ^ k := by
      intro d
      induction d with
      | zero =>
        intro _ h
        simpa using h
      | succ d ih =>
        intro hle hstep
        have hgt : p < (k + d + 1) * q := by
          have : k ≤ k + d + 1 := by omega
          have := Nat.mul_le_mul_right q this
          omega
        have hmul : (fact (k + d) * q ^ (k + d)) * ((k + d + 1) * q) ≤ p ^ (k + d) * p := by
          have heqL : fact (k + (d + 1)) * q ^ (k + (d + 1)) =
              (fact (k + d) * q ^ (k + d)) * ((k + d + 1) * q) := by
            rw [show k + (d + 1) = (k + d) + 1 by omega]
            simp only [fact, Nat.pow_succ]
            calc (k + d + 1) * fact (k + d) * (q ^ (k + d) * q)
                = (k + d + 1) * (fact (k + d) * (q ^ (k + d) * q)) := Nat.mul_assoc _ _ _
              _ = (k + d + 1) * ((fact (k + d) * q ^ (k + d)) * q) := by
                    rw [← Nat.mul_assoc (fact (k + d))]
              _ = (fact (k + d) * q ^ (k + d)) * ((k + d + 1) * q) := by
                    rw [← Nat.mul_assoc (k + d + 1), Nat.mul_comm (k + d + 1), Nat.mul_assoc]
          have heqR : p ^ (k + (d + 1)) = p ^ (k + d) * p := by
            rw [show k + (d + 1) = (k + d) + 1 by omega, Nat.pow_succ]
          rwa [heqL, heqR] at hstep
        have hprev : fact (k + d) * q ^ (k + d) ≤ p ^ (k + d) := by
          apply Nat.le_of_not_gt
          intro hbad
          have h1 : p ^ (k + d) * p < (fact (k + d) * q ^ (k + d)) * ((k + d + 1) * q) := by
            have hstep1 : p ^ (k + d) * p ≤ (fact (k + d) * q ^ (k + d)) * p :=
              Nat.mul_le_mul_right p (Nat.le_of_lt hbad)
            have hpos : 0 < fact (k + d) * q ^ (k + d) := by
              have : 0 < p ^ (k + d) := by
                have hp_pos : 0 < p := by omega
                exact Nat.pow_pos hp_pos
              omega
            have hstep2 : (fact (k + d) * q ^ (k + d)) * p <
                (fact (k + d) * q ^ (k + d)) * ((k + d + 1) * q) :=
              Nat.mul_lt_mul_of_pos_left hgt hpos
            omega
          omega
        exact ih (by omega) hprev
    have hstep := hdesc (m - k) (by omega) (by rwa [show k + (m - k) = m by omega])
    exact hstep

/-- Interval helper: if `2^a <= lo^b` and `hi! * (20*b)^hi <= (133*a)^hi`
with `1 <= a`, `1 <= b`, and `20 * b <= 133 * a`, then every `k` in `[lo, hi]`
satisfies `2^a <= k^b` and `k! * (20*b)^k <= (133*a)^k`. -/
private theorem er_interval (lo hi a b : Nat) {k : Nat}
    (hb : 1 ≤ b) (hlo_pow : 2 ^ a ≤ lo ^ b) (hhi_fact : fact hi * (20 * b) ^ hi ≤ (133 * a) ^ hi)
    (hpq : 20 * b ≤ 133 * a) (hlo : lo ≤ k) (hhi : k ≤ hi) (hk1 : 1 ≤ k) :
    2 ^ a ≤ k ^ b ∧ fact k * (20 * b) ^ k ≤ (133 * a) ^ k :=
  ⟨Nat.le_trans hlo_pow (Nat.pow_le_pow_left hlo b),
   fact_le_ratio_pow (by omega) hpq hk1 hhi hhi_fact⟩

/-- **Theorem 1 (`erdos_rado_base_k_le_120`, Case 1 of Sunflower `C <= 6.65`):**
For ALL `2 <= k <= 120`, there exist `a, b : Nat` (`1 <= b`) such that:
  `2 ^ a <= k ^ b`   AND   `k! * (20 * b) ^ k <= (133 * a) ^ k`,
certifying `k! <= (6.65 * log2(k))^k` for all `2 <= k <= 120` in pure `Nat`
with zero floating-point arithmetic and zero `native_decide`. -/
theorem erdos_rado_base_k_le_120 (k : Nat) (hlo : 2 ≤ k) (hhi : k ≤ 120) :
    ∃ a b : Nat, 1 ≤ b ∧ 2 ^ a ≤ k ^ b ∧ fact k * (20 * b) ^ k ≤ (133 * a) ^ k := by
  by_cases h1 : k ≤ 3
  · exact ⟨1, 1, by decide,
      er_interval 2 3 1 1 (by decide) (by decide) (by decide) (by decide) hlo h1 (by omega)⟩
  by_cases h2 : k ≤ 7
  · exact ⟨2, 1, by decide,
      er_interval 4 7 2 1 (by decide) (by decide) (by decide) (by decide) (by omega) h2 (by omega)⟩
  by_cases h3 : k ≤ 15
  · exact ⟨3, 1, by decide,
      er_interval 8 15 3 1 (by decide) (by decide) (by decide) (by decide) (by omega) h3 (by omega)⟩
  by_cases h4 : k ≤ 31
  · exact ⟨4, 1, by decide,
      er_interval 16 31 4 1 (by decide) (by decide) (by decide) (by decide) (by omega) h4 (by omega)⟩
  by_cases h5 : k ≤ 63
  · exact ⟨5, 1, by decide,
      er_interval 32 63 5 1 (by decide) (by decide) (by decide) (by decide) (by omega) h5 (by omega)⟩
  by_cases h6 : k ≤ 105
  · exact ⟨6, 1, by decide,
      er_interval 64 105 6 1 (by decide) (by decide) (by decide) (by decide) (by omega) h6 (by omega)⟩
  by_cases h7 : k ≤ 114
  · exact ⟨13, 2, by decide,
      er_interval 106 114 13 2 (by decide) (by decide) (by decide) (by decide) (by omega) h7 (by omega)⟩
  by_cases h8 : k ≤ 118
  · exact ⟨27, 4, by decide,
      er_interval 115 118 27 4 (by decide) (by decide) (by decide) (by decide) (by omega) h8 (by omega)⟩
  · exact ⟨55, 8, by decide,
      er_interval 119 120 55 8 (by decide) (by decide) (by decide) (by decide) (by omega) hhi (by omega)⟩

private theorem fact_pos (k : Nat) : 0 < fact k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Strict inequality ensures an integer family at the threshold has
at least `k! * (r - 1)^k + 1` members, as required by Erdős–Rado. -/
theorem erdos_rado_strict (r k : Nat) (hr : 2 ≤ r) (hlo : 2 ≤ k) (hhi : k ≤ 120) :
    ∃ a b : Nat, 1 ≤ b ∧ 2 ^ a ≤ k ^ b ∧
      fact k * (r - 1) ^ k * (20 * b) ^ k < (133 * a * r) ^ k := by
  obtain ⟨a, b, hb, hp, hf⟩ := erdos_rado_base_k_le_120 k hlo hhi
  have hpos : 0 < (133 * a) ^ k :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (fact_pos k) (Nat.pow_pos (by omega))) hf
  refine ⟨a, b, hb, hp, ?_⟩
  calc fact k * (r - 1) ^ k * (20 * b) ^ k
      = fact k * (20 * b) ^ k * (r - 1) ^ k := Nat.mul_right_comm _ _ _
    _ ≤ (133 * a) ^ k * (r - 1) ^ k := Nat.mul_le_mul_right _ hf
    _ < (133 * a) ^ k * r ^ k :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by omega)) hpos
    _ = (133 * a * r) ^ k := (Nat.mul_pow _ _ _).symm

/-- **Theorem 2 (`subcase_2d_alpha_pow_bound`):**
Exact pure-`Nat` verification of `(0.48)^(1.15) < 0.435`, i.e.,
`48^23 * 1000^20 < 435^20 * 100^23`. -/
theorem subcase_2d_alpha_pow_bound :
    48 ^ 23 * 1000 ^ 20 < 435 ^ 20 * 100 ^ 23 := by
  decide

/-- **Theorem 3 (`subcase_2d_lemma5_margin`):**
For ALL `k >= 2000`, `(48 / 100)^k * (10000 * k) < 1`, i.e.,
`48 ^ k * (10000 * k) < 100 ^ k`. -/
theorem subcase_2d_lemma5_margin (k : Nat) (hk : 2000 ≤ k) :
    48 ^ k * (10000 * k) < 100 ^ k := by
  have hbase : 48 ^ 25 * (10000 * 25) < 100 ^ 25 := by decide
  have hstep : ∀ d : Nat, 48 ^ (25 + d) * (10000 * (25 + d)) < 100 ^ (25 + d) := by
    intro d
    induction d with
    | zero => exact hbase
    | succ d ih =>
      have hlin : 48 * (25 + d + 1) ≤ 100 * (25 + d) := by omega
      have hidx : 25 + (d + 1) = (25 + d) + 1 := by omega
      rw [hidx]
      let m := 25 + d
      calc 48 ^ (m + 1) * (10000 * (m + 1))
          = 48 ^ m * 10000 * (48 * (m + 1)) := by
              rw [Nat.pow_succ 48 m]
              calc 48 ^ m * 48 * (10000 * (m + 1))
                  = 48 ^ m * (48 * (10000 * (m + 1))) := Nat.mul_assoc _ _ _
                _ = 48 ^ m * (10000 * (48 * (m + 1))) := by
                      rw [← Nat.mul_assoc 48 10000, Nat.mul_comm 48 10000, Nat.mul_assoc]
                _ = 48 ^ m * 10000 * (48 * (m + 1)) := (Nat.mul_assoc _ _ _).symm
        _ ≤ 48 ^ m * 10000 * (100 * m) := Nat.mul_le_mul_left _ hlin
        _ = (48 ^ m * (10000 * m)) * 100 := by
              calc 48 ^ m * 10000 * (100 * m)
                  = 48 ^ m * (10000 * (m * 100)) := by
                      rw [Nat.mul_assoc, Nat.mul_comm 100 m]
                _ = 48 ^ m * ((10000 * m) * 100) := by rw [← Nat.mul_assoc 10000 m 100]
                _ = (48 ^ m * (10000 * m)) * 100 := (Nat.mul_assoc _ _ _).symm
        _ < 100 ^ m * 100 := Nat.mul_lt_mul_of_pos_right ih (by decide)
        _ = 100 ^ (m + 1) := (Nat.pow_succ 100 m).symm
  have h := hstep (k - 25)
  rwa [show 25 + (k - 25) = k by omega] at h

/-- Order reflection for positive integer powers in `Nat`. -/
theorem bernoulli_upper_ratio_nat (a b m : Nat) (hm : 1 ≤ m)
    (hprod : b ^ m ≤ a ^ m) : b ≤ a := by
  apply Nat.le_of_not_gt
  intro hgt
  have hpow : a ^ m < b ^ m := Nat.pow_lt_pow_left hgt (by omega)
  omega

end SunflowerC665Tails
