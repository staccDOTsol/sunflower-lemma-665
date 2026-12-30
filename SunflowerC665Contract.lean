import SunflowerC665Core
import SunflowerC665Tails
import SunflowerC665FiniteK
import SunflowerC665KTail

/- Checked interfaces for the arithmetic certificates and conditional
   entropy lemmas. REPORT.md supplies the real and probabilistic steps. -/
namespace SunflowerC665Contract
open SunflowerC665Tails SunflowerC665FiniteK SunflowerC665KTail

/-- For every input either one member suffices or the appropriate numerical
    witness is available. The three nontrivial domains are disjoint. -/
theorem coverage (r k : Nat) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    r = 1 ∨
    (2 ≤ r ∧ k ≤ 120 ∧ ∃ a b : Nat, 1 ≤ b ∧ 2 ^ a ≤ k ^ b ∧
      fact k * (r - 1) ^ k * (20 * b) ^ k < (133 * a * r) ^ k) ∨
    (2 ≤ r ∧ 121 ≤ k ∧ k ≤ 1999 ∧ ∃ rp bs b q, (rp, bs) ∈ ranges ∧
      rp.Contains r ∧ rp.ValidAt r q ∧ b ∈ bs ∧ b.kLo ≤ k ∧
      k ≤ b.kHi ∧ checkBlock rp b = true) ∨
    (2 ≤ r ∧ 2000 ≤ k ∧ (ktailBlock r).Covers r k (ktailQ r)
      (Nat.log2 (k * (ktailBlock r).invEps) + 1)) := by
  by_cases h : r = 1
  · exact .inl h
  have hr2 : 2 ≤ r := by omega
  by_cases small : k ≤ 120
  · exact .inr (.inl ⟨hr2, small, erdos_rado_strict r k hr2 hk small⟩)
  by_cases mid : k ≤ 1999
  · exact .inr (.inr (.inl ⟨hr2, by omega, mid, finite_coverage r k hr2 (by omega) mid⟩))
  exact .inr (.inr (.inr ⟨hr2, by omega, ktail_coverage r k hr2 (by omega)⟩))

theorem partition : Partition 2 ranges := ranges_partition

open LogExpField

theorem lock_q_partition_pigeonhole (f : Nat → Nat) (N r : Nat)
    (_hr : 1 ≤ r) (hsum : (r - 1) * N < sumNat f N) :
    ∃ i : Nat, i < N ∧ r ≤ f i :=
  q_partition_pigeonhole f N r _hr hsum

theorem lock_exact_slope_identity (F : LogExpField) (d : F.carrier)
    (hd0 : F.lt F.zero d) (hd1 : F.lt d F.one) :
    F.add (F.hb d) (F.log2 (F.sub F.one d)) =
    F.mul d (F.log2 (F.div (F.sub F.one d) d)) :=
  exact_slope_identity F d hd0 hd1

theorem lock_jensen_binary_entropy (F : LogExpField) (xs : List (F.carrier × F.carrier))
    (alpha : F.carrier)
    (ha0 : F.lt F.zero alpha) (ha1 : F.lt alpha F.one)
    (hw : ∀ wp ∈ xs, F.le F.zero wp.1)
    (hp0 : ∀ wp ∈ xs, F.lt F.zero wp.2)
    (hp1 : ∀ wp ∈ xs, F.lt wp.2 F.one)
    (hmean : wsum F (fun p => p) xs = F.mul (wtotal F xs) alpha) :
    F.le (wsum F F.hb xs) (F.mul (wtotal F xs) (F.hb alpha)) :=
  jensen_binary_entropy F xs alpha ha0 ha1 hw hp0 hp1 hmean

theorem lock_stoeckl_lemma7_forces_alpha_lt (F : LogExpField)
    (Rdelta alpha0 alpha rhs : F.carrier)
    (ha0_pos : F.lt F.zero alpha0) (ha0_lt1 : F.lt alpha0 F.one)
    (ha_pos : F.lt F.zero alpha) (ha_lt1 : F.lt alpha F.one)
    (hge_min : F.le F.one (F.mul alpha0 (F.add F.one Rdelta)))
    (hg_gt : F.lt rhs (F.gObj Rdelta alpha0))
    (hg_le : F.le (F.gObj Rdelta alpha) rhs) :
    F.lt alpha alpha0 :=
  stoeckl_lemma7_forces_alpha_lt F Rdelta alpha0 alpha rhs ha0_pos ha0_lt1 ha_pos ha_lt1 hge_min hg_gt hg_le

theorem lock_delta_bernoulli_lower (F : LogExpField) (delta invQ : F.carrier) (m : Nat)
    (hd_le1 : F.le delta F.one)
    (hpow : F.powNat (F.sub F.one delta) m = F.sub F.one invQ) :
    F.le invQ (F.mulNat delta m) :=
  delta_bernoulli_lower F delta invQ m hd_le1 hpow

theorem lock_delta_exp_upper (F : LogExpField) (u : F.carrier) :
    F.le (F.sub F.one u) (F.exp (F.neg u)) :=
  delta_exp_upper F u

theorem lock_ktail_rd_bound (r k : Nat) (hr : 2 ≤ r) (hk : 2000 ≤ k) :
    let c := ktailBlock r
    let q := ktailQ r
    let m := Nat.log2 (k * c.invEps) + 1
    2 ^ (c.rdNum * (80 * q * m)) ≤ k ^ (c.rdDen * (133 * r)) :=
  ktail_rd_bound r k hr hk

/- Export the actual compiled values to the independent rational replay.
   A zero upper endpoint denotes infinity. No file IO in this module. -/
private def finiteRow (row : RRangeParams × List KBlock) : List (List Nat) :=
  let p := row.1
  [p.rLo, p.rHiOpt.getD 0, p.qMin, p.uEff.num, p.uEff.den,
    p.epsLo.num, p.epsLo.den, p.ompHi.num, p.ompHi.den] ::
  row.2.map fun b => [b.kLo, b.kHi, b.m, b.aNum, b.eK, b.eP, b.eN, b.eR]

private def tailRow (c : HalfAlphaBlockCert) : List Nat :=
  [c.rLo, c.rHiOpt.getD 0, c.qMin, c.mMin, c.uNum, c.uDen,
   c.invEps, c.ieNum, c.ieDen, c.mNum, c.mDen, c.rdNum, c.rdDen,
   c.dNum, c.dDen, c.ratNum, c.ratDen, c.p, c.q, c.t, c.s]

def witnessText : String :=
  let finite := ranges.map fun row => toString (finiteRow row)
  let tail := [certB1, certB2, certB3, certB4, certB5, certB6].map fun c => toString (tailRow c)
  "{\"finite\":[\n" ++ String.intercalate ",\n" finite ++
    "],\n\"tail\":[\n" ++ String.intercalate ",\n" tail ++ "]}\n"

end SunflowerC665Contract
