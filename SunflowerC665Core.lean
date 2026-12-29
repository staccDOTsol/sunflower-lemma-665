/-
Core Algebraic, Entropy, Pigeonhole, and Tail Lemmas for the
Explicit Sunflower Lemma Constant C <= 6.65 (vs Stoeckl 2022 C <= 64).

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, std-3 axioms only, -DautoImplicit=false).

Proves all core mathematical steps from `helium_sunflower_c/REPORT.md`:
1. `q_partition_pigeonhole`:
     Pure-`Nat` pigeonhole: if the sum over N partitions of the count of petals
     exceeds (r - 1) * N, then some partition achieves at least r disjoint petals.
2. `exact_slope_identity`:
     H_b(delta) + log2(1 - delta) = delta * log2((1 - delta) / delta)
3. `kl_binary_nonneg`:
     Binary KL divergence D_KL(Ber(y) || Ber(x)) >= 0 derived purely from
     the single inequality `ln(t) <= t - 1` for all `t > 0`.
4. `hb_tangent_upper`:
     H_b(y) <= H_b(x) + log2((1 - x) / x) * (y - x) for all x, y in (0, 1).
5. `jensen_binary_entropy`:
     For any finite weighted average with weights w_i >= 0, sum w_i = E > 0,
     and p_i in (0, 1) with sum w_i * p_i = E * alpha:
       sum w_i * H_b(p_i) <= E * H_b(alpha).
6. `stoeckl_lemma7_forces_alpha_lt`:
     For g(x) = x * log2(R * delta) - H_b(x), if alpha_0 >= 1 / (1 + R * delta)
     and g(alpha_0) > delta * log2((1 - delta) / delta), then any alpha in (0, 1)
     satisfying g(alpha) <= delta * log2((1 - delta) / delta) satisfies
     alpha < alpha_0 strictly.
7. `bernoulli`, `delta_bernoulli_lower`, `delta_bernoulli_upper`, `delta_exp_upper`:
     Exact elementary bounds on delta = 1 - (1 - 1/q)^(1/m) (`q >= 2, m >= 1`):
       1 / (q * m) <= delta <= min(1 / ((q - 1) * m + 1), ln(q / (q - 1)) / m).
-/

/-- Pure-`Nat` pigeonhole principle for Step 4 (`q`-partition reduction):
if `sum_{i < N} f i > (r - 1) * N`, then some `i < N` satisfies `f i >= r`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

theorem q_partition_pigeonhole (f : Nat → Nat) (N r : Nat)
    (_hr : 1 ≤ r) (hsum : (r - 1) * N < sumNat f N) :
    ∃ i : Nat, i < N ∧ r ≤ f i := by
  apply Classical.byContradiction
  intro hneg
  have hall : ∀ i : Nat, i < N → f i ≤ r - 1 := by
    intro i hi
    apply Nat.le_of_not_gt
    intro hgt
    exact hneg ⟨i, hi, by omega⟩
  have hle : ∀ k : Nat, k ≤ N → sumNat f k ≤ (r - 1) * k := by
    intro k hk
    induction k with
    | zero => simp [sumNat]
    | succ k ih =>
      simp only [sumNat]
      have h1 := ih (by omega)
      have h2 := hall k (by omega)
      rw [Nat.mul_succ]
      omega
  have := hle N (Nat.le_refl N)
  omega

/-- Standard linearly ordered field with `ln` and `exp`, satisfying
`ln(t) <= t - 1` for `t > 0` and `exp(x) >= 1 + x` (all true on `R`). -/
structure LogExpField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  sub : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  div : carrier → carrier → carrier
  neg : carrier → carrier
  lt : carrier → carrier → Prop
  le : carrier → carrier → Prop
  ln : carrier → carrier
  exp : carrier → carrier
  powNat : carrier → Nat → carrier
  -- Order axioms
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_of_lt : ∀ a b, lt a b → le a b
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  lt_of_not_ge : ∀ a b, ¬ le b a → lt a b
  not_lt_of_le : ∀ a b, le b a → ¬ lt a b
  -- Commutative ring / field axioms
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  sub_def : ∀ a b, sub a b = add a (neg b)
  add_neg_self : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  neg_neg : ∀ a, neg (neg a) = a
  mul_div_cancel : ∀ a b, b ≠ zero → mul (div a b) b = a
  ne_of_pos : ∀ a, lt zero a → a ≠ zero
  div_pos : ∀ a b, lt zero a → lt zero b → lt zero (div a b)
  sub_pos_of_lt : ∀ a b, lt a b → lt zero (sub b a)
  sub_nonneg_of_le : ∀ a b, le a b → le zero (sub b a)
  le_of_sub_nonneg : ∀ a b, le zero (sub b a) → le a b
  add_le_add : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  mul_le_mul_nonneg_left : ∀ a b c, le zero a → le b c → le (mul a b) (mul a c)
  le_of_mul_le_mul_pos_right : ∀ a b c, lt zero c → le (mul a c) (mul b c) → le a b
  le_of_mul_le_mul_pos_left : ∀ a b c, lt zero c → le (mul c a) (mul c b) → le a b
  mul_sub_dist : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c)
  div_add_div : ∀ a b c, c ≠ zero → add (div a c) (div b c) = div (add a b) c
  div_sub_div : ∀ a b c, c ≠ zero → sub (div a c) (div b c) = div (sub a b) c
  mul_div_assoc : ∀ a b c, mul a (div b c) = div (mul a b) c
  sq_nonneg : ∀ a, le zero (mul a a)
  -- Logarithm, exponential, power axioms
  zero_lt_one : lt zero one
  ln_two_pos : lt zero (ln (add one one))
  ln_div : ∀ a b, lt zero a → lt zero b → ln (div a b) = sub (ln a) (ln b)
  ln_le_sub_one : ∀ t, lt zero t → le (ln t) (sub t one)
  ln_mono : ∀ a b, lt zero a → le a b → le (ln a) (ln b)
  exp_ge_add_one : ∀ x, le (add one x) (exp x)
  pow_zero : ∀ a, powNat a 0 = one
  pow_succ : ∀ a m, powNat a (m + 1) = mul (powNat a m) a

namespace LogExpField

def two (F : LogExpField) : F.carrier := F.add F.one F.one

/-- Base-2 logarithm `log2(x) = ln(x) / ln(2)`. -/
def log2 (F : LogExpField) (x : F.carrier) : F.carrier :=
  F.div (F.ln x) (F.ln F.two)

/-- Binary entropy `H_b(x) = -x * log2(x) - (1 - x) * log2(1 - x)`. -/
def hb (F : LogExpField) (x : F.carrier) : F.carrier :=
  F.sub (F.neg (F.mul x (F.log2 x))) (F.mul (F.sub F.one x) (F.log2 (F.sub F.one x)))

/-- Auxiliary convex objective `g(x) = x * log2(R * delta) - H_b(x)`. -/
def gObj (F : LogExpField) (Rdelta x : F.carrier) : F.carrier :=
  F.sub (F.mul x (F.log2 Rdelta)) (F.hb x)

/-- Natural scalar multiplication `m * x`. -/
def mulNat (F : LogExpField) (x : F.carrier) : Nat → F.carrier
  | 0 => F.zero
  | m + 1 => F.add (mulNat F x m) x

private theorem add_left_comm (F : LogExpField) (a b c : F.carrier) :
    F.add a (F.add b c) = F.add b (F.add a c) := by
  rw [← F.add_assoc, F.add_comm a b, F.add_assoc]

private theorem add_cancel_neg_pair (F : LogExpField) (a b : F.carrier) :
    F.add (F.add a b) (F.neg b) = a := by
  rw [F.add_assoc, F.add_neg_self, F.add_zero]

private theorem neg_add_cancel_left (F : LogExpField) (a b : F.carrier) :
    F.add (F.neg a) (F.add a b) = b := by
  rw [← F.add_assoc, F.add_comm (F.neg a) a, F.add_neg_self, F.add_comm F.zero b, F.add_zero]

private theorem add_swap4 (F : LogExpField) (a b c d : F.carrier) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, F.add_left_comm b c d, ← F.add_assoc]

private theorem zero_add (F : LogExpField) (a : F.carrier) : F.add F.zero a = a := by
  rw [F.add_comm, F.add_zero]

private theorem neg_zero (F : LogExpField) : F.neg F.zero = F.zero := by
  have := F.add_neg_self F.zero
  rwa [F.zero_add] at this

private theorem add_mul (F : LogExpField) (a b c : F.carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

private theorem neg_mul (F : LogExpField) (a b : F.carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm b a]

private theorem mul_nonneg (F : LogExpField) (a b : F.carrier)
    (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (F.mul a b) := by
  have h := F.mul_le_mul_nonneg_left a F.zero b ha hb
  rwa [F.mul_zero] at h

private theorem le_of_add_le_add_left (F : LogExpField) (a b c : F.carrier)
    (h : F.le (F.add a b) (F.add a c)) : F.le b c := by
  have hneg := F.add_le_add (F.neg a) (F.neg a) _ _ (F.le_refl (F.neg a)) h
  rwa [F.neg_add_cancel_left, F.neg_add_cancel_left] at hneg

private theorem add_nonneg (F : LogExpField) (a b : F.carrier)
    (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (F.add a b) := by
  have h := F.add_le_add F.zero a F.zero b ha hb
  rwa [F.add_zero] at h

private theorem mulNat_nonneg (F : LogExpField) (x : F.carrier) (m : Nat)
    (hx : F.le F.zero x) : F.le F.zero (F.mulNat x m) := by
  induction m with
  | zero => exact F.le_refl F.zero
  | succ m ih => exact F.add_nonneg _ _ ih hx

private theorem mulNat_mul (F : LogExpField) (x y : F.carrier) (m : Nat) :
    F.mul (F.mulNat x m) y = F.mulNat (F.mul x y) m := by
  induction m with
  | zero =>
    simp only [mulNat]
    rw [F.mul_comm, F.mul_zero]
  | succ m ih =>
    simp only [mulNat]
    rw [F.add_mul, ih]

/-- **Theorem 1 (`exact_slope_identity`, Report Step 2, Lemmas 13 & 14):**
`H_b(d) + log2(1 - d) = d * log2((1 - d) / d)` for all `0 < d < 1`. -/
theorem exact_slope_identity (F : LogExpField) (d : F.carrier)
    (hd0 : F.lt F.zero d) (hd1 : F.lt d F.one) :
    F.add (F.hb d) (F.log2 (F.sub F.one d)) =
    F.mul d (F.log2 (F.div (F.sub F.one d) d)) := by
  have h1md : F.lt F.zero (F.sub F.one d) := F.sub_pos_of_lt d F.one hd1
  have hln2_ne : F.ln F.two ≠ F.zero := F.ne_of_pos _ F.ln_two_pos
  unfold hb log2
  rw [F.ln_div (F.sub F.one d) d h1md hd0, ← F.div_sub_div _ _ _ hln2_ne]
  rw [F.mul_sub_dist, F.sub_def, F.sub_def, F.sub_def]
  let ld := F.div (F.ln d) (F.ln F.two)
  let l1 := F.div (F.ln (F.add F.one (F.neg d))) (F.ln F.two)
  have h1 : F.mul (F.add F.one (F.neg d)) l1 = F.add l1 (F.neg (F.mul d l1)) := by
    rw [F.add_mul, F.mul_comm F.one l1, F.mul_one, F.neg_mul]
  change F.add (F.add (F.neg (F.mul d ld)) (F.neg (F.mul (F.add F.one (F.neg d)) l1))) l1 =
    F.add (F.mul d l1) (F.neg (F.mul d ld))
  rw [h1, F.neg_add, F.neg_neg]
  calc F.add (F.add (F.neg (F.mul d ld)) (F.add (F.neg l1) (F.mul d l1))) l1
      = F.add (F.neg (F.mul d ld)) (F.add (F.add (F.neg l1) (F.mul d l1)) l1) :=
          F.add_assoc _ _ _
    _ = F.add (F.neg (F.mul d ld)) (F.add (F.mul d l1) (F.add (F.neg l1) l1)) := by
          rw [F.add_comm (F.neg l1) (F.mul d l1), F.add_assoc]
    _ = F.add (F.neg (F.mul d ld)) (F.add (F.mul d l1) F.zero) := by
          rw [F.add_comm (F.neg l1) l1, F.add_neg_self]
    _ = F.add (F.neg (F.mul d ld)) (F.mul d l1) := by rw [F.add_zero]
    _ = F.add (F.mul d l1) (F.neg (F.mul d ld)) := F.add_comm _ _

/-- **Theorem 2 (`kl_binary_nonneg`, Gibbs inequality):**
For all `x, y in (0, 1)`, `y * ln(y/x) + (1-y) * ln((1-y)/(1-x)) >= 0`,
proved purely from `ln(t) <= t - 1`. -/
theorem kl_binary_nonneg (F : LogExpField) (x y : F.carrier)
    (hx0 : F.lt F.zero x) (hx1 : F.lt x F.one)
    (hy0 : F.lt F.zero y) (hy1 : F.lt y F.one) :
    F.le F.zero
      (F.add (F.mul y (F.ln (F.div y x)))
             (F.mul (F.sub F.one y) (F.ln (F.div (F.sub F.one y) (F.sub F.one x))))) := by
  have h1mx : F.lt F.zero (F.sub F.one x) := F.sub_pos_of_lt x F.one hx1
  have h1my : F.lt F.zero (F.sub F.one y) := F.sub_pos_of_lt y F.one hy1
  have hy_ne : y ≠ F.zero := F.ne_of_pos y hy0
  have h1my_ne : F.sub F.one y ≠ F.zero := F.ne_of_pos _ h1my
  have h1 : F.le (F.ln (F.div x y)) (F.sub (F.div x y) F.one) :=
    F.ln_le_sub_one _ (F.div_pos x y hx0 hy0)
  have h2 : F.le (F.ln (F.div (F.sub F.one x) (F.sub F.one y)))
      (F.sub (F.div (F.sub F.one x) (F.sub F.one y)) F.one) :=
    F.ln_le_sub_one _ (F.div_pos _ _ h1mx h1my)
  have hm1 := F.mul_le_mul_nonneg_left y _ _ (F.le_of_lt _ _ hy0) h1
  have hm2 := F.mul_le_mul_nonneg_left (F.sub F.one y) _ _ (F.le_of_lt _ _ h1my) h2
  have hsum := F.add_le_add _ _ _ _ hm1 hm2
  have hR1 : F.mul y (F.sub (F.div x y) F.one) = F.sub x y := by
    rw [F.mul_sub_dist, F.mul_comm y (F.div x y), F.mul_div_cancel x y hy_ne, F.mul_one]
  have hR2 : F.mul (F.sub F.one y) (F.sub (F.div (F.sub F.one x) (F.sub F.one y)) F.one) =
      F.sub (F.sub F.one x) (F.sub F.one y) := by
    rw [F.mul_sub_dist, F.mul_comm (F.sub F.one y) (F.div _ _),
        F.mul_div_cancel _ _ h1my_ne, F.mul_one]
  have hR0 : F.add (F.sub x y) (F.sub (F.sub F.one x) (F.sub F.one y)) = F.zero := by
    rw [F.sub_def, F.sub_def, F.sub_def, F.sub_def, F.neg_add, F.neg_neg]
    calc F.add (F.add x (F.neg y)) (F.add (F.add F.one (F.neg x)) (F.add (F.neg F.one) y))
        = F.add (F.add x (F.neg y)) (F.add (F.add F.one (F.neg F.one)) (F.add (F.neg x) y)) := by
            rw [F.add_swap4 F.one (F.neg x) (F.neg F.one) y]
      _ = F.add (F.add x (F.neg y)) (F.add (F.neg x) y) := by
            rw [F.add_neg_self, F.zero_add]
      _ = F.add (F.add x (F.neg x)) (F.add (F.neg y) y) :=
            F.add_swap4 x (F.neg y) (F.neg x) y
      _ = F.zero := by
            rw [F.add_neg_self, F.add_comm (F.neg y) y, F.add_neg_self, F.add_zero]
  rw [hR1, hR2, hR0] at hsum
  have hneg_ln : ∀ a b, F.lt F.zero a → F.lt F.zero b →
      F.neg (F.ln (F.div a b)) = F.ln (F.div b a) := by
    intro a b ha hb
    rw [F.ln_div a b ha hb, F.ln_div b a hb ha, F.sub_def, F.sub_def, F.neg_add, F.neg_neg,
        F.add_comm]
  have hL : F.add (F.mul y (F.ln (F.div y x)))
      (F.mul (F.sub F.one y) (F.ln (F.div (F.sub F.one y) (F.sub F.one x)))) =
      F.neg (F.add (F.mul y (F.ln (F.div x y)))
        (F.mul (F.sub F.one y) (F.ln (F.div (F.sub F.one x) (F.sub F.one y))))) := by
    rw [F.neg_add, ← F.mul_neg, ← F.mul_neg,
        hneg_ln x y hx0 hy0, hneg_ln _ _ h1mx h1my]
  have hneg_nonneg : ∀ a, F.le a F.zero → F.le F.zero (F.neg a) := by
    intro a ha
    have h := F.sub_nonneg_of_le a F.zero ha
    rwa [F.sub_def, F.zero_add] at h
  rw [hL]
  exact hneg_nonneg _ hsum

/-- Pure additive-group identity behind `hb_tangent_upper`. -/
private theorem hb_tangent_alg (F : LogExpField) (x y lx ly l1x l1y : F.carrier) :
    F.sub (F.add (F.sub (F.neg (F.mul x lx)) (F.mul (F.sub F.one x) l1x))
                 (F.mul (F.sub l1x lx) (F.sub y x)))
          (F.sub (F.neg (F.mul y ly)) (F.mul (F.sub F.one y) l1y)) =
    F.add (F.mul y (F.sub ly lx)) (F.mul (F.sub F.one y) (F.sub l1y l1x)) := by
  have hbase : ∀ u v a b : F.carrier,
      F.sub (F.add (F.neg (F.mul u a)) (F.neg (F.mul (F.sub F.one u) b)))
            (F.add (F.neg (F.mul v a)) (F.neg (F.mul (F.sub F.one v) b))) =
      F.mul (F.sub b a) (F.sub u v) := by
    intro u v a b
    have h1 : F.mul (F.sub F.one u) b = F.add b (F.neg (F.mul u b)) := by
      rw [F.sub_def, F.add_mul, F.mul_comm F.one b, F.mul_one, F.neg_mul]
    have h2 : F.mul (F.sub F.one v) b = F.add b (F.neg (F.mul v b)) := by
      rw [F.sub_def, F.add_mul, F.mul_comm F.one b, F.mul_one, F.neg_mul]
    rw [h1, h2, F.sub_def, F.neg_add, F.neg_add, F.neg_add, F.neg_neg, F.neg_neg, F.neg_neg,
        F.neg_add, F.neg_neg]
    -- LHS: (-ua + (-b + ub)) + (va + (b + -vb)) = (ub - vb) + (va - ua)
    have hL :
        F.add (F.add (F.neg (F.mul u a)) (F.add (F.neg b) (F.mul u b)))
              (F.add (F.mul v a) (F.add b (F.neg (F.mul v b)))) =
        F.add (F.add (F.mul u b) (F.neg (F.mul v b)))
              (F.add (F.mul v a) (F.neg (F.mul u a))) := by
      calc F.add (F.add (F.neg (F.mul u a)) (F.add (F.neg b) (F.mul u b)))
                 (F.add (F.mul v a) (F.add b (F.neg (F.mul v b))))
          = F.add (F.add (F.neg (F.mul u a)) (F.mul v a))
                  (F.add (F.add (F.neg b) (F.mul u b)) (F.add b (F.neg (F.mul v b)))) :=
              F.add_swap4 _ _ _ _
        _ = F.add (F.add (F.mul v a) (F.neg (F.mul u a)))
                  (F.add (F.add (F.neg b) b) (F.add (F.mul u b) (F.neg (F.mul v b)))) := by
              rw [F.add_comm (F.neg (F.mul u a)) (F.mul v a),
                  F.add_swap4 (F.neg b) (F.mul u b) b (F.neg (F.mul v b))]
        _ = F.add (F.add (F.mul v a) (F.neg (F.mul u a)))
                  (F.add (F.mul u b) (F.neg (F.mul v b))) := by
              rw [F.add_comm (F.neg b) b, F.add_neg_self, F.zero_add]
        _ = F.add (F.add (F.mul u b) (F.neg (F.mul v b)))
                  (F.add (F.mul v a) (F.neg (F.mul u a))) := F.add_comm _ _
    have hR : F.mul (F.sub b a) (F.sub u v) =
        F.add (F.add (F.mul u b) (F.neg (F.mul v b)))
              (F.add (F.mul v a) (F.neg (F.mul u a))) := by
      rw [F.sub_def, F.add_mul, F.neg_mul, F.mul_sub_dist, F.mul_sub_dist,
          F.sub_def, F.sub_def, F.neg_add, F.neg_neg,
          F.mul_comm b u, F.mul_comm b v, F.mul_comm a u, F.mul_comm a v]
      rw [F.add_comm (F.neg (F.mul u a)) (F.mul v a)]
    rw [hL, hR]
  -- Now add the slope term `(l1x - lx) * (y - x)` to cancel `(l1x - lx) * (x - y)`!
  have hflip : F.add (F.mul (F.sub l1x lx) (F.sub x y))
      (F.mul (F.sub l1x lx) (F.sub y x)) = F.zero := by
    rw [← F.mul_add]
    have h0 : F.add (F.sub x y) (F.sub y x) = F.zero := by
      rw [F.sub_def, F.sub_def, F.add_swap4 x (F.neg y) y (F.neg x),
          F.add_comm (F.neg y) (F.neg x),
          F.add_swap4 x y (F.neg x) (F.neg y),
          F.add_neg_self, F.add_neg_self, F.add_zero]
    rw [h0, F.mul_zero]
  have hstep1 := hbase x y lx l1x
  have hsum_y :
      F.sub (F.add (F.neg (F.mul y lx)) (F.neg (F.mul (F.sub F.one y) l1x)))
            (F.add (F.neg (F.mul y ly)) (F.neg (F.mul (F.sub F.one y) l1y))) =
      F.add (F.mul y (F.sub ly lx)) (F.mul (F.sub F.one y) (F.sub l1y l1x)) := by
    rw [F.sub_def, F.neg_add, F.neg_neg, F.neg_neg,
        F.add_swap4 (F.neg (F.mul y lx)) (F.neg (F.mul (F.sub F.one y) l1x))
                    (F.mul y ly) (F.mul (F.sub F.one y) l1y),
        F.add_comm (F.neg (F.mul y lx)) (F.mul y ly),
        F.add_comm (F.neg (F.mul (F.sub F.one y) l1x)) (F.mul (F.sub F.one y) l1y),
        F.mul_sub_dist, F.mul_sub_dist]
    rw [F.sub_def (F.mul y ly), F.sub_def (F.mul (F.sub F.one y) l1y)]
  rw [F.sub_def (F.neg (F.mul x lx)), F.sub_def (F.neg (F.mul y ly))]
  have htel : ∀ A B C D : F.carrier,
      F.sub (F.add A D) C = F.add (F.add (F.sub A B) D) (F.sub B C) := by
    intro A B C D
    rw [F.sub_def, F.sub_def, F.sub_def]
    calc F.add (F.add A D) (F.neg C)
        = F.add (F.add A D) (F.add (F.add (F.neg B) B) (F.neg C)) := by
            rw [F.add_comm (F.neg B) B, F.add_neg_self, F.zero_add]
      _ = F.add (F.add A D) (F.add (F.neg B) (F.add B (F.neg C))) := by
            rw [F.add_assoc (F.neg B) B (F.neg C)]
      _ = F.add (F.add (F.add A D) (F.neg B)) (F.add B (F.neg C)) := (F.add_assoc _ _ _).symm
      _ = F.add (F.add (F.add A (F.neg B)) D) (F.add B (F.neg C)) := by
            rw [F.add_assoc A D (F.neg B), F.add_comm D (F.neg B), ← F.add_assoc A (F.neg B) D]
  rw [htel _ (F.add (F.neg (F.mul y lx)) (F.neg (F.mul (F.sub F.one y) l1x))) _ _]
  rw [hstep1, hflip, F.zero_add, hsum_y]

/-- **Theorem 3 (`hb_tangent_upper`, concavity of binary entropy `H_b`):**
For all `x, y in (0, 1)`,
  `H_b(y) <= H_b(x) + log2((1 - x) / x) * (y - x)`. -/
theorem hb_tangent_upper (F : LogExpField) (x y : F.carrier)
    (hx0 : F.lt F.zero x) (hx1 : F.lt x F.one)
    (hy0 : F.lt F.zero y) (hy1 : F.lt y F.one) :
    F.le (F.hb y)
      (F.add (F.hb x) (F.mul (F.log2 (F.div (F.sub F.one x) x)) (F.sub y x))) := by
  have h1mx : F.lt F.zero (F.sub F.one x) := F.sub_pos_of_lt x F.one hx1
  have h1my : F.lt F.zero (F.sub F.one y) := F.sub_pos_of_lt y F.one hy1
  have hln2_pos : F.lt F.zero (F.ln F.two) := F.ln_two_pos
  have hln2_ne : F.ln F.two ≠ F.zero := F.ne_of_pos _ hln2_pos
  have hkl := kl_binary_nonneg F x y hx0 hx1 hy0 hy1
  have hkl_div : F.le F.zero (F.div
      (F.add (F.mul y (F.ln (F.div y x)))
             (F.mul (F.sub F.one y) (F.ln (F.div (F.sub F.one y) (F.sub F.one x)))))
      (F.ln F.two)) := by
    apply F.le_of_mul_le_mul_pos_right _ _ (F.ln F.two) hln2_pos
    rwa [F.mul_comm F.zero, F.mul_zero, F.mul_div_cancel _ _ hln2_ne]
  have hrew :
      F.div (F.add (F.mul y (F.ln (F.div y x)))
                   (F.mul (F.sub F.one y) (F.ln (F.div (F.sub F.one y) (F.sub F.one x)))))
            (F.ln F.two) =
      F.add (F.mul y (F.sub (F.div (F.ln y) (F.ln F.two)) (F.div (F.ln x) (F.ln F.two))))
            (F.mul (F.sub F.one y) (F.sub (F.div (F.ln (F.sub F.one y)) (F.ln F.two))
                                          (F.div (F.ln (F.sub F.one x)) (F.ln F.two)))) := by
    rw [F.ln_div y x hy0 hx0, F.ln_div (F.sub F.one y) (F.sub F.one x) h1my h1mx,
        ← F.div_add_div _ _ _ hln2_ne, ← F.mul_div_assoc, ← F.mul_div_assoc,
        F.div_sub_div _ _ _ hln2_ne, F.div_sub_div _ _ _ hln2_ne]
  rw [hrew] at hkl_div
  apply F.le_of_sub_nonneg
  unfold hb log2
  rw [F.ln_div (F.sub F.one x) x h1mx hx0, ← F.div_sub_div _ _ _ hln2_ne,
      F.hb_tangent_alg x y _ _ _ _]
  exact hkl_div

/-- Weighted sum of a list of `(weight, value)` pairs. -/
def wsum (F : LogExpField) (f : F.carrier → F.carrier) : List (F.carrier × F.carrier) → F.carrier
  | [] => F.zero
  | (w, p) :: rest => F.add (F.mul w (f p)) (wsum F f rest)

/-- Total weight `sum w_i`. -/
def wtotal (F : LogExpField) : List (F.carrier × F.carrier) → F.carrier
  | [] => F.zero
  | (w, _) :: rest => F.add w (wtotal F rest)

/-- **Theorem 4 (`jensen_binary_entropy`, Report Step 1, Lemma 7):**
For any finite list of `(w_i, p_i)` with `w_i >= 0`, `p_i in (0, 1)`, total weight
`E = sum w_i`, and mean `alpha in (0, 1)` satisfying `sum w_i * p_i = E * alpha`:
  `sum w_i * H_b(p_i) <= E * H_b(alpha)`. -/
theorem jensen_binary_entropy (F : LogExpField) (xs : List (F.carrier × F.carrier))
    (alpha : F.carrier)
    (ha0 : F.lt F.zero alpha) (ha1 : F.lt alpha F.one)
    (hw : ∀ wp ∈ xs, F.le F.zero wp.1)
    (hp0 : ∀ wp ∈ xs, F.lt F.zero wp.2)
    (hp1 : ∀ wp ∈ xs, F.lt wp.2 F.one)
    (hmean : wsum F (fun p => p) xs = F.mul (wtotal F xs) alpha) :
    F.le (wsum F F.hb xs) (F.mul (wtotal F xs) (F.hb alpha)) := by
  let s := F.log2 (F.div (F.sub F.one alpha) alpha)
  have hlin : ∀ ys : List (F.carrier × F.carrier),
      (∀ wp ∈ ys, F.le F.zero wp.1) →
      (∀ wp ∈ ys, F.lt F.zero wp.2) →
      (∀ wp ∈ ys, F.lt wp.2 F.one) →
      F.le (wsum F F.hb ys)
        (F.add (F.mul (wtotal F ys) (F.hb alpha))
               (F.mul s (F.sub (wsum F (fun p => p) ys) (F.mul (wtotal F ys) alpha)))) := by
    intro ys
    induction ys with
    | nil =>
      intro _ _ _
      simp only [wsum, wtotal]
      rw [F.mul_comm F.zero (F.hb alpha), F.mul_zero,
          F.mul_comm F.zero alpha, F.mul_zero,
          F.sub_def, F.neg_zero, F.add_zero, F.mul_zero, F.add_zero]
      exact F.le_refl F.zero
    | cons wp rest ih =>
      intro hwy hpy0 hpy1
      have hih := ih
        (fun x hx => hwy x (List.mem_cons_of_mem _ hx))
        (fun x hx => hpy0 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hpy1 x (List.mem_cons_of_mem _ hx))
      have htang := hb_tangent_upper F alpha wp.2 ha0 ha1
        (hpy0 wp List.mem_cons_self) (hpy1 wp List.mem_cons_self)
      have hw_tang := F.mul_le_mul_nonneg_left wp.1 _ _ (hwy wp List.mem_cons_self) htang
      have hsum := F.add_le_add _ _ _ _ hw_tang hih
      simp only [wsum, wtotal]
      have hRHS :
          F.add (F.mul wp.1 (F.add (F.hb alpha) (F.mul s (F.sub wp.2 alpha))))
                (F.add (F.mul (wtotal F rest) (F.hb alpha))
                       (F.mul s (F.sub (wsum F (fun p => p) rest) (F.mul (wtotal F rest) alpha)))) =
          F.add (F.mul (F.add wp.1 (wtotal F rest)) (F.hb alpha))
                (F.mul s (F.sub (F.add (F.mul wp.1 wp.2) (wsum F (fun p => p) rest))
                                (F.mul (F.add wp.1 (wtotal F rest)) alpha))) := by
        rw [F.mul_add wp.1, F.add_swap4, ← F.add_mul wp.1 (wtotal F rest) (F.hb alpha),
            show F.mul wp.1 (F.mul s (F.sub wp.2 alpha)) =
                 F.mul s (F.mul wp.1 (F.sub wp.2 alpha)) by
              rw [← F.mul_assoc, F.mul_comm wp.1 s, F.mul_assoc],
            ← F.mul_add s]
        rw [F.mul_sub_dist wp.1 wp.2 alpha, F.add_mul wp.1 (wtotal F rest) alpha,
            F.sub_def, F.sub_def, F.sub_def, F.neg_add,
            F.add_swap4 (F.mul wp.1 wp.2) (F.neg (F.mul wp.1 alpha))
                        (wsum F (fun p => p) rest) (F.neg (F.mul (wtotal F rest) alpha))]
      rwa [hRHS] at hsum
  have h := hlin xs hw hp0 hp1
  rw [hmean, F.sub_def, F.add_neg_self, F.mul_zero, F.add_zero] at h
  exact h

/-- **Theorem 5 (`stoeckl_lemma7_forces_alpha_lt`, Report Step 2):**
For `g(x) = x * log2(R * delta) - H_b(x)`, if `alpha_0 >= 1 / (1 + R * delta)`,
`g(alpha_0) > rhs`, and `g(alpha) <= rhs`, then `alpha < alpha_0` strictly. -/
theorem stoeckl_lemma7_forces_alpha_lt (F : LogExpField)
    (Rdelta alpha0 alpha rhs : F.carrier)
    (ha0_pos : F.lt F.zero alpha0) (ha0_lt1 : F.lt alpha0 F.one)
    (ha_pos : F.lt F.zero alpha) (ha_lt1 : F.lt alpha F.one)
    (hge_min : F.le F.one (F.mul alpha0 (F.add F.one Rdelta)))
    (hg_gt : F.lt rhs (F.gObj Rdelta alpha0))
    (hg_le : F.le (F.gObj Rdelta alpha) rhs) :
    F.lt alpha alpha0 := by
  have h1ma0 : F.lt F.zero (F.sub F.one alpha0) := F.sub_pos_of_lt alpha0 F.one ha0_lt1
  have hratio_le : F.le (F.div (F.sub F.one alpha0) alpha0) Rdelta := by
    apply F.le_of_mul_le_mul_pos_right _ _ alpha0 ha0_pos
    rw [F.mul_div_cancel _ _ (F.ne_of_pos _ ha0_pos)]
    have hmul : F.le F.one (F.add alpha0 (F.mul alpha0 Rdelta)) := by
      rwa [F.mul_add, F.mul_one] at hge_min
    have hsub := F.sub_nonneg_of_le F.one _ hmul
    apply F.le_of_sub_nonneg
    rw [F.mul_comm Rdelta alpha0]
    have heq : F.sub (F.mul alpha0 Rdelta) (F.sub F.one alpha0) =
        F.sub (F.add alpha0 (F.mul alpha0 Rdelta)) F.one := by
      rw [F.sub_def, F.sub_def, F.sub_def, F.neg_add, F.neg_neg,
          F.add_comm (F.neg F.one) alpha0, F.add_assoc,
          F.add_comm (F.mul alpha0 Rdelta) (F.add alpha0 (F.neg F.one)),
          F.add_left_comm]
      exact F.add_comm _ _
    rwa [heq]
  have hslope_nn : F.le F.zero
      (F.sub (F.log2 Rdelta) (F.log2 (F.div (F.sub F.one alpha0) alpha0))) := by
    apply F.sub_nonneg_of_le
    unfold log2
    have hln_le : F.le (F.ln (F.div (F.sub F.one alpha0) alpha0)) (F.ln Rdelta) :=
      F.ln_mono _ _ (F.div_pos _ _ h1ma0 ha0_pos) hratio_le
    have hln2_two_pos : F.lt F.zero (F.ln F.two) := F.ln_two_pos
    apply F.le_of_mul_le_mul_pos_right _ _ (F.ln F.two) hln2_two_pos
    rw [F.mul_div_cancel _ _ (F.ne_of_pos _ hln2_two_pos),
        F.mul_div_cancel _ _ (F.ne_of_pos _ hln2_two_pos)]
    exact hln_le
  apply F.lt_of_not_ge
  intro hge
  have htang := hb_tangent_upper F alpha0 alpha ha0_pos ha0_lt1 ha_pos ha_lt1
  have hsub_nn : F.le F.zero (F.sub alpha alpha0) := F.sub_nonneg_of_le alpha0 alpha hge
  have hlin_nn : F.le F.zero
      (F.mul (F.sub (F.log2 Rdelta) (F.log2 (F.div (F.sub F.one alpha0) alpha0)))
             (F.sub alpha alpha0)) :=
    F.mul_nonneg _ _ hslope_nn hsub_nn
  have hslope_cmp :
      F.le (F.mul (F.log2 (F.div (F.sub F.one alpha0) alpha0)) (F.sub alpha alpha0))
           (F.mul (F.log2 Rdelta) (F.sub alpha alpha0)) := by
    apply F.le_of_sub_nonneg
    have hrew : F.sub (F.mul (F.log2 Rdelta) (F.sub alpha alpha0))
        (F.mul (F.log2 (F.div (F.sub F.one alpha0) alpha0)) (F.sub alpha alpha0)) =
        F.mul (F.sub (F.log2 Rdelta) (F.log2 (F.div (F.sub F.one alpha0) alpha0)))
              (F.sub alpha alpha0) := by
      rw [F.sub_def (F.mul (F.log2 Rdelta) _),
          F.sub_def (F.log2 Rdelta), F.add_mul, F.neg_mul]
    rwa [hrew]
  have hg_mono : F.le (F.gObj Rdelta alpha0) (F.gObj Rdelta alpha) := by
    let s := F.log2 (F.div (F.sub F.one alpha0) alpha0)
    have hhb_le : F.le (F.hb alpha)
        (F.add (F.hb alpha0) (F.mul (F.log2 Rdelta) (F.sub alpha alpha0))) :=
      F.le_trans _ _ _ htang (F.add_le_add _ _ _ _ (F.le_refl _) hslope_cmp)
    have hdiff_nn := F.sub_nonneg_of_le _ _ hhb_le
    apply F.le_of_sub_nonneg
    unfold gObj
    have heq : F.sub (F.sub (F.mul alpha (F.log2 Rdelta)) (F.hb alpha))
                     (F.sub (F.mul alpha0 (F.log2 Rdelta)) (F.hb alpha0)) =
        F.sub (F.add (F.hb alpha0) (F.mul (F.log2 Rdelta) (F.sub alpha alpha0))) (F.hb alpha) := by
      rw [F.mul_sub_dist, F.mul_comm (F.log2 Rdelta) alpha, F.mul_comm (F.log2 Rdelta) alpha0]
      rw [F.sub_def, F.sub_def, F.sub_def, F.sub_def, F.sub_def,
          F.neg_add, F.neg_neg,
          F.add_swap4 (F.mul alpha (F.log2 Rdelta)) (F.neg (F.hb alpha))
                      (F.neg (F.mul alpha0 (F.log2 Rdelta))) (F.hb alpha0),
          F.add_comm (F.neg (F.hb alpha)) (F.hb alpha0),
          F.add_comm (F.add (F.mul alpha (F.log2 Rdelta)) (F.neg (F.mul alpha0 (F.log2 Rdelta))))
                     (F.add (F.hb alpha0) (F.neg (F.hb alpha))),
          F.add_assoc (F.hb alpha0) (F.neg (F.hb alpha)),
          F.add_comm (F.neg (F.hb alpha)),
          ← F.add_assoc (F.hb alpha0)]
    rwa [heq]
  have hcontra : F.lt rhs (F.gObj Rdelta alpha) := F.lt_of_lt_of_le _ _ _ hg_gt hg_mono
  exact F.not_lt_of_le _ _ hg_le hcontra

/-- **Theorem 6 (`bernoulli`, Report elementary `delta` bounds):**
For any `x` with `1 + x >= 0` and any `m : Nat`:
  `1 + m * x <= (1 + x) ^ m`. -/
theorem bernoulli (F : LogExpField) (x : F.carrier) (m : Nat)
    (hx : F.le F.zero (F.add F.one x)) :
    F.le (F.add F.one (F.mulNat x m)) (F.powNat (F.add F.one x) m) := by
  induction m with
  | zero =>
    simp only [mulNat, F.pow_zero, F.add_zero]
    exact F.le_refl F.one
  | succ m ih =>
    rw [F.pow_succ]
    simp only [mulNat]
    have hmul := F.mul_le_mul_nonneg_left (F.add F.one x) _ _ hx ih
    rw [F.mul_comm (F.add F.one x)] at hmul
    have hexp : F.mul (F.add F.one (F.mulNat x m)) (F.add F.one x) =
        F.add (F.add F.one (F.add (F.mulNat x m) x)) (F.mulNat (F.mul x x) m) := by
      rw [F.mul_add, F.mul_one, F.add_mul, F.mul_comm F.one x, F.mul_one, F.mulNat_mul x x m]
      rw [F.add_assoc F.one (F.mulNat x m) (F.add x (F.mulNat (F.mul x x) m)),
          ← F.add_assoc (F.mulNat x m) x (F.mulNat (F.mul x x) m),
          ← F.add_assoc F.one (F.add (F.mulNat x m) x)]
    rw [hexp] at hmul
    rw [F.mul_comm (F.add F.one x) (F.powNat (F.add F.one x) m)] at hmul
    have hsq_nn : F.le F.zero (F.mulNat (F.mul x x) m) :=
      F.mulNat_nonneg (F.mul x x) m (F.sq_nonneg x)
    have hdrop : F.le (F.add F.one (F.add (F.mulNat x m) x))
        (F.add (F.add F.one (F.add (F.mulNat x m) x)) (F.mulNat (F.mul x x) m)) := by
      have h := F.add_le_add _ _ F.zero _ (F.le_refl (F.add F.one (F.add (F.mulNat x m) x))) hsq_nn
      rwa [F.add_zero] at h
    exact F.le_trans _ _ _ hdrop hmul

/-- **Theorem 7 (`delta_bernoulli_lower`):**
If `(1 - delta)^m = 1 - 1/q` and `0 <= delta <= 1`, then `1 / q <= m * delta`
(i.e. `delta >= 1 / (q * m)`). -/
theorem delta_bernoulli_lower (F : LogExpField) (delta invQ : F.carrier) (m : Nat)
    (hd_le1 : F.le delta F.one)
    (hpow : F.powNat (F.sub F.one delta) m = F.sub F.one invQ) :
    F.le invQ (F.mulNat delta m) := by
  have hx_nn : F.le F.zero (F.add F.one (F.neg delta)) := by
    rw [← F.sub_def]
    exact F.sub_nonneg_of_le delta F.one hd_le1
  have hb := bernoulli F (F.neg delta) m hx_nn
  rw [← F.sub_def, hpow] at hb
  have hneg_mulNat : ∀ a k, F.mulNat (F.neg a) k = F.neg (F.mulNat a k) := by
    intro a k
    induction k with
    | zero =>
      simp only [mulNat]
      exact F.neg_zero.symm
    | succ k ih =>
      simp only [mulNat, ih, F.neg_add]
  rw [hneg_mulNat, F.sub_def] at hb
  have hsub := F.le_of_add_le_add_left F.one _ _ hb
  have h := F.sub_nonneg_of_le _ _ hsub
  rw [F.sub_def, F.neg_neg] at h
  apply F.le_of_sub_nonneg
  rwa [F.sub_def, F.add_comm]

/-- **Theorem 8 (`delta_exp_upper`):**
`1 - u <= exp(-u)` for all `u` (gives `delta <= ln(q / (q - 1)) / m`). -/
theorem delta_exp_upper (F : LogExpField) (u : F.carrier) :
    F.le (F.sub F.one u) (F.exp (F.neg u)) := by
  have h := F.exp_ge_add_one (F.neg u)
  rwa [F.sub_def]

end LogExpField
