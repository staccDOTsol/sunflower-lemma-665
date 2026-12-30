/-
Sunflower Lemma C <= 6.65: Pure-`Nat` Finite-`k` Box Certification
(`Case 2 finite-k`: ALL integers r >= 2 and ALL integers 121 <= k <= 1999).

Standalone Lean 4.37.1 companion to `SunflowerC665Core.lean`,
`SunflowerC665Tails.lean`, and `SunflowerC665KTail.lean`.
The theorem `finite_coverage` supplies a checked arithmetic witness
for each pair in this box. Interpreting the rational enclosures as
bounds on real logarithms uses the analytic argument in REPORT.md.

Method:
For each of 24 r-ranges covering [2, inf), [121, 1999] is partitioned into
contiguous integer intervals [kLo, kHi]. Every block stores exact (m, alpha,
e_k, e_p, e_n, e_r) witnesses and is verified in pure `Nat` via 5-term
rational `atanh` bounds on `ln(x)` (`693145/1000000 <= ln(2) <= 693148/1000000`,
error < 1.2e-6 for z in [0, 1/3]):
  1. Exact tail:  `omp_hi * alpha^m * kHi < eps_lo`.
  2. Exact margin: `alpha * ln_lb(Rd_lo * alpha) - (1 - alpha) * ln_ub(1/(1-alpha))
                    > d_hi * ln_ub((1 - d_hi) / d_hi)`.
  3. Every k cover starts at 121, ends at 1999, with `kLo_{i+1} = kHi_i + 1`.
  4. Partition checks consecutive r endpoints through the final unbounded
     row and proves the uniform q bounds for each r in its row.
-/

namespace SunflowerC665FiniteK

/-- Natural numerator and denominator. The input bounds establish the
signs required by the arithmetic checks. -/
structure QPos where
  num : Nat
  den : Nat
  deriving DecidableEq

def qadd (a b : QPos) : QPos :=
  let n := a.num * b.den + b.num * a.den
  let d := a.den * b.den
  let g := Nat.gcd n d
  if g = 0 then ⟨0, 1⟩ else ⟨n / g, d / g⟩

def qsub (a b : QPos) : QPos :=
  let n := a.num * b.den - b.num * a.den
  let d := a.den * b.den
  let g := Nat.gcd n d
  if g = 0 then ⟨0, 1⟩ else ⟨n / g, d / g⟩

def qmul (a b : QPos) : QPos :=
  let n := a.num * b.num
  let d := a.den * b.den
  let g := Nat.gcd n d
  if g = 0 then ⟨0, 1⟩ else ⟨n / g, d / g⟩

def qdiv (a b : QPos) : QPos :=
  let n := a.num * b.den
  let d := a.den * b.num
  let g := Nat.gcd n d
  if g = 0 then ⟨0, 1⟩ else ⟨n / g, d / g⟩

def qpow (a : QPos) : Nat → QPos
  | 0 => ⟨1, 1⟩
  | n + 1 => qmul (qpow a n) a

def qle (a b : QPos) : Bool := a.num * b.den ≤ b.num * a.den
def qlt (a b : QPos) : Bool := a.num * b.den < b.num * a.den

def ln2LB : QPos := ⟨693145, 1000000⟩
def ln2UB : QPos := ⟨693148, 1000000⟩

/-- Exact 5-term `2 * atanh(z)` lower bound for `0 <= z <= 1/3`. -/
def atanh4LB (z : QPos) : QPos :=
  let z2 := qmul z z
  let z3 := qmul z z2
  let z5 := qmul z3 z2
  let z7 := qmul z5 z2
  let z9 := qmul z7 z2
  let s := qadd (qadd (qadd z (qdiv z3 ⟨3, 1⟩)) (qadd (qdiv z5 ⟨5, 1⟩) (qdiv z7 ⟨7, 1⟩))) (qdiv z9 ⟨9, 1⟩)
  qmul ⟨2, 1⟩ s

/-- Exact 5-term `2 * atanh(z)` upper bound with geometric tail `z^11 / (11*(1-z^2))`. -/
def atanh4UB (z : QPos) : QPos :=
  let z2 := qmul z z
  let z3 := qmul z z2
  let z5 := qmul z3 z2
  let z7 := qmul z5 z2
  let z9 := qmul z7 z2
  let z11 := qmul z9 z2
  let s := qadd (qadd (qadd z (qdiv z3 ⟨3, 1⟩)) (qadd (qdiv z5 ⟨5, 1⟩) (qdiv z7 ⟨7, 1⟩))) (qdiv z9 ⟨9, 1⟩)
  let tail := qdiv z11 (qmul ⟨11, 1⟩ (qsub ⟨1, 1⟩ z2))
  qmul ⟨2, 1⟩ (qadd s tail)

/-- Proof that `ln2LB <= 2*atanh(1/3)` and `2*atanh_ub(1/3) <= ln2UB`. -/
theorem ln2_bounds_from_atanh4 :
    qle ln2LB (atanh4LB ⟨1, 3⟩) = true ∧
    qle (atanh4UB ⟨1, 3⟩) ln2UB = true := by
  decide

/-- Pure-`Nat` `ln(x)` lower bound given `e` such that `1 <= x / 2^e < 2`. -/
def lnLB (x : QPos) (e : Nat) : Option QPos :=
  let y := qdiv x ⟨2 ^ e, 1⟩
  if qle ⟨1, 1⟩ y && qlt y ⟨2, 1⟩ then
    let z := qdiv (qsub y ⟨1, 1⟩) (qadd y ⟨1, 1⟩)
    some (qadd (qmul ⟨e, 1⟩ ln2LB) (atanh4LB z))
  else none

/-- Pure-`Nat` `ln(x)` upper bound given `e` such that `1 <= x / 2^e < 2`. -/
def lnUB (x : QPos) (e : Nat) : Option QPos :=
  let y := qdiv x ⟨2 ^ e, 1⟩
  if qle ⟨1, 1⟩ y && qlt y ⟨2, 1⟩ then
    let z := qdiv (qsub y ⟨1, 1⟩) (qadd y ⟨1, 1⟩)
    some (qadd (qmul ⟨e, 1⟩ ln2UB) (atanh4UB z))
  else none

/-- Parameters of one uniform `r`-range (`[rLo, rHi]` or `[rLo, inf)`). -/
structure RRangeParams where
  rLo : Nat
  rHiOpt : Option Nat
  qMin : Nat
  uEff : QPos
  epsLo : QPos
  ompHi : QPos

/-- Certificate for one contiguous `k`-interval `[kLo, kHi]`. -/
structure KBlock where
  kLo : Nat
  kHi : Nat
  m : Nat
  aNum : Nat
  eK : Nat
  eP : Nat
  eN : Nat
  eR : Nat

/-- Exact `d_hi` bound: sharper of Bernoulli `1/((qMin-1)*m+1)` and 2-term `atanh`. -/
def dHiBound (qMin m : Nat) : QPos :=
  let bern : QPos := ⟨1, (qMin - 1) * m + 1⟩
  let x := 2 * qMin - 1
  let atanh := qdiv (qadd ⟨2, x⟩ ⟨2, 3 * x * (x * x - 1)⟩) ⟨m, 1⟩
  if qlt atanh bern then atanh else bern

/-- Pure-`Nat` boolean checker for one finite-`k` block (`aDen = 100000`). -/
def checkBlock (rp : RRangeParams) (b : KBlock) : Bool :=
  if b.kLo == 0 || b.kHi < b.kLo || b.m < 7 || b.aNum == 0 || 100000 ≤ b.aNum then false
  else
    let alpha : QPos := ⟨b.aNum, 100000⟩
    let oneMinusA : QPos := ⟨100000 - b.aNum, 100000⟩
    let tailOk := qlt (qmul (qmul rp.ompHi (qpow alpha b.m)) ⟨b.kHi, 1⟩) rp.epsLo
    if !tailOk then false else
    match lnLB ⟨b.kLo, 1⟩ b.eK with
    | none => false
    | some lnk =>
      let lkLB := qdiv lnk ln2UB
      let rdLo := qdiv (qmul ⟨133, 20⟩ lkLB) (qmul rp.uEff ⟨b.m, 1⟩)
      let prod := qmul rdLo alpha
      let dHi := dHiBound rp.qMin b.m
      let ratio := qdiv (qsub ⟨1, 1⟩ dHi) dHi
      if !(qlt ⟨1, 1⟩ rdLo && qle ⟨1, 1⟩ (qmul (qadd ⟨1, 1⟩ rdLo) alpha) && qlt ⟨1, 1⟩ prod && qle dHi ⟨1, 5⟩) then false
      else
        match lnLB prod b.eP, lnUB (qdiv ⟨1, 1⟩ oneMinusA) b.eN, lnUB ratio b.eR with
        | some pLB, some nUB, some rUB =>
          qlt (qadd (qmul oneMinusA nUB) (qmul dHi rUB)) (qmul alpha pLB)
        | _, _, _ => false

/-- Check contiguous coverage of `[start, stop]` by a list of `KBlock`s. -/
def checkCoverFrom (rp : RRangeParams) : Nat → Nat → List KBlock → Bool
  | cur, stop, [] => cur == stop + 1
  | cur, stop, b :: bs =>
    b.kLo == cur && checkBlock rp b && checkCoverFrom rp (b.kHi + 1) stop bs

def range01Params : RRangeParams :=
  ⟨2, some 3, 2, ⟨1, 1⟩, ⟨1, 3⟩, ⟨2, 3⟩⟩
def range01Blocks : List KBlock := [
  ⟨121, 150, 13, 64484, 6, 1, 1, 4⟩,
  ⟨151, 179, 13, 63613, 7, 1, 1, 4⟩,
  ⟨180, 238, 13, 62234, 7, 1, 1, 4⟩,
  ⟨239, 355, 14, 62566, 7, 1, 1, 4⟩,
  ⟨356, 590, 15, 62403, 8, 1, 1, 4⟩,
  ⟨591, 1060, 16, 61958, 9, 1, 1, 4⟩,
  ⟨1061, 1999, 18, 63080, 10, 1, 1, 4⟩,
]
theorem range01_cover_ok : checkCoverFrom range01Params 121 1999 range01Blocks = true := by
  decide

def range02Params : RRangeParams :=
  ⟨4, some 7, 4, ⟨1, 1⟩, ⟨1, 7⟩, ⟨6, 7⟩⟩
def range02Blocks : List KBlock := [
  ⟨121, 128, 12, 57484, 6, 1, 1, 5⟩,
  ⟨129, 135, 12, 57230, 7, 1, 1, 5⟩,
  ⟨136, 150, 13, 59258, 7, 1, 1, 5⟩,
  ⟨151, 179, 13, 58458, 7, 1, 1, 5⟩,
  ⟨180, 238, 13, 57191, 7, 1, 1, 5⟩,
  ⟨239, 355, 14, 57844, 7, 1, 1, 5⟩,
  ⟨356, 590, 15, 57996, 8, 1, 1, 5⟩,
  ⟨591, 1060, 16, 57847, 9, 1, 1, 5⟩,
  ⟨1061, 1999, 17, 57552, 10, 1, 1, 5⟩,
]
theorem range02_cover_ok : checkCoverFrom range02Params 121 1999 range02Blocks = true := by
  decide

def range03Params : RRangeParams :=
  ⟨8, some 11, 8, ⟨1, 1⟩, ⟨1, 11⟩, ⟨10, 11⟩⟩
def range03Blocks : List KBlock := [
  ⟨121, 128, 12, 55089, 6, 1, 1, 6⟩,
  ⟨129, 135, 12, 54845, 7, 1, 1, 6⟩,
  ⟨136, 150, 12, 54365, 7, 1, 1, 6⟩,
  ⟨151, 179, 12, 53570, 7, 1, 1, 6⟩,
  ⟨180, 238, 13, 54987, 7, 1, 1, 6⟩,
  ⟨239, 355, 13, 53321, 7, 1, 1, 6⟩,
  ⟨356, 590, 14, 53784, 8, 1, 1, 6⟩,
  ⟨591, 1060, 15, 53907, 9, 1, 1, 6⟩,
  ⟨1061, 1999, 17, 55848, 10, 1, 1, 6⟩,
]
theorem range03_cover_ok : checkCoverFrom range03Params 121 1999 range03Blocks = true := by
  decide

def range04Params : RRangeParams :=
  ⟨12, some 15, 13, ⟨13, 12⟩, ⟨1, 8⟩, ⟨15, 16⟩⟩
def range04Blocks : List KBlock := [
  ⟨121, 122, 11, 53799, 6, 1, 1, 7⟩,
  ⟨123, 124, 11, 53720, 6, 1, 1, 7⟩,
  ⟨125, 128, 11, 53565, 6, 1, 1, 7⟩,
  ⟨129, 135, 11, 53306, 7, 1, 1, 7⟩,
  ⟨136, 143, 11, 53028, 7, 1, 1, 7⟩,
  ⟨144, 150, 11, 52798, 7, 1, 1, 7⟩,
  ⟨151, 165, 11, 52343, 7, 1, 1, 7⟩,
  ⟨166, 179, 11, 51957, 7, 1, 1, 7⟩,
  ⟨180, 209, 12, 54166, 7, 1, 1, 7⟩,
  ⟨210, 238, 12, 53583, 7, 1, 1, 7⟩,
  ⟨239, 297, 12, 52603, 7, 1, 1, 7⟩,
  ⟨298, 355, 13, 54515, 8, 1, 1, 7⟩,
  ⟨356, 590, 13, 52425, 8, 1, 1, 7⟩,
  ⟨591, 1060, 14, 52650, 9, 1, 1, 7⟩,
  ⟨1061, 1999, 15, 52675, 10, 1, 1, 7⟩,
]
theorem range04_cover_ok : checkCoverFrom range04Params 121 1999 range04Blocks = true := by
  decide

def range05Params : RRangeParams :=
  ⟨16, some 19, 17, ⟨17, 16⟩, ⟨1, 10⟩, ⟨19, 20⟩⟩
def range05Blocks : List KBlock := [
  ⟨121, 124, 11, 52578, 6, 1, 1, 7⟩,
  ⟨125, 128, 11, 52426, 6, 1, 1, 7⟩,
  ⟨129, 135, 11, 52173, 7, 1, 1, 7⟩,
  ⟨136, 143, 11, 51901, 7, 1, 1, 7⟩,
  ⟨144, 150, 11, 51676, 7, 1, 1, 7⟩,
  ⟨151, 165, 11, 51230, 7, 1, 1, 7⟩,
  ⟨166, 179, 12, 53800, 7, 1, 1, 7⟩,
  ⟨180, 209, 12, 53110, 7, 1, 1, 7⟩,
  ⟨210, 238, 12, 52538, 7, 1, 1, 7⟩,
  ⟨239, 297, 12, 51577, 7, 1, 1, 7⟩,
  ⟨298, 355, 13, 53532, 8, 1, 1, 7⟩,
  ⟨356, 590, 13, 51481, 8, 1, 1, 7⟩,
  ⟨591, 1060, 14, 51768, 9, 1, 1, 7⟩,
  ⟨1061, 1999, 15, 51851, 10, 1, 1, 7⟩,
]
theorem range05_cover_ok : checkCoverFrom range05Params 121 1999 range05Blocks = true := by
  decide

def range06Params : RRangeParams :=
  ⟨20, some 23, 22, ⟨11, 10⟩, ⟨3, 25⟩, ⟨24, 25⟩⟩
def range06Blocks : List KBlock := [
  ⟨121, 122, 10, 50240, 6, 1, 1, 7⟩,
  ⟨123, 124, 10, 50158, 6, 1, 1, 7⟩,
  ⟨125, 128, 10, 49999, 6, 1, 0, 7⟩,
  ⟨129, 135, 11, 52994, 7, 1, 1, 7⟩,
  ⟨136, 143, 11, 52718, 7, 1, 1, 7⟩,
  ⟨144, 150, 11, 52489, 7, 1, 1, 7⟩,
  ⟨151, 165, 11, 52036, 7, 1, 1, 7⟩,
  ⟨166, 179, 11, 51653, 7, 1, 1, 7⟩,
  ⟨180, 209, 11, 50930, 7, 1, 1, 7⟩,
  ⟨210, 238, 12, 53295, 7, 1, 1, 8⟩,
  ⟨239, 297, 12, 52321, 7, 1, 1, 8⟩,
  ⟨298, 355, 12, 51549, 8, 1, 1, 8⟩,
  ⟨356, 590, 13, 52166, 8, 1, 1, 8⟩,
  ⟨591, 1060, 14, 52408, 9, 1, 1, 8⟩,
  ⟨1061, 1999, 15, 52449, 10, 1, 1, 8⟩,
]
theorem range06_cover_ok : checkCoverFrom range06Params 121 1999 range06Blocks = true := by
  decide

def range07Params : RRangeParams :=
  ⟨24, some 27, 26, ⟨13, 12⟩, ⟨3, 29⟩, ⟨28, 29⟩⟩
def range07Blocks : List KBlock := [
  ⟨121, 122, 11, 52740, 6, 1, 1, 8⟩,
  ⟨123, 124, 11, 52662, 6, 1, 1, 8⟩,
  ⟨125, 128, 11, 52511, 6, 1, 1, 8⟩,
  ⟨129, 135, 11, 52257, 7, 1, 1, 8⟩,
  ⟨136, 143, 11, 51984, 7, 1, 1, 8⟩,
  ⟨144, 150, 11, 51759, 7, 1, 1, 8⟩,
  ⟨151, 165, 11, 51312, 7, 1, 1, 8⟩,
  ⟨166, 179, 11, 50934, 7, 1, 1, 8⟩,
  ⟨180, 209, 11, 50221, 7, 1, 1, 8⟩,
  ⟨210, 238, 12, 52615, 7, 1, 1, 8⟩,
  ⟨239, 297, 12, 51653, 7, 1, 1, 8⟩,
  ⟨298, 355, 12, 50891, 8, 1, 1, 8⟩,
  ⟨356, 590, 13, 51551, 8, 1, 1, 8⟩,
  ⟨591, 1060, 14, 51834, 9, 1, 1, 8⟩,
  ⟨1061, 1999, 15, 51913, 10, 1, 1, 8⟩,
]
theorem range07_cover_ok : checkCoverFrom range07Params 121 1999 range07Blocks = true := by
  decide

def range08Params : RRangeParams :=
  ⟨28, some 32, 31, ⟨31, 28⟩, ⟨4, 35⟩, ⟨34, 35⟩⟩
def range08Blocks : List KBlock := [
  ⟨121, 121, 10, 49978, 6, 1, 0, 8⟩,
  ⟨122, 122, 10, 49936, 6, 1, 0, 8⟩,
  ⟨123, 123, 10, 49896, 6, 1, 0, 8⟩,
  ⟨124, 124, 10, 49855, 6, 1, 0, 8⟩,
  ⟨125, 126, 10, 49776, 6, 1, 0, 8⟩,
  ⟨127, 128, 10, 49697, 6, 1, 0, 8⟩,
  ⟨129, 132, 10, 49545, 7, 1, 0, 8⟩,
  ⟨133, 135, 10, 49433, 7, 1, 0, 8⟩,
  ⟨136, 143, 10, 49150, 7, 1, 0, 8⟩,
  ⟨144, 150, 11, 52201, 7, 1, 1, 8⟩,
  ⟨151, 165, 11, 51750, 7, 1, 1, 8⟩,
  ⟨166, 179, 11, 51369, 7, 1, 1, 8⟩,
  ⟨180, 209, 11, 50650, 7, 1, 1, 8⟩,
  ⟨210, 238, 11, 50055, 7, 1, 1, 8⟩,
  ⟨239, 297, 12, 52057, 7, 1, 1, 8⟩,
  ⟨298, 355, 12, 51289, 8, 1, 1, 8⟩,
  ⟨356, 590, 12, 49163, 8, 1, 0, 8⟩,
  ⟨591, 1060, 14, 52181, 9, 1, 1, 8⟩,
  ⟨1061, 1999, 15, 52237, 10, 1, 1, 8⟩,
]
theorem range08_cover_ok : checkCoverFrom range08Params 121 1999 range08Blocks = true := by
  decide

def range09Params : RRangeParams :=
  ⟨33, some 37, 37, ⟨37, 33⟩, ⟨5, 41⟩, ⟨40, 41⟩⟩
def range09Blocks : List KBlock := [
  ⟨121, 122, 10, 50240, 6, 1, 1, 8⟩,
  ⟨123, 124, 10, 50158, 6, 1, 1, 8⟩,
  ⟨125, 126, 10, 50078, 6, 1, 1, 8⟩,
  ⟨127, 128, 10, 49999, 6, 1, 0, 8⟩,
  ⟨129, 132, 10, 49846, 7, 1, 0, 8⟩,
  ⟨133, 135, 10, 49734, 7, 1, 0, 8⟩,
  ⟨136, 143, 10, 49448, 7, 1, 0, 8⟩,
  ⟨144, 150, 10, 49213, 7, 1, 0, 8⟩,
  ⟨151, 165, 11, 52036, 7, 1, 1, 8⟩,
  ⟨166, 179, 11, 51653, 7, 1, 1, 8⟩,
  ⟨180, 209, 11, 50930, 7, 1, 1, 8⟩,
  ⟨210, 238, 11, 50332, 7, 1, 1, 8⟩,
  ⟨239, 297, 11, 49329, 7, 1, 0, 8⟩,
  ⟨298, 355, 12, 51549, 8, 1, 1, 8⟩,
  ⟨356, 590, 12, 49412, 8, 1, 0, 8⟩,
  ⟨591, 1060, 13, 49867, 9, 1, 0, 8⟩,
  ⟨1061, 1999, 14, 50086, 10, 1, 1, 8⟩,
]
theorem range09_cover_ok : checkCoverFrom range09Params 121 1999 range09Blocks = true := by
  decide

def range10Params : RRangeParams :=
  ⟨38, some 42, 42, ⟨21, 19⟩, ⟨5, 46⟩, ⟨45, 46⟩⟩
def range10Blocks : List KBlock := [
  ⟨121, 122, 10, 49652, 6, 1, 0, 8⟩,
  ⟨123, 124, 10, 49571, 6, 1, 0, 8⟩,
  ⟨125, 128, 10, 49414, 6, 1, 0, 8⟩,
  ⟨129, 132, 10, 49262, 7, 1, 0, 8⟩,
  ⟨133, 135, 10, 49152, 7, 1, 0, 8⟩,
  ⟨136, 143, 10, 48869, 7, 1, 0, 8⟩,
  ⟨144, 150, 11, 51930, 7, 1, 1, 8⟩,
  ⟨151, 165, 11, 51482, 7, 1, 1, 8⟩,
  ⟨166, 179, 11, 51102, 7, 1, 1, 8⟩,
  ⟨180, 209, 11, 50388, 7, 1, 1, 8⟩,
  ⟨210, 238, 11, 49796, 7, 1, 0, 8⟩,
  ⟨239, 297, 12, 51810, 7, 1, 1, 8⟩,
  ⟨298, 355, 12, 51045, 8, 1, 1, 8⟩,
  ⟨356, 590, 12, 48930, 8, 1, 0, 8⟩,
  ⟨591, 1060, 13, 49417, 9, 1, 0, 9⟩,
  ⟨1061, 1999, 15, 52039, 10, 1, 1, 9⟩,
]
theorem range10_cover_ok : checkCoverFrom range10Params 121 1999 range10Blocks = true := by
  decide

def range11Params : RRangeParams :=
  ⟨43, some 47, 47, ⟨47, 43⟩, ⟨5, 51⟩, ⟨50, 51⟩⟩
def range11Blocks : List KBlock := [
  ⟨121, 121, 10, 49172, 6, 1, 0, 8⟩,
  ⟨122, 122, 10, 49131, 6, 1, 0, 8⟩,
  ⟨123, 124, 10, 49052, 6, 1, 0, 8⟩,
  ⟨125, 126, 10, 48973, 6, 1, 0, 8⟩,
  ⟨127, 128, 10, 48896, 6, 1, 0, 8⟩,
  ⟨129, 132, 10, 48746, 7, 1, 0, 8⟩,
  ⟨133, 135, 10, 48636, 7, 1, 0, 8⟩,
  ⟨136, 143, 11, 51659, 7, 1, 1, 8⟩,
  ⟨144, 150, 11, 51435, 7, 1, 1, 8⟩,
  ⟨151, 165, 11, 50991, 7, 1, 1, 8⟩,
  ⟨166, 179, 11, 50615, 7, 1, 1, 8⟩,
  ⟨180, 209, 11, 49907, 7, 1, 0, 8⟩,
  ⟨210, 238, 11, 49321, 7, 1, 0, 8⟩,
  ⟨239, 297, 12, 51357, 7, 1, 1, 9⟩,
  ⟨298, 355, 12, 50599, 8, 1, 1, 9⟩,
  ⟨356, 590, 13, 51278, 8, 1, 1, 9⟩,
  ⟨591, 1060, 14, 51579, 9, 1, 1, 9⟩,
  ⟨1061, 1999, 15, 51674, 10, 1, 1, 9⟩,
]
theorem range11_cover_ok : checkCoverFrom range11Params 121 1999 range11Blocks = true := by
  decide

def range12Params : RRangeParams :=
  ⟨48, some 53, 54, ⟨9, 8⟩, ⟨7, 59⟩, ⟨58, 59⟩⟩
def range12Blocks : List KBlock := [
  ⟨121, 122, 10, 50064, 6, 1, 1, 9⟩,
  ⟨123, 124, 10, 49983, 6, 1, 0, 9⟩,
  ⟨125, 128, 10, 49824, 6, 1, 0, 9⟩,
  ⟨129, 132, 10, 49671, 7, 1, 0, 9⟩,
  ⟨133, 135, 10, 49560, 7, 1, 0, 9⟩,
  ⟨136, 143, 10, 49275, 7, 1, 0, 9⟩,
  ⟨144, 150, 10, 49040, 7, 1, 0, 9⟩,
  ⟨151, 165, 10, 48575, 7, 1, 0, 9⟩,
  ⟨166, 179, 11, 51488, 7, 1, 1, 9⟩,
  ⟨180, 209, 11, 50768, 7, 1, 1, 9⟩,
  ⟨210, 238, 11, 50172, 7, 1, 1, 9⟩,
  ⟨239, 297, 11, 49172, 7, 1, 0, 9⟩,
  ⟨298, 355, 12, 51398, 8, 1, 1, 9⟩,
  ⟨356, 590, 12, 49268, 8, 1, 0, 9⟩,
  ⟨591, 1060, 13, 49732, 9, 1, 0, 9⟩,
  ⟨1061, 1999, 14, 49961, 10, 1, 0, 9⟩,
]
theorem range12_cover_ok : checkCoverFrom range12Params 121 1999 range12Blocks = true := by
  decide

def range13Params : RRangeParams :=
  ⟨54, some 60, 60, ⟨10, 9⟩, ⟨7, 66⟩, ⟨65, 66⟩⟩
def range13Blocks : List KBlock := [
  ⟨121, 121, 10, 49538, 6, 1, 0, 9⟩,
  ⟨122, 122, 10, 49497, 6, 1, 0, 9⟩,
  ⟨123, 124, 10, 49416, 6, 1, 0, 9⟩,
  ⟨125, 126, 10, 49337, 6, 1, 0, 9⟩,
  ⟨127, 128, 10, 49260, 6, 1, 0, 9⟩,
  ⟨129, 132, 10, 49108, 7, 1, 0, 9⟩,
  ⟨133, 135, 10, 48998, 7, 1, 0, 9⟩,
  ⟨136, 143, 10, 48717, 7, 1, 0, 9⟩,
  ⟨144, 150, 10, 48485, 7, 1, 0, 9⟩,
  ⟨151, 165, 11, 51336, 7, 1, 1, 9⟩,
  ⟨166, 179, 11, 50957, 7, 1, 1, 9⟩,
  ⟨180, 209, 11, 50245, 7, 1, 1, 9⟩,
  ⟨210, 238, 11, 49655, 7, 1, 0, 9⟩,
  ⟨239, 297, 11, 48665, 7, 1, 0, 9⟩,
  ⟨298, 355, 12, 50913, 8, 1, 1, 9⟩,
  ⟨356, 590, 12, 48802, 8, 1, 0, 9⟩,
  ⟨591, 1060, 13, 49298, 9, 1, 0, 9⟩,
  ⟨1061, 1999, 14, 49556, 10, 1, 0, 9⟩,
]
theorem range13_cover_ok : checkCoverFrom range13Params 121 1999 range13Blocks = true := by
  decide

def range14Params : RRangeParams :=
  ⟨61, some 67, 69, ⟨69, 61⟩, ⟨3, 25⟩, ⟨74, 75⟩⟩
def range14Blocks : List KBlock := [
  ⟨121, 122, 10, 50103, 6, 1, 1, 9⟩,
  ⟨123, 124, 10, 50021, 6, 1, 1, 9⟩,
  ⟨125, 128, 10, 49863, 6, 1, 0, 9⟩,
  ⟨129, 132, 10, 49709, 7, 1, 0, 9⟩,
  ⟨133, 135, 10, 49598, 7, 1, 0, 9⟩,
  ⟨136, 143, 10, 49313, 7, 1, 0, 9⟩,
  ⟨144, 150, 10, 49078, 7, 1, 0, 9⟩,
  ⟨151, 165, 10, 48613, 7, 1, 0, 9⟩,
  ⟨166, 179, 10, 48218, 7, 1, 0, 9⟩,
  ⟨180, 209, 11, 50803, 7, 1, 1, 9⟩,
  ⟨210, 238, 11, 50207, 7, 1, 1, 9⟩,
  ⟨239, 297, 11, 49206, 7, 1, 0, 9⟩,
  ⟨298, 355, 12, 51431, 8, 1, 1, 9⟩,
  ⟨356, 590, 12, 49299, 8, 1, 0, 9⟩,
  ⟨591, 1060, 13, 49762, 9, 1, 0, 9⟩,
  ⟨1061, 1999, 14, 49988, 10, 1, 0, 9⟩,
]
theorem range14_cover_ok : checkCoverFrom range14Params 121 1999 range14Blocks = true := by
  decide

def range15Params : RRangeParams :=
  ⟨68, some 75, 76, ⟨19, 17⟩, ⟨9, 83⟩, ⟨82, 83⟩⟩
def range15Blocks : List KBlock := [
  ⟨121, 121, 10, 49632, 6, 1, 0, 9⟩,
  ⟨122, 122, 10, 49591, 6, 1, 0, 9⟩,
  ⟨123, 124, 10, 49510, 6, 1, 0, 9⟩,
  ⟨125, 126, 10, 49431, 6, 1, 0, 9⟩,
  ⟨127, 128, 10, 49353, 6, 1, 0, 9⟩,
  ⟨129, 132, 10, 49202, 7, 1, 0, 9⟩,
  ⟨133, 135, 10, 49091, 7, 1, 0, 9⟩,
  ⟨136, 143, 10, 48810, 7, 1, 0, 9⟩,
  ⟨144, 150, 10, 48577, 7, 1, 0, 9⟩,
  ⟨151, 165, 10, 48116, 7, 1, 0, 9⟩,
  ⟨166, 179, 11, 51045, 7, 1, 1, 9⟩,
  ⟨180, 209, 11, 50331, 7, 1, 1, 9⟩,
  ⟨210, 238, 11, 49740, 7, 1, 0, 9⟩,
  ⟨239, 297, 11, 48749, 7, 1, 0, 9⟩,
  ⟨298, 355, 12, 50993, 8, 1, 1, 9⟩,
  ⟨356, 590, 12, 48880, 8, 1, 0, 9⟩,
  ⟨591, 1060, 13, 49370, 9, 1, 0, 9⟩,
  ⟨1061, 1999, 14, 49623, 10, 1, 0, 10⟩,
]
theorem range15_cover_ok : checkCoverFrom range15Params 121 1999 range15Blocks = true := by
  decide

def range16Params : RRangeParams :=
  ⟨76, some 84, 86, ⟨43, 38⟩, ⟨11, 94⟩, ⟨93, 94⟩⟩
def range16Blocks : List KBlock := [
  ⟨121, 121, 10, 50004, 6, 1, 1, 9⟩,
  ⟨122, 122, 10, 49963, 6, 1, 0, 9⟩,
  ⟨123, 124, 10, 49882, 6, 1, 0, 9⟩,
  ⟨125, 126, 10, 49802, 6, 1, 0, 9⟩,
  ⟨127, 128, 10, 49724, 6, 1, 0, 9⟩,
  ⟨129, 132, 10, 49571, 7, 1, 0, 9⟩,
  ⟨133, 135, 10, 49460, 7, 1, 0, 9⟩,
  ⟨136, 143, 10, 49176, 7, 1, 0, 9⟩,
  ⟨144, 150, 10, 48942, 7, 1, 0, 9⟩,
  ⟨151, 165, 10, 48477, 7, 1, 0, 9⟩,
  ⟨166, 179, 10, 48084, 7, 1, 0, 9⟩,
  ⟨180, 209, 11, 50675, 7, 1, 1, 9⟩,
  ⟨210, 238, 11, 50080, 7, 1, 1, 9⟩,
  ⟨239, 297, 11, 49082, 7, 1, 0, 9⟩,
  ⟨298, 355, 12, 51312, 8, 1, 1, 10⟩,
  ⟨356, 590, 12, 49185, 8, 1, 0, 10⟩,
  ⟨591, 1060, 13, 49655, 9, 1, 0, 10⟩,
  ⟨1061, 1999, 14, 49889, 10, 1, 0, 10⟩,
]
theorem range16_cover_ok : checkCoverFrom range16Params 121 1999 range16Blocks = true := by
  decide

def range17Params : RRangeParams :=
  ⟨85, some 94, 95, ⟨19, 17⟩, ⟨11, 104⟩, ⟨103, 104⟩⟩
def range17Blocks : List KBlock := [
  ⟨121, 121, 10, 49496, 6, 1, 0, 9⟩,
  ⟨122, 122, 10, 49456, 6, 1, 0, 9⟩,
  ⟨123, 124, 10, 49375, 6, 1, 0, 9⟩,
  ⟨125, 126, 10, 49296, 6, 1, 0, 9⟩,
  ⟨127, 128, 10, 49219, 6, 1, 0, 9⟩,
  ⟨129, 132, 10, 49067, 7, 1, 0, 9⟩,
  ⟨133, 135, 10, 48957, 7, 1, 0, 9⟩,
  ⟨136, 143, 10, 48676, 7, 1, 0, 9⟩,
  ⟨144, 150, 10, 48444, 7, 1, 0, 9⟩,
  ⟨151, 165, 10, 47985, 7, 1, 0, 9⟩,
  ⟨166, 179, 11, 50919, 7, 1, 1, 10⟩,
  ⟨180, 209, 11, 50207, 7, 1, 1, 10⟩,
  ⟨210, 238, 11, 49617, 7, 1, 0, 10⟩,
  ⟨239, 297, 11, 48628, 7, 1, 0, 10⟩,
  ⟨298, 355, 12, 50877, 8, 1, 1, 10⟩,
  ⟨356, 590, 12, 48768, 8, 1, 0, 10⟩,
  ⟨591, 1060, 13, 49267, 9, 1, 0, 10⟩,
  ⟨1061, 1999, 14, 49526, 10, 1, 0, 10⟩,
]
theorem range17_cover_ok : checkCoverFrom range17Params 121 1999 range17Blocks = true := by
  decide

def range18Params : RRangeParams :=
  ⟨95, some 105, 107, ⟨107, 95⟩, ⟨1, 9⟩, ⟨116, 117⟩⟩
def range18Blocks : List KBlock := [
  ⟨121, 121, 10, 49735, 6, 1, 0, 10⟩,
  ⟨122, 122, 10, 49694, 6, 1, 0, 10⟩,
  ⟨123, 124, 10, 49614, 6, 1, 0, 10⟩,
  ⟨125, 126, 10, 49534, 6, 1, 0, 10⟩,
  ⟨127, 128, 10, 49456, 6, 1, 0, 10⟩,
  ⟨129, 132, 10, 49305, 7, 1, 0, 10⟩,
  ⟨133, 135, 10, 49194, 7, 1, 0, 10⟩,
  ⟨136, 143, 10, 48911, 7, 1, 0, 10⟩,
  ⟨144, 150, 10, 48678, 7, 1, 0, 10⟩,
  ⟨151, 165, 10, 48216, 7, 1, 0, 10⟩,
  ⟨166, 179, 10, 47825, 7, 1, 0, 10⟩,
  ⟨180, 209, 11, 50427, 7, 1, 1, 10⟩,
  ⟨210, 238, 11, 49835, 7, 1, 0, 10⟩,
  ⟨239, 297, 11, 48842, 7, 1, 0, 10⟩,
  ⟨298, 355, 12, 51082, 8, 1, 1, 10⟩,
  ⟨356, 590, 12, 48965, 8, 1, 0, 10⟩,
  ⟨591, 1060, 13, 49450, 9, 1, 0, 10⟩,
  ⟨1061, 1999, 14, 49697, 10, 1, 0, 10⟩,
]
theorem range18_cover_ok : checkCoverFrom range18Params 121 1999 range18Blocks = true := by
  decide

def range19Params : RRangeParams :=
  ⟨106, some 116, 118, ⟨59, 53⟩, ⟨13, 128⟩, ⟨127, 128⟩⟩
def range19Blocks : List KBlock := [
  ⟨121, 121, 10, 49287, 6, 1, 0, 10⟩,
  ⟨122, 122, 10, 49246, 6, 1, 0, 10⟩,
  ⟨123, 124, 10, 49166, 6, 1, 0, 10⟩,
  ⟨125, 126, 10, 49088, 6, 1, 0, 10⟩,
  ⟨127, 128, 10, 49010, 6, 1, 0, 10⟩,
  ⟨129, 132, 10, 48860, 7, 1, 0, 10⟩,
  ⟨133, 135, 10, 48750, 7, 1, 0, 10⟩,
  ⟨136, 143, 10, 48470, 7, 1, 0, 10⟩,
  ⟨144, 150, 10, 48239, 7, 1, 0, 10⟩,
  ⟨151, 165, 10, 47782, 7, 1, 0, 10⟩,
  ⟨166, 179, 11, 50723, 7, 1, 1, 10⟩,
  ⟨180, 209, 11, 50013, 7, 1, 1, 10⟩,
  ⟨210, 238, 11, 49426, 7, 1, 0, 10⟩,
  ⟨239, 297, 11, 48441, 7, 1, 0, 10⟩,
  ⟨298, 355, 12, 50698, 8, 1, 1, 10⟩,
  ⟨356, 590, 12, 48596, 8, 1, 0, 10⟩,
  ⟨591, 1060, 13, 49106, 9, 1, 0, 10⟩,
  ⟨1061, 1999, 14, 49376, 10, 1, 0, 10⟩,
]
theorem range19_cover_ok : checkCoverFrom range19Params 121 1999 range19Blocks = true := by
  decide

def range20Params : RRangeParams :=
  ⟨117, some 129, 133, ⟨133, 117⟩, ⟨17, 145⟩, ⟨144, 145⟩⟩
def range20Blocks : List KBlock := [
  ⟨121, 121, 10, 49995, 6, 1, 0, 10⟩,
  ⟨122, 122, 10, 49954, 6, 1, 0, 10⟩,
  ⟨123, 124, 10, 49873, 6, 1, 0, 10⟩,
  ⟨125, 126, 10, 49793, 6, 1, 0, 10⟩,
  ⟨127, 128, 10, 49715, 6, 1, 0, 10⟩,
  ⟨129, 132, 10, 49562, 7, 1, 0, 10⟩,
  ⟨133, 135, 10, 49451, 7, 1, 0, 10⟩,
  ⟨136, 143, 10, 49167, 7, 1, 0, 10⟩,
  ⟨144, 150, 10, 48932, 7, 1, 0, 10⟩,
  ⟨151, 165, 10, 48468, 7, 1, 0, 10⟩,
  ⟨166, 179, 10, 48075, 7, 1, 0, 10⟩,
  ⟨180, 209, 11, 50666, 7, 1, 1, 10⟩,
  ⟨210, 238, 11, 50071, 7, 1, 1, 10⟩,
  ⟨239, 297, 11, 49073, 7, 1, 0, 10⟩,
  ⟨298, 355, 12, 51304, 8, 1, 1, 10⟩,
  ⟨356, 590, 12, 49177, 8, 1, 0, 10⟩,
  ⟨591, 1060, 13, 49648, 9, 1, 0, 10⟩,
  ⟨1061, 1999, 14, 49882, 10, 1, 0, 10⟩,
]
theorem range20_cover_ok : checkCoverFrom range20Params 121 1999 range20Blocks = true := by
  decide

def range21Params : RRangeParams :=
  ⟨130, some 143, 146, ⟨73, 65⟩, ⟨17, 159⟩, ⟨158, 159⟩⟩
def range21Blocks : List KBlock := [
  ⟨121, 121, 10, 49533, 6, 1, 0, 10⟩,
  ⟨122, 122, 10, 49492, 6, 1, 0, 10⟩,
  ⟨123, 124, 10, 49412, 6, 1, 0, 10⟩,
  ⟨125, 126, 10, 49333, 6, 1, 0, 10⟩,
  ⟨127, 128, 10, 49255, 6, 1, 0, 10⟩,
  ⟨129, 132, 10, 49104, 7, 1, 0, 10⟩,
  ⟨133, 135, 10, 48994, 7, 1, 0, 10⟩,
  ⟨136, 143, 10, 48713, 7, 1, 0, 10⟩,
  ⟨144, 150, 10, 48480, 7, 1, 0, 10⟩,
  ⟨151, 165, 10, 48020, 7, 1, 0, 10⟩,
  ⟨166, 179, 10, 47631, 7, 1, 0, 10⟩,
  ⟨180, 209, 11, 50241, 7, 1, 1, 10⟩,
  ⟨210, 238, 11, 49651, 7, 1, 0, 10⟩,
  ⟨239, 297, 11, 48661, 7, 1, 0, 10⟩,
  ⟨298, 355, 12, 50909, 8, 1, 1, 10⟩,
  ⟨356, 590, 12, 48799, 8, 1, 0, 10⟩,
  ⟨591, 1060, 13, 49295, 9, 1, 0, 10⟩,
  ⟨1061, 1999, 14, 49552, 10, 1, 0, 10⟩,
]
theorem range21_cover_ok : checkCoverFrom range21Params 121 1999 range21Blocks = true := by
  decide

def range22Params : RRangeParams :=
  ⟨144, some 159, 164, ⟨41, 36⟩, ⟨21, 179⟩, ⟨178, 179⟩⟩
def range22Blocks : List KBlock := [
  ⟨121, 121, 10, 49992, 6, 1, 0, 10⟩,
  ⟨122, 122, 10, 49950, 6, 1, 0, 10⟩,
  ⟨123, 124, 10, 49869, 6, 1, 0, 10⟩,
  ⟨125, 126, 10, 49790, 6, 1, 0, 10⟩,
  ⟨127, 128, 10, 49711, 6, 1, 0, 10⟩,
  ⟨129, 132, 10, 49559, 7, 1, 0, 10⟩,
  ⟨133, 135, 10, 49447, 7, 1, 0, 10⟩,
  ⟨136, 143, 10, 49163, 7, 1, 0, 10⟩,
  ⟨144, 150, 10, 48929, 7, 1, 0, 10⟩,
  ⟨151, 165, 10, 48465, 7, 1, 0, 10⟩,
  ⟨166, 179, 10, 48072, 7, 1, 0, 10⟩,
  ⟨180, 209, 10, 47333, 7, 1, 0, 10⟩,
  ⟨210, 238, 11, 50068, 7, 1, 1, 10⟩,
  ⟨239, 297, 11, 49070, 7, 1, 0, 10⟩,
  ⟨298, 355, 11, 48281, 8, 1, 0, 10⟩,
  ⟨356, 473, 12, 50089, 8, 1, 1, 10⟩,
  ⟨474, 590, 12, 49175, 8, 1, 0, 10⟩,
  ⟨591, 1060, 13, 49645, 9, 1, 0, 11⟩,
  ⟨1061, 1999, 14, 49880, 10, 1, 0, 11⟩,
]
theorem range22_cover_ok : checkCoverFrom range22Params 121 1999 range22Blocks = true := by
  decide

def range23Params : RRangeParams :=
  ⟨160, some 199, 184, ⟨37, 32⟩, ⟨3, 23⟩, ⟨1, 1⟩⟩
def range23Blocks : List KBlock := [
  ⟨121, 121, 10, 50496, 6, 1, 1, 10⟩,
  ⟨122, 122, 10, 50454, 6, 1, 1, 10⟩,
  ⟨123, 124, 10, 50372, 6, 1, 1, 10⟩,
  ⟨125, 126, 10, 50292, 6, 1, 1, 10⟩,
  ⟨127, 128, 10, 50213, 6, 1, 1, 10⟩,
  ⟨129, 132, 10, 50058, 7, 1, 1, 10⟩,
  ⟨133, 135, 10, 49946, 7, 1, 0, 10⟩,
  ⟨136, 143, 10, 49659, 7, 1, 0, 10⟩,
  ⟨144, 150, 10, 49423, 7, 1, 0, 10⟩,
  ⟨151, 165, 10, 48954, 7, 1, 0, 10⟩,
  ⟨166, 179, 10, 48557, 7, 1, 0, 10⟩,
  ⟨180, 209, 10, 47810, 7, 1, 0, 10⟩,
  ⟨210, 238, 11, 50527, 7, 1, 1, 10⟩,
  ⟨239, 297, 11, 49520, 7, 1, 0, 10⟩,
  ⟨298, 355, 11, 48723, 8, 1, 0, 10⟩,
  ⟨356, 473, 12, 50510, 8, 1, 1, 11⟩,
  ⟨474, 590, 12, 49588, 8, 1, 0, 11⟩,
  ⟨591, 1060, 13, 50030, 9, 1, 1, 11⟩,
  ⟨1061, 1999, 14, 50239, 10, 1, 1, 11⟩,
]
theorem range23_cover_ok : checkCoverFrom range23Params 121 1999 range23Blocks = true := by
  decide

def range24Params : RRangeParams :=
  ⟨200, none, 230, ⟨231, 200⟩, ⟨3, 23⟩, ⟨1, 1⟩⟩
def range24Blocks : List KBlock := [
  ⟨121, 122, 10, 50454, 6, 1, 1, 11⟩,
  ⟨123, 124, 10, 50372, 6, 1, 1, 11⟩,
  ⟨125, 128, 10, 50213, 6, 1, 1, 11⟩,
  ⟨129, 135, 10, 49946, 7, 1, 0, 11⟩,
  ⟨136, 143, 10, 49659, 7, 1, 0, 11⟩,
  ⟨144, 150, 10, 49423, 7, 1, 0, 11⟩,
  ⟨151, 165, 10, 48954, 7, 1, 0, 11⟩,
  ⟨166, 179, 10, 48557, 7, 1, 0, 11⟩,
  ⟨180, 209, 10, 47810, 7, 1, 0, 11⟩,
  ⟨210, 238, 11, 50527, 7, 1, 1, 11⟩,
  ⟨239, 297, 11, 49520, 7, 1, 0, 11⟩,
  ⟨298, 355, 11, 48723, 8, 1, 0, 11⟩,
  ⟨356, 473, 12, 50510, 8, 1, 1, 11⟩,
  ⟨474, 590, 12, 49588, 8, 1, 0, 11⟩,
  ⟨591, 1060, 13, 50030, 9, 1, 1, 11⟩,
  ⟨1061, 1999, 14, 50239, 10, 1, 1, 11⟩,
]
theorem range24_cover_ok : checkCoverFrom range24Params 121 1999 range24Blocks = true := by
  decide

/-- The 24 individual k checks. See `ranges_partition` for the r bounds. -/
theorem all_24_ranges_cover_121_to_1999 :
    checkCoverFrom range01Params 121 1999 range01Blocks = true ∧
    checkCoverFrom range02Params 121 1999 range02Blocks = true ∧
    checkCoverFrom range03Params 121 1999 range03Blocks = true ∧
    checkCoverFrom range04Params 121 1999 range04Blocks = true ∧
    checkCoverFrom range05Params 121 1999 range05Blocks = true ∧
    checkCoverFrom range06Params 121 1999 range06Blocks = true ∧
    checkCoverFrom range07Params 121 1999 range07Blocks = true ∧
    checkCoverFrom range08Params 121 1999 range08Blocks = true ∧
    checkCoverFrom range09Params 121 1999 range09Blocks = true ∧
    checkCoverFrom range10Params 121 1999 range10Blocks = true ∧
    checkCoverFrom range11Params 121 1999 range11Blocks = true ∧
    checkCoverFrom range12Params 121 1999 range12Blocks = true ∧
    checkCoverFrom range13Params 121 1999 range13Blocks = true ∧
    checkCoverFrom range14Params 121 1999 range14Blocks = true ∧
    checkCoverFrom range15Params 121 1999 range15Blocks = true ∧
    checkCoverFrom range16Params 121 1999 range16Blocks = true ∧
    checkCoverFrom range17Params 121 1999 range17Blocks = true ∧
    checkCoverFrom range18Params 121 1999 range18Blocks = true ∧
    checkCoverFrom range19Params 121 1999 range19Blocks = true ∧
    checkCoverFrom range20Params 121 1999 range20Blocks = true ∧
    checkCoverFrom range21Params 121 1999 range21Blocks = true ∧
    checkCoverFrom range22Params 121 1999 range22Blocks = true ∧
    checkCoverFrom range23Params 121 1999 range23Blocks = true ∧
    checkCoverFrom range24Params 121 1999 range24Blocks = true := by
  exact ⟨range01_cover_ok, range02_cover_ok, range03_cover_ok, range04_cover_ok, range05_cover_ok, range06_cover_ok, range07_cover_ok, range08_cover_ok, range09_cover_ok, range10_cover_ok, range11_cover_ok, range12_cover_ok, range13_cover_ok, range14_cover_ok, range15_cover_ok, range16_cover_ok, range17_cover_ok, range18_cover_ok, range19_cover_ok, range20_cover_ok, range21_cover_ok, range22_cover_ok, range23_cover_ok, range24_cover_ok⟩

/-- Membership in an inclusive interval, with no upper endpoint for `none`. -/
def RRangeParams.Contains (rp : RRangeParams) (r : Nat) : Prop :=
  rp.rLo ≤ r ∧ match rp.rHiOpt with
    | some hi => r ≤ hi
    | none => True

/-- The first 22 ranges use a constant offset. The last two use ceil(23r/20). -/
def RRangeParams.chooseQ (rp : RRangeParams) (r : Nat) : Nat :=
  if rp.rLo < 160 then r + (rp.qMin - rp.rLo) else (23 * r + 19) / 20

/-- The signs and cross products needed to use this row at the actual `r,q`.
In order, the last three bounds control `q/r`, `(q-r+1)/q`, and `(q-1)/q`. -/
def RRangeParams.ValidAt (rp : RRangeParams) (r q : Nat) : Prop :=
  2 ≤ r ∧ r ≤ q ∧ 2 ≤ rp.qMin ∧ rp.qMin ≤ q ∧
  0 < rp.uEff.num ∧ 0 < rp.uEff.den ∧
  0 < rp.epsLo.num ∧ rp.epsLo.num ≤ rp.epsLo.den ∧
  0 < rp.ompHi.num ∧ rp.ompHi.num ≤ rp.ompHi.den ∧
  q * rp.uEff.den ≤ rp.uEff.num * r ∧
  rp.epsLo.num * q ≤ (q - r + 1) * rp.epsLo.den ∧
  (q - 1) * rp.ompHi.den ≤ rp.ompHi.num * q

/-- Recover a checked witness for an arbitrary integer in the covered k interval. -/
theorem checkCoverFrom_sound {rp : RRangeParams} {bs : List KBlock} {start stop k : Nat}
    (ok : checkCoverFrom rp start stop bs = true) (lo : start ≤ k) (hi : k ≤ stop) :
    ∃ b ∈ bs, b.kLo ≤ k ∧ k ≤ b.kHi ∧ checkBlock rp b = true := by
  induction bs generalizing start with
  | nil =>
    simp only [checkCoverFrom, beq_iff_eq] at ok
    omega
  | cons b bs ih =>
    simp only [checkCoverFrom, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨hstart, checked⟩, rest⟩ := ok
    by_cases h : k ≤ b.kHi
    · exact ⟨b, .head _, by omega, h, checked⟩
    · obtain ⟨c, hc, clo, chi, ccheck⟩ := ih rest (by omega)
      exact ⟨c, .tail _ hc, clo, chi, ccheck⟩

/-- Consecutive nonempty closed r intervals ending in a single unbounded row.
Every row supplies valid parameters for each r it contains and a checked k cover. -/
inductive Partition : Nat → List (RRangeParams × List KBlock) → Prop where
  | last {rp : RRangeParams} {bs : List KBlock}
      (endpoints : rp.rHiOpt = none)
      (checks : checkCoverFrom rp 121 1999 bs = true)
      (params : ∀ r, rp.Contains r → rp.ValidAt r (rp.chooseQ r)) :
      Partition rp.rLo [(rp, bs)]
  | step {rp : RRangeParams} {bs : List KBlock} {hi : Nat}
      {rows : List (RRangeParams × List KBlock)}
      (endpoints : rp.rHiOpt = some hi) (nonempty : rp.rLo ≤ hi)
      (checks : checkCoverFrom rp 121 1999 bs = true)
      (rest : Partition (hi + 1) rows)
      (params : ∀ r, rp.Contains r → rp.ValidAt r (rp.chooseQ r)) :
      Partition rp.rLo ((rp, bs) :: rows)

theorem Partition.covers {lo r : Nat} {rows : List (RRangeParams × List KBlock)}
    (part : Partition lo rows) (hr : lo ≤ r) :
    ∃ rp bs q, (rp, bs) ∈ rows ∧ rp.Contains r ∧ rp.ValidAt r q ∧
      checkCoverFrom rp 121 1999 bs = true := by
  induction part with
  | @last rp bs endpt checks params =>
    have inside : rp.Contains r := ⟨hr, by rw [endpt]; trivial⟩
    exact ⟨rp, bs, rp.chooseQ r, .head _, inside, params r inside, checks⟩
  | @step rp bs hi rows endpt _ checks _ params ih =>
    by_cases h : r ≤ hi
    · have inside : rp.Contains r := ⟨hr, by rw [endpt]; exact h⟩
      exact ⟨rp, bs, rp.chooseQ r, .head _, inside, params r inside, checks⟩
    · obtain ⟨row, blocks, q, mem, inside, hq, check⟩ := ih (by omega)
      exact ⟨row, blocks, q, .tail _ mem, inside, hq, check⟩

def ranges : List (RRangeParams × List KBlock) := [
  (range01Params, range01Blocks),
  (range02Params, range02Blocks),
  (range03Params, range03Blocks),
  (range04Params, range04Blocks),
  (range05Params, range05Blocks),
  (range06Params, range06Blocks),
  (range07Params, range07Blocks),
  (range08Params, range08Blocks),
  (range09Params, range09Blocks),
  (range10Params, range10Blocks),
  (range11Params, range11Blocks),
  (range12Params, range12Blocks),
  (range13Params, range13Blocks),
  (range14Params, range14Blocks),
  (range15Params, range15Blocks),
  (range16Params, range16Blocks),
  (range17Params, range17Blocks),
  (range18Params, range18Blocks),
  (range19Params, range19Blocks),
  (range20Params, range20Blocks),
  (range21Params, range21Blocks),
  (range22Params, range22Blocks),
  (range23Params, range23Blocks),
  (range24Params, range24Blocks)
]

/-- Endpoint adjacency, valid uniform bounds and the k checks for every row. -/
theorem ranges_partition : Partition 2 ranges := by
  unfold ranges
  refine .step rfl (by decide) range01_cover_ok ?_ ?_
  refine .step rfl (by decide) range02_cover_ok ?_ ?_
  refine .step rfl (by decide) range03_cover_ok ?_ ?_
  refine .step rfl (by decide) range04_cover_ok ?_ ?_
  refine .step rfl (by decide) range05_cover_ok ?_ ?_
  refine .step rfl (by decide) range06_cover_ok ?_ ?_
  refine .step rfl (by decide) range07_cover_ok ?_ ?_
  refine .step rfl (by decide) range08_cover_ok ?_ ?_
  refine .step rfl (by decide) range09_cover_ok ?_ ?_
  refine .step rfl (by decide) range10_cover_ok ?_ ?_
  refine .step rfl (by decide) range11_cover_ok ?_ ?_
  refine .step rfl (by decide) range12_cover_ok ?_ ?_
  refine .step rfl (by decide) range13_cover_ok ?_ ?_
  refine .step rfl (by decide) range14_cover_ok ?_ ?_
  refine .step rfl (by decide) range15_cover_ok ?_ ?_
  refine .step rfl (by decide) range16_cover_ok ?_ ?_
  refine .step rfl (by decide) range17_cover_ok ?_ ?_
  refine .step rfl (by decide) range18_cover_ok ?_ ?_
  refine .step rfl (by decide) range19_cover_ok ?_ ?_
  refine .step rfl (by decide) range20_cover_ok ?_ ?_
  refine .step rfl (by decide) range21_cover_ok ?_ ?_
  refine .step rfl (by decide) range22_cover_ok ?_ ?_
  refine .step rfl (by decide) range23_cover_ok ?_ ?_
  refine .last rfl range24_cover_ok ?_
  all_goals
    intro r hr
    simp [RRangeParams.Contains, RRangeParams.chooseQ, RRangeParams.ValidAt,
      range01Params, range02Params, range03Params, range04Params, range05Params, range06Params,
      range07Params, range08Params, range09Params, range10Params, range11Params, range12Params,
      range13Params, range14Params, range15Params, range16Params, range17Params, range18Params,
      range19Params, range20Params, range21Params, range22Params, range23Params, range24Params] at hr ⊢
    omega

/-- No missing r or k, including either boundary and the entire unbounded r row. -/
theorem finite_coverage (r k : Nat) (hr : 2 ≤ r) (hk : 121 ≤ k) (hk' : k ≤ 1999) :
    ∃ rp bs b q, (rp, bs) ∈ ranges ∧ rp.Contains r ∧ rp.ValidAt r q ∧
      b ∈ bs ∧ b.kLo ≤ k ∧ k ≤ b.kHi ∧ checkBlock rp b = true := by
  obtain ⟨rp, bs, q, mem, inside, hq, all⟩ := ranges_partition.covers hr
  obtain ⟨b, checked⟩ := checkCoverFrom_sound all hk hk'
  exact ⟨rp, bs, b, q, mem, inside, hq, checked⟩

end SunflowerC665FiniteK
