import Conway.Z2QuotientBridge
import Conway.BoxCapacityConflict

namespace Conway99.Z2K5Propagator
open Matrix99
open ConwayOrbit
open Matrix99.Z2Quotient
open Conway99.Z2QuotientBridge

/-!
# 2-Round K5 Bound Propagator & Integer Farkas Certificates

This module formalizes Track 2 of the 2-Round K5 Bound Propagation campaign for hypothesis `hZ2`
(`NoInvolutionOneFixed`).

## Mathematical Overview
1. **Integer Pair Capacity Duality**:
   For any binary decision pair `(u, v)` satisfying `u + v ≤ 1` and any integer coefficients `cu, cv : Int`,
   `cu * u + cv * v ≤ pairCapZ cu cv`, where `pairCapZ cu cv = intMax 0 (intMax cu cv)`.
   This extends non-negative Farkas duality to arbitrary signed integer multipliers, which is essential
   for variable clamping via negative dual weights (`-2`) on zero-funnels (`b = 0`).

2. **Local Single-Orbit K5 System with Alive Mask**:
   Each orbit's 10 bucket equations over 20 incident variables form a single-orbit K5 system.
   Local propagation determines alive masks (`aliveU`, `aliveV`).

3. **Sparse Integer Dual Embedding**:
   A local 10-entry dual vector `yLocal ∈ {-1, +1}¹⁰` on an infeasible target orbit `oStar` is embedded
   into `ℤ⁴²⁰` with weight `-2` on zero-funnels (`b_i = 0`) and `0` elsewhere. This produces a global
   integer Farkas vector `Y ∈ ℤ⁴²⁰` with strictly positive deficit `GAP = Yᵀ b - RHS > 0`.

4. **Master Refutation Bridge to Hypothesis hZ2**:
   Any valid integer Farkas certificate refutes `QuotientSystem Q S` and thereby refutes the existence of
   any involution with exactly one fixed point.
-/

/-! ## 1. Integer Pair Capacity Duality Foundations -/

/-- Constructive maximum of two integers in Lean 4 core without Classical axioms. -/
def intMax (a b : Int) : Int := if a ≤ b then b else a

/-- Dual capacity bound for a single binary pair `(u, v)` with `u + v ≤ 1`
    under arbitrary integer coefficients `cu, cv : Int`. -/
def pairCapZ (cu cv : Int) : Int := intMax 0 (intMax cu cv)

/-- `intMax` is an upper bound on its first argument. -/
theorem le_intMax_left (a b : Int) : a ≤ intMax a b := by
  unfold intMax
  split <;> omega

/-- `intMax` is an upper bound on its second argument. -/
theorem le_intMax_right (a b : Int) : b ≤ intMax a b := by
  unfold intMax
  split <;> omega

/-- `pairCapZ` is always non-negative. -/
theorem zero_le_pairCapZ (cu cv : Int) : 0 ≤ pairCapZ cu cv := by
  unfold pairCapZ
  exact le_intMax_left 0 (intMax cu cv)

/-- `pairCapZ` dominates `cu`. -/
theorem le_pairCapZ_left (cu cv : Int) : cu ≤ pairCapZ cu cv := by
  unfold pairCapZ
  have h1 : cu ≤ intMax cu cv := le_intMax_left cu cv
  have h2 : intMax cu cv ≤ intMax 0 (intMax cu cv) := le_intMax_right 0 (intMax cu cv)
  exact Int.le_trans h1 h2

/-- `pairCapZ` dominates `cv`. -/
theorem le_pairCapZ_right (cu cv : Int) : cv ≤ pairCapZ cu cv := by
  unfold pairCapZ
  have h1 : cv ≤ intMax cu cv := le_intMax_right cu cv
  have h2 : intMax cu cv ≤ intMax 0 (intMax cu cv) := le_intMax_right 0 (intMax cu cv)
  exact Int.le_trans h1 h2

/-- Single-pair integer duality inequality:
    `cu * u + cv * v ≤ pairCapZ cu cv` whenever `u + v ≤ 1`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem pair_capacity_duality_int (u v : Nat) (cu cv : Int) (h_bin : u + v ≤ 1) :
    cu * (u : Int) + cv * (v : Int) ≤ pairCapZ cu cv := by
  unfold pairCapZ intMax
  cases u with
  | zero =>
    cases v with
    | zero =>
      change cu * 0 + cv * 0 ≤ _
      rw [Int.mul_zero, Int.mul_zero, Int.add_zero]
      split <;> split <;> omega
    | succ v' =>
      cases v' with
      | zero =>
        change cu * 0 + cv * 1 ≤ _
        rw [Int.mul_zero, Int.mul_one, Int.zero_add]
        split <;> split <;> omega
      | succ v'' => omega
  | succ u' =>
    cases u' with
    | zero =>
      cases v with
      | zero =>
        change cu * 1 + cv * 0 ≤ _
        rw [Int.mul_one, Int.mul_zero, Int.add_zero]
        split <;> split <;> omega
      | succ v' => omega
    | succ u'' => omega

/-- Pure core integer range summation over `0 ≤ i < n`. -/
def sumRangeI (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0     => 0
  | m + 1 => sumRangeI m f + f m

/-- Global summation of integer pair capacity bounds.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem global_pair_duality_int (n : Nat) (u v : Nat → Nat) (cu cv : Nat → Int)
    (h_bin : ∀ e, u e + v e ≤ 1) :
    sumRangeI n (fun e => cu e * (u e : Int) + cv e * (v e : Int)) ≤
    sumRangeI n (fun e => pairCapZ (cu e) (cv e)) := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumRangeI]
    have hm := pair_capacity_duality_int (u m) (v m) (cu m) (cv m) (h_bin m)
    omega

/-- **Universal Global Integer Farkas Starvation Conflict**:
    If a skeleton's dual demand `TotalDemand` strictly exceeds the dual pair capacity,
    then NO valid binary assignment exists.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem global_farkas_integer_conflict
    (cu cv : Nat → Int) (TotalDemand : Int)
    (h_deficit : sumRangeI 420 (fun e => pairCapZ (cu e) (cv e)) < TotalDemand) :
    ¬ ∃ (u v : Nat → Nat),
        (∀ e, u e + v e ≤ 1) ∧
        sumRangeI 420 (fun e => cu e * (u e : Int) + cv e * (v e : Int)) = TotalDemand := by
  rintro ⟨u, v, h_bin, h_eq⟩
  have h_le := global_pair_duality_int 420 u v cu cv h_bin
  omega

/-! ## 2. Local Single-Orbit K5 System with Alive Mask -/

/-- Local binary assignment on 20 incident variables of an orbit K5 system. -/
structure LocalK5Assignment where
  u : Nat → Nat
  v : Nat → Nat

/-- Local single-orbit 10-equation system over 20 Kneser pairs with alive masks. -/
structure LocalK5System where
  Au : Nat → Nat → Nat
  Av : Nat → Nat → Nat
  b  : Nat → Nat
  aliveU : Nat → Bool
  aliveV : Nat → Bool

/-- An assignment satisfies the local K5 system if pairs are binary, dead variables are clamped
    to zero, and all 10 degree equations are satisfied. -/
def SatisfiesLocalK5 (sys : LocalK5System) (x : LocalK5Assignment) : Prop :=
  (∀ p, p < 20 → x.u p + x.v p ≤ 1) ∧
  (∀ p, p < 20 → sys.aliveU p = false → x.u p = 0) ∧
  (∀ p, p < 20 → sys.aliveV p = false → x.v p = 0) ∧
  (∀ i, i < 10 → sumRange 20 (fun p => sys.Au i p * x.u p + sys.Av i p * x.v p) = sys.b i)

/-! ## 3. Sparse Integer Dual Embedding Mapping -/

/-- Sparse embedding of local dual vector `yLocal` on orbit `oStar` into `ℤ⁴²⁰` with weight `-2`
    on zero-funnels (`bGlobal i = 0`).
    - At target orbit `oStar`: if `bGlobal i = 0`, weight is `-2`, else `yLocal (i - 10 * oStar)`.
    - Outside target orbit: if `bGlobal i = 0`, weight is `-2`, else `0`.
    - Beyond 420: weight is `0`. -/
def embedDual (oStar : Nat) (yLocal : Nat → Int) (bGlobal : Nat → Nat) (i : Nat) : Int :=
  if i ≥ 420 then 0
  else if i ≥ 10 * oStar ∧ i < 10 * oStar + 10 then
    if bGlobal i = 0 then -2
    else yLocal (i - 10 * oStar)
  else
    if bGlobal i = 0 then -2
    else 0

/-- Out-of-bounds indices have embedding weight 0. -/
theorem embedDual_out_of_bounds (oStar : Nat) (yLocal : Nat → Int) (bGlobal : Nat → Nat) (i : Nat)
    (h : i ≥ 420) : embedDual oStar yLocal bGlobal i = 0 := by
  unfold embedDual
  rw [if_pos h]

/-- Zero-funnel equations (b = 0) always receive weight -2. -/
theorem embedDual_zero_funnel (oStar : Nat) (yLocal : Nat → Int) (bGlobal : Nat → Nat) (i : Nat)
    (hi : i < 420) (hb : bGlobal i = 0) : embedDual oStar yLocal bGlobal i = -2 := by
  unfold embedDual
  have h_not : ¬ (i ≥ 420) := by omega
  rw [if_neg h_not]
  by_cases h_range : i ≥ 10 * oStar ∧ i < 10 * oStar + 10
  · rw [if_pos h_range]
    rw [if_pos hb]
  · rw [if_neg h_range]
    rw [if_pos hb]

/-- Active equations in target orbit receive their local dual multiplier. -/
theorem embedDual_local_active (oStar : Nat) (yLocal : Nat → Int) (bGlobal : Nat → Nat) (i : Nat)
    (hi_ge : i ≥ 10 * oStar) (hi_lt : i < 10 * oStar + 10) (hi420 : i < 420) (hb : bGlobal i ≠ 0) :
    embedDual oStar yLocal bGlobal i = yLocal (i - 10 * oStar) := by
  unfold embedDual
  have h_not : ¬ (i ≥ 420) := by omega
  rw [if_neg h_not]
  have h_range : i ≥ 10 * oStar ∧ i < 10 * oStar + 10 := ⟨hi_ge, hi_lt⟩
  rw [if_pos h_range]
  rw [if_neg hb]

/-- Active equations outside target orbit receive weight 0. -/
theorem embedDual_external_active (oStar : Nat) (yLocal : Nat → Int) (bGlobal : Nat → Nat) (i : Nat)
    (hi420 : i < 420) (h_ext : ¬ (i ≥ 10 * oStar ∧ i < 10 * oStar + 10)) (hb : bGlobal i ≠ 0) :
    embedDual oStar yLocal bGlobal i = 0 := by
  unfold embedDual
  have h_not : ¬ (i ≥ 420) := by omega
  rw [if_neg h_not]
  rw [if_neg h_ext]
  rw [if_neg hb]

/-! ## 4. Master Refutation Bridge to Hypothesis hZ2 -/

/-- Dual aggregation weights for variable `u e` under integer dual weights `y : Nat → Int`. -/
def dualCuZ (sys : BucketSystem420) (y : Nat → Int) (e : Nat) : Int :=
  sumRangeI 420 (fun i => y i * (sys.Au i e : Int))

/-- Dual aggregation weights for variable `v e` under integer dual weights `y : Nat → Int`. -/
def dualCvZ (sys : BucketSystem420) (y : Nat → Int) (e : Nat) : Int :=
  sumRangeI 420 (fun i => y i * (sys.Av i e : Int))

/-- Total aggregated dual demand under integer dual weights `y : Nat → Int`. -/
def totalDualDemandZ (sys : BucketSystem420) (y : Nat → Int) : Int :=
  sumRangeI 420 (fun i => y i * (sys.b i : Int))

/-- Universal refutation of `QuotientSystem Q S` from an integer Farkas conflict.
    PROVED (choice-free): axioms [propext, Quot.sound].
    Caveat: the hypothesis `extract_sys` is equivalent to `¬ ∃ Q S, QuotientSystem Q S`
    (F3), so this theorem reduces nothing. -/
theorem no_quotient_system_of_integer_bucket_farkas
    (extract_sys : ∀ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int),
      QuotientSystem Q S → ∃ (sys : BucketSystem420) (u v : Nat → Nat),
        SatisfiesBucketSystem sys u v ∧
        ∃ (y : Nat → Int),
          sumRangeI 420 (fun e => dualCuZ sys y e * (u e : Int) + dualCvZ sys y e * (v e : Int)) = totalDualDemandZ sys y ∧
          sumRangeI 420 (fun e => pairCapZ (dualCuZ sys y e) (dualCvZ sys y e)) < totalDualDemandZ sys y) :
    ¬ ∃ Q S, QuotientSystem Q S := by
  apply no_quotient_system_of_farkas_conflict
  intro Q S hQS
  rcases extract_sys Q S hQS with ⟨sys, u, v, ⟨h_bin, _⟩, y, h_eq, h_def⟩
  exact global_farkas_integer_conflict (dualCuZ sys y) (dualCvZ sys y) (totalDualDemandZ sys y)
    h_def ⟨u, v, h_bin, h_eq⟩

/-- Master theorem refuting Z2 involutions from a valid integer Farkas certificate.
    PROVED (choice-free): axioms [propext, Quot.sound].
    Caveat: the hypothesis `extract_sys` is equivalent to `¬ ∃ Q S, QuotientSystem Q S`
    (F3), so this theorem reduces nothing. -/
theorem no_involution_of_integer_bucket_farkas
    (extract_sys : ∀ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int),
      QuotientSystem Q S → ∃ (sys : BucketSystem420) (u v : Nat → Nat),
        SatisfiesBucketSystem sys u v ∧
        ∃ (y : Nat → Int),
          sumRangeI 420 (fun e => dualCuZ sys y e * (u e : Int) + dualCvZ sys y e * (v e : Int)) = totalDualDemandZ sys y ∧
          sumRangeI 420 (fun e => pairCapZ (dualCuZ sys y e) (dualCvZ sys y e)) < totalDualDemandZ sys y) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  no_involution_of_farkas_conflict (fun Q S hQS => by
    have h_no := no_quotient_system_of_integer_bucket_farkas extract_sys
    exact h_no ⟨Q, S, hQS⟩)

#print axioms le_intMax_left
#print axioms le_intMax_right
#print axioms zero_le_pairCapZ
#print axioms le_pairCapZ_left
#print axioms le_pairCapZ_right
#print axioms pair_capacity_duality_int
#print axioms global_pair_duality_int
#print axioms global_farkas_integer_conflict
#print axioms embedDual_out_of_bounds
#print axioms embedDual_zero_funnel
#print axioms embedDual_local_active
#print axioms embedDual_external_active
#print axioms no_quotient_system_of_integer_bucket_farkas
#print axioms no_involution_of_integer_bucket_farkas

end Conway99.Z2K5Propagator
