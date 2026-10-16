/-
  Conway/Z3FpfT6Counting.lean

  Counting facts for the t = 6 branch of a fixed-point-free order-3
  automorphism (orbit matrix `M` with `M.nI = 27`, i.e. 6 triangle orbits
  T = {k | B k k = 2} and 27 non-triangle orbits I = {j | B j j = 0}).

  * `aI_ge_four`, `aI_le_ten`: every j ∈ I has 4 ≤ a_j ≤ 10.
  * `xT_ge_seven`, `xT_le_twelve`: every k ∈ T has 7 ≤ x_k ≤ 12.
  * `t6_linear`, `t6_quadratic`: E + A = 270 and
    Σ_T x_k² + Σ_I a_j² + 9 A = 4158.
  * `t6_deviation_identity`: Σ_T (x_k - 9)² + Σ_I (a_j - 8)² = 7 (E - 54)
    (Nat additive form), hence `t6_E_ge`: E ≥ 54.
  * `eqA0` (any triangle orbit i, any nI): the local counting equation
    Σ_{k ~ i, k ∈ T} x_k + Σ_{k ~ i, k ∈ I} a_k + 7 x_i = 6 nI.

  Status: every theorem above is PROVED (choice-free): `#print axioms` lists
  [propext, Quot.sound] for all of them (checked 2026-10-16, Lean 4.33.1).
  These are necessary conditions only; they do not exclude the t = 6 branch.
-/
import Conway.Z3FpfCounting

namespace Matrix99

open ConwayOrbit

namespace Z3FpfOrbitMatrix

variable (M : Z3FpfOrbitMatrix)

/-- Number of triangle orbits. -/
def tT : Nat := sumFin (fun k => if M.B k k = 2 then 1 else 0)

theorem tT_add_nI : M.tT + M.nI = 33 := by
  unfold tT nI
  rw [← sumFin_add]
  have hpt : ∀ k, (if M.B k k = 2 then (1 : Nat) else 0) + (if M.B k k = 0 then 1 else 0) =
      1 := by
    intro k
    rcases M.diag_parity k with h0 | h2
    · rw [if_neg (by omega : ¬ M.B k k = 2), if_pos h0]
    · rw [if_pos h2, if_neg (by omega : ¬ M.B k k = 0)]
  rw [sumFin_congr hpt]
  decide

/-! ### Local bounds -/

/-- For j ∈ I: the triangle part of row j is at most the number of triangle
    orbits. -/
theorem tpart_le_tT (j : Fin 33) (hj : M.B j j = 0) :
    sumFin (fun k => if M.B k k = 2 then M.B j k else 0) ≤ M.tT := by
  unfold tT
  apply sumFin_le
  intro k
  if hk : M.B k k = 2 then
    rw [if_pos hk, if_pos hk]
    have hkj : j ≠ k := by
      intro h
      rw [h] at hj
      omega
    have h1 := M.tri_offdiag_le_one k j hk hkj
    rw [M.degree_symmetry j k]
    exact h1
  else
    rw [if_neg hk, if_neg hk]
    exact Nat.le_refl 0

/-- a_j ≥ 4 for every non-triangle orbit when there are 6 triangle orbits. -/
theorem aI_ge_four (hn : M.nI = 27) (j : Fin 33) (hj : M.B j j = 0) : 4 ≤ M.aI j := by
  have h1 := M.tpart j hj
  have h2 := M.tpart_le_tT j hj
  have h3 := M.tT_add_nI
  omega

theorem aI_le_ten (j : Fin 33) (hj : M.B j j = 0) : M.aI j ≤ 10 := by
  have h1 := M.tpart j hj
  omega

/-- Split of a row into its I-part (`xT`) and T-part. -/
theorem row_split (k : Fin 33) :
    M.xT k + sumFin (fun j => if M.B j j = 2 then M.B k j else 0) = 14 := by
  unfold xT
  rw [← sumFin_add]
  have hpt : ∀ j, (if M.B j j = 0 then M.B k j else 0) + (if M.B j j = 2 then M.B k j else 0) =
      M.B k j := by
    intro j
    rcases M.diag_parity j with h0 | h2
    · rw [if_pos h0, if_neg (by omega : ¬ M.B j j = 2)]
      exact Nat.add_zero _
    · rw [if_neg (by omega : ¬ M.B j j = 0), if_pos h2]
      exact Nat.zero_add _
  rw [sumFin_congr hpt]
  exact M.row_sum_sf k

/-- For a triangle orbit k the T-part of its row is at most 1 + tT. -/
theorem tpart_tri_le (k : Fin 33) (hk : M.B k k = 2) :
    sumFin (fun j => if M.B j j = 2 then M.B k j else 0) ≤ M.tT + 1 := by
  have hle : sumFin (fun j => if M.B j j = 2 then M.B k j else 0) ≤
      sumFin (fun j => (if M.B j j = 2 then 1 else 0) + (if j = k then 1 else 0)) := by
    apply sumFin_le
    intro j
    if hj : M.B j j = 2 then
      rw [if_pos hj, if_pos hj]
      if hjk : j = k then
        rw [if_pos hjk, hjk, hk]
        exact Nat.le_refl 2
      else
        rw [if_neg hjk]
        exact M.tri_offdiag_le_one k j hk hjk
    else
      rw [if_neg hj, if_neg hj]
      exact Nat.zero_le _
  rw [sumFin_add, sumFin_eq_single k (fun _ => 1)] at hle
  unfold tT
  exact hle

theorem tpart_tri_ge (k : Fin 33) (hk : M.B k k = 2) :
    2 ≤ sumFin (fun j => if M.B j j = 2 then M.B k j else 0) := by
  have h := sumFin_elem_le (fun j => if M.B j j = 2 then M.B k j else 0) k
  simp only [if_pos hk] at h
  rw [hk] at h
  exact h

/-- x_k ≥ 7 for every triangle orbit when there are 6 triangle orbits. -/
theorem xT_ge_seven (hn : M.nI = 27) (k : Fin 33) (hk : M.B k k = 2) : 7 ≤ M.xT k := by
  have h1 := M.row_split k
  have h2 := M.tpart_tri_le k hk
  have h3 := M.tT_add_nI
  omega

theorem xT_le_twelve (k : Fin 33) (hk : M.B k k = 2) : M.xT k ≤ 12 := by
  have h1 := M.row_split k
  have h2 := M.tpart_tri_ge k hk
  omega

/-! ### Global identities -/

/-- E = Σ_T x_k. -/
def sumE : Nat := sumFin (fun k => if M.B k k = 2 then M.xT k else 0)

/-- Σ_T x_k². -/
def sqE : Nat := sumFin (fun k => if M.B k k = 2 then M.xT k * M.xT k else 0)

/-- Σ_I a_j². -/
def sqA : Nat := sumFin (fun j => if M.B j j = 0 then M.aI j * M.aI j else 0)

theorem t6_linear (hn : M.nI = 27) : M.sumE + M.bigA = 270 := by
  have h := M.linear_count
  rw [hn] at h
  exact h

theorem t6_quadratic (hn : M.nI = 27) : M.sqE + M.sqA + 9 * M.bigA = 4158 := by
  have h := M.counting_identity
  rw [hn] at h
  unfold sqE sqA
  omega

theorem sq_bound_x : ∀ x : Nat, x ≤ 12 → 18 * x ≤ x * x + 81 := by decide
theorem sq_bound_a : ∀ x : Nat, x ≤ 10 → 16 * x ≤ x * x + 64 := by decide

theorem sumE_le (hn : M.nI = 27) : 18 * M.sumE ≤ M.sqE + 486 := by
  have hle : sumFin (fun k => if M.B k k = 2 then 18 * M.xT k else 0) ≤
      sumFin (fun k => (if M.B k k = 2 then M.xT k * M.xT k else 0) +
        (if M.B k k = 2 then 81 else 0)) := by
    apply sumFin_le
    intro k
    if hk : M.B k k = 2 then
      rw [if_pos hk, if_pos hk, if_pos hk]
      exact sq_bound_x _ (M.xT_le_twelve k hk)
    else
      rw [if_neg hk, if_neg hk, if_neg hk]
      exact Nat.zero_le _
  have hm : sumFin (fun k => if M.B k k = 2 then 18 * M.xT k else 0) = 18 * M.sumE := by
    unfold sumE
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro k
    if hk : M.B k k = 2 then
      rw [if_pos hk, if_pos hk]
    else
      rw [if_neg hk, if_neg hk]
  have h81 : sumFin (fun k => if M.B k k = 2 then (81 : Nat) else 0) = 81 * M.tT := by
    rw [sumFin_indicator_const, Nat.mul_comm]
    rfl
  rw [hm, sumFin_add, h81] at hle
  have h3 := M.tT_add_nI
  unfold sqE
  omega

theorem bigA_le : 16 * M.bigA ≤ M.sqA + 64 * M.nI := by
  have hle : sumFin (fun j => if M.B j j = 0 then 16 * M.aI j else 0) ≤
      sumFin (fun j => (if M.B j j = 0 then M.aI j * M.aI j else 0) +
        (if M.B j j = 0 then 64 else 0)) := by
    apply sumFin_le
    intro j
    if hj : M.B j j = 0 then
      rw [if_pos hj, if_pos hj, if_pos hj]
      exact sq_bound_a _ (M.aI_le_ten j hj)
    else
      rw [if_neg hj, if_neg hj, if_neg hj]
      exact Nat.zero_le _
  have hm : sumFin (fun j => if M.B j j = 0 then 16 * M.aI j else 0) = 16 * M.bigA := by
    unfold bigA
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro j
    if hj : M.B j j = 0 then
      rw [if_pos hj, if_pos hj]
    else
      rw [if_neg hj, if_neg hj]
  have h64 : sumFin (fun j => if M.B j j = 0 then (64 : Nat) else 0) = 64 * M.nI := by
    rw [sumFin_indicator_const, Nat.mul_comm]
    rfl
  rw [hm, sumFin_add, h64] at hle
  unfold sqA
  omega

/-- Deviation identity (Nat additive form of
    Σ_T (x_k - 9)² + Σ_I (a_j - 8)² = 7 (E - 54)). -/
theorem t6_deviation_identity (hn : M.nI = 27) :
    M.sqE + M.sqA + 2214 + 378 = 18 * M.sumE + 16 * M.bigA + 7 * M.sumE := by
  have h1 := M.t6_linear hn
  have h2 := M.t6_quadratic hn
  omega

/-- E ≥ 54. -/
theorem t6_E_ge (hn : M.nI = 27) : 54 ≤ M.sumE := by
  have h1 := M.t6_linear hn
  have h2 := M.t6_quadratic hn
  have h3 := M.sumE_le hn
  have h4 := M.bigA_le
  rw [hn] at h4
  omega

theorem t6_E_le (hn : M.nI = 27) : M.sumE ≤ 72 := by
  have hle : M.sumE ≤ sumFin (fun k => if M.B k k = 2 then 12 else 0) := by
    unfold sumE
    apply sumFin_le
    intro k
    if hk : M.B k k = 2 then
      rw [if_pos hk, if_pos hk]
      exact M.xT_le_twelve k hk
    else
      rw [if_neg hk, if_neg hk]
      exact Nat.le_refl 0
  have h12 : sumFin (fun k => if M.B k k = 2 then (12 : Nat) else 0) = 12 * M.tT := by
    rw [sumFin_indicator_const, Nat.mul_comm]
    rfl
  have h3 := M.tT_add_nI
  omega

/-! ### Local equation A_0 for a triangle orbit -/

/-- For a triangle orbit i and j ∈ I, `B i j ≤ 1`, so the 0/1 count of
    I-neighbours equals x_i. -/
theorem xT_tri_count (i : Fin 33) (hi : M.B i i = 2) :
    sumFin (fun k => if M.B i k = 1 ∧ M.B k k = 0 then 1 else 0) = M.xT i := by
  unfold xT
  apply sumFin_congr
  intro k
  if hk : M.B k k = 0 then
    have hki : k ≠ i := by
      intro h
      rw [h] at hk
      omega
    have hle := M.tri_offdiag_le_one i k hi hki
    rw [if_pos hk]
    if h1 : M.B i k = 1 then
      rw [if_pos ⟨h1, hk⟩, h1]
    else
      rw [if_neg (fun h => h1 h.1)]
      omega
  else
    rw [if_neg (fun h => hk h.2), if_neg hk]

/-- Pointwise decomposition of B i k * x_k for a triangle orbit i. -/
theorem eqA0_point (i : Fin 33) (hi : M.B i i = 2) (k : Fin 33) :
    M.B i k * M.xT k =
      (if k = i then 2 * M.xT i else 0) +
      ((if M.B i k = 1 ∧ M.B k k = 2 then M.xT k else 0) +
       ((if M.B i k = 1 ∧ M.B k k = 0 then 4 else 0) +
        (if M.B i k = 1 ∧ M.B k k = 0 then M.aI k else 0))) := by
  if hki : k = i then
    subst hki
    rw [if_pos rfl, hi, if_neg (fun h => by omega), if_neg (fun h => by omega),
      if_neg (fun h => by omega)]
    omega
  else
    rw [if_neg hki]
    have hle := M.tri_offdiag_le_one i k hi hki
    if h1 : M.B i k = 1 then
      rw [h1, Nat.one_mul]
      rcases M.diag_parity k with h0 | h2
      · rw [if_neg (fun h => by omega), if_pos ⟨rfl, h0⟩, if_pos ⟨rfl, h0⟩,
          M.xT_eq_of_I k h0]
        omega
      · rw [if_pos ⟨rfl, h2⟩, if_neg (fun h => by omega), if_neg (fun h => by omega)]
        omega
    else
      have h0 : M.B i k = 0 := by omega
      rw [h0, Nat.zero_mul, if_neg (fun h => by omega), if_neg (fun h => by omega),
        if_neg (fun h => by omega)]

/-- Equation A_0 for a triangle orbit i (any number of triangle orbits):
    Σ_{k ~ i, k ∈ T} x_k + Σ_{k ~ i, k ∈ I} a_k + 7 x_i = 6 nI. -/
theorem eqA0 (i : Fin 33) (hi : M.B i i = 2) :
    sumFin (fun k => if M.B i k = 1 ∧ M.B k k = 2 then M.xT k else 0) +
      sumFin (fun k => if M.B i k = 1 ∧ M.B k k = 0 then M.aI k else 0) + 7 * M.xT i =
      6 * M.nI := by
  -- sum the quotient equation (i, j) over j ∈ I
  have hsum : sumFin (fun j => if M.B j j = 0 then
        sumFin (fun k => M.B i k * M.B k j) + M.B i j else 0) =
      sumFin (fun j => if M.B j j = 0 then 6 else 0) := by
    apply sumFin_congr
    intro j
    if hj : M.B j j = 0 then
      rw [if_pos hj, if_pos hj]
      have h := M.srg_sf i j
      have hij : i ≠ j := by
        intro h'
        rw [h'] at hi
        omega
      unfold delta33 at h
      rw [if_neg hij] at h
      exact h
    else
      rw [if_neg hj, if_neg hj]
  have hrhs : sumFin (fun j => if M.B j j = 0 then (6 : Nat) else 0) = 6 * M.nI := by
    rw [sumFin_indicator_const, Nat.mul_comm]
    rfl
  -- left side = Σ_k B i k * x_k + x_i
  have hsplit : ∀ j, (if M.B j j = 0 then sumFin (fun k => M.B i k * M.B k j) + M.B i j else 0) =
      sumFin (fun k => M.B i k * (if M.B j j = 0 then M.B k j else 0)) +
        (if M.B j j = 0 then M.B i j else 0) := by
    intro j
    if hj : M.B j j = 0 then
      rw [if_pos hj, if_pos hj]
      have e : sumFin (fun k => M.B i k * (if M.B j j = 0 then M.B k j else 0)) =
          sumFin (fun k => M.B i k * M.B k j) :=
        sumFin_congr (fun k => by rw [if_pos hj])
      rw [e]
    else
      rw [if_neg hj, if_neg hj]
      have hz : sumFin (fun k => M.B i k * (if M.B j j = 0 then M.B k j else 0)) = 0 := by
        apply zero_fun_sumFin
        intro k
        rw [if_neg hj, Nat.mul_zero]
      rw [hz]
  rw [sumFin_congr hsplit, sumFin_add, sumFin_swap] at hsum
  have hinner : ∀ k, sumFin (fun j => M.B i k * (if M.B j j = 0 then M.B k j else 0)) =
      M.B i k * M.xT k := fun k => sumFin_mul_left _ _
  rw [sumFin_congr hinner] at hsum
  have hxi : sumFin (fun j => if M.B j j = 0 then M.B i j else 0) = M.xT i := rfl
  rw [hxi, hrhs, sumFin_congr (M.eqA0_point i hi)] at hsum
  rw [sumFin_add, sumFin_add, sumFin_add] at hsum
  rw [sumFin_eq_single i (fun _ => 2 * M.xT i)] at hsum
  have h4 : sumFin (fun k => if M.B i k = 1 ∧ M.B k k = 0 then (4 : Nat) else 0) =
      4 * M.xT i := by
    rw [sumFin_indicator_const, M.xT_tri_count i hi, Nat.mul_comm]
  rw [h4] at hsum
  omega

/-- Equation A_0 in the t = 6 branch: right side 162. -/
theorem eqA0_t6 (hn : M.nI = 27) (i : Fin 33) (hi : M.B i i = 2) :
    sumFin (fun k => if M.B i k = 1 ∧ M.B k k = 2 then M.xT k else 0) +
      sumFin (fun k => if M.B i k = 1 ∧ M.B k k = 0 then M.aI k else 0) + 7 * M.xT i = 162 := by
  rw [M.eqA0 i hi, hn]

end Z3FpfOrbitMatrix

#print axioms Z3FpfOrbitMatrix.tT_add_nI
#print axioms Z3FpfOrbitMatrix.aI_ge_four
#print axioms Z3FpfOrbitMatrix.aI_le_ten
#print axioms Z3FpfOrbitMatrix.xT_ge_seven
#print axioms Z3FpfOrbitMatrix.xT_le_twelve
#print axioms Z3FpfOrbitMatrix.t6_linear
#print axioms Z3FpfOrbitMatrix.t6_quadratic
#print axioms Z3FpfOrbitMatrix.t6_deviation_identity
#print axioms Z3FpfOrbitMatrix.t6_E_ge
#print axioms Z3FpfOrbitMatrix.t6_E_le
#print axioms Z3FpfOrbitMatrix.eqA0
#print axioms Z3FpfOrbitMatrix.eqA0_t6

end Matrix99
