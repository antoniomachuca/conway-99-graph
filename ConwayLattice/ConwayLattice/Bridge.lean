/-
  ConwayLattice/Bridge.lean

  From a group-ring frame `Matrix99.Z3FpfGroupRing` (Conway/Z3FpfGroupRing.lean) to the
  pair (Q, M) of `ConwayLattice/Discriminant.lean`:

    Q i j = Σ_s [S i j s] ∈ ℤ,     M i j = Σ_s [S i j s] ω^s ∈ ℤ[ω].

  `no_groupRing`: no `Z3FpfGroupRing` exists.  `conway_no_z3_fpf`: no Conway adjacency matrix
  has a fixed-point-free automorphism of order 3 (via `Matrix99.fpfGroupRing`).
-/
import Conway.Z3FpfGroupRing
import ConwayLattice.Discriminant

namespace ConwayLattice

open Matrix

/-- `[b]` as an integer. -/
def ind (b : Bool) : ℤ := if b then 1 else 0

lemma sumFin_eq {n : ℕ} (f : Fin n → ℕ) : ConwayOrbit.sumFin f = ∑ i, f i :=
  (Fin.sum_univ_def f).symm

lemma fin3_neg0 : -(0 : Fin 3) = 0 := rfl
lemma fin3_s01 : (0 : Fin 3) - 1 = 2 := rfl
lemma fin3_s02 : (0 : Fin 3) - 2 = 1 := rfl
lemma fin3_s12 : (1 : Fin 3) - 2 = 2 := rfl
lemma fin3_s21 : (2 : Fin 3) - 1 = 1 := rfl
lemma fin3_neg1 : -(1 : Fin 3) = 2 := rfl
lemma fin3_neg2 : -(2 : Fin 3) = 1 := rfl

/-- `(Σ_u a_u)(Σ_v b_v) = Σ_s Σ_u a_u b_{s-u}` for indicators. -/
lemma conv_int (a b : Fin 3 → Bool) :
    (∑ u, ind (a u)) * (∑ v, ind (b v)) = ∑ s : Fin 3, ∑ u : Fin 3, ind (a u && b (s - u)) := by
  simp only [Fin.sum_univ_three, sub_zero, sub_self, fin3_s01, fin3_s02, fin3_s12, fin3_s21]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases b 0 <;> cases b 1 <;> cases b 2 <;> decide

/-- The same convolution with the ω-weights. -/
lemma conv_eis (a b : Fin 3 → Bool) :
    (∑ u : Fin 3, (ind (a u) : Eis) * Eis.w ^ u.val) * (∑ v : Fin 3, (ind (b v) : Eis) * Eis.w ^ v.val) =
      ∑ s : Fin 3, (Eis.w ^ s.val * ∑ u : Fin 3, (ind (a u && b (s - u)) : Eis)) := by
  simp only [Fin.sum_univ_three, sub_zero, sub_self, fin3_s01, fin3_s02, fin3_s12, fin3_s21]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases b 0 <;> cases b 1 <;> cases b 2 <;> decide

variable (G : Matrix99.Z3FpfGroupRing)

/-- The orbit matrix `Q`. -/
def Qof : Matrix (Fin 33) (Fin 33) ℤ := Matrix.of fun i j => ∑ s : Fin 3, ind (G.S i j s)

/-- The ω-twisted matrix `M`. -/
def Mof : Matrix (Fin 33) (Fin 33) Eis :=
  Matrix.of fun i j => ∑ s : Fin 3, (ind (G.S i j s) : Eis) * Eis.w ^ s.val

lemma sym0 (i j : Fin 33) : G.S j i 0 = G.S i j 0 := by rw [G.sym]; rfl
lemma sym1 (i j : Fin 33) : G.S j i 1 = G.S i j 2 := by rw [G.sym]; rfl
lemma sym2 (i j : Fin 33) : G.S j i 2 = G.S i j 1 := by rw [G.sym]; rfl

lemma Q_symm : (Qof G)ᵀ = Qof G := by
  ext i j
  simp only [Qof, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
  rw [sym0 G i j, sym1 G i j, sym2 G i j]
  ring

/-- Row sums. -/
lemma row_sum (i : Fin 33) : ∑ j, Qof G i j = 14 := by
  have h := G.deg i
  rw [sumFin_eq] at h
  simp only [sumFin_eq] at h
  simp only [Qof, Matrix.of_apply]
  have : ∀ j, (∑ s : Fin 3, ind (G.S i j s)) =
      ((∑ s : Fin 3, if G.S i j s = true then 1 else 0 : ℕ) : ℤ) := by
    intro j; push_cast; rfl
  simp only [this]
  exact_mod_cast h

lemma Q_row : Qof G * J33 = (14 : ℤ) • J33 := by
  ext i j
  simp only [Matrix.mul_apply, J33, Matrix.of_apply, _root_.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  rw [row_sum]

/-- The summed group-ring equation, over ℤ. -/
lemma eq_int (i j : Fin 33) (s : Fin 3) :
    (∑ k, ∑ u : Fin 3, ind (G.S i k u && G.S k j (s - u))) + ind (G.S i j s) =
      2 + 12 * (if i = j ∧ s = 0 then 1 else 0) := by
  have h := G.eq i j s
  simp only [sumFin_eq] at h
  have e1 : ∀ k u, ind (G.S i k u && G.S k j (s - u)) =
      ((if G.S i k u = true ∧ G.S k j (s - u) = true then 1 else 0 : ℕ) : ℤ) := by
    intro k u; unfold ind
    cases G.S i k u <;> cases G.S k j (s - u) <;> rfl
  have e2 : ind (G.S i j s) = ((if G.S i j s = true then 1 else 0 : ℕ) : ℤ) := by
    unfold ind; cases G.S i j s <;> rfl
  simp only [e1, e2]
  have h' := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at h'
  rw [h']
  by_cases hij : i = j ∧ s = 0
  · simp [hij]
  · simp [hij]

lemma Q_eq : Qof G * Qof G + Qof G =
    (12 : ℤ) • (1 : Matrix (Fin 33) (Fin 33) ℤ) + (6 : ℤ) • J33 := by
  ext i j
  have hconv : (Qof G * Qof G) i j = ∑ s : Fin 3, ∑ k, ∑ u : Fin 3,
      ind (G.S i k u && G.S k j (s - u)) := by
    simp only [Matrix.mul_apply, Qof, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => conv_int (G.S i k) (G.S k j)
  rw [Matrix.add_apply, hconv]
  have hQ : Qof G i j = ∑ s : Fin 3, ind (G.S i j s) := rfl
  rw [hQ, ← Finset.sum_add_distrib]
  simp only [eq_int]
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, J33,
    Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij]

lemma M_herm : (Mof G)ᴴ = Mof G := by
  ext1 i j
  simp only [Mof, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_three, star_add,
    star_mul', star_pow]
  rw [sym0 G i j, sym1 G i j, sym2 G i j]
  have hs : ∀ b : Bool, star (ind b : Eis) = (ind b : Eis) := by
    intro b; cases b <;> rfl
  simp only [hs, Eis.star_w]
  cases G.S i j 0 <;> cases G.S i j 1 <;> cases G.S i j 2 <;> decide

lemma M_eq : Mof G * Mof G + Mof G = (12 : ℤ) • (1 : Matrix (Fin 33) (Fin 33) Eis) := by
  ext1 i j
  have hconv : (Mof G * Mof G) i j = ∑ s : Fin 3, Eis.w ^ s.val *
      ∑ k, ∑ u : Fin 3, (ind (G.S i k u && G.S k j (s - u)) : Eis) := by
    rw [Matrix.mul_apply]
    simp only [Mof, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun k _ => conv_eis (G.S i k) (G.S k j), Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [Matrix.add_apply, hconv]
  have hM : Mof G i j = ∑ s : Fin 3, Eis.w ^ s.val * (ind (G.S i j s) : Eis) := by
    simp only [Mof, Matrix.of_apply, mul_comm]
  rw [hM, ← Finset.sum_add_distrib]
  have hs : ∀ s : Fin 3, (∑ k, ∑ u : Fin 3, (ind (G.S i k u && G.S k j (s - u)) : Eis)) +
      (ind (G.S i j s) : Eis) = ((2 + 12 * (if i = j ∧ s = 0 then 1 else 0) : ℤ) : Eis) := by
    intro s
    rw [← eq_int G i j s]; push_cast; rfl
  simp only [← mul_add, hs]
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · simp only [hij, true_and, if_true]
    decide
  · simp only [hij, false_and, if_false]
    decide

lemma cong (i j : Fin 33) : Eis.rho (Mof G i j) = ((Qof G i j : ℤ) : ZMod 3) := by
  simp only [Mof, Qof, Matrix.of_apply, map_sum, map_mul, map_pow, Eis.rho_w, one_pow,
    _root_.mul_one, Eis.rho_intCast, Int.cast_sum]

/-- The pair (Q, M) of a group-ring frame. -/
def toQM (G : Matrix99.Z3FpfGroupRing) : QMData where
  Q := Qof G
  M := Mof G
  Q_symm := Q_symm G
  Q_row := Q_row G
  Q_eq := Q_eq G
  M_herm := M_herm G
  M_eq := M_eq G
  cong := cong G

/-- No group-ring frame exists.  PROVED (classical). -/
theorem no_groupRing (G : Matrix99.Z3FpfGroupRing) : False := no_QMData (toQM G)

end ConwayLattice

namespace Matrix99

/-- No Conway adjacency matrix has a fixed-point-free automorphism of order 3.
    PROVED (classical): the discriminant obstruction (`ConwayLattice.no_QMData`)
    applied to the group-ring frame `fpfGroupRing`. -/
theorem conway_no_z3_fpf :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ g : Fin 99 → Fin 99, IsZ3FpfAutomorphism A g :=
  fun ⟨A, hA, g, hg⟩ => ConwayLattice.no_groupRing (fpfGroupRing A hA g hg)

end Matrix99

#print axioms ConwayLattice.no_groupRing
#print axioms Matrix99.conway_no_z3_fpf
