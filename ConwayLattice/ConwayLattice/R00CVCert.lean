/-
  ConwayLattice/ConwayLattice/R00CVCert.lean

  Wave 7, Track C (Criterion 3, item 6).  The two integer identities that turn a rejection by
  `check_child_proj_r4` / `ParentProj::check_border` (engine2_d1_v5b.cpp 5446-5628, 3214-3330)
  into an explicit negative-quadratic-form certificate for `Z2CD08.no_sys_of_psd_*`.

  Setting: the parent block `A` (the projection `M_t` restricted to the placed orbits, or to
  the pivot `P`), the child column `c` (`c[a] = C(p, x, o_a) + coeff · X_b`) and the corner
  `δ = C(p, x, x)`, assembled as `fromBlocks A (col c) (row c) δ`.

  * `quad_border_adj` (rule "dx < 0"): with `y = -adj(A) c` and last coordinate `det A`,
    vᵀ M v = det A · (det A · δ - cᵀ adj(A) c) = det A · dx.  With `det A > 0` (Bareiss
    pivot product of a PSD block) and `dx < 0` the form is negative.
  * `quad_border_ker` (rule "acc ≠ 0", the exact kernel test): if `A k = 0`, then with
    `v = (t k, 1)`, vᵀ M v = 2 t (k ⬝ c) + δ.
  * `quad_border_ker_neg`: choosing `t = -(k ⬝ c) (|δ| + 1)` makes it negative whenever
    `k ⬝ c ≠ 0`.

  The step from `v ⬝ᵥ (M *ᵥ v)` here to `Z2CD08.quad` (a `sumI` over `Fin m`) and the
  identification of the code arrays are written in PROOFS.md §6.  The rank rule
  (`r + 1 > rmax`, `dx > 0`) uses `Corank0SqBridge.border1_det` (det of the bordered block is
  `dx`) and `Z2CD08.no_sys_of_rank_*` with `W = adj`; no new Lean is needed for it.

  Status: each theorem is PROVED with the axiom set printed by the `#print axioms` lines at the
  end of the file (recorded in the Track C REPORT.md).
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ConwayLattice
namespace R00CVCert

open Matrix

variable {r : ℕ}

/-- The bordered block `[[A, c], [cᵀ, δ]]`. -/
def bord (A : Matrix (Fin r) (Fin r) ℤ) (c : Fin r → ℤ) (δ : ℤ) :
    Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℤ :=
  fromBlocks A (Matrix.of fun i _ => c i) (Matrix.of fun _ j => c j) (Matrix.of fun _ _ => δ)

theorem bord_mulVec (A : Matrix (Fin r) (Fin r) ℤ) (c : Fin r → ℤ) (δ : ℤ) (y : Fin r → ℤ)
    (t : ℤ) :
    bord A c δ *ᵥ Sum.elim y (fun _ => t) =
      Sum.elim (A *ᵥ y + t • c) (fun _ => c ⬝ᵥ y + δ * t) := by
  ext (i | i)
  · simp [bord, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks,
      mul_comm]
  · simp [bord, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

theorem quad_bord (A : Matrix (Fin r) (Fin r) ℤ) (c : Fin r → ℤ) (δ : ℤ) (y : Fin r → ℤ)
    (t : ℤ) :
    Sum.elim y (fun _ : Fin 1 => t) ⬝ᵥ (bord A c δ *ᵥ Sum.elim y (fun _ => t)) =
      y ⬝ᵥ (A *ᵥ y) + 2 * t * (c ⬝ᵥ y) + δ * t * t := by
  rw [bord_mulVec]
  have e : (Sum.elim y (fun _ : Fin 1 => t)) ⬝ᵥ
      (Sum.elim (A *ᵥ y + t • c) (fun _ : Fin 1 => c ⬝ᵥ y + δ * t)) =
      y ⬝ᵥ (A *ᵥ y + t • c) + t * (c ⬝ᵥ y + δ * t) := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.univ_unique, Finset.sum_singleton]
  rw [e, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm y c]
  ring

/-- Rule "dx < 0": the vector `(-adj(A) c, det A)` has form value `det A · dx`. -/
theorem quad_border_adj (A : Matrix (Fin r) (Fin r) ℤ) (c : Fin r → ℤ) (δ : ℤ) :
    let y := -(A.adjugate *ᵥ c)
    Sum.elim y (fun _ : Fin 1 => A.det) ⬝ᵥ (bord A c δ *ᵥ Sum.elim y (fun _ => A.det)) =
      A.det * (A.det * δ - c ⬝ᵥ (A.adjugate *ᵥ c)) := by
  intro y
  rw [quad_bord]
  have hAy : A *ᵥ y = -(A.det • c) := by
    show A *ᵥ -(A.adjugate *ᵥ c) = _
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hsym : y ⬝ᵥ c = c ⬝ᵥ y := dotProduct_comm _ _
  rw [hAy, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  show -(A.det * (-(A.adjugate *ᵥ c) ⬝ᵥ c)) + 2 * A.det * (c ⬝ᵥ -(A.adjugate *ᵥ c)) +
      δ * A.det * A.det = _
  rw [neg_dotProduct, dotProduct_neg, dotProduct_comm (A.adjugate *ᵥ c) c]
  ring

/-- With `det A > 0` and `dx < 0` the certificate is negative. -/
theorem quad_border_adj_neg (A : Matrix (Fin r) (Fin r) ℤ) (c : Fin r → ℤ)
    (δ : ℤ) (hD : 0 < A.det) (hdx : A.det * δ - c ⬝ᵥ (A.adjugate *ᵥ c) < 0) :
    let y := -(A.adjugate *ᵥ c)
    Sum.elim y (fun _ : Fin 1 => A.det) ⬝ᵥ (bord A c δ *ᵥ Sum.elim y (fun _ => A.det)) < 0 := by
  intro y
  rw [quad_border_adj A c δ]
  exact mul_neg_of_pos_of_neg hD hdx

/-- Rule "acc ≠ 0": for a kernel vector `k` of `A`, `(t k, 1)` has form value
    `2 t (k ⬝ c) + δ`. -/
theorem quad_border_ker (A : Matrix (Fin r) (Fin r) ℤ) (c : Fin r → ℤ) (δ : ℤ)
    (k : Fin r → ℤ) (hk : A *ᵥ k = 0) (t : ℤ) :
    Sum.elim (t • k) (fun _ : Fin 1 => (1 : ℤ)) ⬝ᵥ
        (bord A c δ *ᵥ Sum.elim (t • k) (fun _ => 1)) =
      2 * t * (k ⬝ᵥ c) + δ := by
  rw [quad_bord, Matrix.mulVec_smul, hk, smul_zero, dotProduct_zero, dotProduct_smul,
    smul_eq_mul, dotProduct_comm c k]
  ring

theorem quad_border_ker_neg (A : Matrix (Fin r) (Fin r) ℤ) (c : Fin r → ℤ) (δ : ℤ)
    (k : Fin r → ℤ) (hk : A *ᵥ k = 0) (hacc : k ⬝ᵥ c ≠ 0) :
    let t := -(k ⬝ᵥ c) * (|δ| + 1)
    Sum.elim (t • k) (fun _ : Fin 1 => (1 : ℤ)) ⬝ᵥ
        (bord A c δ *ᵥ Sum.elim (t • k) (fun _ => 1)) < 0 := by
  intro t
  rw [quad_border_ker A c δ k hk t]
  have h1 : 0 < (k ⬝ᵥ c) * (k ⬝ᵥ c) := mul_self_pos.mpr hacc
  have h2 : δ ≤ |δ| := le_abs_self δ
  have h3 : 0 ≤ |δ| := abs_nonneg δ
  have e : 2 * t * (k ⬝ᵥ c) + δ = -(2 * ((k ⬝ᵥ c) * (k ⬝ᵥ c)) * (|δ| + 1)) + δ := by
    show 2 * (-(k ⬝ᵥ c) * (|δ| + 1)) * (k ⬝ᵥ c) + δ = _
    ring
  rw [e]
  nlinarith

end R00CVCert
end ConwayLattice

#print axioms ConwayLattice.R00CVCert.bord_mulVec
#print axioms ConwayLattice.R00CVCert.quad_bord
#print axioms ConwayLattice.R00CVCert.quad_border_adj
#print axioms ConwayLattice.R00CVCert.quad_border_adj_neg
#print axioms ConwayLattice.R00CVCert.quad_border_ker
#print axioms ConwayLattice.R00CVCert.quad_border_ker_neg
