/-
  ConwayLattice/ConwayLattice/R00CVQuadIndex.lean

  Wave 7, Track C2 (Criterion 3, item 6, open item 2 of the Track C report).  The reindexing
  between `Z2CD08.quad` (a `sumI` over an index map `I : Fin m → Fin 42`) and the bordered
  Mathlib form `v ⬝ᵥ (bord A c δ *ᵥ v)` on `Fin r ⊕ Fin 1` used in `R00CVCert`, and the
  composition with the certificate interface `Z2CD08.no_sys_of_psd_*` / `no_sys_of_rank_*`.

  * `sumI_eq_sum`: `Z2Quotient.sumI f = ∑ i, f i`.
  * `quad_eq_dot`: `quad M I v = v ⬝ᵥ (M_I *ᵥ v)` with `M_I a b = M (I a) (I b)`.
  * `quad_eq_bord`: for `I : Fin (r+1) → Fin n` and symmetric `M`, `quad M I v` is the bordered
    form with parent block on `I ∘ castSucc`, border column `M (I a.castSucc) (I last)` and
    corner `M (I last) (I last)`, at the vector `Sum.elim (v ∘ castSucc) (v last)`.
  * `exists_quad_neg_of_dx` / `exists_quad_neg_of_ker`: the two rejections of
    `ParentProj::check_border` (`dx < 0` with `det A > 0`; `k ⬝ c ≠ 0` with `A k = 0`) give an
    explicit `v : Fin (r+1) → ℤ` with `quad M I v < 0`.
  * `adj_cert`, `adj_symm`: `W = adj(M_I)` satisfies the hypotheses of `no_sys_of_rank_*` with
    `D = det(M_I)`.
  * `no_sys_of_dx_sS`, `no_sys_of_ker_sS`, `no_sys_of_det_sS` (and the `rS`, `sQ`, `rQ` forms):
    the composition with `Z2CD08`, stated for a `QuotientSystem`.

  Status: each theorem is PROVED with the axiom set printed by the `#print axioms` lines at the
  end of the file (recorded in the Track C REPORT.md).
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Conway.Z2CD08
import ConwayLattice.R00CVCert

namespace ConwayLattice
namespace R00CVQuadIndex

open Matrix

theorem sumI_eq_sum {n : ℕ} (f : Fin n → ℤ) : Matrix99.Z2Quotient.sumI f = ∑ i, f i := by
  unfold Matrix99.Z2Quotient.sumI
  rw [Fin.sum_univ_def]

/-- The index-map principal submatrix `M_I`. -/
def sub {n m : ℕ} (M : Matrix99.Z2CD08.Mat n) (I : Fin m → Fin n) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun a b => M (I a) (I b)

theorem quad_eq_dot {n m : ℕ} (M : Matrix99.Z2CD08.Mat n) (I : Fin m → Fin n) (v : Fin m → ℤ) :
    Matrix99.Z2CD08.quad M I v = v ⬝ᵥ (sub M I *ᵥ v) := by
  unfold Matrix99.Z2CD08.quad
  simp only [sumI_eq_sum, dotProduct, mulVec, sub, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Parent block, border column and corner of an index map on `Fin (r+1)`. -/
def parA {n r : ℕ} (M : Matrix99.Z2CD08.Mat n) (I : Fin (r + 1) → Fin n) :
    Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun a b => M (I a.castSucc) (I b.castSucc)

def parC {n r : ℕ} (M : Matrix99.Z2CD08.Mat n) (I : Fin (r + 1) → Fin n) : Fin r → ℤ :=
  fun a => M (I a.castSucc) (I (Fin.last r))

def parD {n r : ℕ} (M : Matrix99.Z2CD08.Mat n) (I : Fin (r + 1) → Fin n) : ℤ :=
  M (I (Fin.last r)) (I (Fin.last r))

theorem quad_eq_bord {n r : ℕ} (M : Matrix99.Z2CD08.Mat n) (hs : Matrix99.Z2CD08.Symm M)
    (I : Fin (r + 1) → Fin n) (v : Fin (r + 1) → ℤ) :
    Matrix99.Z2CD08.quad M I v =
      Sum.elim (fun a => v a.castSucc) (fun _ : Fin 1 => v (Fin.last r)) ⬝ᵥ
        (R00CVCert.bord (parA M I) (parC M I) (parD M I) *ᵥ
          Sum.elim (fun a => v a.castSucc) (fun _ => v (Fin.last r))) := by
  rw [R00CVCert.quad_bord]
  have hA : (fun a : Fin r => v a.castSucc) ⬝ᵥ (parA M I *ᵥ fun a => v a.castSucc) =
      ∑ a : Fin r, ∑ b : Fin r, v a.castSucc * v b.castSucc * M (I a.castSucc) (I b.castSucc) := by
    simp only [dotProduct, mulVec, parA, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hc : parC M I ⬝ᵥ (fun a : Fin r => v a.castSucc) =
      ∑ a : Fin r, M (I a.castSucc) (I (Fin.last r)) * v a.castSucc := rfl
  rw [hA, hc]
  unfold Matrix99.Z2CD08.quad parD
  simp only [sumI_eq_sum, Fin.sum_univ_castSucc, Finset.sum_add_distrib]
  have hB : ∑ a : Fin r, v a.castSucc * v (Fin.last r) * M (I a.castSucc) (I (Fin.last r)) =
      v (Fin.last r) * ∑ a : Fin r, M (I a.castSucc) (I (Fin.last r)) * v a.castSucc := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hC : ∑ b : Fin r, v (Fin.last r) * v b.castSucc * M (I (Fin.last r)) (I b.castSucc) =
      v (Fin.last r) * ∑ a : Fin r, M (I a.castSucc) (I (Fin.last r)) * v a.castSucc := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hs (I (Fin.last r)) (I b.castSucc)]; ring
  rw [hB, hC]
  ring

/-- Rule `dx < 0` of `check_border`: an explicit negative vector for `quad`. -/
theorem exists_quad_neg_of_dx {n r : ℕ} (M : Matrix99.Z2CD08.Mat n) (hs : Matrix99.Z2CD08.Symm M)
    (I : Fin (r + 1) → Fin n) (hD : 0 < (parA M I).det)
    (hdx : (parA M I).det * parD M I - parC M I ⬝ᵥ ((parA M I).adjugate *ᵥ parC M I) < 0) :
    ∃ v : Fin (r + 1) → ℤ, Matrix99.Z2CD08.quad M I v < 0 := by
  refine ⟨Fin.snoc (α := fun _ => ℤ) (-((parA M I).adjugate *ᵥ parC M I)) (parA M I).det, ?_⟩
  rw [quad_eq_bord M hs]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact R00CVCert.quad_border_adj_neg (parA M I) (parC M I) (parD M I) hD hdx

/-- Rule `k ⬝ c ≠ 0` of `check_border` (exact kernel test): an explicit negative vector. -/
theorem exists_quad_neg_of_ker {n r : ℕ} (M : Matrix99.Z2CD08.Mat n) (hs : Matrix99.Z2CD08.Symm M)
    (I : Fin (r + 1) → Fin n) (k : Fin r → ℤ) (hk : parA M I *ᵥ k = 0)
    (hacc : k ⬝ᵥ parC M I ≠ 0) :
    ∃ v : Fin (r + 1) → ℤ, Matrix99.Z2CD08.quad M I v < 0 := by
  refine ⟨Fin.snoc (α := fun _ => ℤ) ((-(k ⬝ᵥ parC M I) * (|parD M I| + 1)) • k) 1, ?_⟩
  rw [quad_eq_bord M hs]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact R00CVCert.quad_border_ker_neg (parA M I) (parC M I) (parD M I) k hk hacc

/-- `W = adj(M_I)` and `D = det(M_I)` satisfy the identity required by `no_sys_of_rank_*`. -/
theorem adj_cert {n m : ℕ} (M : Matrix99.Z2CD08.Mat n) (I : Fin m → Fin n) (a b : Fin m) :
    Matrix99.Z2Quotient.sumI (fun k => M (I a) (I k) * (sub M I).adjugate k b) =
      if a = b then (sub M I).det else 0 := by
  rw [sumI_eq_sum]
  have h := congrFun (congrFun (Matrix.mul_adjugate (sub M I)) a) b
  rw [Matrix.mul_apply] at h
  have e : ∀ j, M (I a) (I j) * (sub M I).adjugate j b = sub M I a j * (sub M I).adjugate j b :=
    fun _ => rfl
  rw [Finset.sum_congr rfl (fun j _ => e j), h]
  by_cases hab : a = b
  · subst hab; simp [Matrix.smul_apply]
  · simp [Matrix.smul_apply, hab]

theorem adj_symm {n m : ℕ} (M : Matrix99.Z2CD08.Mat n) (hs : Matrix99.Z2CD08.Symm M)
    (I : Fin m → Fin n) : Matrix99.Z2CD08.Symm (fun a b => (sub M I).adjugate a b) := by
  intro a b
  have hT : (sub M I)ᵀ = sub M I := by
    ext i j
    simp only [Matrix.transpose_apply, sub, Matrix.of_apply]
    exact hs _ _
  have h := congrFun (congrFun (Matrix.adjugate_transpose (sub M I)) a) b
  rw [hT, Matrix.transpose_apply] at h
  show (sub M I).adjugate a b = (sub M I).adjugate b a
  exact h.symm

section sys
variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
open Matrix99.Z2CD08

theorem no_sys_of_dx_sS (h : Matrix99.Z2Quotient.QuotientSystem Q S) {r : ℕ} (I : Fin (r + 1) → Fin 42) (hD : 0 < (parA (MsS S) I).det)
    (hdx : (parA (MsS S) I).det * parD (MsS S) I -
      parC (MsS S) I ⬝ᵥ ((parA (MsS S) I).adjugate *ᵥ parC (MsS S) I) < 0) : False := by
  obtain ⟨v, hv⟩ := exists_quad_neg_of_dx (MsS S) (symm_sS h) I hD hdx
  exact no_sys_of_psd_sS h I v hv

theorem no_sys_of_ker_sS (h : Matrix99.Z2Quotient.QuotientSystem Q S) {r : ℕ} (I : Fin (r + 1) → Fin 42) (k : Fin r → ℤ)
    (hk : parA (MsS S) I *ᵥ k = 0) (hacc : k ⬝ᵥ parC (MsS S) I ≠ 0) : False := by
  obtain ⟨v, hv⟩ := exists_quad_neg_of_ker (MsS S) (symm_sS h) I k hk hacc
  exact no_sys_of_psd_sS h I v hv

theorem no_sys_of_dx_rS (h : Matrix99.Z2Quotient.QuotientSystem Q S) {r : ℕ} (I : Fin (r + 1) → Fin 42) (hD : 0 < (parA (MrS S) I).det)
    (hdx : (parA (MrS S) I).det * parD (MrS S) I -
      parC (MrS S) I ⬝ᵥ ((parA (MrS S) I).adjugate *ᵥ parC (MrS S) I) < 0) : False := by
  obtain ⟨v, hv⟩ := exists_quad_neg_of_dx (MrS S) (symm_rS h) I hD hdx
  exact no_sys_of_psd_rS h I v hv

theorem no_sys_of_ker_rS (h : Matrix99.Z2Quotient.QuotientSystem Q S) {r : ℕ} (I : Fin (r + 1) → Fin 42) (k : Fin r → ℤ)
    (hk : parA (MrS S) I *ᵥ k = 0) (hacc : k ⬝ᵥ parC (MrS S) I ≠ 0) : False := by
  obtain ⟨v, hv⟩ := exists_quad_neg_of_ker (MrS S) (symm_rS h) I k hk hacc
  exact no_sys_of_psd_rS h I v hv

theorem no_sys_of_dx_sQ (h : Matrix99.Z2Quotient.QuotientSystem Q S) {r : ℕ} (I : Fin (r + 1) → Fin 42) (hD : 0 < (parA (MsQ Q) I).det)
    (hdx : (parA (MsQ Q) I).det * parD (MsQ Q) I -
      parC (MsQ Q) I ⬝ᵥ ((parA (MsQ Q) I).adjugate *ᵥ parC (MsQ Q) I) < 0) : False := by
  obtain ⟨v, hv⟩ := exists_quad_neg_of_dx (MsQ Q) (symm_sQ h) I hD hdx
  exact no_sys_of_psd_sQ h I v hv

theorem no_sys_of_ker_sQ (h : Matrix99.Z2Quotient.QuotientSystem Q S) {r : ℕ} (I : Fin (r + 1) → Fin 42) (k : Fin r → ℤ)
    (hk : parA (MsQ Q) I *ᵥ k = 0) (hacc : k ⬝ᵥ parC (MsQ Q) I ≠ 0) : False := by
  obtain ⟨v, hv⟩ := exists_quad_neg_of_ker (MsQ Q) (symm_sQ h) I k hk hacc
  exact no_sys_of_psd_sQ h I v hv

theorem no_sys_of_dx_rQ (h : Matrix99.Z2Quotient.QuotientSystem Q S) {r : ℕ} (I : Fin (r + 1) → Fin 42) (hD : 0 < (parA (MrQ Q) I).det)
    (hdx : (parA (MrQ Q) I).det * parD (MrQ Q) I -
      parC (MrQ Q) I ⬝ᵥ ((parA (MrQ Q) I).adjugate *ᵥ parC (MrQ Q) I) < 0) : False := by
  obtain ⟨v, hv⟩ := exists_quad_neg_of_dx (MrQ Q) (symm_rQ h) I hD hdx
  exact no_sys_of_psd_rQ h I v hv

theorem no_sys_of_ker_rQ (h : Matrix99.Z2Quotient.QuotientSystem Q S) {r : ℕ} (I : Fin (r + 1) → Fin 42) (k : Fin r → ℤ)
    (hk : parA (MrQ Q) I *ᵥ k = 0) (hacc : k ⬝ᵥ parC (MrQ Q) I ≠ 0) : False := by
  obtain ⟨v, hv⟩ := exists_quad_neg_of_ker (MrQ Q) (symm_rQ h) I k hk hacc
  exact no_sys_of_psd_rQ h I v hv

/-- Rank rule on `M_sS`: a nonsingular principal 16-minor with positive determinant. -/
theorem no_sys_of_det_sS (h : Matrix99.Z2Quotient.QuotientSystem Q S) (I : Fin 16 → Fin 42) (hD : 0 < (sub (MsS S) I).det) : False :=
  no_sys_of_rank_sS h I (fun a b => (sub (MsS S) I).adjugate a b) _ hD
    (adj_symm (MsS S) (symm_sS h) I) (adj_cert (MsS S) I)

theorem no_sys_of_det_sQ (h : Matrix99.Z2Quotient.QuotientSystem Q S) (I : Fin 16 → Fin 42) (hD : 0 < (sub (MsQ Q) I).det) : False :=
  no_sys_of_rank_sQ h I (fun a b => (sub (MsQ Q) I).adjugate a b) _ hD
    (adj_symm (MsQ Q) (symm_sQ h) I) (adj_cert (MsQ Q) I)

theorem no_sys_of_det_rS (h : Matrix99.Z2Quotient.QuotientSystem Q S) (I : Fin 21 → Fin 42) (hD : 0 < (sub (MrS S) I).det) : False :=
  no_sys_of_rank_rS h I (fun a b => (sub (MrS S) I).adjugate a b) _ hD
    (adj_symm (MrS S) (symm_rS h) I) (adj_cert (MrS S) I)

theorem no_sys_of_det_rQ (h : Matrix99.Z2Quotient.QuotientSystem Q S) (I : Fin 21 → Fin 42) (hD : 0 < (sub (MrQ Q) I).det) : False :=
  no_sys_of_rank_rQ h I (fun a b => (sub (MrQ Q) I).adjugate a b) _ hD
    (adj_symm (MrQ Q) (symm_rQ h) I) (adj_cert (MrQ Q) I)

end sys

end R00CVQuadIndex
end ConwayLattice

#print axioms ConwayLattice.R00CVQuadIndex.sumI_eq_sum
#print axioms ConwayLattice.R00CVQuadIndex.quad_eq_dot
#print axioms ConwayLattice.R00CVQuadIndex.quad_eq_bord
#print axioms ConwayLattice.R00CVQuadIndex.exists_quad_neg_of_dx
#print axioms ConwayLattice.R00CVQuadIndex.exists_quad_neg_of_ker
#print axioms ConwayLattice.R00CVQuadIndex.adj_cert
#print axioms ConwayLattice.R00CVQuadIndex.adj_symm
#print axioms ConwayLattice.R00CVQuadIndex.no_sys_of_dx_sS
#print axioms ConwayLattice.R00CVQuadIndex.no_sys_of_ker_sS
#print axioms ConwayLattice.R00CVQuadIndex.no_sys_of_dx_rS
#print axioms ConwayLattice.R00CVQuadIndex.no_sys_of_ker_rS
#print axioms ConwayLattice.R00CVQuadIndex.no_sys_of_dx_sQ
#print axioms ConwayLattice.R00CVQuadIndex.no_sys_of_ker_sQ
#print axioms ConwayLattice.R00CVQuadIndex.no_sys_of_dx_rQ
#print axioms ConwayLattice.R00CVQuadIndex.no_sys_of_ker_rQ
#print axioms ConwayLattice.R00CVQuadIndex.no_sys_of_det_sS
#print axioms ConwayLattice.R00CVQuadIndex.no_sys_of_det_sQ
#print axioms ConwayLattice.R00CVQuadIndex.no_sys_of_det_rS
#print axioms ConwayLattice.R00CVQuadIndex.no_sys_of_det_rQ
