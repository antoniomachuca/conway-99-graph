/-
  ConwayLattice/Gram.lean

  Generic lattice lemmas for `ConwayLattice/Discriminant.lean`.

  * `gram_lemma`: if a Hermitian `N` has its columns in a lattice with basis `B`
    (`B * (C * N) = N`, `C * B = 1`) and acts as the scalar `c` on it (`N * B = c • B`),
    then `N = B K Bᴴ` and `K (Bᴴ B) = c • 1` for `K = C N Cᴴ`.
  * `gram_det_nonneg`: Gram determinants are nonnegative after a star-compatible
    embedding into ℂ.
  * `mat_ext_of_mulVec`: two matrices are equal if they agree on all vectors.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

namespace ConwayLattice

open Matrix ComplexOrder

lemma mat_ext_of_mulVec {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {X Y : Matrix m n R}
    (h : ∀ v, X *ᵥ v = Y *ᵥ v) : X = Y := by
  apply Matrix.toLin'.injective
  ext v i
  simp [Matrix.toLin'_apply, h]

/-- If `A * N = 0` and `B * (C * v) = v` on the kernel of `A`, then `B * (C * N) = N`. -/
lemma cols_in_kernel {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] {a : ℕ}
    (A N : Matrix n n R) (B : Matrix n (Fin a) R) (C : Matrix (Fin a) n R)
    (hker : ∀ v, A *ᵥ v = 0 → B *ᵥ (C *ᵥ v) = v) (hAN : A * N = 0) :
    B * (C * N) = N := by
  apply mat_ext_of_mulVec
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  apply hker
  rw [Matrix.mulVec_mulVec, hAN, Matrix.zero_mulVec]

lemma gram_lemma {R : Type*} [CommRing R] [StarRing R] {n : Type*} [Fintype n] {a : ℕ}
    (N : Matrix n n R) (B : Matrix n (Fin a) R)
    (C : Matrix (Fin a) n R) (c : R)
    (hN : Nᴴ = N) (hCB : C * B = 1) (hcol : B * (C * N) = N) (hNB : N * B = c • B) :
    N = B * (C * N * Cᴴ) * Bᴴ ∧ (C * N * Cᴴ) * (Bᴴ * B) = c • 1 := by
  have hright : N * Cᴴ * Bᴴ = N := by
    have := congrArg Matrix.conjTranspose hcol
    rw [hN, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hN] at this
    exact this
  constructor
  · calc N = B * (C * N) := hcol.symm
      _ = B * (C * (N * Cᴴ * Bᴴ)) := by rw [hright]
      _ = B * (C * N * Cᴴ) * Bᴴ := by simp only [Matrix.mul_assoc]
  · calc C * N * Cᴴ * (Bᴴ * B) = C * (N * Cᴴ * Bᴴ) * B := by simp only [Matrix.mul_assoc]
      _ = C * (N * B) := by rw [hright, Matrix.mul_assoc]
      _ = c • 1 := by rw [hNB, Matrix.mul_smul, hCB]

/-- `det K * det (Bᴴ B) = c ^ a` from `gram_lemma`. -/
lemma gram_det {R : Type*} [CommRing R] [StarRing R] {a : ℕ}
    (K G : Matrix (Fin a) (Fin a) R) (c : R) (h : K * G = c • 1) :
    K.det * G.det = c ^ a := by
  rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

lemma gram_det_nonneg {R : Type*} [CommRing R] [StarRing R] (φ : R →+* ℂ)
    (hφ : ∀ x, φ (star x) = star (φ x)) {n : Type*} [Fintype n] {a : ℕ} (B : Matrix n (Fin a) R) :
    0 ≤ φ (Bᴴ * B).det := by
  rw [RingHom.map_det]
  have hmap : φ.mapMatrix (Bᴴ * B) = (B.map φ)ᴴ * B.map φ := by
    rw [RingHom.mapMatrix_apply, Matrix.map_mul]
    congr 1
    exact Matrix.conjTranspose_map (⇑φ) (fun x => hφ x)
  rw [hmap]
  exact (Matrix.posSemidef_conjTranspose_mul_self (B.map φ)).det_nonneg

end ConwayLattice
