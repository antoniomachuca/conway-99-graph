/-
  ConwayLattice/SatKernel.lean

  Over a principal ideal domain the kernel of a square matrix is a direct summand:
  there are matrices `B` (a basis of the kernel, as columns) and `C` with `C * B = 1`
  and `B * C` the identity on the kernel.
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

namespace ConwayLattice

open Matrix

lemma toMatrix'_mulVec' {R : Type*} [CommRing R] {m n : ℕ}
    (f : (Fin n → R) →ₗ[R] (Fin m → R)) (v : Fin n → R) :
    LinearMap.toMatrix' f *ᵥ v = f v := by
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

theorem exists_kernel_basis {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    ∃ (a : ℕ) (B : Matrix (Fin n) (Fin a) R) (C : Matrix (Fin a) (Fin n) R),
      C * B = 1 ∧ A * B = 0 ∧ ∀ v : Fin n → R, A *ᵥ v = 0 → B *ᵥ (C *ᵥ v) = v := by
  classical
  let f : (Fin n → R) →ₗ[R] (Fin n → R) := Matrix.toLin' A
  let K := LinearMap.ker f
  have : Module.Free R (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  have : Module.Free R ((Fin n → R) ⧸ K) := Module.Free.of_equiv f.quotKerEquivRange.symm
  obtain ⟨s, hs⟩ := Module.projective_lifting_property K.mkQ LinearMap.id
    (Submodule.mkQ_surjective K)
  let p : (Fin n → R) →ₗ[R] (Fin n → R) := LinearMap.id - s ∘ₗ K.mkQ
  have hpK : ∀ v, p v ∈ K := by
    intro v
    rw [← Submodule.Quotient.mk_eq_zero]
    have h1 : K.mkQ (s (K.mkQ v)) = K.mkQ v := by
      have := congrArg (fun g => g (K.mkQ v)) hs
      simpa using this
    change K.mkQ (v - s (K.mkQ v)) = 0
    rw [map_sub, h1, sub_self]
  have hpid : ∀ v ∈ K, p v = v := by
    intro v hv
    have h0 : K.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hv
    change v - s (K.mkQ v) = v
    rw [h0, map_zero, sub_zero]
  obtain ⟨a, b⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin n)) K
  let L : (Fin n → R) →ₗ[R] (Fin a → R) := b.equivFun.toLinearMap ∘ₗ p.codRestrict K hpK
  let Bm : (Fin a → R) →ₗ[R] (Fin n → R) := K.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hBK : ∀ c, Bm c ∈ K := fun c => (b.equivFun.symm c).2
  have hLB : ∀ c, L (Bm c) = c := by
    intro c
    have hp : p (Bm c) = Bm c := hpid _ (hBK c)
    have : p.codRestrict K hpK (Bm c) = b.equivFun.symm c := by
      apply Subtype.ext
      simp only [LinearMap.codRestrict_apply]
      exact hp
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, this, LinearEquiv.apply_symm_apply]
  refine ⟨a, LinearMap.toMatrix' Bm, LinearMap.toMatrix' L, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext c i
    simp [hLB]
  · have hAB : f ∘ₗ Bm = 0 := by
      ext c i
      have := hBK (Pi.single c 1)
      simp only [LinearMap.mem_ker, K] at this
      simp [this]
    have : A = LinearMap.toMatrix' f := by simp [f]
    rw [this, ← LinearMap.toMatrix'_comp, hAB, map_zero]
  · intro v hv
    have hvK : v ∈ K := by
      simp only [K, LinearMap.mem_ker, f, Matrix.toLin'_apply]
      exact hv
    rw [toMatrix'_mulVec', toMatrix'_mulVec']
    have : p.codRestrict K hpK v = ⟨v, hvK⟩ := Subtype.ext (hpid v hvK)
    simp only [Bm, L, LinearMap.comp_apply, LinearEquiv.coe_coe, this,
      LinearEquiv.symm_apply_apply, Submodule.subtype_apply]

#print axioms exists_kernel_basis

end ConwayLattice
