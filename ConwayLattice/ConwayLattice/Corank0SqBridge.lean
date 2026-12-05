/-
  ConwayLattice/ConwayLattice/Corank0SqBridge.lean

  Formalization in Lean 4 of the classical rational-projection principal-minor square
  lemma (`Corank0_Sq`) and the general r × r matrix 2 × 2 Sylvester border identity
  (`Sylvester2_Mate`), bridged directly to `Matrix99.Z2Quotient.QuotientSystem Q S`
  for all four m = 7 quotient projectors (see Note 82):
    * `M_sQ` (λ = 14, r = 15)
    * `M_sS` (λ = 28, r = 15)
    * `M_rS` (λ = 21, r = 20)
    * `M_rQ` (λ = 105, r = 20)

  Proof architecture (saturated-basis method entirely over `ℤ`, zero exterior powers / Cauchy-Binet):
    1. Apply `ConwayLattice.exists_kernel_basis` to `M - λ I` over `ℤ`, obtaining
       `U : Matrix ι (Fin a) ℤ`, `V : Matrix (Fin a) ι ℤ` with `V * U = 1`, `M * U = λ • U`,
       and `U * V * M = M`.
    2. By symmetry `Mᵀ = M`, `M * Vᵀ * Uᵀ = M`, so `W := V * M * Vᵀ` satisfies
       `M = U * W * Uᵀ` and `W * (Uᵀ * U) = λ • 1` entirely over `ℤ`.
    3. Taking traces gives `M.trace = a * λ`, forcing `a = r`.
    4. Taking determinants gives `W.det * (Uᵀ * U).det = λ ^ r`, `0 < (Uᵀ * U).det` (from
       `V * U = 1` via `Matrix.det_pos_of_symm_pos`), so `0 < W.det` and `W.det ∣ λ ^ r`.
    5. Restricting `M = U * W * Uᵀ` to `r`-tuples `I, J : Fin r → ι` gives
       `det(M_{I,J}) = W.det * det(U_I) * det(U_J)`,
       `det(M_{P,P}) = W.det * det(U_P)^2`, and
       `det(M_{I,I}) * det(M_{J,J}) = det(M_{I,J})^2`.
    6. For the general `r × r` Sylvester 2 × 2 border identity, block Gaussian elimination
       `[[I_r, 0], [-Cᵀ adj(A), D I_2]] * [[A, C], [Cᵀ, E]] = [[A, C], [0, D E - Cᵀ adj(A) C]]`
       gives `D * det(B) = Δ₁ Δ₂ - β²` whenever `D = det(A) ≠ 0`.

  Verification (inside `ConwayLattice/`):
    nice -n 10 lake build ConwayLattice.Corank0SqBridge
    nice -n 10 lake env lean -M3072 -j1 ConwayLattice/Corank0SqBridge.lean

  Scope & honesty:
  * Mathematical novelty: the projection minor factorization is classical linear algebra /
    saturated-lattice Gram theory (Horn & Johnson, Matrix Analysis, 2nd ed., ch. 0); the
    contribution documented in Note 82 is algorithmic (exact corank-0 square + 2 × 2 Sylvester
    mate-pair pruning in the `r00` search engine) plus this machine-checked Criterion 3 bridge.
  * All 16 exported theorems below are PROVED (classical) with 0 `sorry`, 0 `sorryAx`, and
    0 custom axioms; see `#print axioms` at the bottom (`[propext, Classical.choice, Quot.sound]`).
  * `hZ2` and `r00` remain PENDING.
-/
import ConwayLattice.SatKernel
import ConwayLattice.Order2Frame
import ConwayLattice.EvenOrthSublattice
import Conway.Z2QuotientSpectrum
import Conway.Z2BlockUnion3
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic

namespace ConwayLattice
namespace Corank0SqBridge

open Matrix
open Matrix99.Z2Quotient (QuotientSystem E Mq g G sumI)
open Matrix99.Z2QuotientSpectrum
  (gram sys_Qdiag sys_Qsym sys_row sys_U sys_Ue sys_Ssym sys_So system_S G_diag S_diag_zero)
open Matrix99.Z2TwinQuotient (mate)

/-! ## Part 1. General Saturated-Basis Factorization (`Corank0_Sq`) -/

section Corank0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Since `V * U = 1` over `ℤ`, `Uᵀ * U` is symmetric positive definite over `ℤ`, hence
    `(Uᵀ * U).det > 0`. -/
lemma det_transpose_mul_pos {a : ℕ} (U : Matrix ι (Fin a) ℤ) (V : Matrix (Fin a) ι ℤ)
    (hVU : V * U = 1) : 0 < (Uᵀ * U).det := by
  apply Matrix.det_pos_of_symm_pos (Uᵀ * U)
  · simp [Matrix.IsSymm, Matrix.transpose_mul]
  · intro x hx
    have hUx_ne : U *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      have h1 : V *ᵥ (U *ᵥ x) = 0 := by rw [h0, mulVec_zero]
      rw [mulVec_mulVec, hVU, one_mulVec] at h1
      exact h1
    have hquad : x ⬝ᵥ (Uᵀ * U) *ᵥ x = ∑ i : ι, (U *ᵥ x) i * (U *ᵥ x) i := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [hquad]
    have ⟨i0, hi0⟩ : ∃ i : ι, (U *ᵥ x) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hUx_ne (funext hall)
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨i0, Finset.mem_univ i0, mul_self_pos.mpr hi0⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Exact entrywise restriction of `U * W * Uᵀ` to `(I, J)`. -/
lemma submatrix_mul_three {r : ℕ} (U : Matrix ι (Fin r) ℤ) (W : Matrix (Fin r) (Fin r) ℤ)
    (I J : Fin r → ι) :
    (U * W * Uᵀ).submatrix I J = (U.submatrix I id) * W * (U.submatrix J id)ᵀ := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- **Theorem 1 (`Corank0_Sq`, Saturated-Basis Factorization)**:
    Any symmetric `M : Matrix ι ι ℤ` with `M * M = lam • M`, `lam > 0`, and `M.trace = r * lam`
    admits an integral factorization `M = U * W * Uᵀ` with `U : Matrix ι (Fin r) ℤ`,
    `W : Matrix (Fin r) (Fin r) ℤ`, `W * (Uᵀ * U) = lam • 1`, `0 < W.det`, `W.det ∣ lam ^ r`,
    and for all `r`-tuples `I, J`:
      * `det(M_{I, J}) = W.det * det(U_I) * det(U_J)`
      * `det(M_{P, P}) = W.det * det(U_P)^2`
      * `det(M_{I, I}) * det(M_{J, J}) = det(M_{I, J})^2`. -/
theorem scaled_idem_factor (M : Matrix ι ι ℤ) (lam : ℤ) (r : ℕ)
    (hMsym : Mᵀ = M) (hMsq : M * M = lam • M) (hlam : 0 < lam)
    (htr : M.trace = (r : ℤ) * lam) :
    ∃ (U : Matrix ι (Fin r) ℤ) (W : Matrix (Fin r) (Fin r) ℤ),
      M = U * W * Uᵀ ∧
      W * (Uᵀ * U) = lam • (1 : Matrix (Fin r) (Fin r) ℤ) ∧
      0 < W.det ∧
      W.det * (Uᵀ * U).det = lam ^ r ∧
      (W.det ∣ lam ^ r) ∧
      (∀ I J : Fin r → ι,
        (M.submatrix I J).det = W.det * (U.submatrix I id).det * (U.submatrix J id).det) ∧
      (∀ P : Fin r → ι,
        (M.submatrix P P).det = W.det * ((U.submatrix P id).det) ^ 2) ∧
      (∀ I J : Fin r → ι,
        (M.submatrix I I).det * (M.submatrix J J).det = ((M.submatrix I J).det) ^ 2) := by
  obtain ⟨a, U0, V0, hVU0, hAU0, hUV0⟩ := exists_kernel_basis (M - lam • (1 : Matrix ι ι ℤ))
  have hMU0 : M * U0 = lam • U0 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hAU0
    exact sub_eq_zero.mp hAU0
  have hAM : (M - lam • (1 : Matrix ι ι ℤ)) * M = 0 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hMsq, sub_self]
  have hUVM : U0 * V0 * M = M := by
    ext i j
    have hcol : (M - lam • (1 : Matrix ι ι ℤ)) *ᵥ (M *ᵥ Pi.single j 1) = 0 := by
      rw [mulVec_mulVec, hAM, zero_mulVec]
    have hfix := hUV0 (M *ᵥ Pi.single j 1) hcol
    have hi := congrFun hfix i
    have h1 : (U0 *ᵥ (V0 *ᵥ (M *ᵥ Pi.single j 1))) i = (U0 * V0 * M) i j := by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_single]
      simp
    have h2 : (M *ᵥ Pi.single j 1) i = M i j := by
      rw [mulVec_single]
      simp
    rw [← h1, hi, h2]
  have hMVU : M * V0ᵀ * U0ᵀ = M := by
    have ht := congrArg Matrix.transpose hUVM
    simpa [Matrix.transpose_mul, Matrix.mul_assoc, hMsym] using ht
  let W0 : Matrix (Fin a) (Fin a) ℤ := V0 * M * V0ᵀ
  have hM0 : M = U0 * W0 * U0ᵀ := by
    calc M = M * V0ᵀ * U0ᵀ := hMVU.symm
      _ = (U0 * V0 * M) * V0ᵀ * U0ᵀ := by rw [hUVM]
      _ = U0 * W0 * U0ᵀ := by simp only [W0, Matrix.mul_assoc]
  have hW0UtU : W0 * (U0ᵀ * U0) = lam • (1 : Matrix (Fin a) (Fin a) ℤ) := by
    calc W0 * (U0ᵀ * U0)
        = V0 * (M * V0ᵀ * U0ᵀ) * U0 := by simp only [W0, Matrix.mul_assoc]
      _ = V0 * M * U0 := by rw [hMVU]
      _ = V0 * (M * U0) := by rw [Matrix.mul_assoc]
      _ = V0 * (lam • U0) := by rw [hMU0]
      _ = lam • (V0 * U0) := by rw [Matrix.mul_smul]
      _ = lam • 1 := by rw [hVU0]
  have ha_eq : a = r := by
    have htr0 : M.trace = (a : ℤ) * lam := by
      calc M.trace = (U0 * (W0 * U0ᵀ)).trace := by rw [hM0, Matrix.mul_assoc]
        _ = ((W0 * U0ᵀ) * U0).trace := Matrix.trace_mul_comm U0 (W0 * U0ᵀ)
        _ = (W0 * (U0ᵀ * U0)).trace := by rw [Matrix.mul_assoc]
        _ = (lam • (1 : Matrix (Fin a) (Fin a) ℤ)).trace := by rw [hW0UtU]
        _ = (a : ℤ) * lam := by simp [Matrix.trace, Matrix.diag]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have hza : (a : ℤ) = (r : ℤ) := mul_right_cancel₀ hlam_ne (htr0.symm.trans htr)
    exact_mod_cast hza
  subst ha_eq
  have hdet_prod : W0.det * (U0ᵀ * U0).det = lam ^ a := by
    have h1 := congrArg Matrix.det hW0UtU
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h1
    exact h1
  have hUtU_pos : 0 < (U0ᵀ * U0).det := det_transpose_mul_pos U0 V0 hVU0
  have hW_pos : 0 < W0.det := by
    have hlam_pow_pos : 0 < lam ^ a := pow_pos hlam a
    nlinarith
  have hsub : ∀ I J : Fin a → ι,
      (M.submatrix I J).det = W0.det * (U0.submatrix I id).det * (U0.submatrix J id).det := by
    intro I J
    rw [hM0, submatrix_mul_three, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  refine ⟨U0, W0, hM0, hW0UtU, hW_pos, hdet_prod, ⟨(U0ᵀ * U0).det, hdet_prod.symm⟩, hsub, ?_, ?_⟩
  · intro P
    rw [hsub P P]
    ring
  · intro I J
    rw [hsub I I, hsub J J, hsub I J]
    ring

/-- **Prime-to-`lam` Square Corollary (`prime_to_lam_part_is_sq`)**:
    If `D = d * u ^ 2` with `0 < d`, `d ∣ lam ^ r`, and we strip `lam`-smooth factors to write
    `D = c * b` with `0 < c`, `0 < b`, every prime dividing `c.natAbs` dividing `lam`, and
    `IsCoprime b lam`, then `b` is an exact integer square (`∃ v : ℤ, b = v ^ 2`). -/
theorem prime_to_lam_part_is_sq {D d u lam c b : ℤ} {r : ℕ}
    (hd_pos : 0 < d) (hd_dvd : d ∣ lam ^ r) (hD : D = d * u ^ 2)
    (hc_pos : 0 < c) (hb_pos : 0 < b) (hcb : D = c * b)
    (hc_smooth : ∀ p : ℕ, Nat.Prime p → p ∣ c.natAbs → (p : ℤ) ∣ lam)
    (hb_cop : IsCoprime b lam) :
    ∃ v : ℤ, b = v ^ 2 := by
  have hb_nat_pos : 0 < b.natAbs := Int.natAbs_pos.mpr (ne_of_gt hb_pos)
  have hu_ne : u.natAbs ≠ 0 := by
    intro hu0
    have : u = 0 := Int.natAbs_eq_zero.mp hu0
    have : D = 0 := by rw [hD, this]; ring
    nlinarith
  have hd_nat_pos : 0 < d.natAbs := Int.natAbs_pos.mpr (ne_of_gt hd_pos)
  have hc_nat_pos : 0 < c.natAbs := Int.natAbs_pos.mpr (ne_of_gt hc_pos)
  have heq_nat : c.natAbs * b.natAbs = d.natAbs * (u.natAbs * u.natAbs) := by
    have h1 : (c * b).natAbs = (d * u ^ 2).natAbs := by rw [← hcb, hD]
    simpa [Int.natAbs_mul, sq] using h1
  have heven : ∀ p : ℕ, Nat.Prime p → Even (b.natAbs.factorization p) := by
    intro p hp
    by_cases hplam : (p : ℤ) ∣ lam
    · have hp_not_b : ¬ (p ∣ b.natAbs) := by
        intro hpb
        have hpb_int : (p : ℤ) ∣ b := Int.natCast_dvd.mpr hpb
        have hp_dvd_one : (p : ℤ) ∣ 1 := by
          rcases hb_cop with ⟨x, y, hxy⟩
          rw [← hxy]
          exact dvd_add (dvd_mul_of_dvd_right hpb_int x) (dvd_mul_of_dvd_right hplam y)
        have : p ∣ 1 := Int.natCast_dvd_natCast.mp hp_dvd_one
        exact hp.not_dvd_one this
      rw [Nat.factorization_eq_zero_of_not_dvd hp_not_b]
      exact ⟨0, rfl⟩
    · have hp_not_c : ¬ (p ∣ c.natAbs) := fun hpc => hplam (hc_smooth p hp hpc)
      have hp_not_d : ¬ (p ∣ d.natAbs) := by
        intro hpd
        have hpd_int : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
        have hplam_r : (p : ℤ) ∣ lam ^ r := dvd_trans hpd_int hd_dvd
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        exact hplam (hp_int.dvd_of_dvd_pow hplam_r)
      have hfac := congrArg (fun n => n.factorization p) heq_nat
      rw [Nat.factorization_mul (ne_of_gt hc_nat_pos) (ne_of_gt hb_nat_pos),
          Nat.factorization_mul (ne_of_gt hd_nat_pos) (mul_ne_zero hu_ne hu_ne),
          Nat.factorization_mul hu_ne hu_ne] at hfac
      simp only [Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp_not_c,
        Nat.factorization_eq_zero_of_not_dvd hp_not_d, zero_add] at hfac
      exact ⟨u.natAbs.factorization p, hfac⟩
  let v : ℕ := b.natAbs.factorization.prod (fun p k => p ^ (k / 2))
  have hv_sq : v * v = b.natAbs := by
    have hprod := Nat.prod_factorization_pow_eq_self (ne_of_gt hb_nat_pos)
    calc v * v = b.natAbs.factorization.prod (fun p k => p ^ (k / 2) * p ^ (k / 2)) := by
          simp only [v, Finsupp.prod, Finset.prod_mul_distrib]
      _ = b.natAbs.factorization.prod (fun p k => p ^ k) := by
          apply Finset.prod_congr rfl
          intro p hp_mem
          dsimp only
          have hp : Nat.Prime p := by
            have hmem' : p ∈ b.natAbs.primeFactors := by simpa [Nat.support_factorization] using hp_mem
            exact Nat.prime_of_mem_primeFactors hmem'
          rw [← pow_add]
          rcases heven p hp with ⟨m, hm⟩
          have h2 : b.natAbs.factorization p / 2 + b.natAbs.factorization p / 2 =
              b.natAbs.factorization p := by omega
          rw [h2]
      _ = b.natAbs := hprod
  refine ⟨(v : ℤ), ?_⟩
  have hcast : (b.natAbs : ℤ) = (v : ℤ) ^ 2 := by
    have := congrArg (Nat.cast (R := ℤ)) hv_sq.symm
    simpa [sq] using this
  have hb_eq : b = (b.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hb_pos)).symm
  rw [hb_eq, hcast]

end Corank0

/-! ## Part 2. General `r × r` Matrix Sylvester `2 × 2` (and `1 × 1`) Border Identities -/

section Sylvester

variable {r : ℕ}

/-- General `1 × 1` border determinant identity over `ℤ`:
    for `A : Matrix (Fin r) (Fin r) ℤ` with `det(A) ≠ 0`,
    `det([[A, c], [cᵀ, δ]]) = det(A) * δ - c ⬝ᵥ (adj(A) *ᵥ c)`. -/
theorem border1_det (A : Matrix (Fin r) (Fin r) ℤ) (hD : A.det ≠ 0)
    (c : Fin r → ℤ) (δ : ℤ) :
    let C : Matrix (Fin r) (Fin 1) ℤ := Matrix.of fun i _ => c i
    let R : Matrix (Fin 1) (Fin r) ℤ := Matrix.of fun _ j => c j
    let E : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => δ
    (fromBlocks A C R E).det = A.det * δ - c ⬝ᵥ (A.adjugate *ᵥ c) := by
  intro C R E
  let L : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℤ :=
    fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 (-(R * A.adjugate)) (A.det • 1)
  have hmul : L * fromBlocks A C R E =
      fromBlocks A C 0 (A.det • E - R * A.adjugate * C) := by
    rw [fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, neg_add_cancel]
    · simp [sub_eq_add_neg, add_comm, Matrix.mul_assoc]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, pow_one] at hdet
  have hS : (A.det • E - R * A.adjugate * C).det = A.det * δ - c ⬝ᵥ (A.adjugate *ᵥ c) := by
    rw [Matrix.det_fin_one]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
      E, R, C, Matrix.of_apply, dotProduct, mulVec]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hS] at hdet
  exact mul_left_cancel₀ hD hdet

/-- General `r × r` matrix Sylvester `2 × 2` border determinant identity over `ℤ`:
    for symmetric `A : Matrix (Fin r) (Fin r) ℤ` with `D = det(A) ≠ 0`, `c1 c2 : Fin r → ℤ`,
    and `δ1 δ2 μ : ℤ`:
      `D * det([[A, [c1|c2]], [[c1|c2]ᵀ, [[δ1, μ], [μ, δ2]]]]) = Δ₁ * Δ₂ - β ^ 2`,
    where `Δ₁ = D δ₁ - c₁ᵀ adj(A) c₁`, `Δ₂ = D δ₂ - c₂ᵀ adj(A) c₂`,
    and `β = D μ - c₂ᵀ adj(A) c₁`. -/
theorem sylvester_border2_det (A : Matrix (Fin r) (Fin r) ℤ) (hAsym : Aᵀ = A) (hD : A.det ≠ 0)
    (c1 c2 : Fin r → ℤ) (δ1 δ2 μ : ℤ) :
    let C : Matrix (Fin r) (Fin 2) ℤ := Matrix.of fun i j => if j = 0 then c1 i else c2 i
    let E : Matrix (Fin 2) (Fin 2) ℤ := !![δ1, μ; μ, δ2]
    let Δ1 : ℤ := A.det * δ1 - c1 ⬝ᵥ (A.adjugate *ᵥ c1)
    let Δ2 : ℤ := A.det * δ2 - c2 ⬝ᵥ (A.adjugate *ᵥ c2)
    let β : ℤ := A.det * μ - c2 ⬝ᵥ (A.adjugate *ᵥ c1)
    A.det * (fromBlocks A C Cᵀ E).det = Δ1 * Δ2 - β ^ 2 := by
  intro C E Δ1 Δ2 β
  let L : Matrix (Fin r ⊕ Fin 2) (Fin r ⊕ Fin 2) ℤ :=
    fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 (-(Cᵀ * A.adjugate)) (A.det • 1)
  have hmul : L * fromBlocks A C Cᵀ E =
      fromBlocks A C 0 (A.det • E - Cᵀ * A.adjugate * C) := by
    rw [fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, neg_add_cancel]
    · simp [sub_eq_add_neg, add_comm, Matrix.mul_assoc]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hdet
  have hadj_sym : A.adjugateᵀ = A.adjugate := by
    have h1 := Matrix.adjugate_transpose A
    rw [hAsym] at h1
    exact h1
  have hquad : ∀ (a b : Fin 2),
      (Cᵀ * A.adjugate * C) a b =
        (fun i => C i a) ⬝ᵥ (A.adjugate *ᵥ (fun j => C j b)) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS00 : (A.det • E - Cᵀ * A.adjugate * C) 0 0 = Δ1 := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hquad 0 0, E, C, Δ1]
    simp
  have hS11 : (A.det • E - Cᵀ * A.adjugate * C) 1 1 = Δ2 := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hquad 1 1, E, C, Δ2]
    simp
  have hS10 : (A.det • E - Cᵀ * A.adjugate * C) 1 0 = β := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hquad 1 0, E, C, β]
    simp
  have hS01 : (A.det • E - Cᵀ * A.adjugate * C) 0 1 = β := by
    have hsym_q : c1 ⬝ᵥ (A.adjugate *ᵥ c2) = c2 ⬝ᵥ (A.adjugate *ᵥ c1) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hadj_sym, dotProduct_comm]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hquad 0 1, E, C, β]
    simp [hsym_q]
  have hdetS : (A.det • E - Cᵀ * A.adjugate * C).det = Δ1 * Δ2 - β ^ 2 := by
    rw [Matrix.det_fin_two, hS00, hS11, hS01, hS10]
    ring
  rw [hdetS, sq] at hdet
  have hdet' : A.det * (A.det * (fromBlocks A C Cᵀ E).det) = A.det * (Δ1 * Δ2 - β ^ 2) := by
    linarith [hdet]
  exact mul_left_cancel₀ hD hdet'

/-- Sylvester `2 × 2` border identity phrased directly on a principal submatrix
    `M.submatrix (Sum.elim P ![x, y]) (Sum.elim P ![x, y])` of a symmetric matrix `M`. -/
theorem sylvester_border2_submatrix {ι : Type*} (M : Matrix ι ι ℤ) (hMsym : Mᵀ = M)
    (P : Fin r → ι) (x y : ι) (hD : (M.submatrix P P).det ≠ 0) :
    let A : Matrix (Fin r) (Fin r) ℤ := M.submatrix P P
    let cx : Fin r → ℤ := fun i => M (P i) x
    let cy : Fin r → ℤ := fun i => M (P i) y
    let Δx : ℤ := A.det * M x x - cx ⬝ᵥ (A.adjugate *ᵥ cx)
    let Δy : ℤ := A.det * M y y - cy ⬝ᵥ (A.adjugate *ᵥ cy)
    let β : ℤ := A.det * M x y - cy ⬝ᵥ (A.adjugate *ᵥ cx)
    A.det * (M.submatrix (Sum.elim P ![x, y]) (Sum.elim P ![x, y])).det = Δx * Δy - β ^ 2 := by
  intro A cx cy Δx Δy β
  have hMsym_at : ∀ u v, M u v = M v u := fun u v => by
    have h := congrFun (congrFun hMsym v) u
    simpa [Matrix.transpose_apply] using h
  have hAsym : Aᵀ = A := by
    ext i j
    simp only [A, Matrix.submatrix_apply, Matrix.transpose_apply]
    exact hMsym_at (P j) (P i)
  have hMsub : M.submatrix (Sum.elim P ![x, y]) (Sum.elim P ![x, y]) =
      fromBlocks A (Matrix.of fun i j => if j = 0 then cx i else cy i)
        (Matrix.of fun i j => if j = 0 then cx i else cy i)ᵀ
        !![M x x, M x y; M x y, M y y] := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j => simp [A, Matrix.submatrix_apply, fromBlocks_apply₁₁]
      | inr j =>
        fin_cases j <;> simp [cx, cy, Matrix.submatrix_apply, fromBlocks_apply₁₂]
    | inr i =>
      cases b with
      | inl j =>
        fin_cases i
        · simp only [cx, Matrix.submatrix_apply, fromBlocks_apply₂₁, Matrix.transpose_apply,
            Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
          exact hMsym_at x (P j)
        · simp only [cy, Matrix.submatrix_apply, fromBlocks_apply₂₁, Matrix.transpose_apply,
            Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
          exact hMsym_at y (P j)
      | inr j =>
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.submatrix_apply, fromBlocks_apply₂₂, hMsym_at y x]
  rw [hMsub]
  exact sylvester_border2_det A hAsym hD cx cy (M x x) (M y y) (M x y)

/-- **Combined Theorem 1 + Theorem 2 (`sylvester_corank0_sq`)**:
    For symmetric `M : Matrix ι ι ℤ` with `M * M = lam • M`, `lam > 0`, and `M.trace = (r + 2) * lam`,
    at any `r`-pivot `P` with `D = det(M_{P,P}) > 0` and any pair `x, y : ι`:
    letting `N = Δ_x * Δ_y - β²`, there exist `d > 0` (`d ∣ lam ^ (r + 2)`) and `u : ℤ` such that
      `N = D * (d * u ^ 2)`, hence `0 ≤ N` and `D ∣ N` and `N / D = d * u ^ 2`. -/
theorem sylvester_corank0_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (lam : ℤ) (r : ℕ)
    (hMsym : Mᵀ = M) (hMsq : M * M = lam • M) (hlam : 0 < lam)
    (htr : M.trace = ((r + 2 : ℕ) : ℤ) * lam)
    (P : Fin r → ι) (x y : ι) (hD : 0 < (M.submatrix P P).det) :
    let A : Matrix (Fin r) (Fin r) ℤ := M.submatrix P P
    let cx : Fin r → ℤ := fun i => M (P i) x
    let cy : Fin r → ℤ := fun i => M (P i) y
    let Δx : ℤ := A.det * M x x - cx ⬝ᵥ (A.adjugate *ᵥ cx)
    let Δy : ℤ := A.det * M y y - cy ⬝ᵥ (A.adjugate *ᵥ cy)
    let β : ℤ := A.det * M x y - cy ⬝ᵥ (A.adjugate *ᵥ cx)
    ∃ d u : ℤ, 0 < d ∧ d ∣ lam ^ (r + 2) ∧
      Δx * Δy - β ^ 2 = A.det * (d * u ^ 2) ∧
      0 ≤ Δx * Δy - β ^ 2 ∧
      (A.det ∣ Δx * Δy - β ^ 2) := by
  intro A cx cy Δx Δy β
  obtain ⟨U, W, _, _, hWpos, _, hWdvd, _, hPsq, _⟩ :=
    scaled_idem_factor M lam (r + 2) hMsym hMsq hlam htr
  let e : Fin (r + 2) ≃ Fin r ⊕ Fin 2 := finSumFinEquiv.symm
  let Q : Fin (r + 2) → ι := Sum.elim P ![x, y] ∘ e
  have hsub_eq : (M.submatrix Q Q).det =
      (M.submatrix (Sum.elim P ![x, y]) (Sum.elim P ![x, y])).det := by
    have h1 : M.submatrix Q Q =
        (M.submatrix (Sum.elim P ![x, y]) (Sum.elim P ![x, y])).submatrix e e := rfl
    rw [h1, Matrix.det_submatrix_equiv_self]
  have hsylv := sylvester_border2_submatrix M hMsym P x y (ne_of_gt hD)
  rw [← hsub_eq, hPsq Q] at hsylv
  refine ⟨W.det, (U.submatrix Q id).det, hWpos, hWdvd, hsylv.symm, ?_, ?_⟩
  · rw [← hsylv]
    exact mul_nonneg (le_of_lt hD) (mul_nonneg (le_of_lt hWpos) (sq_nonneg _))
  · exact ⟨W.det * ((U.submatrix Q id).det) ^ 2, hsylv.symm⟩

end Sylvester

/-! ## Part 3. Direct Bridge to `Matrix99.Z2Quotient.QuotientSystem Q S` -/

section QuotientBridge

private lemma sumFin_eq_finset {n : ℕ} (f : Fin n → ℕ) :
    ConwayOrbit.sumFin f = ∑ i : Fin n, f i := by
  unfold ConwayOrbit.sumFin
  rw [Fin.sum_univ_def]

/-- Incidence matrix `E : Matrix (Fin 7) (Fin 42) ℤ`. -/
def EMat : Matrix (Fin 7) (Fin 42) ℤ := Matrix.of fun v o => (E v o : ℤ)

/-- All-ones `42 × 42` matrix `J`. -/
def JMat : Matrix (Fin 42) (Fin 42) ℤ := Matrix.of fun _ _ => 1

/-- All-ones `7 × 42` matrix `J_{7,42}`. -/
def J742 : Matrix (Fin 7) (Fin 42) ℤ := Matrix.of fun _ _ => 1

/-- `Mq = Eᵀ E` as a `42 × 42` integer matrix. -/
def MqMat : Matrix (Fin 42) (Fin 42) ℤ := Matrix.of fun o o' => (Mq o o' : ℤ)

/-- `G = gᵀ g` as a `42 × 42` integer matrix. -/
def GMat : Matrix (Fin 42) (Fin 42) ℤ := Matrix.of fun o o' => G o o'

/-- `Q` as a `42 × 42` integer matrix. -/
def QMat (Q : Fin 42 → Fin 42 → ℕ) : Matrix (Fin 42) (Fin 42) ℤ :=
  Matrix.of fun o o' => (Q o o' : ℤ)

/-- `S` as a `42 × 42` integer matrix. -/
def SMat (S : Fin 42 → Fin 42 → ℤ) : Matrix (Fin 42) (Fin 42) ℤ := Matrix.of S

/-- The four scaled-idempotent quotient projectors at `m = 7`:
    `M_sQ` (λ=14, r=15), `M_sS` (λ=28, r=15), `M_rS` (λ=21, r=20), `M_rQ` (λ=105, r=20). -/
def M_sQ (Q : Fin 42 → Fin 42 → ℕ) : Matrix (Fin 42) (Fin 42) ℤ :=
  (6 : ℤ) • (1 : Matrix (Fin 42) (Fin 42) ℤ) + JMat - MqMat - (2 : ℤ) • QMat Q

def M_sS (S : Fin 42 → Fin 42 → ℤ) : Matrix (Fin 42) (Fin 42) ℤ :=
  (12 : ℤ) • (1 : Matrix (Fin 42) (Fin 42) ℤ) - GMat - (4 : ℤ) • SMat S

def M_rS (S : Fin 42 → Fin 42 → ℤ) : Matrix (Fin 42) (Fin 42) ℤ :=
  (12 : ℤ) • (1 : Matrix (Fin 42) (Fin 42) ℤ) - GMat + (3 : ℤ) • SMat S

def M_rQ (Q : Fin 42 → Fin 42 → ℕ) : Matrix (Fin 42) (Fin 42) ℤ :=
  (60 : ℤ) • (1 : Matrix (Fin 42) (Fin 42) ℤ) - (4 : ℤ) • JMat - (3 : ℤ) • MqMat + (15 : ℤ) • QMat Q

-- Fixed combinatorial identities for `E`, `Mq`, `G`, `J`:

private lemma E_row_sum : ∀ v : Fin 7, ∑ o : Fin 42, (E v o : ℤ) = 12 := by decide +kernel
private lemma E_col_sum : ∀ o : Fin 42, ∑ v : Fin 7, (E v o : ℤ) = 2 := by decide +kernel
private lemma E_mul_E_transpose :
    ∀ u v : Fin 7, ∑ o : Fin 42, (E u o : ℤ) * (E v o : ℤ) = (if u = v then 10 else 0) + 2 := by
  decide +kernel
private lemma Mq_eq_ET_E (o o' : Fin 42) :
    (Mq o o' : ℤ) = ∑ v : Fin 7, (E v o : ℤ) * (E v o' : ℤ) := by
  change (ConwayOrbit.sumFin (fun v : Fin 7 => E v o * E v o') : ℤ) = _
  rw [sumFin_eq_finset]
  push_cast
  rfl
private lemma Mq_diag_two : ∀ o : Fin 42, (Mq o o : ℤ) = 2 := by decide +kernel
private lemma Mq_symm_entry (o o' : Fin 42) : (Mq o o' : ℤ) = (Mq o' o : ℤ) := by
  rw [Mq_eq_ET_E, Mq_eq_ET_E]
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _
private lemma Mq_mate_two : ∀ o : Fin 42, Mq o (mate o) = 2 := by decide +kernel
private lemma G_mate_zero : ∀ o : Fin 42, G o (mate o) = 0 := by decide +kernel
private lemma mate_ne' : ∀ o : Fin 42, o ≠ mate o := by decide +kernel

lemma MqMat_eq : MqMat = EMatᵀ * EMat := by
  ext o o'
  simp [MqMat, EMat, Matrix.mul_apply, Matrix.transpose_apply, Mq_eq_ET_E]

lemma MqMat_symm : MqMatᵀ = MqMat := by
  ext o o'
  simp only [MqMat, Matrix.transpose_apply, Matrix.of_apply]
  exact Mq_symm_entry o' o

lemma JMat_symm : JMatᵀ = JMat := by ext o o'; rfl

lemma JMat_mul_JMat : JMat * JMat = (42 : ℤ) • JMat := by
  ext o o'; simp [JMat, Matrix.mul_apply]

lemma EMat_mul_JMat : EMat * JMat = (12 : ℤ) • J742 := by
  ext v o
  simp [EMat, JMat, J742, Matrix.mul_apply, E_row_sum v]

lemma EMat_transpose_mul_J742 : EMatᵀ * J742 = (2 : ℤ) • JMat := by
  ext o o'
  simp [EMat, J742, JMat, Matrix.mul_apply, E_col_sum o]

lemma EMat_mul_MqMat : EMat * MqMat = (10 : ℤ) • EMat + (4 : ℤ) • J742 := by
  ext v o
  rw [MqMat_eq, ← Matrix.mul_assoc]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, EMat, J742,
    Matrix.of_apply, Matrix.transpose_apply]
  have h1 : ∑ u : Fin 7, (∑ w : Fin 42, (E v w : ℤ) * (E u w : ℤ)) * (E u o : ℤ) =
      ∑ u : Fin 7, ((if v = u then (10 : ℤ) else 0) + 2) * (E u o : ℤ) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [E_mul_E_transpose v u]
  rw [h1]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, E_col_sum o]
  ring

lemma MqMat_mul_JMat : MqMat * JMat = (24 : ℤ) • JMat := by
  calc MqMat * JMat = EMatᵀ * (EMat * JMat) := by rw [MqMat_eq, Matrix.mul_assoc]
    _ = EMatᵀ * ((12 : ℤ) • J742) := by rw [EMat_mul_JMat]
    _ = (12 : ℤ) • (EMatᵀ * J742) := by rw [Matrix.mul_smul]
    _ = (12 : ℤ) • ((2 : ℤ) • JMat) := by rw [EMat_transpose_mul_J742]
    _ = (24 : ℤ) • JMat := by rw [smul_smul]; norm_num

lemma JMat_mul_MqMat : JMat * MqMat = (24 : ℤ) • JMat := by
  have h := congrArg Matrix.transpose MqMat_mul_JMat
  rw [Matrix.transpose_mul, Matrix.transpose_smul, JMat_symm, MqMat_symm] at h
  exact h

lemma MqMat_mul_MqMat : MqMat * MqMat = (10 : ℤ) • MqMat + (8 : ℤ) • JMat := by
  calc MqMat * MqMat = EMatᵀ * (EMat * MqMat) := by rw [MqMat_eq, Matrix.mul_assoc]
    _ = EMatᵀ * ((10 : ℤ) • EMat + (4 : ℤ) • J742) := by rw [EMat_mul_MqMat]
    _ = (10 : ℤ) • (EMatᵀ * EMat) + (4 : ℤ) • (EMatᵀ * J742) := by
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    _ = (10 : ℤ) • MqMat + (4 : ℤ) • ((2 : ℤ) • JMat) := by
        rw [← MqMat_eq, EMat_transpose_mul_J742]
    _ = (10 : ℤ) • MqMat + (8 : ℤ) • JMat := by rw [smul_smul]; norm_num

lemma GMat_eq : GMat = Order2Frame.gMatᵀ * Order2Frame.gMat := by
  ext o o'
  rw [Order2Frame.gMat_transpose_mul]
  rfl

lemma GMat_symm : GMatᵀ = GMat := by
  rw [GMat_eq, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma GMat_mul_GMat : GMat * GMat = (12 : ℤ) • GMat := by
  calc GMat * GMat
      = Order2Frame.gMatᵀ * (Order2Frame.gMat * Order2Frame.gMatᵀ) * Order2Frame.gMat := by
        simp only [GMat_eq, Matrix.mul_assoc]
    _ = Order2Frame.gMatᵀ * ((12 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)) * Order2Frame.gMat := by
        rw [Order2Frame.gMat_mul_transpose]
    _ = (12 : ℤ) • (Order2Frame.gMatᵀ * Order2Frame.gMat) := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    _ = (12 : ℤ) • GMat := by rw [GMat_eq]

-- System identities for `QMat` and `SMat` from `QuotientSystem Q S`:

lemma QMat_symm {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : (QMat Q)ᵀ = QMat Q := by
  ext o o'
  simp [QMat, sys_Qsym h o' o]

lemma QMat_mul_JMat {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : QMat Q * JMat = (12 : ℤ) • JMat := by
  ext o o'
  simp only [QMat, JMat, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, mul_one,
    smul_eq_mul]
  have hr := sys_row h o
  rw [sumFin_eq_finset] at hr
  exact_mod_cast hr

lemma JMat_mul_QMat {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : JMat * QMat Q = (12 : ℤ) • JMat := by
  have ht := congrArg Matrix.transpose (QMat_mul_JMat h)
  rw [Matrix.transpose_mul, Matrix.transpose_smul, JMat_symm, QMat_symm h] at ht
  exact ht

lemma EMat_mul_QMat {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : EMat * QMat Q = (4 : ℤ) • J742 - (2 : ℤ) • EMat := by
  ext v o
  simp only [EMat, QMat, J742, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_one]
  have hue := sys_Ue h o v
  rw [sumFin_eq_finset] at hue
  have hsym : ∑ w : Fin 42, (E v w : ℤ) * (Q w o : ℤ) =
      ∑ w : Fin 42, (E v w : ℤ) * (Q o w : ℤ) :=
    Finset.sum_congr rfl fun w _ => by rw [sys_Qsym h w o]
  rw [hsym]
  have hue_z : (∑ w : Fin 42, (E v w : ℤ) * (Q o w : ℤ)) + 2 * (E v o : ℤ) = 4 := by
    exact_mod_cast hue
  linarith

lemma MqMat_mul_QMat {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : MqMat * QMat Q = (8 : ℤ) • JMat - (2 : ℤ) • MqMat := by
  calc MqMat * QMat Q = EMatᵀ * (EMat * QMat Q) := by rw [MqMat_eq, Matrix.mul_assoc]
    _ = EMatᵀ * ((4 : ℤ) • J742 - (2 : ℤ) • EMat) := by rw [EMat_mul_QMat h]
    _ = (4 : ℤ) • (EMatᵀ * J742) - (2 : ℤ) • (EMatᵀ * EMat) := by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
    _ = (4 : ℤ) • ((2 : ℤ) • JMat) - (2 : ℤ) • MqMat := by
        rw [EMat_transpose_mul_J742, ← MqMat_eq]
    _ = (8 : ℤ) • JMat - (2 : ℤ) • MqMat := by rw [smul_smul]; norm_num

lemma QMat_mul_MqMat {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : QMat Q * MqMat = (8 : ℤ) • JMat - (2 : ℤ) • MqMat := by
  have ht := congrArg Matrix.transpose (MqMat_mul_QMat h)
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      MqMat_symm, QMat_symm h, JMat_symm] at ht
  exact ht

lemma QMat_sq {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) :
    QMat Q * QMat Q = (12 : ℤ) • 1 + (4 : ℤ) • JMat - MqMat - QMat Q := by
  ext o o'
  simp only [QMat, JMat, MqMat, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  have hu := sys_U h o o'
  rw [sumFin_eq_finset] at hu
  have hu_z : (∑ w : Fin 42, (Q o w : ℤ) * (Q w o' : ℤ)) + (Q o o' : ℤ) + (Mq o o' : ℤ) =
      (if o = o' then (12 : ℤ) else 0) + 4 := by
    exact_mod_cast hu
  split_ifs at hu_z ⊢ <;> linarith

lemma SMat_mul_GMat {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : SMat S * GMat = 0 := by
  calc SMat S * GMat = (Order2Frame.SMat S * Order2Frame.gMatᵀ) * Order2Frame.gMat := by
        simp only [SMat, Order2Frame.SMat, GMat_eq, Matrix.mul_assoc]
    _ = (0 : Matrix (Fin 42) (Fin 7) ℤ) * Order2Frame.gMat := by
        rw [Order2Frame.SMat_mul_gMat_transpose h]
    _ = 0 := Matrix.zero_mul _

lemma GMat_mul_SMat {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : GMat * SMat S = 0 := by
  have ht := congrArg Matrix.transpose (SMat_mul_GMat h)
  have hSs : (SMat S)ᵀ = SMat S := Order2Frame.SMat_symm h
  rw [Matrix.transpose_mul, Matrix.transpose_zero, GMat_symm, hSs] at ht
  exact ht

lemma SMat_sq' {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : SMat S * SMat S = (12 : ℤ) • 1 - GMat - SMat S := by
  have h1 := Order2Frame.SMat_sq h
  change SMat S * SMat S + SMat S = (12 : ℤ) • 1 - GMat at h1
  exact eq_sub_of_add_eq h1

-- Symmetry, scaled-idempotence, and trace for all four projectors:

theorem M_sQ_symm {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : (M_sQ Q)ᵀ = M_sQ Q := by
  unfold M_sQ
  rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
      JMat_symm, MqMat_symm, QMat_symm h]

theorem M_sQ_sq {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : M_sQ Q * M_sQ Q = (14 : ℤ) • M_sQ Q := by
  unfold M_sQ
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    JMat_mul_JMat, JMat_mul_MqMat, MqMat_mul_JMat, MqMat_mul_MqMat,
    QMat_mul_JMat h, JMat_mul_QMat h, QMat_mul_MqMat h, MqMat_mul_QMat h, QMat_sq h]
  module

theorem M_sQ_trace {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : (M_sQ Q).trace = (15 : ℕ) * (14 : ℤ) := by
  simp only [Matrix.trace, Matrix.diag, M_sQ, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, JMat, MqMat, QMat, Matrix.of_apply, smul_eq_mul,
    mul_one, Mq_diag_two, sys_Qdiag h, Nat.cast_zero, mul_zero, sub_zero]
  norm_num

theorem M_sS_symm {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : (M_sS S)ᵀ = M_sS S := by
  have hSs : (SMat S)ᵀ = SMat S := Order2Frame.SMat_symm h
  unfold M_sS
  rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, GMat_symm, hSs]

theorem M_sS_sq {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : M_sS S * M_sS S = (28 : ℤ) • M_sS S := by
  unfold M_sS
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, GMat_mul_GMat, GMat_mul_SMat h, SMat_mul_GMat h, SMat_sq' h]
  module

theorem M_sS_trace {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : (M_sS S).trace = (15 : ℕ) * (28 : ℤ) := by
  simp only [Matrix.trace, Matrix.diag, M_sS, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, GMat, SMat, Matrix.of_apply, smul_eq_mul, mul_one,
    G_diag, S_diag_zero h, mul_zero, sub_zero]
  norm_num

theorem M_rS_symm {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : (M_rS S)ᵀ = M_rS S := by
  have hSs : (SMat S)ᵀ = SMat S := Order2Frame.SMat_symm h
  unfold M_rS
  rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, GMat_symm, hSs]

theorem M_rS_sq {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : M_rS S * M_rS S = (21 : ℤ) • M_rS S := by
  unfold M_rS
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    GMat_mul_GMat, GMat_mul_SMat h, SMat_mul_GMat h, SMat_sq' h]
  module

theorem M_rS_trace {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : (M_rS S).trace = (20 : ℕ) * (21 : ℤ) := by
  simp only [Matrix.trace, Matrix.diag, M_rS, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, GMat, SMat, Matrix.of_apply, smul_eq_mul, mul_one,
    G_diag, S_diag_zero h, mul_zero, add_zero]
  norm_num

theorem M_rQ_symm {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : (M_rQ Q)ᵀ = M_rQ Q := by
  unfold M_rQ
  rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, JMat_symm, MqMat_symm, QMat_symm h]

theorem M_rQ_sq {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : M_rQ Q * M_rQ Q = (105 : ℤ) • M_rQ Q := by
  unfold M_rQ
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    JMat_mul_JMat, JMat_mul_MqMat, MqMat_mul_JMat, MqMat_mul_MqMat,
    QMat_mul_JMat h, JMat_mul_QMat h, QMat_mul_MqMat h, MqMat_mul_QMat h, QMat_sq h]
  module

theorem M_rQ_trace {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : (M_rQ Q).trace = (20 : ℕ) * (105 : ℤ) := by
  simp only [Matrix.trace, Matrix.diag, M_rQ, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, JMat, MqMat, QMat, Matrix.of_apply, smul_eq_mul,
    mul_one, Mq_diag_two, sys_Qdiag h, Nat.cast_zero, mul_zero, add_zero]
  norm_num

/-! ## Part 4. Instantiated `Corank0_Sq` and `Sylvester2_Mate` on `QuotientSystem Q S` -/

/-- **Theorem 1 (`Corank0_Sq`) on `M_sQ`** (`λ = 14`, `r = 15`) for any `QuotientSystem Q S`. -/
theorem corank0_sq_M_sQ {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) :
    ∃ d : ℤ, 0 < d ∧ (d ∣ (14 : ℤ) ^ 15) ∧
      (∀ P : Fin 15 → Fin 42, ∃ u : ℤ, ((M_sQ Q).submatrix P P).det = d * u ^ 2) ∧
      (∀ I J : Fin 15 → Fin 42,
        ((M_sQ Q).submatrix I I).det * ((M_sQ Q).submatrix J J).det =
          (((M_sQ Q).submatrix I J).det) ^ 2) := by
  obtain ⟨U, W, _, _, hWpos, _, hWdvd, _, hPsq, hcross⟩ :=
    scaled_idem_factor (M_sQ Q) 14 15 (M_sQ_symm h) (M_sQ_sq h) (by decide) (M_sQ_trace h)
  exact ⟨W.det, hWpos, hWdvd, fun P => ⟨(U.submatrix P id).det, hPsq P⟩, hcross⟩

/-- **Theorem 1 (`Corank0_Sq`) on `M_sS`** (`λ = 28`, `r = 15`) for any `QuotientSystem Q S`. -/
theorem corank0_sq_M_sS {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) :
    ∃ d : ℤ, 0 < d ∧ (d ∣ (28 : ℤ) ^ 15) ∧
      (∀ P : Fin 15 → Fin 42, ∃ u : ℤ, ((M_sS S).submatrix P P).det = d * u ^ 2) ∧
      (∀ I J : Fin 15 → Fin 42,
        ((M_sS S).submatrix I I).det * ((M_sS S).submatrix J J).det =
          (((M_sS S).submatrix I J).det) ^ 2) := by
  obtain ⟨U, W, _, _, hWpos, _, hWdvd, _, hPsq, hcross⟩ :=
    scaled_idem_factor (M_sS S) 28 15 (M_sS_symm h) (M_sS_sq h) (by decide) (M_sS_trace h)
  exact ⟨W.det, hWpos, hWdvd, fun P => ⟨(U.submatrix P id).det, hPsq P⟩, hcross⟩

/-- **Theorem 1 (`Corank0_Sq`) on `M_rS`** (`λ = 21`, `r = 20`) for any `QuotientSystem Q S`. -/
theorem corank0_sq_M_rS {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) :
    ∃ d : ℤ, 0 < d ∧ (d ∣ (21 : ℤ) ^ 20) ∧
      (∀ P : Fin 20 → Fin 42, ∃ u : ℤ, ((M_rS S).submatrix P P).det = d * u ^ 2) ∧
      (∀ I J : Fin 20 → Fin 42,
        ((M_rS S).submatrix I I).det * ((M_rS S).submatrix J J).det =
          (((M_rS S).submatrix I J).det) ^ 2) := by
  obtain ⟨U, W, _, _, hWpos, _, hWdvd, _, hPsq, hcross⟩ :=
    scaled_idem_factor (M_rS S) 21 20 (M_rS_symm h) (M_rS_sq h) (by decide) (M_rS_trace h)
  exact ⟨W.det, hWpos, hWdvd, fun P => ⟨(U.submatrix P id).det, hPsq P⟩, hcross⟩

/-- **Theorem 1 (`Corank0_Sq`) on `M_rQ`** (`λ = 105`, `r = 20`) for any `QuotientSystem Q S`. -/
theorem corank0_sq_M_rQ {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) :
    ∃ d : ℤ, 0 < d ∧ (d ∣ (105 : ℤ) ^ 20) ∧
      (∀ P : Fin 20 → Fin 42, ∃ u : ℤ, ((M_rQ Q).submatrix P P).det = d * u ^ 2) ∧
      (∀ I J : Fin 20 → Fin 42,
        ((M_rQ Q).submatrix I I).det * ((M_rQ Q).submatrix J J).det =
          (((M_rQ Q).submatrix I J).det) ^ 2) := by
  obtain ⟨U, W, _, _, hWpos, _, hWdvd, _, hPsq, hcross⟩ :=
    scaled_idem_factor (M_rQ Q) 105 20 (M_rQ_symm h) (M_rQ_sq h) (by decide) (M_rQ_trace h)
  exact ⟨W.det, hWpos, hWdvd, fun P => ⟨(U.submatrix P id).det, hPsq P⟩, hcross⟩

/-- Mate off-diagonal entry on `M_sQ` whenever `Q x (mate x) = 0`: `M_sQ x (mate x) = -1`. -/
theorem M_sQ_mate_entry {Q : Fin 42 → Fin 42 → ℕ}
    (x : Fin 42) (hq0 : Q x (mate x) = 0) :
    M_sQ Q x (mate x) = -1 := by
  simp only [M_sQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_ne (mate_ne' x), JMat, MqMat, QMat, Matrix.of_apply, smul_eq_mul,
    mul_zero, zero_add, Mq_mate_two x, hq0, Nat.cast_zero, sub_zero]
  norm_num

/-- Mate off-diagonal entry on `M_sS` whenever `Q x (mate x) = 0`: `M_sS x (mate x) = 0`. -/
theorem M_sS_mate_entry {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (x : Fin 42) (hq0 : Q x (mate x) = 0) :
    M_sS S x (mate x) = 0 := by
  have hs0 : S x (mate x) = 0 :=
    Matrix99.Z2BlockUnion3.S_zero_of_Q_ne_one h (by rw [hq0]; decide)
  simp only [M_sS, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (mate_ne' x),
    GMat, SMat, Matrix.of_apply, smul_eq_mul, mul_zero, G_mate_zero x, hs0, sub_zero]

/-- **Theorem 2 (`Sylvester2_Mate`) on `M_sQ`** (`r_P = 13`, `Q x (mate x) = 0`):
    at any 13-pivot `P` with `D = det(M_sQ|_{P,P}) > 0`, for `y = mate x` with `Q x y = 0`
    (`M_sQ x y = -1`, `M_sQ x x = M_sQ y y = 5`),
    `N := Δ_x * Δ_y - β²` satisfies `0 ≤ N`, `D ∣ N`, and `N = D * (d * u²)` with `0 < d ∣ 14^15`. -/
theorem sylvester2_mate_M_sQ {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42) (x : Fin 42) (hq0 : Q x (mate x) = 0)
    (hD : 0 < ((M_sQ Q).submatrix P P).det) :
    let A := (M_sQ Q).submatrix P P
    let cx : Fin 13 → ℤ := fun i => M_sQ Q (P i) x
    let cy : Fin 13 → ℤ := fun i => M_sQ Q (P i) (mate x)
    let Δx : ℤ := A.det * 5 - cx ⬝ᵥ (A.adjugate *ᵥ cx)
    let Δy : ℤ := A.det * 5 - cy ⬝ᵥ (A.adjugate *ᵥ cy)
    let β : ℤ := A.det * (-1) - cy ⬝ᵥ (A.adjugate *ᵥ cx)
    ∃ d u : ℤ, 0 < d ∧ (d ∣ (14 : ℤ) ^ 15) ∧
      Δx * Δy - β ^ 2 = A.det * (d * u ^ 2) ∧
      0 ≤ Δx * Δy - β ^ 2 ∧
      (A.det ∣ Δx * Δy - β ^ 2) := by
  have hdiag : ∀ z : Fin 42, M_sQ Q z z = 5 := fun z => by
    simp only [M_sQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      JMat, MqMat, QMat, Matrix.of_apply, smul_eq_mul, mul_one, Mq_diag_two z, sys_Qdiag h z,
      Nat.cast_zero, mul_zero, sub_zero]
    norm_num
  have hxy : M_sQ Q x (mate x) = -1 := M_sQ_mate_entry x hq0
  have hres := sylvester_corank0_sq (M_sQ Q) 14 13 (M_sQ_symm h) (M_sQ_sq h) (by decide)
    (M_sQ_trace h) P x (mate x) hD
  simpa only [hdiag x, hdiag (mate x), hxy] using hres

/-- **Theorem 2 (`Sylvester2_Mate`) on `M_sS`** (`r_P = 13`, `Q x (mate x) = 0`):
    at any 13-pivot `P` with `D = det(M_sS|_{P,P}) > 0`, for `y = mate x` with `Q x y = 0`
    (`M_sS x y = 0`, `M_sS x x = M_sS y y = 10`),
    `N := Δ_x * Δ_y - β²` satisfies `0 ≤ N`, `D ∣ N`, and `N = D * (d * u²)` with `0 < d ∣ 28^15`. -/
theorem sylvester2_mate_M_sS {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42) (x : Fin 42) (hq0 : Q x (mate x) = 0)
    (hD : 0 < ((M_sS S).submatrix P P).det) :
    let A := (M_sS S).submatrix P P
    let cx : Fin 13 → ℤ := fun i => M_sS S (P i) x
    let cy : Fin 13 → ℤ := fun i => M_sS S (P i) (mate x)
    let Δx : ℤ := A.det * 10 - cx ⬝ᵥ (A.adjugate *ᵥ cx)
    let Δy : ℤ := A.det * 10 - cy ⬝ᵥ (A.adjugate *ᵥ cy)
    let β : ℤ := -(cy ⬝ᵥ (A.adjugate *ᵥ cx))
    ∃ d u : ℤ, 0 < d ∧ (d ∣ (28 : ℤ) ^ 15) ∧
      Δx * Δy - β ^ 2 = A.det * (d * u ^ 2) ∧
      0 ≤ Δx * Δy - β ^ 2 ∧
      (A.det ∣ Δx * Δy - β ^ 2) := by
  have hdiag : ∀ z : Fin 42, M_sS S z z = 10 := fun z => by
    simp only [M_sS, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      GMat, SMat, Matrix.of_apply, smul_eq_mul, mul_one, G_diag z, S_diag_zero h z,
      mul_zero, sub_zero]
    norm_num
  have hxy : M_sS S x (mate x) = 0 := M_sS_mate_entry h x hq0
  have hres := sylvester_corank0_sq (M_sS S) 28 13 (M_sS_symm h) (M_sS_sq h) (by decide)
    (M_sS_trace h) P x (mate x) hD
  simpa only [hdiag x, hdiag (mate x), hxy, mul_zero, zero_sub] using hres

end QuotientBridge

end Corank0SqBridge
end ConwayLattice

#print axioms ConwayLattice.Corank0SqBridge.scaled_idem_factor
#print axioms ConwayLattice.Corank0SqBridge.prime_to_lam_part_is_sq
#print axioms ConwayLattice.Corank0SqBridge.border1_det
#print axioms ConwayLattice.Corank0SqBridge.sylvester_border2_det
#print axioms ConwayLattice.Corank0SqBridge.sylvester_border2_submatrix
#print axioms ConwayLattice.Corank0SqBridge.sylvester_corank0_sq
#print axioms ConwayLattice.Corank0SqBridge.M_sQ_sq
#print axioms ConwayLattice.Corank0SqBridge.M_sS_sq
#print axioms ConwayLattice.Corank0SqBridge.M_rS_sq
#print axioms ConwayLattice.Corank0SqBridge.M_rQ_sq
#print axioms ConwayLattice.Corank0SqBridge.corank0_sq_M_sQ
#print axioms ConwayLattice.Corank0SqBridge.corank0_sq_M_sS
#print axioms ConwayLattice.Corank0SqBridge.corank0_sq_M_rS
#print axioms ConwayLattice.Corank0SqBridge.corank0_sq_M_rQ
#print axioms ConwayLattice.Corank0SqBridge.sylvester2_mate_M_sQ
#print axioms ConwayLattice.Corank0SqBridge.sylvester2_mate_M_sS
