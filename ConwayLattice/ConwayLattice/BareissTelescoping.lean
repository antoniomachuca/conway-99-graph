/-
  Wave 6, Track 2, Layer 2A.

  * Bareiss / leading-principal-minor diagonalisation of a symmetric rational matrix.
  * The `p`-adic Hilbert symbol on `ℚ`, *defined* by Serre's explicit formula
    (A Course in Arithmetic, ch. III, Thm. 1), and its algebraic laws.
  * Telescoping of the Hasse invariant of `⟨D₀D₁, …, D_{n-1}D_n⟩`.

  NOT formalized: that the explicit formula equals the solvability symbol of `z² = a x² + b y²`
  over `ℚ_p`.  For `a = 0` or `b = 0` the value of `hilbertSym` is junk.
-/
import ConwayLattice.MsSHasse2Adic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

namespace ConwayLattice
namespace HilbertWitt

open Matrix ConwayLattice.MsSHasseW15

/-! ## 1. Generic congruence lemmas -/

lemma isCongr_refl {α : Type*} [Fintype α] [DecidableEq α] (F : Matrix α α ℚ) : IsCongr F F :=
  ⟨1, 1, Matrix.one_mul _, Matrix.one_mul _, by simp⟩

/-- Reindexing is a congruence. -/
lemma isCongr_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : Matrix α α ℚ) (e : β ≃ α) : IsCongr F (F.submatrix e e) := by
  refine ⟨(1 : Matrix α α ℚ).submatrix e id, (1 : Matrix α α ℚ).submatrix id e, ?_, ?_, ?_⟩
  · ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  · rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  · ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]

/-- Square scaling of a diagonal form. -/
lemma isCongr_diagonal_sq {α : Type*} [Fintype α] [DecidableEq α] (d c : α → ℚ)
    (hc : ∀ i, c i ≠ 0) : IsCongr (diagonal d) (diagonal fun i => c i ^ 2 * d i) := by
  refine ⟨diagonal c, diagonal fun i => (c i)⁻¹, ?_, ?_, ?_⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hc i)
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hc i)
  · rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; ring

/-- `IsCongr` in the `Qᵀ F Q = G`, `IsUnit Q.det` form. -/
lemma IsCongr.exists_transpose_mul {α : Type*} [Fintype α] [DecidableEq α]
    {F G : Matrix α α ℚ} (h : IsCongr F G) :
    ∃ Q : Matrix α α ℚ, IsUnit Q.det ∧ Qᵀ * F * Q = G := by
  obtain ⟨P, R, hPR, _, hP⟩ := h
  refine ⟨Pᵀ, ?_, by rwa [transpose_transpose]⟩
  rw [det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_iff_exists.mpr
    ⟨R, hPR, mul_eq_one_comm.mp hPR⟩)

/-! ## 2. Bareiss leading-principal-minor diagonalisation -/

/-- `D_k`: the leading principal minor of size `k` (junk `0` for `k > n`). -/
def leadingMinor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : ℚ :=
  if h : k ≤ n then (B.submatrix (Fin.castLE h) (Fin.castLE h)).det else 0

lemma leadingMinor_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : leadingMinor B 0 = 1 := by
  rw [leadingMinor, dif_pos (Nat.zero_le n), det_fin_zero]

lemma leadingMinor_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : leadingMinor B n = B.det := by
  rw [leadingMinor, dif_pos le_rfl]
  rfl

lemma leadingMinor_castSucc {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) {k : ℕ}
    (h : k ≤ n) : leadingMinor (B.submatrix Fin.castSucc Fin.castSucc) k = leadingMinor B k := by
  rw [leadingMinor, leadingMinor, dif_pos h, dif_pos (Nat.le_succ_of_le h)]
  rfl

/-- One bordering step: `B ≅ A ⊥ ⟨det B / det A⟩`. -/
private lemma schur_step {n : ℕ} (B : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℚ) (hB : Bᵀ = B)
    (hA : B.toBlocks₁₁.det ≠ 0) :
    ∃ L : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℚ,
      L * B * Lᵀ = fromBlocks B.toBlocks₁₁ 0 0
        (diagonal fun _ : Fin 1 => B.det / B.toBlocks₁₁.det) := by
  obtain ⟨A, hAdef⟩ : ∃ A, A = B.toBlocks₁₁ := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = B.toBlocks₁₂ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = B.toBlocks₂₂ := ⟨_, rfl⟩
  rw [← hAdef] at hA ⊢
  have hAs : Aᵀ = A := by
    ext i j
    rw [hAdef]
    exact congrFun (congrFun hB (Sum.inl i)) (Sum.inl j)
  have h21 : B.toBlocks₂₁ = cᵀ := by
    ext i j
    rw [hcdef]
    exact (congrFun (congrFun hB (Sum.inr i)) (Sum.inl j)).symm
  have hBb : B = fromBlocks A c cᵀ δ := by
    rw [← h21, hAdef, hcdef, hδ, fromBlocks_toBlocks]
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hAinv : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAs]
  let L : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℚ := fromBlocks 1 0 (-(cᵀ * A⁻¹)) 1
  let s : Matrix (Fin 1) (Fin 1) ℚ := δ - cᵀ * A⁻¹ * c
  have hL : L * B * Lᵀ = fromBlocks A 0 0 s := by
    have h1 : L * B = fromBlocks A c 0 s := by
      rw [hBb]
      simp only [L, s, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
        Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul A hAu, Matrix.mul_one,
        sub_eq_add_neg, add_comm, add_neg_cancel]
    rw [h1]
    simp only [L, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
      transpose_neg, transpose_mul, transpose_transpose, hAinv, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv A hAu,
      Matrix.one_mul, neg_add_cancel, neg_zero, zero_add]
  have hLdet : L.det = 1 := by simp [L]
  have hs : s 0 0 = B.det / A.det := by
    have h1 := congrArg Matrix.det hL
    rw [det_mul, det_mul, det_transpose, hLdet, one_mul, mul_one, det_fromBlocks_zero₁₂,
      det_fin_one s] at h1
    rw [h1, mul_div_cancel_left₀ _ hA]
  refine ⟨L, ?_⟩
  rw [hL]
  congr 1
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, diagonal_apply_eq, hs]

/-- **Bareiss diagonalisation.**  A symmetric rational matrix with nonzero leading principal
    minors `D₀ = 1, D₁, …, D_n` is `ℚ`-congruent to `⟨D₀D₁, D₁D₂, …, D_{n-1}D_n⟩`. -/
theorem isCongr_leadingMinors : ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ), Bᵀ = B →
    (∀ k ≤ n, leadingMinor B k ≠ 0) →
    IsCongr B (diagonal fun k : Fin n => leadingMinor B k * leadingMinor B (k + 1)) := by
  intro n
  induction n with
  | zero =>
    intro B _ _
    have h : B = diagonal fun k : Fin 0 => leadingMinor B k * leadingMinor B (k + 1) := by
      ext i; exact i.elim0
    exact h ▸ isCongr_refl B
  | succ n ih =>
    intro B hB hD
    obtain ⟨A, hAdef⟩ : ∃ A, A = B.submatrix Fin.castSucc Fin.castSucc := ⟨_, rfl⟩
    have hm : ∀ k ≤ n, leadingMinor A k = leadingMinor B k := by
      intro k hk; rw [hAdef, leadingMinor_castSucc B hk]
    have hAs : Aᵀ = A := by rw [hAdef, transpose_submatrix, hB]
    obtain ⟨P, R, hPR, _, hP⟩ := ih A hAs fun k hk => by
      rw [hm k hk]; exact hD k (Nat.le_succ_of_le hk)
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let Bb := B.submatrix e e
    have hBbs : Bbᵀ = Bb := by simp only [Bb, transpose_submatrix, hB]
    have h11 : Bb.toBlocks₁₁ = A := by
      rw [hAdef]; rfl
    have hAdet : A.det = leadingMinor B n := by rw [← leadingMinor_self A, hm n le_rfl]
    have hBdet : Bb.det = leadingMinor B (n + 1) := by
      rw [leadingMinor_self]; exact det_submatrix_equiv_self e B
    have hDn : leadingMinor B n ≠ 0 := hD n (Nat.le_succ n)
    have hDn1 : leadingMinor B (n + 1) ≠ 0 := hD (n + 1) le_rfl
    obtain ⟨L, hL⟩ := schur_step Bb hBbs (by rw [h11, hAdet]; exact hDn)
    rw [h11, hAdet, hBdet] at hL
    let M : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℚ :=
      fromBlocks P 0 0 (diagonal fun _ : Fin 1 => leadingMinor B n)
    let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
      diagonal fun k : Fin (n + 1) => leadingMinor B k * leadingMinor B (k + 1)
    have hG : G.submatrix e e = fromBlocks
        (diagonal fun k : Fin n => leadingMinor A k * leadingMinor A (k + 1)) 0 0
        (diagonal fun _ : Fin 1 => leadingMinor B n * leadingMinor B (n + 1)) := by
      have h1 : G.submatrix e e = diagonal
          ((fun k : Fin (n + 1) => leadingMinor B k * leadingMinor B (k + 1)) ∘ e) :=
        submatrix_diagonal_equiv _ e
      rw [h1, fromBlocks_diagonal]
      congr 1
      funext x
      rcases x with i | i
      · have hv : ((e (Sum.inl i) : Fin (n + 1)) : ℕ) = i := rfl
        simp only [Function.comp, Sum.elim_inl, hv]
        rw [hm i (Nat.le_of_lt i.isLt), hm (i + 1) i.isLt]
      · have hv : ((e (Sum.inr i) : Fin (n + 1)) : ℕ) = n := by
          rw [Subsingleton.elim i 0]; rfl
        simp only [Function.comp, Sum.elim_inr, hv]
    have hcong : (M * L) * Bb * (M * L)ᵀ = G.submatrix e e := by
      have h1 : (M * L) * Bb * (M * L)ᵀ = M * (L * Bb * Lᵀ) * Mᵀ := by
        simp only [transpose_mul, Matrix.mul_assoc]
      rw [h1, hL, hG]
      simp only [M, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, diagonal_transpose,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hP, diagonal_mul_diagonal]
      congr 2
      funext _
      field_simp
    have hGne : (G.submatrix e e).det ≠ 0 := by
      rw [det_submatrix_equiv_self, det_diagonal, Finset.prod_ne_zero_iff]
      intro i _
      exact mul_ne_zero (hD _ (Nat.le_of_lt i.isLt)) (hD _ i.isLt)
    have h2 : IsCongr Bb (G.submatrix e e) :=
      isCongr_of_det (Equiv.refl _) _ _ _ hcong hGne
    exact ((isCongr_reindex B e).trans h2).trans (isCongr_reindex G e).symm

/-! ## 3. Serre's explicit formula on integers -/

/-- `ε(u) = (u-1)/2 (mod 2)`. -/
def epsS (u : ℤ) : ℕ := (((u - 1) / 2) % 2).toNat

/-- `ω(u) = (u²-1)/8 (mod 2)`. -/
def omgS (u : ℤ) : ℕ := (((u ^ 2 - 1) / 8) % 2).toNat

lemma neg_one_pow_epsS {u v : ℤ} (hu : Odd u) (hv : Odd v) :
    (-1 : ℤ) ^ (epsS u * epsS v) = hil2 u v := by
  have key : ∀ w : ℤ, Odd w → epsS w = if w % 4 = 3 then 1 else 0 := by
    intro w hw
    obtain ⟨m, hm⟩ := hw
    unfold epsS
    split <;> omega
  rw [key u hu, key v hv]
  unfold hil2
  by_cases h1 : u % 4 = 3 <;> by_cases h2 : v % 4 = 3 <;> simp [h1, h2]

lemma neg_one_pow_omgS {u : ℤ} (hu : Odd u) : (-1 : ℤ) ^ omgS u = ZMod.χ₈ (u : ZMod 8) := by
  obtain ⟨m, hm⟩ := hu
  have hr : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  have h2 : ¬ u % 2 = 0 := by omega
  obtain ⟨k, r, hur, hr8⟩ : ∃ k r : ℤ, u = 8 * k + r ∧ r = u % 8 :=
    ⟨u / 8, u % 8, by omega, rfl⟩
  have hsq : (u ^ 2 - 1) / 8 = 2 * (4 * k ^ 2 + k * r) + (r ^ 2 - 1) / 8 := by
    have : u ^ 2 - 1 = (r ^ 2 - 1) + 8 * (2 * (4 * k ^ 2 + k * r)) := by rw [hur]; ring
    rw [this, Int.add_mul_ediv_left _ _ (by norm_num : (8 : ℤ) ≠ 0), add_comm]
  have ho : omgS u = (((r ^ 2 - 1) / 8) % 2).toNat := by
    unfold omgS
    rw [hsq, Int.mul_add_emod_self_left]
  rw [ho, ZMod.χ₈_int_eq_if_mod_eight, if_neg h2, ← hr8]
  rw [← hr8] at hr
  rcases hr with h | h | h | h <;> rw [h] <;> decide

/-- Serre ch. III Thm. 1 for `a = p^α u`, `b = p^β v` with `u, v` prime to `p`. -/
def serreSym (p : ℕ) [Fact p.Prime] (α : ℕ) (u : ℤ) (β : ℕ) (v : ℤ) : ℤ :=
  if p = 2 then (-1) ^ (epsS u * epsS v + α * omgS v + β * omgS u)
  else (-1) ^ (α * β * ((p - 1) / 2)) * legendreSym p u ^ β * legendreSym p v ^ α

lemma odd_of_not_two_dvd {u : ℤ} (h : ¬ ((2 : ℕ) : ℤ) ∣ u) : Odd u := by
  rw [Int.odd_iff]
  have : ¬ (2 : ℤ) ∣ u := by exact_mod_cast h
  omega

lemma serreSym_two {α β : ℕ} {u v : ℤ} (hu : Odd u) (hv : Odd v) [Fact (Nat.Prime 2)] :
    serreSym 2 α u β v = hil2 u v * ZMod.χ₈ (v : ZMod 8) ^ α * ZMod.χ₈ (u : ZMod 8) ^ β := by
  rw [serreSym, if_pos rfl, pow_add, pow_add, neg_one_pow_epsS hu hv, mul_comm α, mul_comm β,
    pow_mul, pow_mul, neg_one_pow_omgS hu, neg_one_pow_omgS hv]

lemma serreSym_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (α : ℕ) (u : ℤ) (β : ℕ) (v : ℤ) :
    serreSym p α u β v =
      (-1) ^ (α * β * ((p - 1) / 2)) * legendreSym p u ^ β * legendreSym p v ^ α := by
  rw [serreSym, if_neg hp]

lemma hil2_comm (u v : ℤ) : hil2 u v = hil2 v u := by
  unfold hil2; exact if_congr and_comm rfl rfl

lemma hil2_mul_left {u₁ u₂ v : ℤ} (h1 : Odd u₁) (h2 : Odd u₂) :
    hil2 (u₁ * u₂) v = hil2 u₁ v * hil2 u₂ v := by
  have key : (u₁ * u₂) % 4 = 3 ↔ ¬ (u₁ % 4 = 3 ↔ u₂ % 4 = 3) := by
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    rw [Int.mul_emod]
    have e1 : u₁ % 4 = 1 ∨ u₁ % 4 = 3 := by omega
    have e2 : u₂ % 4 = 1 ∨ u₂ % 4 = 3 := by omega
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2] <;> decide
  unfold hil2
  by_cases a : u₁ % 4 = 3 <;> by_cases b : u₂ % 4 = 3 <;> by_cases c : v % 4 = 3 <;>
    simp [key, a, b, c]

lemma serreSym_comm (p : ℕ) [Fact p.Prime] (α : ℕ) (u : ℤ) (β : ℕ) (v : ℤ) :
    serreSym p α u β v = serreSym p β v α u := by
  unfold serreSym
  split
  · congr 1; ring
  · rw [mul_comm α β]; ring

lemma serreSym_mul_left (p : ℕ) [hp : Fact p.Prime] {α₁ α₂ β : ℕ} {u₁ u₂ v : ℤ}
    (h1 : ¬ (p : ℤ) ∣ u₁) (h2 : ¬ (p : ℤ) ∣ u₂) (hv : ¬ (p : ℤ) ∣ v) :
    serreSym p (α₁ + α₂) (u₁ * u₂) β v = serreSym p α₁ u₁ β v * serreSym p α₂ u₂ β v := by
  by_cases h : p = 2
  · subst h
    have o1 := odd_of_not_two_dvd h1
    have o2 := odd_of_not_two_dvd h2
    have ov := odd_of_not_two_dvd hv
    rw [serreSym_two (o1.mul o2) ov, serreSym_two o1 ov, serreSym_two o2 ov,
      hil2_mul_left o1 o2, pow_add, Int.cast_mul, map_mul, mul_pow]
    ring
  · rw [serreSym_odd h, serreSym_odd h, serreSym_odd h, legendreSym.mul, mul_pow, pow_add,
      add_mul, add_mul, pow_add]
    ring

lemma legendre_unit {p : ℕ} [Fact p.Prime] {u : ℤ} (h : ¬ (p : ℤ) ∣ u) :
    legendreSym p u = 1 ∨ legendreSym p u = -1 :=
  legendreSym.eq_one_or_neg_one p
    (fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp e))

lemma serreSym_eq_one_or_neg_one (p : ℕ) [Fact p.Prime] {α β : ℕ} {u v : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v) :
    serreSym p α u β v = 1 ∨ serreSym p α u β v = -1 := by
  rw [← Int.isUnit_iff]
  unfold serreSym
  split
  · exact (isUnit_one.neg).pow _
  · exact (((isUnit_one.neg).pow _).mul ((Int.isUnit_iff.mpr (legendre_unit hu)).pow _)).mul
      ((Int.isUnit_iff.mpr (legendre_unit hv)).pow _)

/-! ## 4. `p`-adic decomposition of integers and the symbol on `ℤ` -/

/-- The `p`-free part of an integer. -/
def unitPart (p : ℕ) (m : ℤ) : ℤ := m / (p : ℤ) ^ padicValInt p m

/-- Hilbert symbol of two nonzero integers. -/
def hilInt (p : ℕ) (hp : p.Prime) (m n : ℤ) : ℤ :=
  haveI : Fact p.Prime := ⟨hp⟩
  serreSym p (padicValInt p m) (unitPart p m) (padicValInt p n) (unitPart p n)

lemma padicValInt_pow_mul {p : ℕ} (hp : p.Prime) (α : ℕ) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    padicValInt p ((p : ℤ) ^ α * u) = α := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu0 : u ≠ 0 := fun e => hu (e ▸ dvd_zero _)
  induction α with
  | zero => rw [pow_zero, one_mul]; exact padicValInt.eq_zero_of_not_dvd hu
  | succ α ih =>
    rw [pow_succ', mul_assoc, padicValInt.mul hp0 (mul_ne_zero (pow_ne_zero _ hp0) hu0),
      padicValInt_self, ih, add_comm]

lemma unitPart_pow_mul {p : ℕ} (hp : p.Prime) (α : ℕ) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    unitPart p ((p : ℤ) ^ α * u) = u := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [unitPart, padicValInt_pow_mul hp α hu, Int.mul_ediv_cancel_left _ (pow_ne_zero _ hp0)]

lemma exists_pow_mul {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : m ≠ 0) :
    ∃ (α : ℕ) (u : ℤ), ¬ (p : ℤ) ∣ u ∧ m = (p : ℤ) ^ α * u := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := p) m
  refine ⟨_, u, ?_, hu⟩
  intro hd
  obtain ⟨w, hw⟩ := hd
  have : (p : ℤ) ^ (padicValInt p m + 1) ∣ m :=
    ⟨w, by conv_lhs => rw [hu, hw]
           rw [pow_succ, mul_assoc]⟩
  rcases (padicValInt_dvd_iff _ _).mp this with h | h
  · exact hm h
  · omega

lemma hilInt_decomp {p : ℕ} (hp : p.Prime) (α β : ℕ) {u v : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (hv : ¬ (p : ℤ) ∣ v) [Fact p.Prime] :
    hilInt p hp ((p : ℤ) ^ α * u) ((p : ℤ) ^ β * v) = serreSym p α u β v := by
  unfold hilInt
  rw [padicValInt_pow_mul hp α hu, unitPart_pow_mul hp α hu, padicValInt_pow_mul hp β hv,
    unitPart_pow_mul hp β hv]

lemma hilInt_comm {p : ℕ} (hp : p.Prime) (m n : ℤ) : hilInt p hp m n = hilInt p hp n m := by
  have : Fact p.Prime := ⟨hp⟩
  exact serreSym_comm p _ _ _ _

lemma hilInt_eq_one_or_neg_one {p : ℕ} (hp : p.Prime) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    hilInt p hp m n = 1 ∨ hilInt p hp m n = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨α, u, hu, rfl⟩ := exists_pow_mul hp hm
  obtain ⟨β, v, hv, rfl⟩ := exists_pow_mul hp hn
  rw [hilInt_decomp hp α β hu hv]
  exact serreSym_eq_one_or_neg_one p hu hv

lemma hilInt_mul_left {p : ℕ} (hp : p.Prime) {m₁ m₂ n : ℤ} (h1 : m₁ ≠ 0) (h2 : m₂ ≠ 0)
    (hn : n ≠ 0) : hilInt p hp (m₁ * m₂) n = hilInt p hp m₁ n * hilInt p hp m₂ n := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨α₁, u₁, hu1, rfl⟩ := exists_pow_mul hp h1
  obtain ⟨α₂, u₂, hu2, rfl⟩ := exists_pow_mul hp h2
  obtain ⟨β, v, hv, rfl⟩ := exists_pow_mul hp hn
  have hu12 : ¬ (p : ℤ) ∣ u₁ * u₂ := fun h =>
    ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim hu1 hu2
  have e : (p : ℤ) ^ α₁ * u₁ * ((p : ℤ) ^ α₂ * u₂) = (p : ℤ) ^ (α₁ + α₂) * (u₁ * u₂) := by
    rw [pow_add]; ring
  rw [e, hilInt_decomp hp _ _ hu12 hv, hilInt_decomp hp _ _ hu1 hv, hilInt_decomp hp _ _ hu2 hv]
  exact serreSym_mul_left p hu1 hu2 hv

lemma hilInt_mul_sq_left {p : ℕ} (hp : p.Prime) {m k n : ℤ} (hm : m ≠ 0) (hk : k ≠ 0)
    (hn : n ≠ 0) : hilInt p hp (m * k ^ 2) n = hilInt p hp m n := by
  rw [sq, hilInt_mul_left hp hm (mul_ne_zero hk hk) hn, hilInt_mul_left hp hk hk hn]
  rcases hilInt_eq_one_or_neg_one hp hk hn with h | h <;> rw [h] <;> simp

/-! ## 5. The Hilbert symbol on `ℚ` -/

/-- An integer in the square class of `a`. -/
def intRep (a : ℚ) : ℤ := a.num * (a.den : ℤ)

lemma intRep_cast (a : ℚ) : (intRep a : ℚ) = a * (a.den : ℚ) ^ 2 := by
  unfold intRep
  push_cast
  rw [← Rat.mul_den_eq_num a]
  ring

lemma intRep_ne_zero {a : ℚ} (ha : a ≠ 0) : intRep a ≠ 0 :=
  mul_ne_zero (Rat.num_ne_zero.mpr ha) (by exact_mod_cast a.den_nz)

/-- The `p`-adic Hilbert symbol `(a, b)_p` (junk if `a = 0` or `b = 0`). -/
def hilbertSym (p : ℕ) (hp : p.Prime) (a b : ℚ) : ℤ := hilInt p hp (intRep a) (intRep b)

variable {p : ℕ} (hp : p.Prime)

theorem hilbertSym_symm (a b : ℚ) : hilbertSym p hp a b = hilbertSym p hp b a :=
  hilInt_comm hp _ _

theorem hilbertSym_eq_one_or_neg_one {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSym p hp a b = 1 ∨ hilbertSym p hp a b = -1 :=
  hilInt_eq_one_or_neg_one hp (intRep_ne_zero ha) (intRep_ne_zero hb)

theorem hilbertSym_mul_self_eq_one {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSym p hp a b * hilbertSym p hp a b = 1 := by
  rcases hilbertSym_eq_one_or_neg_one hp ha hb with h | h <;> rw [h] <;> rfl

private lemma hilInt_class_left {a s : ℚ} {m n : ℤ} (ha : a = m * s ^ 2) (hm : m ≠ 0)
    (hs : s ≠ 0) (hn : n ≠ 0) : hilInt p hp (intRep a) n = hilInt p hp m n := by
  have ha0 : a ≠ 0 := by
    rw [ha]; exact mul_ne_zero (by exact_mod_cast hm) (pow_ne_zero 2 hs)
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r = s * a.den := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by
    rw [hr]; exact mul_ne_zero hs (by exact_mod_cast a.den_nz)
  have key : intRep a * (r.den : ℤ) ^ 2 = m * r.num ^ 2 := by
    have : (intRep a : ℚ) * (r.den : ℚ) ^ 2 = m * (r.num : ℚ) ^ 2 := by
      rw [intRep_cast, ← Rat.mul_den_eq_num r, hr]
      conv_lhs => arg 1; arg 1; rw [ha]
      ring
    exact_mod_cast this
  have hden : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_nz
  rw [← hilInt_mul_sq_left hp (intRep_ne_zero ha0) hden hn, key,
    hilInt_mul_sq_left hp hm (Rat.num_ne_zero.mpr hr0) hn]

/-- Evaluation of `(a, b)_p` on any integer representatives of the square classes. -/
theorem hilbertSym_eq_hilInt {a b s t : ℚ} {m n : ℤ} (ha : a = m * s ^ 2) (hb : b = n * t ^ 2)
    (hm : m ≠ 0) (hn : n ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    hilbertSym p hp a b = hilInt p hp m n := by
  have hb0 : b ≠ 0 := by
    rw [hb]; exact mul_ne_zero (by exact_mod_cast hn) (pow_ne_zero 2 ht)
  rw [hilbertSym, hilInt_class_left hp ha hm hs (intRep_ne_zero hb0), hilInt_comm,
    hilInt_class_left hp hb hn ht hm, hilInt_comm]

lemma eq_intRep_mul_sq (a : ℚ) : a = (intRep a : ℚ) * ((a.den : ℚ)⁻¹) ^ 2 := by
  have : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  rw [intRep_cast]; field_simp

theorem hilbertSym_intCast {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    hilbertSym p hp m n = hilInt p hp m n :=
  hilbertSym_eq_hilInt hp (s := 1) (t := 1) (by ring) (by ring) hm hn one_ne_zero one_ne_zero

theorem hilbertSym_mul_left {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hilbertSym p hp (a * b) c = hilbertSym p hp a c * hilbertSym p hp b c := by
  have hda : ((a.den : ℚ)⁻¹ * (b.den : ℚ)⁻¹) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (by exact_mod_cast a.den_nz))
      (inv_ne_zero (by exact_mod_cast b.den_nz))
  have hab : a * b = ((intRep a * intRep b : ℤ) : ℚ) * ((a.den : ℚ)⁻¹ * (b.den : ℚ)⁻¹) ^ 2 := by
    conv_lhs => rw [eq_intRep_mul_sq a, eq_intRep_mul_sq b]
    push_cast; ring
  rw [hilbertSym_eq_hilInt hp hab (eq_intRep_mul_sq c)
    (mul_ne_zero (intRep_ne_zero ha) (intRep_ne_zero hb)) (intRep_ne_zero hc) hda
    (inv_ne_zero (by exact_mod_cast c.den_nz))]
  exact hilInt_mul_left hp (intRep_ne_zero ha) (intRep_ne_zero hb) (intRep_ne_zero hc)

theorem hilbertSym_mul_right {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hilbertSym p hp c (a * b) = hilbertSym p hp c a * hilbertSym p hp c b := by
  rw [hilbertSym_symm, hilbertSym_mul_left hp ha hb hc, hilbertSym_symm hp a,
    hilbertSym_symm hp b]

theorem hilbertSym_mul_sq_left {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hilbertSym p hp (a * c ^ 2) b = hilbertSym p hp a b := by
  rw [sq, hilbertSym_mul_left hp ha (mul_ne_zero hc hc) hb, hilbertSym_mul_left hp hc hc hb,
    hilbertSym_mul_self_eq_one hp hc hb, mul_one]

theorem hilbertSym_mul_sq_right {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hilbertSym p hp a (b * c ^ 2) = hilbertSym p hp a b := by
  rw [hilbertSym_symm, hilbertSym_mul_sq_left hp hb ha hc, hilbertSym_symm]

theorem hilbertSym_one_left {b : ℚ} (hb : b ≠ 0) : hilbertSym p hp 1 b = 1 := by
  have h := hilbertSym_mul_left hp one_ne_zero one_ne_zero hb
  rw [one_mul] at h
  rcases hilbertSym_eq_one_or_neg_one hp one_ne_zero hb with e | e
  · exact e
  · rw [e] at h; exact absurd h (by decide)

theorem hilbertSym_one_right {b : ℚ} (hb : b ≠ 0) : hilbertSym p hp b 1 = 1 := by
  rw [hilbertSym_symm]; exact hilbertSym_one_left hp hb

private lemma serreSym_self (p : ℕ) [hp : Fact p.Prime] (α : ℕ) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    serreSym p α u α u = serreSym p α u 0 (-1) := by
  have hm1 : ¬ (p : ℤ) ∣ (-1) := by
    rw [dvd_neg]
    exact (Nat.prime_iff_prime_int.mp hp.out).not_dvd_one
  by_cases h : p = 2
  · subst h
    have ou := odd_of_not_two_dvd hu
    have h8 : ZMod.χ₈ ((-1 : ℤ) : ZMod 8) = 1 := by decide
    have hh : hil2 u u = hil2 u (-1) := by
      unfold hil2
      exact if_congr (by
        have : (-1 : ℤ) % 4 = 3 := by decide
        simp [this]) rfl rfl
    have hs : ZMod.χ₈ (u : ZMod 8) ^ α * ZMod.χ₈ (u : ZMod 8) ^ α = 1 := by
      rw [← neg_one_pow_omgS ou, ← pow_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [serreSym_two ou ou, serreSym_two ou (by decide : Odd (-1 : ℤ)), h8, one_pow, mul_one,
      pow_zero, mul_one, mul_assoc, hs, mul_one, hh]
  · have hodd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left h
    have hL : legendreSym p (-1) = (-1) ^ ((p - 1) / 2) := by
      rw [legendreSym.at_neg_one h, ZMod.χ₄_eq_neg_one_pow hodd]
      congr 1; omega
    have hs : legendreSym p u ^ α * legendreSym p u ^ α = 1 := by
      rw [← mul_pow]
      rcases legendre_unit hu with e | e <;> rw [e] <;> simp
    have hsq : ((-1 : ℤ)) ^ (α * α * ((p - 1) / 2)) = (-1) ^ (α * ((p - 1) / 2)) := by
      rcases Nat.even_or_odd α with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [Even.neg_one_pow, Even.neg_one_pow]
        · exact (show Even α from ⟨k, hk⟩).mul_right _
        · exact ((show Even α from ⟨k, hk⟩).mul_right _).mul_right _
      · have e : α * α * ((p - 1) / 2) =
            α * ((p - 1) / 2) + 2 * (k * (2 * k + 1) * ((p - 1) / 2)) := by
          rw [hk]; ring
        rw [e, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]
    rw [serreSym_odd h, serreSym_odd h, mul_assoc, hs, mul_one, hsq, Nat.mul_zero, Nat.zero_mul,
      pow_zero, pow_zero, one_mul, one_mul, hL, ← pow_mul, mul_comm α]

theorem hilbertSym_self {a : ℚ} (ha : a ≠ 0) :
    hilbertSym p hp a a = hilbertSym p hp a (-1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hm := intRep_ne_zero ha
  have hm1 : ¬ (p : ℤ) ∣ (-1) := by
    rw [dvd_neg]; exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  have h1 : hilbertSym p hp a (-1) = hilInt p hp (intRep a) (-1) :=
    hilbertSym_eq_hilInt hp (s := (a.den : ℚ)⁻¹) (t := 1) (eq_intRep_mul_sq a)
      (by push_cast; ring) hm (by decide) (inv_ne_zero (by exact_mod_cast a.den_nz)) one_ne_zero
  rw [h1, hilbertSym]
  obtain ⟨α, u, hu, e⟩ := exists_pow_mul hp hm
  rw [e]
  have e1 : (-1 : ℤ) = (p : ℤ) ^ 0 * (-1) := by ring
  conv_rhs => rw [e1]
  rw [hilInt_decomp hp _ _ hu hu, hilInt_decomp hp _ _ hu hm1]
  exact serreSym_self p α hu

theorem hilbertSym_neg_self {a : ℚ} (ha : a ≠ 0) : hilbertSym p hp a (-a) = 1 := by
  have h1 : (-1 : ℚ) ≠ 0 := by norm_num
  rw [neg_eq_neg_one_mul, hilbertSym_mul_right hp h1 ha ha, hilbertSym_self hp ha,
    hilbertSym_mul_self_eq_one hp ha h1]

/-- Bridge to `MsSHasseW15.hil2`. -/
theorem hilbertSym_two_eq_hil2 {u v : ℤ} (hu : Odd u) (hv : Odd v) :
    hilbertSym 2 Nat.prime_two u v = hil2 u v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have nd : ∀ w : ℤ, Odd w → ¬ ((2 : ℕ) : ℤ) ∣ w := by
    intro w hw h
    have : (2 : ℤ) ∣ w := by exact_mod_cast h
    rw [Int.odd_iff] at hw
    omega
  have n0 : ∀ w : ℤ, Odd w → w ≠ 0 := by
    intro w hw e
    exact nd w hw (e ▸ dvd_zero _)
  rw [hilbertSym_intCast _ (n0 u hu) (n0 v hv)]
  have eu : u = ((2 : ℕ) : ℤ) ^ 0 * u := by ring
  have ev : v = ((2 : ℕ) : ℤ) ^ 0 * v := by ring
  conv_lhs => rw [eu, ev]
  rw [hilInt_decomp _ _ _ (nd u hu) (nd v hv), serreSym_two hu hv, pow_zero, pow_zero, mul_one,
    mul_one]

theorem hilbertSym_prod_left {ι : Type*} (s : Finset ι) (d : ι → ℚ) {b : ℚ}
    (hd : ∀ i ∈ s, d i ≠ 0) (hb : b ≠ 0) :
    hilbertSym p hp (∏ i ∈ s, d i) b = ∏ i ∈ s, hilbertSym p hp (d i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, hilbertSym_one_left hp hb]
  | insert a s ha ih =>
    have h1 : ∀ i ∈ s, d i ≠ 0 := fun i hi => hd i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      hilbertSym_mul_left hp (hd a (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr h1)
        hb, ih h1]

/-! ## 6. The Hasse invariant and Bareiss telescoping -/

/-- `∏_{i<j} (d i, d j)_p` (same ordering convention as `hasse2` and `qf.py`). -/
def hasse (p : ℕ) (hp : p.Prime) {n : ℕ} (d : Fin n → ℚ) : ℤ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, hilbertSym p hp (d i) (d j)

theorem hasse_zero (d : Fin 0 → ℚ) : hasse p hp d = 1 := by
  unfold hasse; exact Fin.prod_univ_zero _

theorem hasse_cons {n : ℕ} (d : Fin (n + 1) → ℚ) (hd : ∀ i, d i ≠ 0) :
    hasse p hp d = hilbertSym p hp (d 0) (∏ i : Fin n, d i.succ) *
      hasse p hp (fun i : Fin n => d i.succ) := by
  have h : hilbertSym p hp (d 0) (∏ i : Fin n, d i.succ) =
      ∏ j : Fin n, hilbertSym p hp (d 0) (d j.succ) := by
    rw [hilbertSym_symm, hilbertSym_prod_left hp _ _ (fun i _ => hd _) (hd 0)]
    exact Finset.prod_congr rfl fun i _ => hilbertSym_symm hp _ _
  rw [h]
  unfold hasse
  rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [Fin.prod_Ioi_succ]

theorem hasse_snoc : ∀ {n : ℕ} (d : Fin n → ℚ) (x : ℚ), (∀ i, d i ≠ 0) → x ≠ 0 →
    hasse p hp (Fin.snoc d x : Fin (n + 1) → ℚ) = hasse p hp d * hilbertSym p hp (∏ i, d i) x := by
  intro n
  induction n with
  | zero =>
    intro d x _ hx
    rw [hasse_zero, Fin.prod_univ_zero, hilbertSym_one_left hp hx, mul_one]
    unfold hasse
    rw [Fin.prod_univ_one]
    exact Finset.prod_eq_one fun j hj => by
      rw [Finset.mem_Ioi] at hj
      omega
  | succ n ih =>
    intro d x hd hx
    have hs : ∀ i, (Fin.snoc d x : Fin (n + 2) → ℚ) i ≠ 0 := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rwa [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; exact hd j
    have h0 : (Fin.snoc d x : Fin (n + 2) → ℚ) 0 = d 0 := by
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    have ht : (fun i : Fin (n + 1) => (Fin.snoc d x : Fin (n + 2) → ℚ) i.succ) =
        (Fin.snoc (fun i : Fin n => d i.succ) x : Fin (n + 1) → ℚ) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hP : (∏ i : Fin n, d i.succ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd _
    have hprod : (∏ i : Fin (n + 1), (Fin.snoc (fun i : Fin n => d i.succ) x : Fin (n + 1) → ℚ) i)
        = (∏ i : Fin n, d i.succ) * x := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hasse_cons hp _ hs, h0]
    simp only [ht]
    rw [hprod, ih _ x (fun i => hd _) hx, hasse_cons hp d hd, Fin.prod_univ_succ d,
      hilbertSym_mul_right hp hP hx (hd 0), hilbertSym_mul_left hp (hd 0) hP hx]
    ring

/-- `∏_{k<n} D_k D_{k+1} ≡ D_n` modulo squares. -/
lemma prod_telescope (D : ℕ → ℚ) (h0 : D 0 = 1) : ∀ n, (∀ k ≤ n, D k ≠ 0) →
    ∃ s : ℚ, s ≠ 0 ∧ ∏ i : Fin n, D i * D (i + 1) = D n * s ^ 2 := by
  intro n
  induction n with
  | zero => intro _; exact ⟨1, one_ne_zero, by simp [h0]⟩
  | succ n ih =>
    intro hD
    obtain ⟨s, hs, e⟩ := ih fun k hk => hD k (Nat.le_succ_of_le hk)
    refine ⟨s * D n, mul_ne_zero hs (hD n (Nat.le_succ n)), ?_⟩
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [e]; ring

private lemma hasse_telescope_range (D : ℕ → ℚ) (h0 : D 0 = 1) : ∀ n, (∀ k ≤ n, D k ≠ 0) →
    hasse p hp (fun i : Fin n => D i * D (i + 1)) =
      ∏ k ∈ Finset.range n, hilbertSym p hp (D k) (-D (k + 1)) := by
  intro n
  induction n with
  | zero => intro _; rw [hasse_zero, Finset.prod_range_zero]
  | succ n ih =>
    intro hD
    have hD' : ∀ k ≤ n, D k ≠ 0 := fun k hk => hD k (Nat.le_succ_of_le hk)
    have hn : D n ≠ 0 := hD' n le_rfl
    have hn1 : D (n + 1) ≠ 0 := hD _ le_rfl
    have hsnoc : (fun i : Fin (n + 1) => D i * D (i + 1)) =
        (Fin.snoc (fun i : Fin n => D i * D (i + 1)) (D n * D (n + 1)) : Fin (n + 1) → ℚ) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, Fin.val_last]
      · rw [Fin.snoc_castSucc, Fin.val_castSucc]
    obtain ⟨s, hs, e⟩ := prod_telescope D h0 n hD'
    have hstep : hilbertSym p hp (∏ i : Fin n, D i * D (i + 1)) (D n * D (n + 1)) =
        hilbertSym p hp (D n) (-D (n + 1)) := by
      have h1 : (-1 : ℚ) ≠ 0 := by norm_num
      rw [e, hilbertSym_mul_sq_left hp hn (mul_ne_zero hn hn1) hs,
        hilbertSym_mul_right hp hn hn1 hn, hilbertSym_self hp hn, neg_eq_neg_one_mul (D (n + 1)),
        hilbertSym_mul_right hp h1 hn1 hn]
    rw [hsnoc, hasse_snoc hp _ _ (fun i => mul_ne_zero (hD' _ (Nat.le_of_lt i.isLt))
      (hD' _ i.isLt)) (mul_ne_zero hn hn1), hstep, ih hD', Finset.prod_range_succ]

/-- **Telescoping**, `ℕ`-indexed form: `c_p⟨D₀D₁, …⟩ = ∏_{1 ≤ k < n} (D_k, -D_{k+1})_p`. -/
theorem hasse_telescope (D : ℕ → ℚ) (h0 : D 0 = 1) (n : ℕ) (hD : ∀ k ≤ n, D k ≠ 0) :
    hasse p hp (fun i : Fin n => D i * D (i + 1)) =
      ∏ k ∈ Finset.Ico 1 n, hilbertSym p hp (D k) (-D (k + 1)) := by
  rw [hasse_telescope_range hp D h0 n hD]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (Nat.succ_pos n), h0,
      hilbertSym_one_left hp (neg_ne_zero.mpr (hD _ (Nat.succ_le_succ (Nat.zero_le n)))), one_mul]

/-- **Telescoping**, `Fin`-indexed form. -/
theorem hasse_leadingMinors {n : ℕ} (D : Fin (n + 1) → ℚ) (h0 : D 0 = 1) (hD : ∀ k, D k ≠ 0) :
    hasse p hp (fun k : Fin n => D k.castSucc * D k.succ) =
      ∏ k : Fin (n - 1),
        hilbertSym p hp (D ⟨k + 1, by omega⟩) (-D ⟨k + 2, by omega⟩) := by
  let E : ℕ → ℚ := fun k => if h : k < n + 1 then D ⟨k, h⟩ else 1
  have hE : ∀ (k : ℕ) (h : k < n + 1), E k = D ⟨k, h⟩ := fun k h => dif_pos h
  have hE0 : E 0 = 1 := by rw [hE 0 (Nat.succ_pos n)]; exact h0
  have hEne : ∀ k ≤ n, E k ≠ 0 := fun k hk => by rw [hE k (Nat.lt_succ_of_le hk)]; exact hD _
  have hl : (fun k : Fin n => D k.castSucc * D k.succ) = fun i : Fin n => E i * E (i + 1) := by
    funext k
    rw [hE k (by omega), hE (k + 1) (by omega)]
    rfl
  rw [hl, hasse_telescope hp E hE0 n hEne, Finset.prod_Ico_eq_prod_range,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hE (1 + k) (by omega), hE (1 + k + 1) (by omega)]
  congr 2
  · exact Fin.ext (Nat.add_comm _ _)
  · congr 1; exact Fin.ext (show 1 + (k : ℕ) + 1 = k + 2 by omega)

/-- **Corank 1**: the Hasse invariant of `⟨D₀D₁, …, D_{n-1}D_n⟩ ⊥ ⟨D_n⟩`. -/
theorem hasse_telescope_corank_one (D : ℕ → ℚ) (h0 : D 0 = 1) (n : ℕ) (hD : ∀ k ≤ n, D k ≠ 0) :
    hasse p hp (Fin.snoc (fun i : Fin n => D i * D (i + 1)) (D n) : Fin (n + 1) → ℚ) =
      (∏ k ∈ Finset.Ico 1 n, hilbertSym p hp (D k) (-D (k + 1))) *
        hilbertSym p hp (D n) (-1) := by
  have hn : D n ≠ 0 := hD n le_rfl
  obtain ⟨s, hs, e⟩ := prod_telescope D h0 n hD
  rw [hasse_snoc hp _ _ (fun i => mul_ne_zero (hD _ (Nat.le_of_lt i.isLt)) (hD _ i.isLt)) hn,
    hasse_telescope hp D h0 n hD, e, hilbertSym_mul_sq_left hp hn hn hs, hilbertSym_self hp hn]

/-- **Incremental update** `r-1 → r` (here `r = s + 2`). -/
theorem hasse_incremental (D : ℕ → ℚ) (s : ℕ) (h1 : D (s + 1) ≠ 0) (h2 : D (s + 2) ≠ 0) :
    (∏ k ∈ Finset.Ico 1 (s + 2), hilbertSym p hp (D k) (-D (k + 1))) *
        hilbertSym p hp (D (s + 2)) (-1) =
      ((∏ k ∈ Finset.Ico 1 (s + 1), hilbertSym p hp (D k) (-D (k + 1))) *
          hilbertSym p hp (D (s + 1)) (-1)) *
        hilbertSym p hp (-D (s + 1)) (D (s + 2)) := by
  have m1 : (-1 : ℚ) ≠ 0 := by norm_num
  have key : hilbertSym p hp (D (s + 1)) (-D (s + 2)) * hilbertSym p hp (D (s + 2)) (-1) =
      hilbertSym p hp (D (s + 1)) (-1) * hilbertSym p hp (-D (s + 1)) (D (s + 2)) := by
    rw [neg_eq_neg_one_mul (D (s + 2)), neg_eq_neg_one_mul (D (s + 1)),
      hilbertSym_mul_right hp m1 h2 h1, hilbertSym_mul_left hp m1 h1 h2,
      hilbertSym_symm hp (-1) (D (s + 2))]
    ring
  rw [Finset.prod_Ico_succ_top (show 1 ≤ s + 1 by omega), mul_assoc, mul_assoc]
  congr 1

/-- Bareiss diagonalisation together with its telescoped Hasse invariant. -/
theorem exists_diag_hasse_leadingMinors {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (hB : Bᵀ = B)
    (hD : ∀ k ≤ n, leadingMinor B k ≠ 0) :
    ∃ d : Fin n → ℚ, (∀ i, d i ≠ 0) ∧ IsCongr B (diagonal d) ∧
      ∀ (p : ℕ) (hp : p.Prime), hasse p hp d =
        ∏ k ∈ Finset.Ico 1 n,
          hilbertSym p hp (leadingMinor B k) (-leadingMinor B (k + 1)) :=
  ⟨_, fun i => mul_ne_zero (hD _ (Nat.le_of_lt i.isLt)) (hD _ i.isLt),
    isCongr_leadingMinors B hB hD,
    fun _ hp => hasse_telescope hp _ (leadingMinor_zero B) n hD⟩

/-- On odd integer diagonals `hasse 2` is `MsSHasseW15.hasse2`. -/
theorem hasse_two_eq_hasse2 {n : ℕ} (d : Fin n → ℤ) (hd : ∀ i, Odd (d i)) :
    hasse 2 Nat.prime_two (fun i => (d i : ℚ)) = hasse2 d :=
  Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
    hilbertSym_two_eq_hil2 (hd i) (hd j)

end HilbertWitt
end ConwayLattice

#print axioms ConwayLattice.HilbertWitt.isCongr_refl
#print axioms ConwayLattice.HilbertWitt.isCongr_reindex
#print axioms ConwayLattice.HilbertWitt.isCongr_diagonal_sq
#print axioms ConwayLattice.HilbertWitt.IsCongr.exists_transpose_mul
#print axioms ConwayLattice.HilbertWitt.leadingMinor_zero
#print axioms ConwayLattice.HilbertWitt.leadingMinor_self
#print axioms ConwayLattice.HilbertWitt.leadingMinor_castSucc
#print axioms ConwayLattice.HilbertWitt.isCongr_leadingMinors
#print axioms ConwayLattice.HilbertWitt.neg_one_pow_epsS
#print axioms ConwayLattice.HilbertWitt.neg_one_pow_omgS
#print axioms ConwayLattice.HilbertWitt.odd_of_not_two_dvd
#print axioms ConwayLattice.HilbertWitt.serreSym_two
#print axioms ConwayLattice.HilbertWitt.serreSym_odd
#print axioms ConwayLattice.HilbertWitt.hil2_comm
#print axioms ConwayLattice.HilbertWitt.hil2_mul_left
#print axioms ConwayLattice.HilbertWitt.serreSym_comm
#print axioms ConwayLattice.HilbertWitt.serreSym_mul_left
#print axioms ConwayLattice.HilbertWitt.legendre_unit
#print axioms ConwayLattice.HilbertWitt.serreSym_eq_one_or_neg_one
#print axioms ConwayLattice.HilbertWitt.padicValInt_pow_mul
#print axioms ConwayLattice.HilbertWitt.unitPart_pow_mul
#print axioms ConwayLattice.HilbertWitt.exists_pow_mul
#print axioms ConwayLattice.HilbertWitt.hilInt_decomp
#print axioms ConwayLattice.HilbertWitt.hilInt_comm
#print axioms ConwayLattice.HilbertWitt.hilInt_eq_one_or_neg_one
#print axioms ConwayLattice.HilbertWitt.hilInt_mul_left
#print axioms ConwayLattice.HilbertWitt.hilInt_mul_sq_left
#print axioms ConwayLattice.HilbertWitt.intRep_cast
#print axioms ConwayLattice.HilbertWitt.intRep_ne_zero
#print axioms ConwayLattice.HilbertWitt.hilbertSym_symm
#print axioms ConwayLattice.HilbertWitt.hilbertSym_eq_one_or_neg_one
#print axioms ConwayLattice.HilbertWitt.hilbertSym_mul_self_eq_one
#print axioms ConwayLattice.HilbertWitt.hilbertSym_eq_hilInt
#print axioms ConwayLattice.HilbertWitt.eq_intRep_mul_sq
#print axioms ConwayLattice.HilbertWitt.hilbertSym_intCast
#print axioms ConwayLattice.HilbertWitt.hilbertSym_mul_left
#print axioms ConwayLattice.HilbertWitt.hilbertSym_mul_right
#print axioms ConwayLattice.HilbertWitt.hilbertSym_mul_sq_left
#print axioms ConwayLattice.HilbertWitt.hilbertSym_mul_sq_right
#print axioms ConwayLattice.HilbertWitt.hilbertSym_one_left
#print axioms ConwayLattice.HilbertWitt.hilbertSym_one_right
#print axioms ConwayLattice.HilbertWitt.hilbertSym_self
#print axioms ConwayLattice.HilbertWitt.hilbertSym_neg_self
#print axioms ConwayLattice.HilbertWitt.hilbertSym_two_eq_hil2
#print axioms ConwayLattice.HilbertWitt.hilbertSym_prod_left
#print axioms ConwayLattice.HilbertWitt.hasse_zero
#print axioms ConwayLattice.HilbertWitt.hasse_cons
#print axioms ConwayLattice.HilbertWitt.hasse_snoc
#print axioms ConwayLattice.HilbertWitt.prod_telescope
#print axioms ConwayLattice.HilbertWitt.hasse_telescope
#print axioms ConwayLattice.HilbertWitt.hasse_leadingMinors
#print axioms ConwayLattice.HilbertWitt.hasse_telescope_corank_one
#print axioms ConwayLattice.HilbertWitt.hasse_incremental
#print axioms ConwayLattice.HilbertWitt.exists_diag_hasse_leadingMinors
#print axioms ConwayLattice.HilbertWitt.hasse_two_eq_hasse2
