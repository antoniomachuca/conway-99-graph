/-
  Wave 5, Track 1, Deliverable 1B — Part 1 (pure Mathlib, zero ConwayLattice imports).

  Promoted from Wave 5 Track 1 Deliverable 1B (split) so all 2-adic diagonalization, Hasse-2 arithmetic,
  and generic rational-congruence / bordered-form lemmas elaborate without the
  `ConwayLattice` import footprint.

  Contents:
    * Part 1: `odd_unimodular_diagonalizes` (via `quad_zmod2`, `exists_good_vector`, `split_step`).
    * Part 2: `sum_diag_of_char`, `hil2`, `hasse2`, `hasse2_eq_pow`, `hasse2_eq_neg_one`.
    * Part 3 (generic rational congruence): `toQ`, `IsCongr`, `IsCongr.trans`, `IsCongr.symm`,
      `isCongr_of_det`, `plusI7`, `IsCongr.plusI7`, `HasW15Data`, `isCongr_border`.

  NOT formalized here (PENDING in Lean): identification of `hil2` with the 2-adic Hilbert
  symbol, Hasse-Witt invariance under rational congruence, 7-adic/other places, and the
  Hasse-Minkowski theorem.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace ConwayLattice
namespace MsSHasseW15

open Matrix

private instance : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
private instance : IsDomain (ZMod 2) := NoZeroDivisors.to_isDomain (ZMod 2)

/-! ## Part 1. Odd unimodular forms are diagonalisable over `ℤ_(2)` -/

lemma odd_iff_cast (x : ℤ) : Odd x ↔ (x : ZMod 2) = 1 := (ZMod.intCast_eq_one_iff_odd).symm

/-- Over `F₂` a symmetric form satisfies `vᵀ A v = Σ A_ii v_i`. -/
lemma quad_zmod2 : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)), A.IsSymm →
    ∀ v : Fin n → ZMod 2, v ⬝ᵥ (A *ᵥ v) = ∑ i, A i i * v i := by
  intro n
  induction n with
  | zero => intro A _ v; simp [dotProduct]
  | succ n ih =>
    intro A hA v
    have h2 : ∀ x : ZMod 2, x * x = x := by decide
    have h0 : ∀ x : ZMod 2, x + x = 0 := by decide
    have hs := ih (A.submatrix Fin.succ Fin.succ) (hA.submatrix _) (fun i => v i.succ)
    simp only [dotProduct, mulVec, Matrix.submatrix_apply] at hs ⊢
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => A i i * v i)]
    simp only [Fin.sum_univ_succ (fun j => A _ j * v j), mul_add, Finset.sum_add_distrib]
    rw [hs]
    have hc : ∑ i : Fin n, v i.succ * (A i.succ 0 * v 0) =
        v 0 * ∑ j : Fin n, A 0 j.succ * v j.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hA.apply 0 i.succ]
      ring
    rw [hc]
    have h00 : v 0 * (A 0 0 * v 0) = A 0 0 * v 0 := by
      calc v 0 * (A 0 0 * v 0) = A 0 0 * (v 0 * v 0) := by ring
        _ = A 0 0 * v 0 := by rw [h2]
    rw [h00]
    have := h0 (v 0 * ∑ j : Fin n, A 0 j.succ * v j.succ)
    linear_combination this

/-- A vector of odd norm which is not characteristic mod 2, for size at least 2. -/
lemma exists_good_vector {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) (ZMod 2))
    (hA : A.IsSymm) (hdet : A.det ≠ 0) (i0 : Fin (n + 2)) (hi0 : A i0 i0 = 1) :
    ∃ v : Fin (n + 2) → ZMod 2, v ⬝ᵥ (A *ᵥ v) = 1 ∧ ∃ i, A i i ≠ (A *ᵥ v) i := by
  have hsingle : ∀ k, A *ᵥ Pi.single k 1 = fun i => A i k := by
    intro k; ext i; simp [mulVec_single]
  have hnorm : ∀ k, (Pi.single k 1 : Fin (n + 2) → ZMod 2) ⬝ᵥ (A *ᵥ Pi.single k 1) = A k k := by
    intro k; rw [hsingle, single_dotProduct, one_mul]
  by_cases h1 : ∃ i, A i i ≠ A i i0
  · exact ⟨Pi.single i0 1, by rw [hnorm, hi0], by rw [hsingle]; exact h1⟩
  push Not at h1
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 2), k ≠ i0 := exists_ne i0
  have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hb (A k k) with hkk | hkk
  · have h0 : ∀ x : ZMod 2, x + x = 0 := by decide
    refine ⟨Pi.single i0 1 + Pi.single k 1, ?_, ?_⟩
    · rw [mulVec_add, hsingle, hsingle, add_dotProduct, single_dotProduct, single_dotProduct]
      simp only [Pi.add_apply, one_mul, hi0, hkk, add_zero]
      rw [hA.apply i0 k, add_assoc, h0, add_zero]
    · by_contra h2
      push Not at h2
      apply hdet
      apply Matrix.det_eq_zero_of_column_eq_zero k
      intro i
      have := h2 i
      rw [mulVec_add, hsingle, hsingle, Pi.add_apply, h1 i] at this
      exact left_eq_add.mp this
  · refine ⟨Pi.single k 1, by rw [hnorm, hkk], ?_⟩
    rw [hsingle]
    by_contra h2
    push Not at h2
    exact hdet (Matrix.det_zero_of_column_eq hk (fun i => (h2 i).symm.trans (h1 i)))

/-- One Gram–Schmidt step: split off a vector `v` of odd norm along an odd coordinate `j`. -/
lemma split_step {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hA : A.IsSymm)
    (hdet : Odd A.det) (v : Fin (n + 1) → ℤ) (hv : Odd (v ⬝ᵥ (A *ᵥ v)))
    (hgood : n = 0 ∨ ∃ i, ((A i i : ℤ) : ZMod 2) ≠ (((A *ᵥ v) i : ℤ) : ZMod 2)) :
    ∃ (T : Matrix (Fin (n + 1)) (Fin 1 ⊕ Fin n) ℤ) (C : Matrix (Fin n) (Fin n) ℤ),
      Tᵀ * A * T = fromBlocks (Matrix.of fun _ _ => v ⬝ᵥ (A *ᵥ v)) 0 0 C ∧
      C.IsSymm ∧ Odd C.det ∧ (n = 0 ∨ ∃ i, Odd (C i i)) ∧
      Odd ((T.submatrix id ((finCongr (Nat.add_comm n 1)).trans finSumFinEquiv.symm)).det) := by
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hAf : (A.map f).IsSymm := hA.map f
  have hmv : ∀ (x : Fin (n + 1) → ℤ) (i), f ((A *ᵥ x) i) = ((A.map f) *ᵥ (f ∘ x)) i :=
    fun x i => RingHom.map_mulVec f A x i
  have ha : f (v ⬝ᵥ (A *ᵥ v)) = 1 := (odd_iff_cast _).mp hv
  have hq : (f ∘ v) ⬝ᵥ ((A.map f) *ᵥ (f ∘ v)) = ∑ i, f (A i i) * f (v i) :=
    quad_zmod2 _ _ hAf _
  have ha' : (f ∘ v) ⬝ᵥ ((A.map f) *ᵥ (f ∘ v)) = 1 := by
    rw [← ha, RingHom.map_dotProduct]
    congr 1
    funext i
    exact (hmv v i).symm
  have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain ⟨j, hj⟩ : ∃ j, f (v j) = 1 := by
    by_contra h
    push Not at h
    have h0 : ∀ j, f (v j) = 0 := fun j => (hb _).resolve_right (h j)
    rw [hq] at ha'
    simp [h0] at ha'
  obtain ⟨a, haeq⟩ : ∃ a, a = v ⬝ᵥ (A *ᵥ v) := ⟨_, rfl⟩
  obtain ⟨c, hceq⟩ : ∃ c, c = A *ᵥ v := ⟨_, rfl⟩
  let s : Fin n → Fin (n + 1) := j.succAbove
  let X : Matrix (Fin (n + 1)) (Fin n) ℤ :=
    Matrix.of fun i l => a * (if i = s l then 1 else 0) - c (s l) * v i
  let V1 : Matrix (Fin (n + 1)) (Fin 1) ℤ := Matrix.of fun i _ => v i
  let T : Matrix (Fin (n + 1)) (Fin 1 ⊕ Fin n) ℤ := fromCols V1 X
  let C : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun l l' => a * (a * A (s l) (s l') - c (s l') * c (s l))
  have hAX : ∀ i l', (A * X) i l' = a * A i (s l') - c (s l') * c i := by
    intro i l'
    have hc : c i = ∑ k, A i k * v k := by rw [hceq]; rfl
    rw [Matrix.mul_apply, hc, Finset.mul_sum]
    simp only [X, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have hAV : ∀ i k, (A * V1) i k = c i := by
    intro i k; rw [hceq]; rfl
  have hvc : ∑ i, v i * c i = a := by rw [haeq, hceq]; rfl
  have hvA : ∀ l', ∑ i, v i * (A * X) i l' = 0 := by
    intro l'
    have hvAs : ∑ i, v i * A i (s l') = c (s l') := by
      rw [hceq]
      simp only [mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by rw [hA.apply (s l') i, mul_comm]
    simp only [hAX, mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ i, v i * (a * A i (s l')) = a * c (s l') := by
      rw [← hvAs, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, v i * (c (s l') * c i) = c (s l') * a := by
      rw [← hvc, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]; ring
  have hXM : ∀ (k : Type) (M : Matrix (Fin (n + 1)) k ℤ) (l : Fin n) (y : k),
      (Xᵀ * M) l y = a * M (s l) y - c (s l) * ∑ i, v i * M i y := by
    intro k M l y
    rw [Matrix.mul_apply, Finset.mul_sum]
    simp only [X, Matrix.transpose_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hXAX : Xᵀ * (A * X) = C := by
    ext l l'
    rw [hXM, hvA, mul_zero, sub_zero, hAX]
    rfl
  have hXAV : Xᵀ * (A * V1) = 0 := by
    ext l k
    rw [hXM]
    simp only [hAV, hvc, Matrix.zero_apply]
    ring
  have hVAV : V1ᵀ * (A * V1) = Matrix.of fun _ _ => a := by
    ext k k'
    rw [Matrix.mul_apply]
    simp only [hAV, V1, Matrix.transpose_apply, Matrix.of_apply]
    exact hvc
  have hVAX : V1ᵀ * (A * X) = 0 := by
    ext k l'
    rw [Matrix.mul_apply]
    exact hvA l'
  have hTAT : Tᵀ * A * T = fromBlocks (Matrix.of fun _ _ => a) 0 0 C := by
    rw [Matrix.mul_assoc]
    simp only [T, transpose_fromCols, mul_fromCols, fromRows_mul,
      fromCols_fromRows_eq_fromBlocks, hVAV, hVAX, hXAV, hXAX]
  have hC : C.IsSymm := by
    ext l l'
    simp only [C, Matrix.transpose_apply, Matrix.of_apply]
    rw [hA.apply (s l) (s l')]
    ring
  let e := (finCongr (Nat.add_comm n 1)).trans (finSumFinEquiv (m := 1) (n := n)).symm
  have hfa : f a = 1 := by rw [haeq]; exact ha
  have hTodd : Odd ((T.submatrix id e).det) := by
    rw [odd_iff_cast]
    by_contra h
    have h0 : ((T.submatrix id e).map f).det = 0 := by
      have hm : ((T.submatrix id e).map f).det = f (T.submatrix id e).det :=
        (RingHom.map_det f _).symm
      rw [hm]
      exact (hb _).resolve_right h
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hy0
    let z : Fin 1 ⊕ Fin n → ZMod 2 := y ∘ e.symm
    have hz : (T.map f) *ᵥ z = 0 := by
      rw [← hy, ← Matrix.submatrix_map]
      rw [Matrix.submatrix_mulVec_equiv]
      rfl
    have hrow : ∀ i, f (v i) * (z (Sum.inl 0) - ∑ l, f (c (s l)) * z (Sum.inr l)) +
        ∑ l, (if i = s l then z (Sum.inr l) else 0) = 0 := by
      intro i
      have hi := congrFun hz i
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, T,
        fromCols_apply_inl, fromCols_apply_inr, Pi.zero_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, V1, X, Matrix.of_apply] at hi
      have hl : ∀ l, f ((a * if i = s l then 1 else 0) - c (s l) * v i) * z (Sum.inr l) =
          (if i = s l then z (Sum.inr l) else 0) - f (v i) * (f (c (s l)) * z (Sum.inr l)) := by
        intro l
        rw [map_sub, map_mul, map_mul, hfa, one_mul, apply_ite f, map_one, map_zero]
        split_ifs <;> ring
      refine Eq.trans ?_ hi
      simp only [hl, Finset.sum_sub_distrib]
      rw [mul_sub, Finset.mul_sum]
      ring
    have hmain : z (Sum.inl 0) - ∑ l, f (c (s l)) * z (Sum.inr l) = 0 := by
      have := hrow j
      have h0 : (∑ l, if j = s l then z (Sum.inr l) else 0) = 0 :=
        Finset.sum_eq_zero fun l _ => if_neg (Fin.succAbove_ne j l).symm
      rw [hj, one_mul, h0, add_zero] at this
      exact this
    have hr : ∀ l, z (Sum.inr l) = 0 := by
      intro l
      have := hrow (s l)
      rw [hmain, mul_zero, zero_add, Finset.sum_eq_single l] at this
      · simpa using this
      · intro l' _ hl'
        exact if_neg fun h => hl' (Fin.succAbove_right_injective h).symm
      · simp
    have hl : z (Sum.inl 0) = 0 := by simpa [hr] using hmain
    have hz0 : z = 0 := by
      funext q
      rcases q with q | q
      · rw [Subsingleton.elim q 0]; exact hl
      · exact hr q
    funext q
    have := congrFun hz0 (e q)
    simpa [z] using this
  have hdetC : Odd C.det := by
    have h1 : ((T.submatrix id e)ᵀ * A * (T.submatrix id e)) =
        (Tᵀ * A * T).submatrix e e := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self,
      hTAT, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one, Matrix.of_apply] at h2
    have h3 : Odd (a * C.det) := h2 ▸ (hTodd.mul hdet).mul hTodd
    exact (Int.odd_mul.mp h3).2
  refine ⟨T, C, by rw [← haeq]; exact hTAT, hC, hdetC, ?_, hTodd⟩
  rcases hgood with h | ⟨i, hi⟩
  · exact Or.inl h
  right
  obtain ⟨k, hkj, hk⟩ : ∃ k, k ≠ j ∧ f (A k k) ≠ f (c k) := by
    by_contra h
    push Not at h
    have hsum : ∑ k, (f (A k k) - f (c k)) * f (v k) = 0 := by
      have h2 : ∑ k, f (c k) * f (v k) = 1 := by
        rw [← hfa, ← hvc, map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_comm]
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hq, ha', h2, sub_self]
    rw [Finset.sum_eq_single j] at hsum
    · rw [hj, mul_one, sub_eq_zero] at hsum
      by_cases hij : i = j
      · subst hij; rw [hceq] at hsum; exact hi hsum
      · have := h i hij; rw [hceq] at this; exact hi this
    · intro k _ hk
      rw [h k hk, sub_self, zero_mul]
    · simp
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hkj
  refine ⟨l, ?_⟩
  rw [odd_iff_cast]
  have hCll : C l l = a * (a * A k k - c k * c k) := by
    simp only [C, Matrix.of_apply, s, hl]
  change f (C l l) = 1
  rw [hCll, map_mul, map_sub, map_mul, map_mul, hfa, one_mul, one_mul]
  have key : ∀ x y : ZMod 2, x ≠ y → x - y * y = 1 := by decide
  exact key _ _ hk

/-- **Odd unimodular forms diagonalise over `ℤ_(2)`.**  `A` symmetric over `ℤ` with `det A` odd
    and some odd diagonal entry: there is an integer `T` of odd determinant with `Tᵀ A T`
    diagonal with odd entries. -/
theorem odd_unimodular_diagonalizes : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.IsSymm →
    Odd A.det → (n = 0 ∨ ∃ i, Odd (A i i)) →
    ∃ (T : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
      Odd T.det ∧ Tᵀ * A * T = diagonal d ∧ ∀ i, Odd (d i) := by
  intro n
  induction n with
  | zero =>
    intro A _ _ _
    refine ⟨1, fun i => i.elim0, by simp, ?_, fun i => i.elim0⟩
    ext i; exact i.elim0
  | succ n ih =>
    intro A hA hdet hodd
    obtain ⟨i0, hi0⟩ := hodd.resolve_left (Nat.succ_ne_zero n)
    obtain ⟨v, hv, hgood⟩ : ∃ v : Fin (n + 1) → ℤ, Odd (v ⬝ᵥ (A *ᵥ v)) ∧
        (n = 0 ∨ ∃ i, ((A i i : ℤ) : ZMod 2) ≠ (((A *ᵥ v) i : ℤ) : ZMod 2)) := by
      cases n with
      | zero =>
        refine ⟨Pi.single i0 1, ?_, Or.inl rfl⟩
        rw [mulVec_single_one, single_dotProduct, one_mul]
        exact hi0
      | succ m =>
        let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
        have hdet' : (A.map f).det ≠ 0 := by
          have hm : (A.map f).det = f A.det := (RingHom.map_det f A).symm
          rw [hm, show f A.det = 1 from (odd_iff_cast _).mp hdet]
          exact one_ne_zero
        obtain ⟨w, hw, i, hi⟩ := exists_good_vector (A.map f) (hA.map f) hdet' i0
          ((odd_iff_cast _).mp hi0)
        have hsur : ∀ x : ZMod 2, ∃ z : ℤ, f z = x := fun x => ZMod.intCast_surjective x
        choose z hz using fun k => hsur (w k)
        have hfz : f ∘ z = w := funext hz
        have hmv : ∀ k, f ((A *ᵥ z) k) = ((A.map f) *ᵥ w) k := fun k => by
          rw [RingHom.map_mulVec, hfz]
        refine ⟨z, ?_, Or.inr ⟨i, ?_⟩⟩
        · rw [odd_iff_cast]
          change f (z ⬝ᵥ (A *ᵥ z)) = 1
          rw [RingHom.map_dotProduct, hfz, ← hw]
          congr 1
          funext k
          exact hmv k
        · change f (A i i) ≠ f ((A *ᵥ z) i)
          rw [hmv]
          exact hi
    obtain ⟨T, C, hTAT, hC, hCdet, hCodd, hTodd⟩ := split_step A hA hdet v hv hgood
    obtain ⟨T2, d2, hT2, hT2C, hd2⟩ := ih C hC hCdet hCodd
    let e := (finCongr (Nat.add_comm n 1)).trans (finSumFinEquiv (m := 1) (n := n)).symm
    let B : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℤ := fromBlocks 1 0 0 T2
    let dd : Fin 1 ⊕ Fin n → ℤ := Sum.elim (fun _ => v ⬝ᵥ (A *ᵥ v)) d2
    refine ⟨T.submatrix id e * B.submatrix e e, dd ∘ e, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self]
      refine hTodd.mul ?_
      simp only [B, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
      exact hT2
    · have h1 : (T.submatrix id e)ᵀ * A * (T.submatrix id e) =
          (Tᵀ * A * T).submatrix e e := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      have h2 : Bᵀ * (Tᵀ * A * T) * B = diagonal dd := by
        rw [hTAT]
        simp only [B, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
          Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
          hT2C]
        ext p q
        rcases p with p | p <;> rcases q with q | q
        · rw [Subsingleton.elim p q]; simp [dd]
        · simp [dd]
        · simp [dd]
        · simp [dd, diagonal_apply]
      calc (T.submatrix id e * B.submatrix e e)ᵀ * A * (T.submatrix id e * B.submatrix e e)
          = (B.submatrix e e)ᵀ * ((T.submatrix id e)ᵀ * A * (T.submatrix id e)) *
              (B.submatrix e e) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = (Bᵀ * (Tᵀ * A * T) * B).submatrix e e := by
            rw [h1, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
        _ = diagonal (dd ∘ e) := by rw [h2, submatrix_diagonal_equiv]
    · intro i
      change Odd (dd (e i))
      rcases e i with p | p
      · exact hv
      · exact hd2 p

/-! ## Part 2. The 2-adic data of the diagonalisation -/

lemma odd_sq_zmod8 {y : ℤ} (hy : Odd y) : ((y : ZMod 8)) ^ 2 = 1 := by
  obtain ⟨m, rfl⟩ := hy
  have h : ∀ x : ZMod 8, (2 * x + 1) ^ 2 = 1 := by decide
  push_cast
  exact h _

/-- The norm of a characteristic vector is `Σ d_i (mod 8)` in any odd diagonalisation. -/
theorem sum_diag_of_char {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℤ) (d w : Fin n → ℤ)
    (hT : Odd T.det) (hTAT : Tᵀ * A * T = diagonal d) (hd : ∀ i, Odd (d i))
    (hchar : ∀ x : Fin n → ℤ,
      ((x ⬝ᵥ A *ᵥ x : ℤ) : ZMod 2) = ((w ⬝ᵥ A *ᵥ x : ℤ) : ZMod 2)) :
    ((∑ i, d i : ℤ) : ZMod 8) = ((w ⬝ᵥ A *ᵥ w : ℤ) : ZMod 8) := by
  obtain ⟨y, hy⟩ : ∃ y, y = T.adjugate *ᵥ w := ⟨_, rfl⟩
  have hTy : T *ᵥ y = T.det • w := by
    rw [hy, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have hbil : ∀ x z : Fin n → ℤ, (T *ᵥ x) ⬝ᵥ (A *ᵥ (T *ᵥ z)) = x ⬝ᵥ (diagonal d *ᵥ z) := by
    intro x z
    rw [← hTAT, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have hyodd : ∀ i, Odd (y i) := by
    intro i
    have h1 := hchar (T *ᵥ Pi.single i 1)
    have h2 : (T *ᵥ Pi.single i 1) ⬝ᵥ (A *ᵥ (T *ᵥ Pi.single i 1)) = d i := by
      rw [hbil, single_dotProduct, one_mul, mulVec_single_one]
      simp [col_apply]
    have h3 : T.det * (w ⬝ᵥ (A *ᵥ (T *ᵥ Pi.single i 1))) = y i * d i := by
      have : (T.det • w) ⬝ᵥ (A *ᵥ (T *ᵥ Pi.single i 1)) = y i * d i := by
        rw [← hTy, hbil, mulVec_single_one]
        have : (diagonal d).col i = Pi.single i (d i) := by
          ext k
          rw [col_apply, diagonal_apply, Pi.single_apply]
          split_ifs with h
          · rw [h]
          · rfl
        rw [this, dotProduct_single]
      rwa [smul_dotProduct, smul_eq_mul] at this
    have h4 := congrArg (Int.cast (R := ZMod 2)) h3
    rw [h2, (odd_iff_cast _).mp (hd i)] at h1
    rw [Int.cast_mul, Int.cast_mul, ← h1, (odd_iff_cast _).mp hT, (odd_iff_cast _).mp (hd i),
      mul_one, mul_one] at h4
    exact (odd_iff_cast _).mpr h4.symm
  have hnorm : y ⬝ᵥ (diagonal d *ᵥ y) = T.det ^ 2 * (w ⬝ᵥ A *ᵥ w) := by
    rw [← hbil, hTy, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hsum : y ⬝ᵥ (diagonal d *ᵥ y) = ∑ i, d i * y i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]; ring
  rw [hsum] at hnorm
  have h := congrArg (Int.cast (R := ZMod 8)) hnorm
  rw [Int.cast_mul, Int.cast_pow, odd_sq_zmod8 hT, one_mul] at h
  rw [← h, Int.cast_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, Int.cast_pow, odd_sq_zmod8 (hyodd i), mul_one]

/-- The value of the 2-adic Hilbert symbol on a pair of odd integers (Serre III, Thm. 1):
    `-1` iff both are `3 mod 4`.  Here it is a definition; the identification is not formalised. -/
def hil2 (u v : ℤ) : ℤ := if u % 4 = 3 ∧ v % 4 = 3 then -1 else 1

/-- `∏_{i<j} hil2 (d i) (d j)`. -/
def hasse2 {n : ℕ} (d : Fin n → ℤ) : ℤ := ∏ i, ∏ j ∈ Finset.Ioi i, hil2 (d i) (d j)

private def cnt {n : ℕ} (d : Fin n → ℤ) : ℕ := (Finset.univ.filter fun i => d i % 4 = 3).card

private lemma cnt_succ {n : ℕ} (d : Fin (n + 1) → ℤ) :
    cnt d = (if d 0 % 4 = 3 then 1 else 0) + cnt (fun i => d i.succ) := by
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

lemma hasse2_eq_pow : ∀ {n : ℕ} (d : Fin n → ℤ), hasse2 d = (-1) ^ (cnt d).choose 2 := by
  intro n
  induction n with
  | zero => intro d; simp [hasse2, cnt]
  | succ n ih =>
    intro d
    have hsplit : hasse2 d =
        (∏ j : Fin n, hil2 (d 0) (d j.succ)) * hasse2 (fun i => d i.succ) := by
      unfold hasse2
      rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [Fin.prod_Ioi_succ]
    rw [hsplit, ih, cnt_succ d]
    by_cases h0 : d 0 % 4 = 3
    · have h1 : (∏ j : Fin n, hil2 (d 0) (d j.succ)) = (-1) ^ cnt (fun i => d i.succ) := by
        unfold hil2 cnt
        simp only [h0, true_and]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rw [h1, if_pos h0, ← pow_add, Nat.add_comm 1, Nat.choose_succ_succ', Nat.choose_one_right]
    · have h1 : (∏ j : Fin n, hil2 (d 0) (d j.succ)) = 1 :=
        Finset.prod_eq_one fun j _ => if_neg fun h => h0 h.1
      rw [h1, one_mul, if_neg h0, Nat.zero_add]

/-- Invariant linking sum, product and number of entries `3 mod 4` of odd residues mod 8. -/
private def Inv (s p : ZMod 8) (t : ZMod 4) : Prop :=
  s = 2 * (t.val : ZMod 8) + (if p = 5 ∨ p = 7 then 4 else 0) ∧
  ((p = 3 ∨ p = 7) ↔ t.val % 2 = 1) ∧ (p = 1 ∨ p = 3 ∨ p = 5 ∨ p = 7)

private instance (s p : ZMod 8) (t : ZMod 4) : Decidable (Inv s p t) := by
  unfold Inv; infer_instance

private lemma inv_step : ∀ r : ZMod 8, (r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) →
    ∀ (s p : ZMod 8) (t : ZMod 4), Inv s p t →
      Inv (r - 1 + s) (r * p) ((if r = 3 ∨ r = 7 then 1 else 0) + t) := by decide +kernel

private lemma odd_res {x : ℤ} (hx : Odd x) :
    ((x : ZMod 8) = 1 ∨ (x : ZMod 8) = 3 ∨ (x : ZMod 8) = 5 ∨ (x : ZMod 8) = 7) ∧
    (((x : ZMod 8) = 3 ∨ (x : ZMod 8) = 7) ↔ x % 4 = 3) := by
  obtain ⟨m, hm⟩ := hx
  have h8 : (x : ZMod 8) = ((x % 8 : ℤ) : ZMod 8) := (ZMod.intCast_mod x 8).symm
  have hr : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  have h4 : x % 4 = (x % 8) % 4 := by omega
  rw [h8, h4]
  rcases hr with h | h | h | h <;> rw [h] <;> decide

private lemma inv_finset {n : ℕ} (d : Fin n → ℤ) (hd : ∀ i, Odd (d i)) (s : Finset (Fin n)) :
    Inv (∑ i ∈ s, ((d i : ZMod 8) - 1)) (∏ i ∈ s, (d i : ZMod 8))
      ((s.filter fun i => d i % 4 = 3).card : ZMod 4) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero]
    decide
  | insert a s ha ih =>
    have hr := odd_res (hd a)
    have hstep := inv_step _ hr.1 _ _ _ ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.filter_insert]
    by_cases h : d a % 4 = 3
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp [ha]), Nat.cast_succ, add_comm _ (1 : ZMod 4)]
      rwa [if_pos (hr.2.mpr h)] at hstep
    · rw [if_neg h]
      rwa [if_neg (fun e => h (hr.2.mp e)), zero_add] at hstep

/-- 22 odd numbers with `Σ ≡ 2` and `∏ ≡ 1 (mod 8)` have `hasse2 = -1`. -/
theorem hasse2_eq_neg_one (d : Fin 22 → ℤ) (hd : ∀ i, Odd (d i))
    (hs : ((∑ i, d i : ℤ) : ZMod 8) = 2) (hp : ((∏ i, d i : ℤ) : ZMod 8) = 1) :
    hasse2 d = -1 := by
  have h := inv_finset d hd Finset.univ
  rw [Finset.sum_sub_distrib, ← Int.cast_sum, hs, ← Int.cast_prod, hp] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  have key : ∀ t : ZMod 4, Inv (2 - (22 : ℕ) • 1) 1 t → t.val = 2 := by decide +kernel
  have ht := key _ h
  rw [ZMod.val_natCast] at ht
  have ht' : cnt d % 4 = 2 := ht
  rw [hasse2_eq_pow]
  apply Odd.neg_one_pow
  obtain ⟨q, hq⟩ : ∃ q, cnt d = 4 * q + 2 := ⟨cnt d / 4, by omega⟩
  have hc : (cnt d).choose 2 = (2 * q + 1) * (4 * q + 1) := by
    rw [Nat.choose_two_right, hq, show 4 * q + 2 - 1 = 4 * q + 1 by omega,
      show (4 * q + 2) * (4 * q + 1) = 2 * ((2 * q + 1) * (4 * q + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hc]
  exact (odd_two_mul_add_one q).mul ⟨2 * q, by ring⟩

/-! ## Part 3. Generic rational congruence and bordered forms -/

/-- Entrywise cast to `ℚ`. -/
abbrev toQ {α β : Type*} (A : Matrix α β ℤ) : Matrix α β ℚ := A.map (Int.castRingHom ℚ)

/-- Rational congruence of Gram matrices: `P F Pᵀ = G` with `P` two-sided invertible. -/
def IsCongr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : Matrix α α ℚ) (G : Matrix β β ℚ) : Prop :=
  ∃ (P : Matrix β α ℚ) (R : Matrix α β ℚ), P * R = 1 ∧ R * P = 1 ∧ P * F * Pᵀ = G

lemma IsCongr.trans {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] {F : Matrix α α ℚ} {G : Matrix β β ℚ} {H : Matrix γ γ ℚ}
    (h1 : IsCongr F G) (h2 : IsCongr G H) : IsCongr F H := by
  obtain ⟨P, R, hPR, hRP, hP⟩ := h1
  obtain ⟨P', R', hPR', hRP', hP'⟩ := h2
  refine ⟨P' * P, R * R', ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hPR, Matrix.one_mul, hPR']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R', hRP', Matrix.one_mul, hRP]
  · rw [← hP', ← hP]
    simp only [transpose_mul, Matrix.mul_assoc]

lemma IsCongr.symm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {F : Matrix α α ℚ} {G : Matrix β β ℚ} (h : IsCongr F G) : IsCongr G F := by
  obtain ⟨P, R, hPR, hRP, hP⟩ := h
  refine ⟨R, P, hRP, hPR, ?_⟩
  rw [← hP]
  calc R * (P * F * Pᵀ) * Rᵀ = (R * P) * F * (R * P)ᵀ := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = F := by rw [hRP, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Build a congruence between equinumerous index types from nonsingularity of the target. -/
lemma isCongr_of_det {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (F : Matrix α α ℚ) (G : Matrix β β ℚ) (P : Matrix β α ℚ)
    (h : P * F * Pᵀ = G) (hG : G.det ≠ 0) : IsCongr F G := by
  have hPR : P * (F * Pᵀ * G⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h,
      Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG)]
  exact ⟨P, _, hPR, (Matrix.mul_eq_one_comm_of_equiv e.symm).mp hPR, h⟩

/-- The form `I_7 ⊥ M`. -/
abbrev plusI7 {β : Type*} (M : Matrix β β ℚ) : Matrix (Fin 7 ⊕ β) (Fin 7 ⊕ β) ℚ :=
  fromBlocks 1 0 0 M

/-- Adding `I_7` preserves congruence. -/
lemma IsCongr.plusI7 {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {F : Matrix α α ℚ} {G : Matrix β β ℚ} (h : IsCongr F G) :
    IsCongr (MsSHasseW15.plusI7 F) (MsSHasseW15.plusI7 G) := by
  obtain ⟨P, R, hPR, hRP, hP⟩ := h
  refine ⟨fromBlocks 1 0 0 P, fromBlocks 1 0 0 R, ?_, ?_, ?_⟩
  · simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, hPR, fromBlocks_one]
  · simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, hRP, fromBlocks_one]
  · simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hP]

/-- `F` is `ℚ`-congruent to an odd diagonal form of rank 22 with `Σ ≡ 2`, `∏ ≡ 1 (mod 8)` and
    `hasse2 = -1`. -/
def HasW15Data {β : Type*} [Fintype β] [DecidableEq β] (F : Matrix β β ℚ) : Prop :=
  ∃ d : Fin 22 → ℤ, (∀ i, Odd (d i)) ∧ IsCongr F (diagonal fun i => (d i : ℚ)) ∧
    ((∑ i, d i : ℤ) : ZMod 8) = 2 ∧ ((∏ i, d i : ℤ) : ZMod 8) = 1 ∧ hasse2 d = -1

/-- A bordered form `B ⊇ A` with `det B = k² ≠ 0` is `ℚ`-congruent to `A ⊥ ⟨det A⟩`. -/
lemma isCongr_border {n : ℕ} (B : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℚ) (hB : Bᵀ = B)
    (hA : B.toBlocks₁₁.det ≠ 0) (k : ℚ) (hk : k ≠ 0) (hBk : B.det = k ^ 2) :
    IsCongr B (fromBlocks B.toBlocks₁₁ 0 0 (diagonal fun _ : Fin 1 => B.toBlocks₁₁.det)) := by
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
  have hs : s 0 0 = k ^ 2 / A.det := by
    have h1 := congrArg Matrix.det hL
    rw [det_mul, det_mul, det_transpose, hLdet, one_mul, mul_one, det_fromBlocks_zero₁₂,
      det_fin_one s, hBk] at h1
    rw [h1, mul_div_cancel_left₀ _ hA]
  let E : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℚ :=
    fromBlocks 1 0 0 (diagonal fun _ : Fin 1 => A.det / k)
  have hE : E * fromBlocks A 0 0 s * Eᵀ = fromBlocks A 0 0 (diagonal fun _ : Fin 1 => A.det) := by
    simp only [E, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
      diagonal_transpose, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    congr 1
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, mul_diagonal, diagonal_mul,
      diagonal_apply_eq, hs]
    field_simp
  refine isCongr_of_det (Equiv.refl _) B _ (E * L) ?_ ?_
  · rw [← hE, ← hL]
    simp only [transpose_mul, Matrix.mul_assoc]
  · rw [det_fromBlocks_zero₁₂, det_diagonal, Fin.prod_univ_one]
    exact mul_ne_zero hA hA

end MsSHasseW15
end ConwayLattice

#print axioms ConwayLattice.MsSHasseW15.odd_iff_cast
#print axioms ConwayLattice.MsSHasseW15.quad_zmod2
#print axioms ConwayLattice.MsSHasseW15.exists_good_vector
#print axioms ConwayLattice.MsSHasseW15.split_step
#print axioms ConwayLattice.MsSHasseW15.odd_unimodular_diagonalizes
#print axioms ConwayLattice.MsSHasseW15.sum_diag_of_char
#print axioms ConwayLattice.MsSHasseW15.hasse2_eq_pow
#print axioms ConwayLattice.MsSHasseW15.hasse2_eq_neg_one
#print axioms ConwayLattice.MsSHasseW15.IsCongr.trans
#print axioms ConwayLattice.MsSHasseW15.IsCongr.symm
#print axioms ConwayLattice.MsSHasseW15.IsCongr.plusI7
#print axioms ConwayLattice.MsSHasseW15.isCongr_of_det
#print axioms ConwayLattice.MsSHasseW15.isCongr_border
