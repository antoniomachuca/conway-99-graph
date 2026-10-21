/-
  Conway/Z3FpfT6Links.lean

  Structural links and row identities for hypothesis hT6 (docs/hT6_structure.md,
  scratch/hT6_trackB_20261019.md).

  Let `SysT6 n G` hold with `n ≤ 5`.
  * `row_split_T`, `t_cov_mass`: for any triangle orbit `t` in the T-block `[1, n]` with
    partner `k = partner n G t`, `B t t = 2`, `B t 0 = 1`, `B t k = 1`, and `B t j = 0`
    for every other `j ∈ P n`.  The row sum 14 forces `∑_{j ∈ Cov n} B t j = 10`.
    (`T6C.cmass` is the special case of a T-T pair.)
  * `tn_link`: when `k` lies in the N-block `[6, 17-n]`, the orbit equation
    `B² + B = 12 I + 6 J` against `t` expands on `{0, t, k} ∪ Cov n` to
    `∑_{j ∈ Cov n} B t j * B k j = 2`.
  * `tt_disjoint_link`: when `t₁, t₂` are distinct triangle orbits of the T-block
    not matched by σ (`B t₁ t₂ = 0`), `∑_{j ∈ Cov n} B t₁ j * B t₂ j = 5`.
  * `shift1_to_N_in_N`, `shift1_N_not_self`: an orbit of `P n` with a shift-1 edge to an
    N-orbit lies in the N-block, and no N-orbit has a shift-1 loop.  With `lemB1` this
    makes the shift-1 permutation of `P n` a derangement of the N-block; that corollary
    is not stated as a theorem here.

  No case of `casesT6S` has been excluded from these identities so far (paper analysis in
  docs/hT6_structure.md, EXPLORED).

  Status: PROVED (choice-free), axioms [propext, Quot.sound] for every theorem below,
  per the `#print axioms` lines.
-/
import Conway.Z3FpfT6Cover

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z3FpfGroupRing
namespace T6Links
open T6 T6L T6S T6P T6C Z3FpfOrbitMatrix

section Links
variable {n : Nat} {G : Z3FpfGroupRing}

/-- Symmetry: a triangle orbit in `P` has no shift-1 or shift-2 edge to any other orbit of `P`. -/
theorem off_shift_symm (h : SysT6 n G) (t : Fin 33) (htP : P n t) (hd : G.S t t 1 = true)
    (k : Fin 33) (hkP : P n k) (hkt : k ≠ t) (s : Fin 3) (hs : s ≠ 0) :
    G.S t k s = false := by
  have hs' : -s ≠ 0 := f3_neg_ne s hs
  rw [show G.S t k s = G.S k t (-s) from G.sym k t s]
  exact off_shift h t htP hd k hkP hkt (-s) hs'

/-- The diagonal entry of a triangle orbit in the T-block is 2. -/
theorem B_diag_T (h : SysT6 n G) (hn : n ≤ 5) (t : Fin 33) (htT : 1 ≤ t.val ∧ t.val ≤ n) :
    G.toOrbitMatrix.B t t = 2 := by
  have hd : G.S t t 1 = true := (h.1 t).mpr (by have := htT.2; omega)
  exact (T6.B_diag2_iff G t).mpr hd

/-- A triangle orbit meets its partner with mass exactly 1. -/
theorem B_partner (h : SysT6 n G) (t : Fin 33) (htP : P n t) (hd : G.S t t 1 = true) :
    G.toOrbitMatrix.B t (partner n G t) = 1 := by
  have hkP := (partner_spec h t htP).1
  have hpart := (partner_spec h t htP).2
  have hne := partner_ne h t htP
  have e0 : G.S t (partner n G t) 0 = true := by rw [S0_symm]; exact hpart
  have e1 : G.S t (partner n G t) 1 = false :=
    off_shift_symm h t htP hd (partner n G t) hkP hne 1 (by decide)
  have e2 : G.S t (partner n G t) 2 = false :=
    off_shift_symm h t htP hd (partner n G t) hkP hne 2 (by decide)
  rw [toOrbitMatrix_B, sumFin_fin3, e0, e1, e2]
  rfl

/-- A triangle orbit meets no other orbit of `P n` outside `{t, partner n G t}`. -/
theorem B_other_P (h : SysT6 n G) (t : Fin 33) (htP : P n t) (hd : G.S t t 1 = true)
    (j : Fin 33) (hjP : P n j) (hjt : j ≠ t) (hjk : j ≠ partner n G t) :
    G.toOrbitMatrix.B t j = 0 := by
  apply B_zero
  intro s
  rcases f3_cases s with e | e | e
  · subst e
    rw [S0_symm]
    cases hv : G.S j t 0 with
    | false => rfl
    | true =>
      exfalso
      have eqk := partner_unique h t htP j hjP hv
      exact hjk eqk
  · subst e
    exact off_shift_symm h t htP hd j hjP hjt 1 (by decide)
  · subst e
    exact off_shift_symm h t htP hd j hjP hjt 2 (by decide)

/-- Any orbit in `P n` meets orbit 0 with mass 1. -/
theorem B_0_P (h : SysT6 n G) (j : Fin 33) (hjP : P n j) :
    G.toOrbitMatrix.B j 0 = 1 := by
  have hj1 : 1 ≤ j.val := by unfold P at hjP; omega
  have hr := h.2.2.1 j hj1
  have e0 : G.S j 0 0 = true := by
    rw [S0_symm]; exact (hr 0).mpr ⟨rfl, hjP⟩
  have e1 : G.S j 0 1 = false := by
    rw [G.sym 0 j 1]
    cases hv : G.S 0 j (-1) with
    | false => rfl
    | true => exact absurd ((hr (-1)).mp hv).1 (by decide)
  have e2 : G.S j 0 2 = false := by
    rw [G.sym 0 j 2]
    cases hv : G.S 0 j (-2) with
    | false => rfl
    | true => exact absurd ((hr (-2)).mp hv).1 (by decide)
  rw [toOrbitMatrix_B, sumFin_fin3, e0, e1, e2]
  rfl

/-- The row of any triangle orbit `t ∈ [1, n]` split into `{0, t, partner n G t}` and `Cov n`. -/
theorem row_split_T (h : SysT6 n G) (hn : n ≤ 5) (t : Fin 33) (htT : 1 ≤ t.val ∧ t.val ≤ n)
    (j : Fin 33) :
    G.toOrbitMatrix.B t j =
      (if j = t then 2 else 0) + (if j = 0 then 1 else 0) +
        (if j = partner n G t then 1 else 0) +
        (if Cov n j then G.toOrbitMatrix.B t j else 0) := by
  have htP : P n t := Or.inl htT
  have hd : G.S t t 1 = true := (h.1 t).mpr (by have := htT.2; omega)
  have ht0 : t ≠ 0 := ne0_of_pos t htT.1
  have hk := partner_spec h t htP
  have hk0 : partner n G t ≠ 0 := fun e => by
    have hp := hk.1; unfold P at hp; rw [e] at hp; omega
  have htk : t ≠ partner n G t := (partner_ne h t htP).symm
  if hjt : j = t then
    rw [hjt, if_pos rfl, if_neg ht0, if_neg htk, if_neg (not_cov_T hn t htT),
      B_diag_T h hn t htT]
  else if hj0 : j = 0 then
    rw [hj0, if_neg (Ne.symm ht0), if_pos rfl, if_neg (Ne.symm hk0), if_neg (not_cov_0 n),
      B_t0 h t htT]
  else if hjk : j = partner n G t then
    have hnotCov : ¬ Cov n (partner n G t) := fun hc => by
      have hp := hk.1; unfold P at hp; unfold Cov at hc
      cases hp with
      | inl h1 => cases hc with | inl h3 => omega | inr h4 => omega
      | inr h2 => cases hc with | inl h3 => omega | inr h4 => omega
    rw [hjk, if_neg (fun e => htk e.symm), if_neg hk0, if_pos rfl,
      if_neg hnotCov, B_partner h t htP hd]
  else
    rw [if_neg hjt, if_neg hj0, if_neg hjk]
    if hc : Cov n j then
      rw [if_pos hc]; exact pad3 _
    else
      rw [if_neg hc]
      show G.toOrbitMatrix.B t j = 0
      have hj1 := pos_of_ne0 j hj0
      if hjT : j.val ≤ n then
        exact B_other_P h t htP hd j (Or.inl ⟨hj1, hjT⟩) hjt hjk
      else if hj6 : j.val < 6 then
        exact absurd (Or.inl ⟨by omega, hj6⟩) hc
      else if hjN : j.val < 6 + (12 - n) then
        exact B_other_P h t htP hd j (Or.inr ⟨by omega, hjN⟩) hjt hjk
      else
        exact absurd (Or.inr (by omega)) hc

/-- PROVED (choice-free): axioms [propext, Quot.sound].
    Mass 10 on `Cov n` for every triangle orbit in the T-block. -/
theorem t_cov_mass (h : SysT6 n G) (hn : n ≤ 5) (t : Fin 33) (htT : 1 ≤ t.val ∧ t.val ≤ n) :
    sumFin (fun j => if Cov n j then G.toOrbitMatrix.B t j else 0) = 10 := by
  have hr : sumFin (fun j =>
      (if j = t then 2 else 0) + (if j = 0 then 1 else 0) +
        (if j = partner n G t then 1 else 0) +
        (if Cov n j then G.toOrbitMatrix.B t j else 0)) = 14 :=
    (sumFin_congr (row_split_T h hn t htT)).symm.trans (row_sum_sf G.toOrbitMatrix t)
  rw [sumFin_add, sumFin_add, sumFin_add] at hr
  have e1 : sumFin (fun j : Fin 33 => if j = t then (2 : Nat) else 0) = 2 :=
    sumFin_eq_single t (fun _ => 2)
  have e2 : sumFin (fun j : Fin 33 => if j = 0 then (1 : Nat) else 0) = 1 :=
    sumFin_eq_single 0 (fun _ => 1)
  have e3 : sumFin (fun j : Fin 33 => if j = partner n G t then (1 : Nat) else 0) = 1 :=
    sumFin_eq_single (partner n G t) (fun _ => 1)
  rw [e1, e2, e3] at hr
  omega

/-! ## Lemma tn_link: quadratic Cov product = 2 -/

/-- For two distinct orbits `i ≠ j`, the inner product of rows in B satisfies
    `∑_{l} B i l * B j l + B i j = 6`. -/
theorem srg_offdiag (G : Z3FpfGroupRing) (i j : Fin 33) (hij : i ≠ j) :
    sumFin (fun l => G.toOrbitMatrix.B i l * G.toOrbitMatrix.B j l) +
      G.toOrbitMatrix.B i j = 6 := by
  have h := Z3FpfOrbitMatrix.srg_sf G.toOrbitMatrix i j
  have hd : delta33 i j = 0 := if_neg hij
  have hsym : ∀ l, G.toOrbitMatrix.B l j = G.toOrbitMatrix.B j l :=
    fun l => G.toOrbitMatrix.degree_symmetry l j
  have hpt : (fun k => G.toOrbitMatrix.B i k * G.toOrbitMatrix.B k j) =
      (fun k => G.toOrbitMatrix.B i k * G.toOrbitMatrix.B j k) := by
    funext k; rw [hsym k]
  rw [hpt, hd] at h
  omega

/-- For a T-orbit `t` and its partner `k` in the N-block, the product on `{0, t, k}` is 3. -/
theorem tn_product_fixed (h : SysT6 n G) (hn : n ≤ 5) (t : Fin 33) (htT : 1 ≤ t.val ∧ t.val ≤ n)
    (hkN : 6 ≤ (partner n G t).val ∧ (partner n G t).val < 6 + (12 - n)) :
    G.toOrbitMatrix.B t 0 * G.toOrbitMatrix.B (partner n G t) 0 +
      G.toOrbitMatrix.B t t * G.toOrbitMatrix.B (partner n G t) t +
      G.toOrbitMatrix.B t (partner n G t) * G.toOrbitMatrix.B (partner n G t) (partner n G t) = 3 := by
  let k := partner n G t
  have htP : P n t := Or.inl htT
  have hkP : P n k := Or.inr hkN
  have hd : G.S t t 1 = true := (h.1 t).mpr (by have := htT.2; omega)
  have h0t : G.toOrbitMatrix.B t 0 = 1 := B_t0 h t htT
  have h0k : G.toOrbitMatrix.B k 0 = 1 := B_0_P h k hkP
  have htt : G.toOrbitMatrix.B t t = 2 := B_diag_T h hn t htT
  have hkt : G.toOrbitMatrix.B k t = 1 := by
    rw [G.toOrbitMatrix.degree_symmetry k t]
    exact B_partner h t htP hd
  have htk : G.toOrbitMatrix.B t k = 1 := B_partner h t htP hd
  have hkk : G.toOrbitMatrix.B k k = 0 := by
    cases hv : G.S k k 1 with
    | true =>
      have ht := (h.1 k).mp hv
      have := hkN.1; omega
    | false =>
      have hd0 : G.S k k 2 = false := by
        have := G.diag k; rw [← this]; exact hv
      rw [toOrbitMatrix_B, sumFin_fin3, G.loopless k, hv, hd0]; rfl
  rw [h0t, h0k, htt, hkt, htk, hkk]

/-- PROVED (choice-free): axioms [propext, Quot.sound].
    For any T-orbit `t` paired with an N-orbit `k`, `∑_{j ∈ Cov n} B t j * B k j = 2`. -/
theorem tn_link (h : SysT6 n G) (hn : n ≤ 5) (t : Fin 33) (htT : 1 ≤ t.val ∧ t.val ≤ n)
    (hkN : 6 ≤ (partner n G t).val ∧ (partner n G t).val < 6 + (12 - n)) :
    sumFin (fun j => if Cov n j then G.toOrbitMatrix.B t j * G.toOrbitMatrix.B (partner n G t) j else 0) = 2 := by
  let k := partner n G t
  have htk : t ≠ k := fun e => by
    have h1 := htT.2; have h2 := hkN.1
    have eqv : t.val = (partner n G t).val := congrArg Fin.val e
    omega
  have htk_val : G.toOrbitMatrix.B t k = 1 := by
    exact B_partner h t (Or.inl htT) ((h.1 t).mpr (by have := htT.2; omega))
  have hsrg := srg_offdiag G t k htk
  rw [htk_val] at hsrg
  have hsum : sumFin (fun l => G.toOrbitMatrix.B t l * G.toOrbitMatrix.B k l) = 5 := by omega
  have hpt : ∀ l, G.toOrbitMatrix.B t l * G.toOrbitMatrix.B k l =
      (if l = 0 then G.toOrbitMatrix.B t 0 * G.toOrbitMatrix.B k 0 else 0) +
      (if l = t then G.toOrbitMatrix.B t t * G.toOrbitMatrix.B k t else 0) +
      (if l = k then G.toOrbitMatrix.B t k * G.toOrbitMatrix.B k k else 0) +
      (if Cov n l then G.toOrbitMatrix.B t l * G.toOrbitMatrix.B k l else 0) := by
    intro l
    have hd : G.S t t 1 = true := (h.1 t).mpr (by have := htT.2; omega)
    if hl0 : l = 0 then
      rw [hl0, if_pos rfl, if_neg (ne0_of_pos t htT.1).symm,
        if_neg (fun e => by
          have := hkN.1
          have e' : (0 : Fin 33).val = (partner n G t).val := congrArg Fin.val e
          omega),
        if_neg (not_cov_0 n)]; omega
    else if hlt : l = t then
      rw [hlt, if_neg (ne0_of_pos t htT.1), if_pos rfl, if_neg htk,
        if_neg (not_cov_T hn t htT)]; omega
    else if hlk : l = k then
      rw [hlk, if_neg (fun e => by
          have := hkN.1
          have e' : (partner n G t).val = (0 : Fin 33).val := congrArg Fin.val e
          omega),
        if_neg (Ne.symm htk), if_pos rfl,
        if_neg (fun hc => by unfold Cov at hc; rcases hc with h1 | h2 <;> omega)]; omega
    else
      rw [if_neg hl0, if_neg hlt, if_neg hlk]
      if hc : Cov n l then
        rw [if_pos hc]; exact pad3 _
      else
        rw [if_neg hc]
        have hl1 := pos_of_ne0 l hl0
        if hlT : l.val ≤ n then
          have h0 := B_other_P h t (Or.inl htT) hd l (Or.inl ⟨hl1, hlT⟩) hlt hlk
          rw [h0, Nat.zero_mul]
        else if hl6 : l.val < 6 then
          exact absurd (Or.inl ⟨by omega, hl6⟩) hc
        else if hlN : l.val < 6 + (12 - n) then
          have h0 := B_other_P h t (Or.inl htT) hd l (Or.inr ⟨by omega, hlN⟩) hlt hlk
          rw [h0, Nat.zero_mul]
        else
          exact absurd (Or.inr (by omega)) hc
  have hsplit : sumFin (fun l =>
      (if l = 0 then G.toOrbitMatrix.B t 0 * G.toOrbitMatrix.B k 0 else 0) +
      (if l = t then G.toOrbitMatrix.B t t * G.toOrbitMatrix.B k t else 0) +
      (if l = k then G.toOrbitMatrix.B t k * G.toOrbitMatrix.B k k else 0) +
      (if Cov n l then G.toOrbitMatrix.B t l * G.toOrbitMatrix.B k l else 0)) = 5 :=
    (sumFin_congr hpt).symm.trans hsum
  rw [sumFin_add, sumFin_add, sumFin_add] at hsplit
  have e0 : sumFin (fun (l : Fin 33) => if l = 0 then G.toOrbitMatrix.B t 0 * G.toOrbitMatrix.B k 0 else 0) =
      G.toOrbitMatrix.B t 0 * G.toOrbitMatrix.B k 0 :=
    sumFin_eq_single (0 : Fin 33) (fun _ => G.toOrbitMatrix.B t 0 * G.toOrbitMatrix.B k 0)
  have et : sumFin (fun l => if l = t then G.toOrbitMatrix.B t t * G.toOrbitMatrix.B k t else 0) =
      G.toOrbitMatrix.B t t * G.toOrbitMatrix.B k t :=
    sumFin_eq_single t (fun _ => G.toOrbitMatrix.B t t * G.toOrbitMatrix.B k t)
  have ek : sumFin (fun l => if l = k then G.toOrbitMatrix.B t k * G.toOrbitMatrix.B k k else 0) =
      G.toOrbitMatrix.B t k * G.toOrbitMatrix.B k k :=
    sumFin_eq_single k (fun _ => G.toOrbitMatrix.B t k * G.toOrbitMatrix.B k k)
  rw [e0, et, ek] at hsplit
  have hfixed := tn_product_fixed h hn t htT hkN
  dsimp only [k] at hsplit
  omega

/-! ## Lemma tt_disjoint_link: disjoint T-orbits intersect on 5 orbits of Cov -/

/-- PROVED (choice-free): axioms [propext, Quot.sound].
    For two distinct triangle orbits of the T-block not paired by σ,
    `∑_{j ∈ Cov n} B t₁ j * B t₂ j = 5`. -/
theorem tt_disjoint_link (h : SysT6 n G) (hn : n ≤ 5) (t1 t2 : Fin 33)
    (h1T : 1 ≤ t1.val ∧ t1.val ≤ n) (h2T : 1 ≤ t2.val ∧ t2.val ≤ n)
    (ht : t1 ≠ t2) (hB12 : G.toOrbitMatrix.B t1 t2 = 0) :
    sumFin (fun j => if Cov n j then G.toOrbitMatrix.B t1 j * G.toOrbitMatrix.B t2 j else 0) = 5 := by
  have hsrg := srg_offdiag G t1 t2 ht
  rw [hB12] at hsrg
  have hsum : sumFin (fun l => G.toOrbitMatrix.B t1 l * G.toOrbitMatrix.B t2 l) = 6 := by omega
  have hpt : ∀ l, G.toOrbitMatrix.B t1 l * G.toOrbitMatrix.B t2 l =
      (if l = 0 then 1 else 0) +
      (if Cov n l then G.toOrbitMatrix.B t1 l * G.toOrbitMatrix.B t2 l else 0) := by
    intro l
    have hd1 : G.S t1 t1 1 = true := (h.1 t1).mpr (by have := h1T.2; omega)
    have hd2 : G.S t2 t2 1 = true := (h.1 t2).mpr (by have := h2T.2; omega)
    if hl0 : l = 0 then
      rw [hl0, if_pos rfl, if_neg (not_cov_0 n), B_t0 h t1 h1T, B_t0 h t2 h2T]
    else
      rw [if_neg hl0]
      if hc : Cov n l then
        rw [if_pos hc, Nat.zero_add]
      else
        rw [if_neg hc, Nat.add_zero]
        have hl1 := pos_of_ne0 l hl0
        if hlt1 : l = t1 then
          rw [hlt1, show G.toOrbitMatrix.B t2 t1 = 0 by rw [G.toOrbitMatrix.degree_symmetry]; exact hB12,
            Nat.mul_zero]
        else if hlt2 : l = t2 then
          rw [hlt2, hB12, Nat.zero_mul]
        else if hl1' : l = partner n G t1 then
          have h2z : G.toOrbitMatrix.B t2 l = 0 := by
            have hlP : P n l := by rw [hl1']; exact (partner_spec h t1 (Or.inl h1T)).1
            apply B_other_P h t2 (Or.inl h2T) hd2 l hlP hlt2
            intro hl2
            have ep : partner n G t1 = partner n G t2 := hl1'.symm.trans hl2
            have ept : partner n G (partner n G t1) = partner n G (partner n G t2) := by rw [ep]
            rw [partner_invol h t1 (Or.inl h1T), partner_invol h t2 (Or.inl h2T)] at ept
            exact ht ept
          rw [h2z, Nat.mul_zero]
        else
          if hlT : l.val ≤ n then
            have h1z := B_other_P h t1 (Or.inl h1T) hd1 l (Or.inl ⟨hl1, hlT⟩) hlt1 hl1'
            rw [h1z, Nat.zero_mul]
          else if hl6 : l.val < 6 then
            exact absurd (Or.inl ⟨by omega, hl6⟩) hc
          else if hlN : l.val < 6 + (12 - n) then
            have h1z := B_other_P h t1 (Or.inl h1T) hd1 l (Or.inr ⟨by omega, hlN⟩) hlt1 hl1'
            rw [h1z, Nat.zero_mul]
          else
            exact absurd (Or.inr (by omega)) hc
  have hsplit : sumFin (fun l =>
      (if l = 0 then 1 else 0) +
      (if Cov n l then G.toOrbitMatrix.B t1 l * G.toOrbitMatrix.B t2 l else 0)) = 6 :=
    (sumFin_congr hpt).symm.trans hsum
  rw [sumFin_add] at hsplit
  have e0 : sumFin (fun (l : Fin 33) => if l = 0 then (1 : Nat) else 0) = 1 := sumFin_eq_single (0 : Fin 33) _
  rw [e0] at hsplit
  omega

/-! ## Lemma phi_N: shift-1 permutation is fixed-point-free on the N-block -/

/-- Any orbit `k ∈ P n` with a shift-1 edge to an N-orbit `j` cannot lie in the T-block. -/
theorem shift1_to_N_not_T (h : SysT6 n G) (hn : n ≤ 5) (j : Fin 33)
    (hjN : 6 ≤ j.val ∧ j.val < 6 + (12 - n)) (k : Fin 33) (hkT : 1 ≤ k.val ∧ k.val ≤ n) :
    G.S k j 1 = false := by
  have hd : G.S k k 1 = true := (h.1 k).mpr (by have := hkT.2; omega)
  have hkj : j ≠ k := fun e => by
    have h1 := hkT.2; have h2 := hjN.1; rw [← e] at h1; omega
  have hjP : P n j := Or.inr hjN
  have hkP : P n k := Or.inl hkT
  exact off_shift_symm h k hkP hd j hjP hkj 1 (by decide)

/-- The unique orbit `k ∈ P n` with `G.S k j 1 = true` (`lemB1`) must lie in the N-block. -/
theorem shift1_to_N_in_N (h : SysT6 n G) (hn : n ≤ 5) (j : Fin 33)
    (hjN : 6 ≤ j.val ∧ j.val < 6 + (12 - n)) (k : Fin 33) (hkP : P n k)
    (hs1 : G.S k j 1 = true) : 6 ≤ k.val ∧ k.val < 6 + (12 - n) := by
  rcases hkP with hkT | hkN'
  · exfalso
    have hf := shift1_to_N_not_T h hn j hjN k hkT
    rw [hf] at hs1
    exact Bool.false_ne_true hs1
  · exact hkN'

/-- An orbit in the N-block has no shift-1 self loop (not a triangle orbit). -/
theorem shift1_N_not_self (h : SysT6 n G) (_hn : n ≤ 5) (j : Fin 33)
    (hjN : 6 ≤ j.val ∧ j.val < 6 + (12 - n)) : G.S j j 1 = false := by
  cases hv : G.S j j 1 with
  | false => rfl
  | true =>
    have ht := (h.1 j).mp hv
    have := hjN.1; omega

end Links

#print axioms off_shift_symm
#print axioms B_diag_T
#print axioms B_partner
#print axioms B_other_P
#print axioms B_0_P
#print axioms row_split_T
#print axioms t_cov_mass
#print axioms srg_offdiag
#print axioms tn_product_fixed
#print axioms tn_link
#print axioms tt_disjoint_link
#print axioms shift1_to_N_not_T
#print axioms shift1_to_N_in_N
#print axioms shift1_N_not_self

end T6Links
end Z3FpfGroupRing
end Matrix99
