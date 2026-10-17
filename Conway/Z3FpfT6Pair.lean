/-
  Conway/Z3FpfT6Pair.lean

  A shift-0 edge between two triangle neighbours of orbit 0 (a "T-T pair" of the
  matching σ) in a normalized t = 6 frame forces `n ≥ 3` (`tt_pair_n_ge3`).

  Argument (vertices are pairs (orbit, shift)): let t₁, t₂ be triangle orbits in
  `P n` with `S t₁ t₂ 0`.
  * `off_shift`: for a triangle orbit t ∈ P, no other k ∈ P has `S k t s` with
    s ≠ 0 (lemB1/lemB2: the term k = t already uses the single slot).  With σ this
    leaves t₁, t₂ without edges to the N-block [6, 17-n] (`no_edge_N`).
  * `excl_same`: an orbit j ≠ t has at most one shift with `S t j s`
    (group-ring equation (t, t, s - s'), λ = 1 on the g-triangle of t).
  * `excl_cross`: an orbit j ∉ {0, t₁, t₂} cannot meet both t₁ and t₂
    (equation (t₁, t₂, 0) with the common neighbour 0, or (t₁, t₂, u) with the
    common neighbours t₁, t₂: λ = 1, μ = 2).
  * So every orbit j ≥ 18 - n carries at most one edge to {t₁, t₂}, while each
    of t₁, t₂ has mass ≥ 12 - n on the orbits ≥ 6: 2(12 - n) ≤ 15 + n.

  Consequence: the σ case (n, b) = (2, 0) of `CnfT6S` is impossible
  (`no_case_2_0`).

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.Z3FpfT6Sigma

namespace Matrix99
open ConwayOrbit

namespace Z3FpfGroupRing
namespace T6P
open T6 T6L T6S Z3FpfOrbitMatrix

/-! ## Fin 3 arithmetic and small sums -/

theorem f3_cases : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
theorem f3_sub_ne : ∀ a b : Fin 3, a ≠ b → a - b ≠ 0 := by decide
theorem f3_neg_ne : ∀ u : Fin 3, u ≠ 0 → -u ≠ 0 := by decide
theorem f3_dbl_ne : ∀ u : Fin 3, u ≠ 0 → u - -u ≠ 0 := by decide
theorem f3_back : ∀ s s' : Fin 3, -((s - s') - s) = s' := by decide
theorem f3_zero_sub : ∀ s : Fin 3, -(0 - s) = s := by decide
theorem f3_sub_self : ∀ u : Fin 3, u - u = 0 := by decide
theorem f3_sub_zero : ∀ u : Fin 3, u - 0 = u := by decide

theorem le_sumFin3 (f : Fin 3 → Nat) (v : Fin 3) : f v ≤ sumFin f := by
  rw [sumFin_fin3]
  rcases f3_cases v with e | e | e <;> (subst e; omega)

theorem sum_ge_three (f : Fin 33 → Nat) {x y z : Fin 33} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : f x + f y + f z ≤ sumFin f := by
  have hpt : ∀ i, ((if i = x then f i else 0) + (if i = y then f i else 0)) +
      (if i = z then f i else 0) ≤ f i := by
    intro i
    if hix : i = x then
      rw [if_pos hix, if_neg (fun e => hxy (hix.symm.trans e)),
        if_neg (fun e => hxz (hix.symm.trans e))]; omega
    else if hiy : i = y then
      rw [if_neg hix, if_pos hiy, if_neg (fun e => hyz (hiy.symm.trans e))]; omega
    else if hiz : i = z then
      rw [if_neg hix, if_neg hiy, if_pos hiz]; omega
    else
      rw [if_neg hix, if_neg hiy, if_neg hiz]; omega
  have h := sumFin_le hpt
  rw [sumFin_add, sumFin_add, sumFin_eq_single x f, sumFin_eq_single y f,
    sumFin_eq_single z f] at h
  exact h

/-- Two Boolean rows over `Fin 3`, pairwise exclusive, carry at most one `true`. -/
theorem count_le_one (p q : Fin 3 → Bool)
    (hpp : ∀ s s' : Fin 3, s ≠ s' → p s = true → p s' = true → False)
    (hqq : ∀ s s' : Fin 3, s ≠ s' → q s = true → q s' = true → False)
    (hpq : ∀ s s' : Fin 3, p s = true → q s' = true → False) :
    sumFin (fun s : Fin 3 => if p s = true then 1 else 0) +
      sumFin (fun s : Fin 3 => if q s = true then 1 else 0) ≤ 1 := by
  rw [sumFin_fin3, sumFin_fin3]
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;>
    cases k0 : q 0 <;> cases k1 : q 1 <;> cases k2 : q 2 <;>
    first
    | decide
    | exact (hpp 0 1 (by decide) h0 h1).elim
    | exact (hpp 0 2 (by decide) h0 h2).elim
    | exact (hpp 1 2 (by decide) h1 h2).elim
    | exact (hqq 0 1 (by decide) k0 k1).elim
    | exact (hqq 0 2 (by decide) k0 k2).elim
    | exact (hqq 1 2 (by decide) k1 k2).elim
    | exact (hpq 0 0 h0 k0).elim
    | exact (hpq 0 1 h0 k1).elim
    | exact (hpq 0 2 h0 k2).elim
    | exact (hpq 1 0 h1 k0).elim
    | exact (hpq 1 1 h1 k1).elim
    | exact (hpq 1 2 h1 k2).elim
    | exact (hpq 2 0 h2 k0).elim
    | exact (hpq 2 1 h2 k1).elim
    | exact (hpq 2 2 h2 k2).elim

/-! ## Group-ring exclusions -/

/-- inner sum of the group-ring equation `(i, j, s)` at the middle orbit `k` -/
def inner (G : Z3FpfGroupRing) (i j : Fin 33) (s : Fin 3) (k : Fin 33) : Nat :=
  sumFin (fun u : Fin 3 => if G.S i k u = true ∧ G.S k j (s - u) = true then 1 else 0)

theorem inner_ge (G : Z3FpfGroupRing) (i k j : Fin 33) (s v : Fin 3)
    (h1 : G.S i k v = true) (h2 : G.S k j (s - v) = true) : 1 ≤ inner G i j s k := by
  have hv := le_sumFin3
    (fun u : Fin 3 => if G.S i k u = true ∧ G.S k j (s - u) = true then (1 : Nat) else 0) v
  have e : (if G.S i k v = true ∧ G.S k j (s - v) = true then (1 : Nat) else 0) = 1 :=
    if_pos ⟨h1, h2⟩
  have hv' : (if G.S i k v = true ∧ G.S k j (s - v) = true then (1 : Nat) else 0) ≤
      inner G i j s k := hv
  omega

theorem eq_inner (G : Z3FpfGroupRing) (i j : Fin 33) (s : Fin 3) :
    sumFin (inner G i j s) + (if G.S i j s = true then 1 else 0) =
      2 + 12 * (if i = j ∧ s = 0 then 1 else 0) := G.eq i j s

theorem S_d (G : Z3FpfGroupRing) (t : Fin 33) (hd : G.S t t 1 = true) (u : Fin 3)
    (hu : u ≠ 0) : G.S t t u = true := by
  rcases f3_cases u with e | e | e
  · exact absurd e hu
  · rw [e]; exact hd
  · rw [e, ← G.diag t]; exact hd

/-- An orbit `j ≠ t` meets a triangle orbit `t` in at most one shift. -/
theorem excl_same (G : Z3FpfGroupRing) (t j : Fin 33) (hd : G.S t t 1 = true) (hjt : j ≠ t)
    (s s' : Fin 3) (hss : s ≠ s') (h1 : G.S t j s = true) (h2 : G.S t j s' = true) :
    False := by
  have hu := f3_sub_ne s s' hss
  have he := eq_inner G t t (s - s')
  rw [if_pos (S_d G t hd _ hu), if_neg (fun hc : t = t ∧ s - s' = 0 => hu hc.2)] at he
  have i1 : 1 ≤ inner G t t (s - s') t :=
    inner_ge G t t t (s - s') (-(s - s')) (S_d G t hd _ (f3_neg_ne _ hu))
      (S_d G t hd _ (f3_dbl_ne _ hu))
  have i2 : 1 ≤ inner G t t (s - s') j :=
    inner_ge G t j t (s - s') s h1 (by rw [G.sym t j, f3_back]; exact h2)
  have := Z3Fixed3OrbitMatrix.sum_ge_two (inner G t t (s - s')) (Ne.symm hjt)
  omega

/-- An orbit `j ∉ {0, t₁, t₂}` cannot meet both orbits of a shift-0 pair of triangle
    orbits that are both adjacent to orbit 0. -/
theorem excl_cross (G : Z3FpfGroupRing) (t1 t2 j : Fin 33) (hd1 : G.S t1 t1 1 = true)
    (hd2 : G.S t2 t2 1 = true) (h12 : G.S t1 t2 0 = true)
    (h12' : ∀ u : Fin 3, u ≠ 0 → G.S t1 t2 u = false)
    (h01 : G.S t1 0 0 = true) (h02 : G.S 0 t2 0 = true)
    (hj0 : j ≠ 0) (hj1 : j ≠ t1) (hj2 : j ≠ t2) (ht : t1 ≠ t2)
    (s s' : Fin 3) (h1 : G.S t1 j s = true) (h2 : G.S t2 j s' = true) : False := by
  if hss : s = s' then
    subst hss
    have he := eq_inner G t1 t2 0
    rw [if_pos h12, if_neg (fun hc : t1 = t2 ∧ (0 : Fin 3) = 0 => ht hc.1)] at he
    have i1 : 1 ≤ inner G t1 t2 0 0 :=
      inner_ge G t1 0 t2 0 0 h01 (by rw [f3_sub_zero]; exact h02)
    have i2 : 1 ≤ inner G t1 t2 0 j :=
      inner_ge G t1 j t2 0 s h1 (by rw [G.sym t2 j, f3_zero_sub]; exact h2)
    have := Z3Fixed3OrbitMatrix.sum_ge_two (inner G t1 t2 0) (Ne.symm hj0)
    omega
  else
    have hu := f3_sub_ne s s' hss
    have he := eq_inner G t1 t2 (s - s')
    have hz : (if G.S t1 t2 (s - s') = true then (1 : Nat) else 0) = 0 := by
      rw [h12' _ hu]; rfl
    rw [hz, if_neg (fun hc : t1 = t2 ∧ s - s' = 0 => ht hc.1)] at he
    have i1 : 1 ≤ inner G t1 t2 (s - s') t1 :=
      inner_ge G t1 t1 t2 (s - s') (s - s') (S_d G t1 hd1 _ hu)
        (by rw [f3_sub_self]; exact h12)
    have i2 : 1 ≤ inner G t1 t2 (s - s') t2 :=
      inner_ge G t1 t2 t2 (s - s') 0 h12 (by rw [f3_sub_zero]; exact S_d G t2 hd2 _ hu)
    have i3 : 1 ≤ inner G t1 t2 (s - s') j :=
      inner_ge G t1 j t2 (s - s') s h1 (by rw [G.sym t2 j, f3_back]; exact h2)
    have := sum_ge_three (inner G t1 t2 (s - s')) ht (Ne.symm hj1) (Ne.symm hj2)
    omega

/-! ## The T-T pair bound -/

section pair
variable {n : Nat} {G : Z3FpfGroupRing}

/-- A triangle orbit in `P` has no shift-1 or shift-2 edge from another orbit of `P`. -/
theorem off_shift (h : SysT6 n G) (t : Fin 33) (htP : P n t) (hd : G.S t t 1 = true)
    (k : Fin 33) (hkP : P n k) (hkt : k ≠ t) (s : Fin 3) (hs : s ≠ 0) :
    G.S k t s = false := by
  rcases f3_cases s with e | e | e
  · exact absurd e hs
  · subst e
    have hsum := lemB1 h t htP
    cases hv : G.S k t 1 with
    | false => rfl
    | true =>
      exfalso
      have h2 := Z3Fixed3OrbitMatrix.sum_ge_two
        (fun k : Fin 33 => if P n k ∧ G.S k t 1 = true then 1 else 0) hkt
      rw [if_pos ⟨hkP, hv⟩, if_pos ⟨htP, hd⟩] at h2
      omega
  · subst e
    have hsum := lemB2 h t htP
    have hd2 : G.S t t 2 = true := by rw [← G.diag t]; exact hd
    cases hv : G.S k t 2 with
    | false => rfl
    | true =>
      exfalso
      have h2 := Z3Fixed3OrbitMatrix.sum_ge_two
        (fun k : Fin 33 => if P n k ∧ G.S k t 2 = true then 1 else 0) hkt
      rw [if_pos ⟨hkP, hv⟩, if_pos ⟨htP, hd2⟩] at h2
      omega

/-- Orbits of a T-T pair have no edges to the N-block. -/
theorem no_edge_N (h : SysT6 n G) (hn : n ≤ 5) (t t' : Fin 33)
    (htT : 1 ≤ t.val ∧ t.val ≤ n) (ht'T : 1 ≤ t'.val ∧ t'.val ≤ n)
    (hpair : G.S t' t 0 = true) (j : Fin 33) (hjN : 6 ≤ j.val ∧ j.val < 6 + (12 - n))
    (s : Fin 3) : G.S t j s = false := by
  have htP : P n t := Or.inl htT
  have ht'P : P n t' := Or.inl ht'T
  have hjP : P n j := Or.inr hjN
  have hd : G.S t t 1 = true := (h.1 t).mpr (by have := htT.2; omega)
  have hjt : j ≠ t := fun e => by
    have h6 := hjN.1; rw [e] at h6; have := htT.2; omega
  rcases f3_cases s with e | e | e
  · subst e
    rw [S0_symm]
    cases hv : G.S j t 0 with
    | false => rfl
    | true =>
      exfalso
      have e1 := (S0_iff h j t hjP htP).mp hv
      have e2 := (S0_iff h t' t ht'P htP).mp hpair
      have e3 : j = t' := e1.trans e2.symm
      have h6 := hjN.1; rw [e3] at h6; have := ht'T.2; omega
  · rw [show G.S t j s = G.S j t (-s) from G.sym j t s]
    exact off_shift h t htP hd j hjP hjt (-s) (f3_neg_ne s (by rw [e]; decide))
  · rw [show G.S t j s = G.S j t (-s) from G.sym j t s]
    exact off_shift h t htP hd j hjP hjt (-s) (f3_neg_ne s (by rw [e]; decide))

theorem B_zero (t j : Fin 33) (hf : ∀ s : Fin 3, G.S t j s = false) :
    G.toOrbitMatrix.B t j = 0 := by
  rw [toOrbitMatrix_B]
  exact zero_fun_sumFin (fun s => by rw [hf s]; rfl)

/-- A shift-0 edge between two triangle neighbours of orbit 0 forces `n ≥ 3`. -/
theorem tt_pair_n_ge3 (h : SysT6 n G) (hn : n ≤ 5) (t1 t2 : Fin 33)
    (h1T : 1 ≤ t1.val ∧ t1.val ≤ n) (h2T : 1 ≤ t2.val ∧ t2.val ≤ n)
    (h12 : G.S t1 t2 0 = true) : 3 ≤ n := by
  have ht : t1 ≠ t2 := fun e => by
    rw [e, G.loopless t2] at h12; exact Bool.false_ne_true h12
  have hd1 : G.S t1 t1 1 = true := (h.1 t1).mpr (by have := h1T.2; omega)
  have hd2 : G.S t2 t2 1 = true := (h.1 t2).mpr (by have := h2T.2; omega)
  have h21 : G.S t2 t1 0 = true := by rw [S0_symm]; exact h12
  have h12' : ∀ u : Fin 3, u ≠ 0 → G.S t1 t2 u = false := fun u hu => by
    rw [show G.S t1 t2 u = G.S t2 t1 (-u) from G.sym t2 t1 u]
    exact off_shift h t1 (Or.inl h1T) hd1 t2 (Or.inl h2T) (Ne.symm ht) (-u) (f3_neg_ne u hu)
  have h01 : G.S t1 0 0 = true := by
    rw [S0_symm]; exact (h.2.2.1 t1 h1T.1 0).mpr ⟨rfl, Or.inl h1T⟩
  have h02 : G.S 0 t2 0 = true := (h.2.2.1 t2 h2T.1 0).mpr ⟨rfl, Or.inl h2T⟩
  have hpt : ∀ j : Fin 33,
      (if 6 ≤ j.val ∧ j ≠ t1 then G.toOrbitMatrix.B t1 j else 0) +
        (if 6 ≤ j.val ∧ j ≠ t2 then G.toOrbitMatrix.B t2 j else 0) ≤
      (if 6 + (12 - n) ≤ j.val ∧ j.val < 33 then 1 else 0) := by
    intro j
    if hj6 : 6 ≤ j.val then
      have hjt1 : j ≠ t1 := fun e => by rw [e] at hj6; have := h1T.2; omega
      have hjt2 : j ≠ t2 := fun e => by rw [e] at hj6; have := h2T.2; omega
      have hj0 : j ≠ 0 := fun e => by rw [e] at hj6; exact absurd hj6 (by decide)
      rw [if_pos ⟨hj6, hjt1⟩, if_pos ⟨hj6, hjt2⟩]
      if hjN : j.val < 6 + (12 - n) then
        rw [B_zero t1 j (no_edge_N h hn t1 t2 h1T h2T h21 j ⟨hj6, hjN⟩),
          B_zero t2 j (no_edge_N h hn t2 t1 h2T h1T h12 j ⟨hj6, hjN⟩)]
        exact Nat.zero_le _
      else
        rw [if_pos ⟨by omega, j.isLt⟩, toOrbitMatrix_B, toOrbitMatrix_B]
        exact count_le_one (G.S t1 j) (G.S t2 j)
          (fun s s' hss a b => excl_same G t1 j hd1 hjt1 s s' hss a b)
          (fun s s' hss a b => excl_same G t2 j hd2 hjt2 s s' hss a b)
          (fun s s' a b => excl_cross G t1 t2 j hd1 hd2 h12 h12' h01 h02 hj0 hjt1 hjt2 ht
            s s' a b)
    else
      rw [if_neg (fun hc : 6 ≤ j.val ∧ j ≠ t1 => hj6 hc.1),
        if_neg (fun hc : 6 ≤ j.val ∧ j ≠ t2 => hj6 hc.1)]
      exact Nat.zero_le _
  have hsum : imass G t1 + imass G t2 ≤
      sumFin (fun j : Fin 33 => if 6 + (12 - n) ≤ j.val ∧ j.val < 33 then 1 else 0) := by
    unfold imass
    rw [← sumFin_add]
    exact sumFin_le hpt
  rw [count_range (6 + (12 - n)) 33 (Nat.le_refl 33) (by omega)] at hsum
  have m1 := h.2.2.2.1 t1 (by have := h1T.2; omega)
  have m2 := h.2.2.2.1 t2 (by have := h2T.2; omega)
  omega

/-- The σ case `(n, b) = (2, 0)`: the two triangle neighbours 1, 2 of orbit 0 are
    paired by σ.  Impossible. -/
theorem no_case_2_0 (h : SysT6 2 G) (h12 : G.S 1 2 0 = true) : False := by
  have := tt_pair_n_ge3 h (by decide) 1 2 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ h12
  omega

end pair

#print axioms count_le_one
#print axioms excl_same
#print axioms excl_cross
#print axioms off_shift
#print axioms no_edge_N
#print axioms tt_pair_n_ge3
#print axioms no_case_2_0

end T6P
end Z3FpfGroupRing
end Matrix99
