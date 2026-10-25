/-
  Conway/Z3FpfT6Cover.lean

  Exact cover by a T-T pair of the σ matching (docs/hT6_structure.md).

  Let t₁, t₂ be triangle neighbours of orbit 0 with `S t₁ t₂ 0`, and let
  `Cov n` = `[n+1, 5] ∪ [18-n, 32]` (triangle orbits not adjacent to 0 and far orbits,
  20 orbits).
  * `cmass`: the row of t ∈ {t₁, t₂} is 2 on t, 1 on 0, 1 on the partner, 0 on the rest
    of `P n`; the row sum 14 leaves mass exactly 10 on `Cov n`.
  * `cover_le`: each orbit of `Cov n` meets {t₁, t₂} at most once (`T6P.count_le_one`).
  * `tt_cover`: 10 + 10 = 20 = |Cov n|, so every orbit of `Cov n` meets {t₁, t₂} exactly once.

  `CnfT6C.cnfT6C n b` adds to `cnfT6S n b` the at-least-one half of `tt_cover` for each
  T-T pair of `cp n b` (20 clauses of 6 literals per pair). `cnfT6C_sound`,
  `conway_no_z3_fpf_t6_of_cnfC` (bridge from refutations of these CNFs).

  Status: PROVED (choice-free) for every theorem below, per the `#print axioms` lines:
  axioms [propext, Quot.sound], except `coverClauses_length` with [propext].
  The refutations of `cnfT6C n b` are NOT established here.
-/
import Conway.Z3FpfCNFT6S

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z3FpfGroupRing
namespace T6C
open T6 T6L T6S T6P Z3FpfOrbitMatrix

/-- non-neighbour triangle orbits `[n+1, 5]` and far orbits `[18-n, 32]` -/
def Cov (n : Nat) (j : Fin 33) : Prop := (n + 1 ≤ j.val ∧ j.val < 6) ∨ 6 + (12 - n) ≤ j.val

instance (n : Nat) : DecidablePred (Cov n) := fun j => by unfold Cov; infer_instance

theorem eq_of_sum_le (f g : Fin 33 → Nat) (hle : ∀ j, f j ≤ g j)
    (hs : sumFin g ≤ sumFin f) (j : Fin 33) : f j = g j := by
  cases Nat.lt_or_ge (f j) (g j) with
  | inl hlt =>
    exfalso
    have hpt : ∀ i, f i + (if i = j then 1 else 0) ≤ g i := by
      intro i
      if hij : i = j then
        rw [if_pos hij]; subst hij; exact hlt
      else
        rw [if_neg hij, Nat.add_zero]; exact hle i
    have h := sumFin_le hpt
    have e1 : sumFin (fun i => f i + (if i = j then 1 else 0)) =
        sumFin f + sumFin (fun i : Fin 33 => if i = j then 1 else 0) := sumFin_add _ _
    have e2 : sumFin (fun i : Fin 33 => if i = j then (1 : Nat) else 0) = 1 :=
      sumFin_eq_single j (fun _ => 1)
    rw [e1, e2] at h
    omega
  | inr hge => exact Nat.le_antisymm (hle j) hge

theorem pos_of_ne0 (j : Fin 33) (h : j ≠ 0) : 1 ≤ j.val := by
  cases j with
  | mk v hv =>
    cases v with
    | zero => exact absurd (Fin.ext rfl) h
    | succ v => exact Nat.succ_le_succ (Nat.zero_le v)

theorem ne0_of_pos (j : Fin 33) (h : 1 ≤ j.val) : j ≠ 0 := fun e => by
  rw [e] at h; exact absurd h (by decide)

theorem pad3 (x : Nat) : x = 0 + 0 + 0 + x := by omega

theorem not_cov_0 (n : Nat) : ¬ Cov n 0 := fun hc => by
  have h0 : (0 : Fin 33).val = 0 := rfl
  exact hc.elim (fun h' => by have := h'.1; omega) (fun h' => by omega)

section cover
variable {n : Nat} {G : Z3FpfGroupRing}

theorem B_t0 (h : SysT6 n G) (t : Fin 33) (htT : 1 ≤ t.val ∧ t.val ≤ n) :
    G.toOrbitMatrix.B t 0 = 1 := by
  have hr := h.2.2.1 t htT.1
  have e0 : G.S t 0 0 = true := by
    rw [S0_symm]; exact (hr 0).mpr ⟨rfl, Or.inl htT⟩
  have e1 : G.S t 0 1 = false := by
    rw [G.sym 0 t 1]
    cases hv : G.S 0 t (-1) with
    | false => rfl
    | true => exact absurd ((hr (-1)).mp hv).1 (by decide)
  have e2 : G.S t 0 2 = false := by
    rw [G.sym 0 t 2]
    cases hv : G.S 0 t (-2) with
    | false => rfl
    | true => exact absurd ((hr (-2)).mp hv).1 (by decide)
  rw [toOrbitMatrix_B, sumFin_fin3, e0, e1, e2]
  rfl

theorem B_pair (h : SysT6 n G) (hn : n ≤ 5) (t t' : Fin 33) (htT : 1 ≤ t.val ∧ t.val ≤ n)
    (ht'T : 1 ≤ t'.val ∧ t'.val ≤ n) (hpair : G.S t' t 0 = true) :
    G.toOrbitMatrix.B t t' = 1 := by
  have htt : t' ≠ t := fun e => by
    rw [e, G.loopless t] at hpair; exact Bool.false_ne_true hpair
  have hd : G.S t t 1 = true := (h.1 t).mpr (by have := htT.2; omega)
  have e0 : G.S t t' 0 = true := by rw [S0_symm]; exact hpair
  have e1 : G.S t t' 1 = false := by
    rw [G.sym t' t 1]
    exact off_shift h t (Or.inl htT) hd t' (Or.inl ht'T) htt (-1) (by decide)
  have e2 : G.S t t' 2 = false := by
    rw [G.sym t' t 2]
    exact off_shift h t (Or.inl htT) hd t' (Or.inl ht'T) htt (-2) (by decide)
  rw [toOrbitMatrix_B, sumFin_fin3, e0, e1, e2]
  rfl

theorem B_T_other (h : SysT6 n G) (hn : n ≤ 5) (t t' : Fin 33)
    (htT : 1 ≤ t.val ∧ t.val ≤ n) (ht'T : 1 ≤ t'.val ∧ t'.val ≤ n)
    (hpair : G.S t' t 0 = true) (j : Fin 33) (hjT : 1 ≤ j.val ∧ j.val ≤ n)
    (hjt : j ≠ t) (hjt' : j ≠ t') : G.toOrbitMatrix.B t j = 0 := by
  have hd : G.S t t 1 = true := (h.1 t).mpr (by have := htT.2; omega)
  apply B_zero
  intro s
  rcases f3_cases s with e | e | e
  · subst e
    rw [S0_symm]
    cases hv : G.S j t 0 with
    | false => rfl
    | true =>
      exfalso
      have e1 := (S0_iff h j t (Or.inl hjT) (Or.inl htT)).mp hv
      have e2 := (S0_iff h t' t (Or.inl ht'T) (Or.inl htT)).mp hpair
      exact hjt' (e1.trans e2.symm)
  · rw [show G.S t j s = G.S j t (-s) from G.sym j t s]
    exact off_shift h t (Or.inl htT) hd j (Or.inl hjT) hjt (-s) (f3_neg_ne s (by rw [e]; decide))
  · rw [show G.S t j s = G.S j t (-s) from G.sym j t s]
    exact off_shift h t (Or.inl htT) hd j (Or.inl hjT) hjt (-s) (f3_neg_ne s (by rw [e]; decide))

theorem not_cov_T (hn : n ≤ 5) (t : Fin 33) (htT : 1 ≤ t.val ∧ t.val ≤ n) : ¬ Cov n t :=
  fun hc => hc.elim (fun h' => by have := htT.2; omega) (fun h' => by have := htT.2; omega)

/-- The row of a T-T paired triangle orbit, split into its fixed part and `Cov n`. -/
theorem row_pt (h : SysT6 n G) (hn : n ≤ 5) (t t' : Fin 33) (htT : 1 ≤ t.val ∧ t.val ≤ n)
    (ht'T : 1 ≤ t'.val ∧ t'.val ≤ n) (hpair : G.S t' t 0 = true) (j : Fin 33) :
    G.toOrbitMatrix.B t j =
      (if j = t then 2 else 0) + (if j = 0 then 1 else 0) + (if j = t' then 1 else 0) +
        (if Cov n j then G.toOrbitMatrix.B t j else 0) := by
  have ht0 : t ≠ 0 := ne0_of_pos t htT.1
  have ht'0 : t' ≠ 0 := ne0_of_pos t' ht'T.1
  have htt : t ≠ t' := fun e => by
    rw [← e, G.loopless t] at hpair; exact Bool.false_ne_true hpair
  have hd : G.S t t 1 = true := (h.1 t).mpr (by have := htT.2; omega)
  if hjt : j = t then
    rw [hjt, if_pos rfl, if_neg ht0, if_neg htt, if_neg (not_cov_T hn t htT),
      (T6.B_diag2_iff G t).mpr hd]
  else if hj0 : j = 0 then
    rw [hj0, if_neg (Ne.symm ht0), if_pos rfl, if_neg (Ne.symm ht'0), if_neg (not_cov_0 n),
      B_t0 h t htT]
  else if hjt' : j = t' then
    rw [hjt', if_neg (fun e => htt e.symm), if_neg ht'0, if_pos rfl,
      if_neg (not_cov_T hn t' ht'T), B_pair h hn t t' htT ht'T hpair]
  else
    rw [if_neg hjt, if_neg hj0, if_neg hjt']
    have hj1 := pos_of_ne0 j hj0
    if hc : Cov n j then
      rw [if_pos hc]; exact pad3 _
    else
      rw [if_neg hc]
      show G.toOrbitMatrix.B t j = 0
      if hjT : j.val ≤ n then
        exact B_T_other h hn t t' htT ht'T hpair j ⟨hj1, hjT⟩ hjt hjt'
      else if hj6 : j.val < 6 then
        exact absurd (Or.inl ⟨by omega, hj6⟩) hc
      else if hjN : j.val < 6 + (12 - n) then
        exact B_zero t j (no_edge_N h hn t t' htT ht'T hpair j ⟨by omega, hjN⟩)
      else
        exact absurd (Or.inr (by omega)) hc

/-- PROVED (choice-free): axioms [propext, Quot.sound]. Mass 10 on `Cov n`. -/
theorem cmass (h : SysT6 n G) (hn : n ≤ 5) (t t' : Fin 33) (htT : 1 ≤ t.val ∧ t.val ≤ n)
    (ht'T : 1 ≤ t'.val ∧ t'.val ≤ n) (hpair : G.S t' t 0 = true) :
    sumFin (fun j => if Cov n j then G.toOrbitMatrix.B t j else 0) = 10 := by
  have hr : sumFin (fun j =>
      (if j = t then 2 else 0) + (if j = 0 then 1 else 0) + (if j = t' then 1 else 0) +
        (if Cov n j then G.toOrbitMatrix.B t j else 0)) = 14 :=
    (sumFin_congr (row_pt h hn t t' htT ht'T hpair)).symm.trans (row_sum_sf G.toOrbitMatrix t)
  rw [sumFin_add, sumFin_add, sumFin_add] at hr
  have e1 : sumFin (fun j : Fin 33 => if j = t then (2 : Nat) else 0) = 2 :=
    sumFin_eq_single t (fun _ => 2)
  have e2 : sumFin (fun j : Fin 33 => if j = 0 then (1 : Nat) else 0) = 1 :=
    sumFin_eq_single 0 (fun _ => 1)
  have e3 : sumFin (fun j : Fin 33 => if j = t' then (1 : Nat) else 0) = 1 :=
    sumFin_eq_single t' (fun _ => 1)
  rw [e1, e2, e3] at hr
  omega

theorem cov_pt (n : Nat) (hn : n ≤ 5) (j : Fin 33) :
    (if Cov n j then (1 : Nat) else 0) =
      (if n + 1 ≤ j.val ∧ j.val < 6 then 1 else 0) +
        (if 6 + (12 - n) ≤ j.val ∧ j.val < 33 then 1 else 0) := by
  if ha : n + 1 ≤ j.val ∧ j.val < 6 then
    have hb : ¬ (6 + (12 - n) ≤ j.val ∧ j.val < 33) := fun hb => by
      have := ha.2; have := hb.1; omega
    rw [if_pos (show Cov n j from Or.inl ha), if_pos ha, if_neg hb]
  else if hb : 6 + (12 - n) ≤ j.val then
    rw [if_pos (show Cov n j from Or.inr hb), if_neg ha, if_pos ⟨hb, j.isLt⟩]
  else
    rw [if_neg (fun hc : Cov n j => hc.elim ha hb), if_neg ha,
      if_neg (fun hc : 6 + (12 - n) ≤ j.val ∧ j.val < 33 => hb hc.1)]

theorem cov_count (n : Nat) (hn : n ≤ 5) :
    sumFin (fun j : Fin 33 => if Cov n j then (1 : Nat) else 0) = 20 := by
  rw [sumFin_congr (cov_pt n hn), sumFin_add, count_range (n + 1) 6 (by omega) (by omega),
    count_range (6 + (12 - n)) 33 (Nat.le_refl 33) (by omega)]
  omega

theorem cover_le (h : SysT6 n G) (hn : n ≤ 5) (t1 t2 : Fin 33)
    (h1T : 1 ≤ t1.val ∧ t1.val ≤ n) (h2T : 1 ≤ t2.val ∧ t2.val ≤ n)
    (h12 : G.S t1 t2 0 = true) (j : Fin 33) :
    (if Cov n j then G.toOrbitMatrix.B t1 j else 0) +
      (if Cov n j then G.toOrbitMatrix.B t2 j else 0) ≤ (if Cov n j then 1 else 0) := by
  if hc : Cov n j then
    rw [if_pos hc, if_pos hc, if_pos hc]
    have hjn : n + 1 ≤ j.val := hc.elim (fun h' => h'.1) (fun h' => by omega)
    have ht : t1 ≠ t2 := fun e => by
      rw [e, G.loopless t2] at h12; exact Bool.false_ne_true h12
    have hd1 : G.S t1 t1 1 = true := (h.1 t1).mpr (by have := h1T.2; omega)
    have hd2 : G.S t2 t2 1 = true := (h.1 t2).mpr (by have := h2T.2; omega)
    have hjt1 : j ≠ t1 := fun e => by rw [e] at hjn; have := h1T.2; omega
    have hjt2 : j ≠ t2 := fun e => by rw [e] at hjn; have := h2T.2; omega
    have hj0 : j ≠ 0 := ne0_of_pos j (by omega)
    have h12' : ∀ u : Fin 3, u ≠ 0 → G.S t1 t2 u = false := fun u hu => by
      rw [show G.S t1 t2 u = G.S t2 t1 (-u) from G.sym t2 t1 u]
      exact off_shift h t1 (Or.inl h1T) hd1 t2 (Or.inl h2T) (Ne.symm ht) (-u) (f3_neg_ne u hu)
    have h01 : G.S t1 0 0 = true := by
      rw [S0_symm]; exact (h.2.2.1 t1 h1T.1 0).mpr ⟨rfl, Or.inl h1T⟩
    have h02 : G.S 0 t2 0 = true := (h.2.2.1 t2 h2T.1 0).mpr ⟨rfl, Or.inl h2T⟩
    rw [toOrbitMatrix_B, toOrbitMatrix_B]
    exact count_le_one (G.S t1 j) (G.S t2 j)
      (fun s s' hss a b => excl_same G t1 j hd1 hjt1 s s' hss a b)
      (fun s s' hss a b => excl_same G t2 j hd2 hjt2 s s' hss a b)
      (fun s s' a b => excl_cross G t1 t2 j hd1 hd2 h12 h12' h01 h02 hj0 hjt1 hjt2 ht s s' a b)
  else
    rw [if_neg hc, if_neg hc, if_neg hc]
    exact Nat.zero_le 0

/-- PROVED (choice-free): axioms [propext, Quot.sound]. Every orbit of `Cov n` meets a
    T-T pair of triangle neighbours of orbit 0 exactly once. -/
theorem tt_cover (h : SysT6 n G) (hn : n ≤ 5) (t1 t2 : Fin 33)
    (h1T : 1 ≤ t1.val ∧ t1.val ≤ n) (h2T : 1 ≤ t2.val ∧ t2.val ≤ n)
    (h12 : G.S t1 t2 0 = true) (j : Fin 33) (hj : Cov n j) :
    G.toOrbitMatrix.B t1 j + G.toOrbitMatrix.B t2 j = 1 := by
  have h21 : G.S t2 t1 0 = true := by rw [S0_symm]; exact h12
  have m1 := cmass h hn t1 t2 h1T h2T h21
  have m2 := cmass h hn t2 t1 h2T h1T h12
  have hc := cov_count n hn
  have ha : sumFin (fun j => (if Cov n j then G.toOrbitMatrix.B t1 j else 0) +
      (if Cov n j then G.toOrbitMatrix.B t2 j else 0)) =
      sumFin (fun j => if Cov n j then G.toOrbitMatrix.B t1 j else 0) +
        sumFin (fun j => if Cov n j then G.toOrbitMatrix.B t2 j else 0) := sumFin_add _ _
  have hs : sumFin (fun j : Fin 33 => if Cov n j then (1 : Nat) else 0) ≤
      sumFin (fun j => (if Cov n j then G.toOrbitMatrix.B t1 j else 0) +
        (if Cov n j then G.toOrbitMatrix.B t2 j else 0)) := by
    rw [ha, m1, m2, hc]; exact Nat.le_refl 20
  have e := eq_of_sum_le _ _ (cover_le h hn t1 t2 h1T h2T h12) hs j
  rw [if_pos hj, if_pos hj, if_pos hj] at e
  exact e

theorem some_of_sum (p q : Fin 3 → Bool)
    (e : sumFin (fun s : Fin 3 => if p s = true then 1 else 0) +
      sumFin (fun s : Fin 3 => if q s = true then 1 else 0) = 1) :
    ∃ s : Fin 3, p s = true ∨ q s = true := by
  rw [sumFin_fin3, sumFin_fin3] at e
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;>
    cases k0 : q 0 <;> cases k1 : q 1 <;> cases k2 : q 2 <;>
    rw [h0, h1, h2, k0, k1, k2] at e <;>
    first
    | exact absurd e (by decide)
    | exact ⟨0, Or.inl h0⟩
    | exact ⟨1, Or.inl h1⟩
    | exact ⟨2, Or.inl h2⟩
    | exact ⟨0, Or.inr k0⟩
    | exact ⟨1, Or.inr k1⟩
    | exact ⟨2, Or.inr k2⟩

/-- At-least-one half of `tt_cover`. -/
theorem tt_cover_some (h : SysT6 n G) (hn : n ≤ 5) (t1 t2 : Fin 33)
    (h1T : 1 ≤ t1.val ∧ t1.val ≤ n) (h2T : 1 ≤ t2.val ∧ t2.val ≤ n)
    (h12 : G.S t1 t2 0 = true) (j : Fin 33) (hj : Cov n j) :
    ∃ s : Fin 3, G.S t1 j s = true ∨ G.S t2 j s = true := by
  have e := tt_cover h hn t1 t2 h1T h2T h12 j hj
  rw [toOrbitMatrix_B, toOrbitMatrix_B] at e
  exact some_of_sum (G.S t1 j) (G.S t2 j) e

end cover

#print axioms eq_of_sum_le
#print axioms row_pt
#print axioms cmass
#print axioms cov_count
#print axioms cover_le
#print axioms tt_cover
#print axioms tt_cover_some

end T6C

namespace CnfT6C
open CnfT27 CnfT6 CnfT6L CnfT6S T6 T6L T6S T6P T6C

/-- `i < i'` both in the T-block and paired by `cp n b` -/
def isTT (n b : Nat) (i i' : Fin 33) : Bool :=
  decide (1 ≤ i.val ∧ i.val ≤ n ∧ 1 ≤ i'.val ∧ i'.val ≤ n ∧ i.val < i'.val ∧
    i'.val = cp n b i.val)

/-- one clause per T-T pair `(i, i')` of `cp n b` and orbit `j ∈ Cov n` -/
def coverClauses (n b : Nat) : CNF :=
  (List.finRange 33).flatMap fun i =>
    ((List.finRange 33).filter (isTT n b i)).flatMap fun i' =>
      ((List.finRange 33).filter fun j => decide (Cov n j)).map fun j =>
        [litOf i j 0, litOf i j 1, litOf i j 2, litOf i' j 0, litOf i' j 1, litOf i' j 2]

def cnfT6C (n b : Nat) : Nat × CNF := ((cnfT6S n b).1, (cnfT6S n b).2 ++ coverClauses n b)

/-- PROVED (choice-free). Axioms: [propext]. `cnfT6C` is `cnfT6S` plus
    `coverClauses`, so a refutation of `cnfT6S` is a refutation of `cnfT6C`. -/
theorem unsat_of_cnfT6S (n b : Nat) (h : ¬ Satisfiable (cnfT6S n b).2) :
    ¬ Satisfiable (cnfT6C n b).2 := by
  unfold cnfT6C
  dsimp only
  exact unsat_append _ _ h

theorem coverClauses_true (G : Z3FpfGroupRing) (l : List (Nat × List Lit)) (n b : Nat)
    (hn : n ≤ 5) (h : SysT6 n G)
    (hs : ∀ i j : Fin 33, P n i → P n j → (G.S i j 0 = true ↔ i.val = cp n b j.val)) :
    evalCNF (extAll (baseAssign G) (allocSpecs l baseVars)) (coverClauses n b) = true := by
  rw [evalCNF, List.all_eq_true]
  intro c hm
  unfold coverClauses at hm
  rcases List.mem_flatMap.mp hm with ⟨i, _, hm2⟩
  rcases List.mem_flatMap.mp hm2 with ⟨i', hi', hm3⟩
  rcases List.mem_map.mp hm3 with ⟨j, hj, hc⟩
  subst hc
  have htt := (List.mem_filter.mp hi').2
  unfold isTT at htt
  obtain ⟨a1, a2, a3, a4, _, a6⟩ := of_decide_eq_true htt
  have hjc : Cov n j := of_decide_eq_true (List.mem_filter.mp hj).2
  have h12 : G.S i' i 0 = true := (hs i' i (Or.inl ⟨a3, a4⟩) (Or.inl ⟨a1, a2⟩)).mpr a6
  obtain ⟨s, hsv⟩ := tt_cover_some h hn i' i ⟨a3, a4⟩ ⟨a1, a2⟩ h12 j hjc
  rw [evalClause, List.any_eq_true]
  rcases hsv with hv | hv
  · rcases f3_cases s with e | e | e <;> subst e
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), (evalLit_litOf_ext G l i' j _).trans hv⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))),
        (evalLit_litOf_ext G l i' j _).trans hv⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
        (evalLit_litOf_ext G l i' j _).trans hv⟩
  · rcases f3_cases s with e | e | e <;> subst e
    · exact ⟨_, .head _, (evalLit_litOf_ext G l i j _).trans hv⟩
    · exact ⟨_, .tail _ (.head _), (evalLit_litOf_ext G l i j _).trans hv⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), (evalLit_litOf_ext G l i j _).trans hv⟩

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem cnfT6C_sound (n b : Nat) (hn : n ≤ 5) (G : Z3FpfGroupRing) (h : SysT6 n G)
    (hs : ∀ i j : Fin 33, P n i → P n j → (G.S i j 0 = true ↔ i.val = cp n b j.val)) :
    Satisfiable (cnfT6C n b).2 := by
  refine ⟨extAll (baseAssign G) (allocSpecs (eqSpecsL n ++ geSpecs6 n) baseVars), ?_⟩
  show evalCNF _ (((cnfT6L n).2 ++ sigmaUnits n b) ++ coverClauses n b) = true
  rw [evalCNF_append, evalCNF_append, cnfT6L_eval n G h, sigmaUnits_true G _ n b hs,
    coverClauses_true G _ n b hn h hs]
  rfl

/-- PROVED (choice-free) as an implication: axioms [propext, Quot.sound]. -/
theorem no_sysT6_of_cnfC (n : Nat) (hn : n ≤ 5)
    (hu : ∀ b, b ≤ n → (n - b) % 2 = 0 → ¬ (n = 2 ∧ b = 0) →
      ¬ Satisfiable (cnfT6C n b).2) :
    ¬ ∃ G, SysT6 n G := by
  intro ⟨G, hG⟩
  obtain ⟨b, hb, hpar, G', hG', hs⟩ := sigma_normal hn hG
  if hc : n = 2 ∧ b = 0 then
    obtain ⟨rfl, rfl⟩ := hc
    have h12 : G'.S 1 2 0 = true := (hs 1 2 (by decide) (by decide)).mpr (by decide)
    exact T6P.no_case_2_0 hG' h12
  else
    exact hu b hb hpar hc (cnfT6C_sound n b hn G' hG' hs)

/-- PROVED (choice-free): axioms [propext].
    Added clauses per case of `casesT6S`: 20 per T-T pair of `cp n b`. -/
theorem coverClauses_length :
    casesT6S.map (fun nb => (coverClauses nb.1 nb.2).length) =
      [0, 0, 20, 0, 20, 0, 40, 20, 0, 40, 20, 0] := by decide

end CnfT6C
end Z3FpfGroupRing

/-- PROVED (choice-free) as an implication: axioms [propext, Quot.sound]. The t = 6
    branch is excluded once the 11 CNFs `cnfT6C n b`, (n, b) ∈ `casesT6S` \ {(2, 0)},
    are refuted. -/
theorem conway_no_z3_fpf_t6_of_cnfC
    (h : ∀ nb ∈ Z3FpfGroupRing.CnfT6S.casesT6S, nb ≠ (2, 0) →
      ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6C.cnfT6C nb.1 nb.2).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ g : Fin 99 → Fin 99,
      IsZ3FpfAutomorphism A g ∧
      sumFin (fun x : Fin 99 => if A x (g x) = 1 then (1 : Nat) else 0) = 18 := by
  apply Z3FpfGroupRing.T6.conway_no_z3_fpf_t6
  intro n hn
  exact Z3FpfGroupRing.CnfT6C.no_sysT6_of_cnfC n hn fun b hb hpar hc =>
    h (n, b) (Z3FpfGroupRing.CnfT6S.mem_casesT6S n hn b hb hpar)
      (fun e => hc ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)

#print axioms Z3FpfGroupRing.CnfT6C.unsat_of_cnfT6S
#print axioms Z3FpfGroupRing.CnfT6C.coverClauses_true
#print axioms Z3FpfGroupRing.CnfT6C.cnfT6C_sound
#print axioms Z3FpfGroupRing.CnfT6C.no_sysT6_of_cnfC
#print axioms Z3FpfGroupRing.CnfT6C.coverClauses_length
#print axioms conway_no_z3_fpf_t6_of_cnfC

end Matrix99
