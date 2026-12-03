/-
  scratch/proved_tracks_20261203/t3_r00_l345_sym/Z2R00CombCuts.lean

  Choice-free consequences of `Matrix99.Z2Quotient.QuotientSystem Q S` used as search cuts
  by the Phase 7 `D1` engines (`engine1_d1.cpp`, `l345_extend`, `build_sym_elem`,
  `compute_stab_r0`, `reduce_by`, `sym_max_d0`, `sym_d1`).

  Part A (Note 80 §3.1, `l345_extend`).  For a placed set `P : Fin 42 → Bool`:
    * `l3_partialSo`: the placed part of `(So)` on line `e` is bounded in absolute value by the
      unplaced `Q`-mass `need = 4 - 2 E(e,o) - Σ_{v ∈ P} E(e,v) Q(o,v)` (which equals the unplaced
      sum by `(Ue)`, `need_eq`).
    * `l4_edgeSupply`: `need ≤ unpl + [unpl > 0 ∧ no entry 2 of row o is placed]`.
    * `l5_pairSupply`: for `o ≠ w`, the `(U)` defect `4 - Mq - Q - Σ_{v ∈ P} Q(o,v) Q(v,w)`
      is at most `(12 - Σ_{v ∈ P} Q(o,v)) + (0 if the entry 2 of row w is placed or at o, else 2)`.
    * Engine-shaped corollaries `l3_x`, `l4_x`, `l3_w`, `l4_w`, `l5_xw`, `l5_ww`, with the
      quantities named as in `l345_extend`.

  Part B (Note 80 §3.3, PHASE7_SPEC §3.3).  `SignedSym`: a permutation `pi` of the seven
  matching edges with signs `sgn`, an orbit map `sig` (with inverse) and orbit signs `eta`,
  tied by `g (pi k) (sig o) = eta o * sgn k * g k o`.
    * `mkSym`: the engine formula of `build_sym_elem` (via `place`) gives a `SignedSym` for
      every permutation and every sign vector; `sym_unique`: `sig`, `eta` are determined by
      `pi`, `sgn`.
    * `act_preserves`: the action `Q' (σ a) (σ b) = Q a b`,
      `S' (σ a) (σ b) = eta a * eta b * S a b` preserves `QuotientSystem`; `kEmpty_act`,
      `lineTier_act`: it preserves `K = ∅` and maps the tier of line k to line `pi k`.
    * `exists_line0_min`: every system with `K = ∅` has an image with line 0 of minimal tier.
    * `extends_act`, `reduce_canon`, `stab_glue`: the orbit lemma behind `reduce_by` at depth 0
      (`sym_max_d0`) and depth 1 (`sym_d1`).

  Nothing here proves `r00` or `hZ2`; both stay PENDING.  Code-to-Lean correspondence is a
  reading of the C++ source, recorded in REPORT.md; it is not a Lean theorem.
-/
import Conway.Z2D1Reduction

namespace Matrix99
namespace Z2R00CombCuts

open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_le sumFin_elem_le)
open Z2Quotient
open Z2TwinQuotient (mate mate_mate mate_ne)
open Z2D1Reduction (hasStar hasK1 hasC4 lineTier hasStar_iff hasK1_iff hasC4_iff
  exists_min_lineTier)

/-! ## Part 0. Sums over a placed set -/

/-- Sum over placed orbits. -/
def sIn (P : Fin 42 → Bool) (f : Fin 42 → Nat) : Nat :=
  sumFin (fun v => if P v = true then f v else 0)

/-- Sum over unplaced orbits. -/
def sOut (P : Fin 42 → Bool) (f : Fin 42 → Nat) : Nat :=
  sumFin (fun v => if P v = true then 0 else f v)

/-- Integer sum over placed orbits. -/
def sInI (P : Fin 42 → Bool) (f : Fin 42 → Int) : Int :=
  sumI (fun v => if P v = true then f v else 0)

/-- The placed set with one more orbit. -/
def ins (P : Fin 42 → Bool) (x : Fin 42) : Fin 42 → Bool := fun v => P v || v == x

theorem split_in_out (P : Fin 42 → Bool) (f : Fin 42 → Nat) :
    sumFin f = sIn P f + sOut P f := by
  unfold sIn sOut
  rw [← sumFin_add]
  apply sumFin_congr
  intro v
  cases P v <;> simp

theorem lsumI_add {α : Type} (l : List α) (f h : α → Int) :
    (l.map (fun x => f x + h x)).sum = (l.map f).sum + (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, ih]
    omega

theorem lsumI_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => exact (Int.mul_zero c).symm
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Int.mul_add]

theorem lsumI_bound {α : Type} (l : List α) (f : α → Int) (b : α → Nat)
    (h : ∀ x, -(b x : Int) ≤ f x ∧ f x ≤ (b x : Int)) :
    -((l.map b).sum : Int) ≤ (l.map f).sum ∧ (l.map f).sum ≤ ((l.map b).sum : Int) := by
  induction l with
  | nil => exact ⟨Int.le_refl _, Int.le_refl _⟩
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Int.natCast_add]
    obtain ⟨hx1, hx2⟩ := h x
    obtain ⟨ih1, ih2⟩ := ih
    exact ⟨by omega, by omega⟩

theorem sumI_add {n : Nat} (f h : Fin n → Int) :
    sumI (fun v => f v + h v) = sumI f + sumI h := lsumI_add _ f h

theorem sumI_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumI (fun v => c * f v) = c * sumI f := lsumI_mul_left _ c f

theorem sumI_bound {n : Nat} (f : Fin n → Int) (b : Fin n → Nat)
    (h : ∀ x, -(b x : Int) ≤ f x ∧ f x ≤ (b x : Int)) :
    -(sumFin b : Int) ≤ sumI f ∧ sumI f ≤ (sumFin b : Int) := lsumI_bound _ f b h

theorem sumI_split (P : Fin 42 → Bool) (f : Fin 42 → Int) :
    sumI f = sInI P f + sumI (fun v => if P v = true then 0 else f v) := by
  unfold sInI
  rw [← sumI_add]
  apply sumI_congr
  intro v
  cases P v <;> simp

/-- An integer sum is the difference of two natural sums.  PROVED (choice-free). -/
theorem sumI_eq_sub {n : Nat} (f : Fin n → Int) :
    sumI f = (sumFin (fun v => (f v).toNat) : Int) - (sumFin (fun v => (-f v).toNat) : Int) := by
  rw [← sumI_sub]
  exact sumI_congr (fun v => (Int.toNat_sub_toNat_neg (f v)).symm)

theorem sumFin_reindex_bij {n : Nat} (τ τ' : Fin n → Fin n) (hl : ∀ a, τ' (τ a) = a)
    (hr : ∀ a, τ (τ' a) = a) (f : Fin n → Nat) : sumFin (fun a => f (τ a)) = sumFin f :=
  sumFin_reindex_support τ (fun i j e => by rw [← hl i, e, hl j]) f
    (fun v hv => absurd (hr v) (hv (τ' v)))

theorem sumI_reindex_bij {n : Nat} (τ τ' : Fin n → Fin n) (hl : ∀ a, τ' (τ a) = a)
    (hr : ∀ a, τ (τ' a) = a) (f : Fin n → Int) : sumI (fun a => f (τ a)) = sumI f := by
  rw [sumI_eq_sub (fun a => f (τ a)), sumI_eq_sub f,
    sumFin_reindex_bij τ τ' hl hr (fun a => (f a).toNat),
    sumFin_reindex_bij τ τ' hl hr (fun a => (-f a).toNat)]

theorem sumI_single {n : Nat} (a : Fin n) (f : Fin n → Int) :
    sumI (fun v => if v = a then f v else 0) = f a := by
  rw [sumI_eq_sub]
  have h1 : sumFin (fun v => ((if v = a then f v else 0 : Int)).toNat) = (f a).toNat := by
    rw [← sumFin_eq_single a (fun v => (f v).toNat)]
    apply sumFin_congr
    intro v
    if hv : v = a then rw [if_pos hv, if_pos hv] else rw [if_neg hv, if_neg hv]; rfl
  have h2 : sumFin (fun v => (-(if v = a then f v else 0 : Int)).toNat) = (-f a).toNat := by
    rw [← sumFin_eq_single a (fun v => (-f v).toNat)]
    apply sumFin_congr
    intro v
    if hv : v = a then rw [if_pos hv, if_pos hv] else rw [if_neg hv, if_neg hv]; rfl
  rw [h1, h2]
  exact Int.toNat_sub_toNat_neg (f a)

theorem beq_fin_iff {n : Nat} (a b : Fin n) : (a == b) = true ↔ a = b := beq_iff_eq

theorem sIn_ins (P : Fin 42 → Bool) (x : Fin 42) (hx : P x = false) (f : Fin 42 → Nat) :
    sIn (ins P x) f = sIn P f + f x := by
  unfold sIn ins
  rw [← sumFin_eq_single x f, ← sumFin_add]
  apply sumFin_congr
  intro v
  cases hv : P v with
  | true =>
    have hne : v ≠ x := fun e => by rw [e, hx] at hv; cases hv
    rw [if_neg hne]
    simp
  | false =>
    if hvx : v = x then
      rw [if_pos hvx]
      have hb : (v == x) = true := (beq_fin_iff v x).mpr hvx
      simp [hb]
    else
      rw [if_neg hvx]
      have hb : (v == x) = false := by
        cases hh : (v == x) with
        | false => rfl
        | true => exact absurd ((beq_fin_iff v x).mp hh) hvx
      simp [hb]

theorem sInI_ins (P : Fin 42 → Bool) (x : Fin 42) (hx : P x = false) (f : Fin 42 → Int) :
    sInI (ins P x) f = sInI P f + f x := by
  unfold sInI ins
  rw [← sumI_single x f, ← sumI_add]
  apply sumI_congr
  intro v
  cases hv : P v with
  | true =>
    have hne : v ≠ x := fun e => by rw [e, hx] at hv; cases hv
    rw [if_neg hne]
    simp
  | false =>
    if hvx : v = x then
      rw [if_pos hvx]
      have hb : (v == x) = true := (beq_fin_iff v x).mpr hvx
      simp [hb]
    else
      rw [if_neg hvx]
      have hb : (v == x) = false := by
        cases hh : (v == x) with
        | false => rfl
        | true => exact absurd ((beq_fin_iff v x).mp hh) hvx
      simp [hb]

/-! ## Part 0b. Facts read off a `QuotientSystem` -/

section sys
variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

theorem sys_le2 (h : QuotientSystem Q S) : ∀ o o', Q o o' ≤ 2 := h.1
theorem sys_diag (h : QuotientSystem Q S) : ∀ o, Q o o = 0 := h.2.1
theorem sys_symm (h : QuotientSystem Q S) : ∀ o o', Q o o' = Q o' o := h.2.2.1
theorem sys_row (h : QuotientSystem Q S) : ∀ o, sumFin (fun w => Q o w) = 12 := h.2.2.2.1
theorem sys_U (h : QuotientSystem Q S) : ∀ o o', sumFin (fun w => Q o w * Q w o') + Q o o' +
    Mq o o' = (if o = o' then 12 else 0) + 4 := h.2.2.2.2.1
theorem sys_Ue (h : QuotientSystem Q S) :
    ∀ o (v : Fin 7), sumFin (fun w => E v w * Q o w) + 2 * E v o = 4 := h.2.2.2.2.2.1
theorem sys_Srange (h : QuotientSystem Q S) :
    ∀ o o', S o o' = -1 ∨ S o o' = 0 ∨ S o o' = 1 := h.2.2.2.2.2.2.1
theorem sys_Ssymm (h : QuotientSystem Q S) : ∀ o o', S o o' = S o' o := h.2.2.2.2.2.2.2.1
theorem sys_S (h : QuotientSystem Q S) : ∀ o o', sumI (fun w => S o w * S w o') + S o o' =
    (if o = o' then 12 else 0) - G o o' := h.2.2.2.2.2.2.2.2.1
theorem sys_So (h : QuotientSystem Q S) :
    ∀ o (i : Fin 7), sumI (fun w => g i w * S o w) = 0 := h.2.2.2.2.2.2.2.2.2.1
theorem sys_QS (h : QuotientSystem Q S) : ∀ o o', Q o o' = 1 ↔ S o o' ≠ 0 :=
  h.2.2.2.2.2.2.2.2.2.2

/-- |S| ≤ Q entrywise.  PROVED (choice-free). -/
theorem S_bound (h : QuotientSystem Q S) (o w : Fin 42) :
    -(Q o w : Int) ≤ S o w ∧ S o w ≤ (Q o w : Int) := by
  rcases sys_Srange h o w with e | e | e
  · have hq : Q o w = 1 := (sys_QS h o w).mpr (by rw [e]; decide)
    rw [hq, e]; decide
  · rw [e]; exact ⟨by omega, by omega⟩
  · have hq : Q o w = 1 := (sys_QS h o w).mpr (by rw [e]; decide)
    rw [hq, e]; decide

/-- Exactly one entry 2 in each row of Q.  PROVED (choice-free). -/
theorem two_count (h : QuotientSystem Q S) (o : Fin 42) :
    sumFin (fun w => if Q o w = 2 then 1 else 0) = 1 := by
  have hu := sys_U h o o
  rw [if_pos rfl, sys_diag h o, Mq_diag o] at hu
  have hs : sumFin (fun w => Q o w * Q w o) = sumFin (fun w => Q o w * Q o w) :=
    sumFin_congr (fun w => by rw [sys_symm h w o])
  have e : sumFin (fun w => Q o w * Q o w) =
      sumFin (fun w => Q o w) + 2 * sumFin (fun w => if Q o w = 2 then 1 else 0) := by
    rw [← sumFin_mul_left, ← sumFin_add]
    exact sumFin_congr (fun w => sq_of_le_two _ (sys_le2 h o w))
  have hr := sys_row h o
  omega

/-- The entry 2 of a row is unique.  PROVED (choice-free). -/
theorem two_unique (h : QuotientSystem Q S) (o a b : Fin 42) (ha : Q o a = 2)
    (hb : Q o b = 2) : a = b := by
  if hab : a = b then exact hab
  else
    exfalso
    have := two_le_sum (fun j => if Q o j = 2 then 1 else 0) a b hab
    rw [if_pos ha, if_pos hb, two_count h o] at this
    omega

end sys

/-! ## Part 0c. The sign matrix `g`, tabulated -/

/-- The 21 bases (edge pairs i < j) in the engine's `cidx` order. -/
def baseTab : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),
   (3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

/-- Smaller edge of the base of an orbit. -/
def bI (o : Fin 42) : Fin 7 := ⟨(baseTab.getD (o.val / 2) (0, 1)).1 % 7, Nat.mod_lt _ (by decide)⟩

/-- Larger edge of the base of an orbit. -/
def bJ (o : Fin 42) : Fin 7 := ⟨(baseTab.getD (o.val / 2) (0, 1)).2 % 7, Nat.mod_lt _ (by decide)⟩

/-- Sign of the larger edge: `+1` for `2c` (`e_i + e_j`), `-1` for `2c+1` (`e_i - e_j`). -/
def par (o : Fin 42) : Int := if o.val % 2 = 0 then 1 else -1

/-- The engine's `GV` table. -/
def gT (k : Fin 7) (o : Fin 42) : Int :=
  (if k = bI o then 1 else 0) + (if k = bJ o then par o else 0)

/-- `g` of `Conway/Z2Quotient.lean` is the engine table `GV` (orbit `2c` = `e_i + e_j`,
    `2c+1` = `e_i - e_j`, bases in `cidx` order).  PROVED (choice-free). -/
theorem g_eq_gT : ∀ k : Fin 7, ∀ o : Fin 42, g k o = gT k o := by decide +kernel

/-- `E = g²` and `g ∈ {-1, 0, 1}`.  PROVED (choice-free). -/
theorem gE : ∀ k : Fin 7, ∀ o : Fin 42,
    (g k o = -1 ∨ g k o = 0 ∨ g k o = 1) ∧ (E k o : Int) = g k o * g k o := by
  decide +kernel

/-- Each line carries 12 orbits.  PROVED (choice-free). -/
theorem line_card : ∀ e : Fin 7, sumFin (fun v => E e v) = 12 := by decide +kernel

/-- Line 0 is the set of orbits 0..11.  PROVED (choice-free). -/
theorem line0_iff : ∀ o : Fin 42, E 0 o = 1 ↔ o.val < 12 := by decide +kernel

theorem E_le_one (k : Fin 7) (o : Fin 42) : E k o ≤ 1 := by
  obtain ⟨hg, hE⟩ := gE k o
  rcases hg with e | e | e <;> rw [e] at hE <;> omega

/-- |g S| ≤ E Q entrywise.  PROVED (choice-free). -/
theorem gS_bound {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (e : Fin 7) (o w : Fin 42) :
    -((E e w * Q o w : Nat) : Int) ≤ g e w * S o w ∧
      g e w * S o w ≤ ((E e w * Q o w : Nat) : Int) := by
  obtain ⟨hg, hE⟩ := gE e w
  obtain ⟨hb1, hb2⟩ := S_bound h o w
  rw [Int.natCast_mul]
  rcases hg with hg | hg | hg <;> rw [hg] at hE ⊢
  · have h1 : (E e w : Int) = 1 := by rw [hE]; decide
    rw [h1, Int.one_mul, Int.neg_one_mul]
    exact ⟨by omega, by omega⟩
  · have h0 : (E e w : Int) = 0 := by rw [hE]; decide
    rw [h0, Int.zero_mul, Int.zero_mul]
    exact ⟨by omega, by omega⟩
  · have h1 : (E e w : Int) = 1 := by rw [hE]; decide
    rw [h1, Int.one_mul, Int.one_mul]
    exact ⟨by omega, by omega⟩

/-! ## Part A. The `L3–L5` cuts of `l345_extend` -/

section cuts
variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

/-- `need` is the unplaced `Q`-mass on line `e` (from `(Ue)`).  PROVED (choice-free). -/
theorem need_eq (h : QuotientSystem Q S) (P : Fin 42 → Bool) (o : Fin 42) (e : Fin 7) :
    (4 : Int) - 2 * (E e o : Int) - (sIn P (fun v => E e v * Q o v) : Int) =
      (sOut P (fun v => E e v * Q o v) : Int) := by
  have hue := sys_Ue h o e
  have hs := split_in_out P (fun v => E e v * Q o v)
  omega

/-- **L3 (partial `(So)`).**  The placed part of `Σ_v g(e,v) S(o,v)` is at most `need` in
    absolute value.  PROVED (choice-free). -/
theorem l3_partialSo (h : QuotientSystem Q S) (P : Fin 42 → Bool) (o : Fin 42) (e : Fin 7) :
    -((4 : Int) - 2 * (E e o : Int) - (sIn P (fun v => E e v * Q o v) : Int)) ≤
        sInI P (fun v => g e v * S o v) ∧
      sInI P (fun v => g e v * S o v) ≤
        (4 : Int) - 2 * (E e o : Int) - (sIn P (fun v => E e v * Q o v) : Int) := by
  rw [need_eq h P o e]
  have hso := sys_So h o e
  rw [sumI_split P] at hso
  have hb := sumI_bound (fun v => if P v = true then 0 else g e v * S o v)
    (fun v => if P v = true then 0 else E e v * Q o v) (by
      intro v
      cases P v
      · exact gS_bound h e o v
      · exact ⟨by simp, by simp⟩)
  obtain ⟨hb1, hb2⟩ := hb
  dsimp only [sOut]
  exact ⟨by omega, by omega⟩

/-- Number of unplaced orbits on line `e`, other than `o`. -/
def unplCount (P : Fin 42 → Bool) (o : Fin 42) (e : Fin 7) : Nat :=
  sumFin (fun v => if (P v || v == o) = true then 0 else E e v)

/-- `unpl + placed-on-line + [o unplaced on e] = 12`; with `P o = false` this is the
    engine's `unpl[e] = star - ecount[e] - E[e][x]`.  PROVED (choice-free). -/
theorem unpl_identity (P : Fin 42 → Bool) (o : Fin 42) (e : Fin 7) :
    unplCount P o e + sIn P (fun v => E e v) + (if P o = true then 0 else E e o) = 12 := by
  have hpt : ∀ v, E e v = (if (P v || v == o) = true then 0 else E e v) +
      (if P v = true then E e v else 0) +
      (if v = o then (if P o = true then 0 else E e o) else 0) := by
    intro v
    if hvo : v = o then
      subst hvo
      have hb : (v == v) = true := (beq_fin_iff v v).mpr rfl
      rw [hb, Bool.or_true, if_pos rfl, if_pos rfl]
      cases hp : P v
      · rw [if_neg (fun h => Bool.noConfusion h), if_neg (fun h => Bool.noConfusion h)]
        omega
      · rw [if_pos rfl, if_pos rfl]
        omega
    else
      have hb : (v == o) = false := by
        cases hh : (v == o) with
        | false => rfl
        | true => exact absurd ((beq_fin_iff v o).mp hh) hvo
      rw [if_neg hvo]
      cases hp : P v <;> simp [hb]
  have hsum := sumFin_congr hpt
  rw [sumFin_add, sumFin_add, sumFin_eq_single o (fun _ => if P o = true then 0 else E e o),
    line_card e] at hsum
  dsimp only [unplCount, sIn]
  omega

/-- **L4 (edge supply).**  `need ≤ unpl + [unpl > 0 ∧ ¬ has2]`, for any flag `h2` that is
    set only when some entry 2 of row `o` is already placed.  PROVED (choice-free). -/
theorem l4_edgeSupply (h : QuotientSystem Q S) (P : Fin 42 → Bool) (o : Fin 42) (e : Fin 7)
    (h2 : Bool) (hh2 : h2 = true → ∃ v, P v = true ∧ Q o v = 2) :
    sOut P (fun v => E e v * Q o v) ≤
      unplCount P o e + (if (decide (0 < unplCount P o e) && !h2) = true then 1 else 0) := by
  let T := sumFin (fun v => if (P v || v == o) = true then 0 else
    (if Q o v = 2 then E e v else 0))
  let C := sumFin (fun v => if P v = true then 0 else (if Q o v = 2 then 1 else 0))
  have h1 : sOut P (fun v => E e v * Q o v) ≤ unplCount P o e + T := by
    dsimp only [sOut, unplCount]
    rw [← sumFin_add]
    apply sumFin_le
    intro v
    cases hp : P v
    · if hvo : v = o then
        subst hvo
        rw [sys_diag h v, Nat.mul_zero]
        exact Nat.zero_le _
      else
        have hb : (v == o) = false := by
          cases hh : (v == o) with
          | false => rfl
          | true => exact absurd ((beq_fin_iff v o).mp hh) hvo
        simp only [hb, Bool.or_false]
        have hq := sys_le2 h o v
        have hc : Q o v = 0 ∨ Q o v = 1 ∨ Q o v = 2 := by omega
        rcases hc with c | c | c <;> rw [c] <;> simp <;> omega
    · simp
  have h2T : T ≤ unplCount P o e := by
    apply sumFin_le
    intro v
    cases (P v || v == o)
    · simp only [Bool.false_eq_true, if_false]
      if hq : Q o v = 2 then rw [if_pos hq]; exact Nat.le_refl _
      else rw [if_neg hq]; exact Nat.zero_le _
    · exact Nat.le_refl 0
  have hTC : T ≤ C := by
    apply sumFin_le
    intro v
    cases hp : P v
    · cases (v == o)
      · if hq : Q o v = 2 then simp [hq, E_le_one e v] else simp [hq]
      · simp
    · simp
  have hC1 : C ≤ 1 := by
    rw [← two_count h o]
    apply sumFin_le
    intro v
    cases P v <;> simp
  have hC0 : h2 = true → C = 0 := by
    intro ht
    obtain ⟨v0, hv0, hq0⟩ := hh2 ht
    have hz : C ≤ sumFin (fun _ : Fin 42 => 0) := by
      apply sumFin_le
      intro v
      cases hp : P v
      · if hq : Q o v = 2 then
          have := two_unique h o v v0 hq hq0
          rw [this, hv0] at hp
          cases hp
        else simp [hq]
      · simp
    have h0 : sumFin (fun _ : Fin 42 => 0) = 0 := by decide
    omega
  cases h2 with
  | true =>
    have := hC0 rfl
    simp only [Bool.not_true, Bool.and_false]
    omega
  | false =>
    simp only [Bool.not_false, Bool.and_true]
    if hu : 0 < unplCount P o e then
      rw [decide_eq_true hu]
      simp only [if_true]
      omega
    else
      rw [decide_eq_false hu]
      simp only [Bool.false_eq_true, if_false]
      omega

/-- **L5 (pair supply).**  For `o ≠ w` the `(U)` defect still owed by unplaced orbits is
    at most `R_o + (0 or 2)`.  PROVED (choice-free). -/
theorem l5_pairSupply (h : QuotientSystem Q S) (P : Fin 42 → Bool) (o w : Fin 42)
    (hne : o ≠ w) (h2 : Bool)
    (hh2 : h2 = true → ∃ v, (P v = true ∨ v = o) ∧ Q w v = 2) :
    (4 : Int) - (Mq o w : Int) - (Q o w : Int) - (sIn P (fun v => Q o v * Q v w) : Int) ≤
      (12 : Int) - (sIn P (fun v => Q o v) : Int) + (if h2 = true then 0 else 2) := by
  have hu := sys_U h o w
  rw [if_neg hne] at hu
  have hs := split_in_out P (fun v => Q o v * Q v w)
  have hr := sys_row h o
  have hs2 := split_in_out P (fun v => Q o v)
  let X := sumFin (fun v => if P v = true then 0 else (if Q w v = 2 then Q o v else 0))
  have h1 : sOut P (fun v => Q o v * Q v w) ≤ sOut P (fun v => Q o v) + X := by
    dsimp only [sOut]
    rw [← sumFin_add]
    apply sumFin_le
    intro v
    cases P v
    · rw [sys_symm h v w]
      have hq := sys_le2 h w v
      have hc : Q w v = 0 ∨ Q w v = 1 ∨ Q w v = 2 := by omega
      rcases hc with c | c | c <;> rw [c] <;> simp <;> omega
    · simp
  have hX : X ≤ (if h2 = true then 0 else 2) := by
    cases h2 with
    | true =>
      obtain ⟨v0, hv0, hq0⟩ := hh2 rfl
      have hz : X ≤ sumFin (fun _ : Fin 42 => 0) := by
        apply sumFin_le
        intro v
        cases hp : P v
        · if hq : Q w v = 2 then
            rw [if_pos hq]
            have hvv := two_unique h w v v0 hq hq0
            rcases hv0 with hp0 | ho
            · rw [hvv, hp0] at hp; cases hp
            · rw [hvv, ho, sys_diag h o]
              exact Nat.le_refl 0
          else simp [hq]
        · simp
      have h0 : sumFin (fun _ : Fin 42 => 0) = 0 := by decide
      simp only [if_true]
      omega
    | false =>
      have hc := two_count h w
      have hz : X ≤ sumFin (fun v => 2 * (if Q w v = 2 then 1 else 0)) := by
        apply sumFin_le
        intro v
        cases P v
        · if hq : Q w v = 2 then
            rw [if_pos hq, if_pos hq]
            exact sys_le2 h o v
          else simp [hq]
        · simp
      rw [sumFin_mul_left, hc] at hz
      simp only [Bool.false_eq_true, if_false]
      omega
  have hXi : (X : Int) ≤ (if h2 = true then (0 : Int) else 2) := by
    cases h2
    · have h' : X ≤ 2 := hX
      show (X : Int) ≤ 2
      omega
    · have h' : X ≤ 0 := hX
      show (X : Int) ≤ 0
      omega
  dsimp only [sIn, sOut] at hs hs2 h1 ⊢
  omega

/-! ### Engine-shaped corollaries (`engine1_d1.cpp`, `l345_extend`)

    `I` is `st.placed`, `x` the new orbit, `q[w] = Q x w`, `s[w] = S x w` for `w ∈ I`. -/

/-- L3 for the new row x, every line e (`if (std::abs(ssx[e]) > need) return false`).
    PROVED (choice-free). -/
theorem l3_x (h : QuotientSystem Q S) (I : Fin 42 → Bool) (x : Fin 42) (e : Fin 7) :
    -((4 : Int) - 2 * (E e x : Int) - (sIn I (fun w => E e w * Q x w) : Int)) ≤
        sInI I (fun w => g e w * S x w) ∧
      sInI I (fun w => g e w * S x w) ≤
        (4 : Int) - 2 * (E e x : Int) - (sIn I (fun w => E e w * Q x w) : Int) :=
  l3_partialSo h I x e

/-- L4 for the new row x: `need > unpl[e] + ((unpl[e] > 0 && !has2x) ? 1 : 0)` is impossible,
    with `unpl[e] = 12 - ecount[e] - E[e][x]`.  PROVED (choice-free). -/
theorem l4_x (h : QuotientSystem Q S) (I : Fin 42 → Bool) (x : Fin 42) (hx : I x = false)
    (e : Fin 7) (has2x : Bool) (hh : has2x = true → ∃ v, I v = true ∧ Q x v = 2) :
    (4 : Int) - 2 * (E e x : Int) - (sIn I (fun w => E e w * Q x w) : Int) ≤
      ((12 : Int) - (sIn I (fun v => E e v) : Int) - (E e x : Int)) +
        (if (decide ((0 : Int) < (12 : Int) - (sIn I (fun v => E e v) : Int) - (E e x : Int))
          && !has2x) = true then 1 else 0) := by
  have hid := unpl_identity I x e
  rw [hx] at hid
  simp only [Bool.false_eq_true, if_false] at hid
  have hl4 := l4_edgeSupply h I x e has2x hh
  rw [need_eq h I x e]
  have hu : ((12 : Int) - (sIn I (fun v => E e v) : Int) - (E e x : Int)) =
      (unplCount I x e : Int) := by omega
  rw [hu]
  have hd : decide ((0 : Int) < (unplCount I x e : Int)) = decide (0 < unplCount I x e) := by
    if hp : 0 < unplCount I x e then
      rw [decide_eq_true hp, decide_eq_true (by omega)]
    else
      rw [decide_eq_false hp, decide_eq_false (by omega)]
  rw [hd]
  revert hl4
  cases (decide (0 < unplCount I x e) && !has2x)
  · intro hl4
    rw [if_neg (fun h => Bool.noConfusion h)] at hl4 ⊢
    omega
  · intro hl4
    rw [if_pos rfl] at hl4 ⊢
    omega

/-- L3 for a placed row w on a line e of x (`L3 (w)`): `nss = ssum[w][e] + GV[e][x] * s[w]`,
    `need = (4 - 2 E[e][w]) - esum[w][e] - q[w]`.  PROVED (choice-free). -/
theorem l3_w (h : QuotientSystem Q S) (I : Fin 42 → Bool) (x : Fin 42) (hx : I x = false)
    (w : Fin 42) (e : Fin 7) (hex : E e x = 1) :
    -((4 : Int) - 2 * (E e w : Int) - (sIn I (fun v => E e v * Q w v) : Int) - (Q x w : Int)) ≤
        sInI I (fun v => g e v * S w v) + g e x * S x w ∧
      sInI I (fun v => g e v * S w v) + g e x * S x w ≤
        (4 : Int) - 2 * (E e w : Int) - (sIn I (fun v => E e v * Q w v) : Int) -
          (Q x w : Int) := by
  have hl := l3_partialSo h (ins I x) w e
  rw [sIn_ins I x hx, sInI_ins I x hx, hex, Nat.one_mul, sys_symm h w x,
    sys_Ssymm h w x] at hl
  rw [Int.natCast_add] at hl
  obtain ⟨hl1, hl2⟩ := hl
  exact ⟨by omega, by omega⟩

/-- L4 for a placed row w on a line e of x (`L4 (w)`), with `h2 = has2[w] || q[w] == 2`.
    PROVED (choice-free). -/
theorem l4_w (h : QuotientSystem Q S) (I : Fin 42 → Bool) (x : Fin 42) (hx : I x = false)
    (w : Fin 42) (hw : I w = true) (e : Fin 7) (hex : E e x = 1) (h2 : Bool)
    (hh : h2 = true → ∃ v, (I v = true ∨ v = x) ∧ Q w v = 2) :
    (4 : Int) - 2 * (E e w : Int) - (sIn I (fun v => E e v * Q w v) : Int) - (Q x w : Int) ≤
      ((12 : Int) - (sIn I (fun v => E e v) : Int) - (E e x : Int)) +
        (if (decide ((0 : Int) < (12 : Int) - (sIn I (fun v => E e v) : Int) - (E e x : Int))
          && !h2) = true then 1 else 0) := by
  have hh' : h2 = true → ∃ v, ins I x v = true ∧ Q w v = 2 := by
    intro ht
    obtain ⟨v, hv, hq⟩ := hh ht
    refine ⟨v, ?_, hq⟩
    unfold ins
    rcases hv with hv | hv
    · rw [hv]; rfl
    · rw [hv, (beq_fin_iff x x).mpr rfl, Bool.or_true]
  have hid := unpl_identity (ins I x) w e
  have hinsw : ins I x w = true := by unfold ins; rw [hw]; rfl
  rw [hinsw, sIn_ins I x hx] at hid
  simp only [if_true] at hid
  have hl4 := l4_edgeSupply h (ins I x) w e h2 hh'
  have hn := need_eq h (ins I x) w e
  rw [sIn_ins I x hx, hex, Nat.one_mul, sys_symm h w x] at hn
  rw [Int.natCast_add] at hn
  have hu : ((12 : Int) - (sIn I (fun v => E e v) : Int) - (E e x : Int)) =
      (unplCount (ins I x) w e : Int) := by rw [hex]; omega
  rw [hu]
  have hd : decide ((0 : Int) < (unplCount (ins I x) w e : Int)) =
      decide (0 < unplCount (ins I x) w e) := by
    if hp : 0 < unplCount (ins I x) w e then
      rw [decide_eq_true hp, decide_eq_true (by omega)]
    else
      rw [decide_eq_false hp, decide_eq_false (by omega)]
  rw [hd]
  revert hl4
  cases (decide (0 < unplCount (ins I x) w e) && !h2)
  · intro hl4
    rw [if_neg (fun h => Bool.noConfusion h)] at hl4 ⊢
    omega
  · intro hl4
    rw [if_pos rfl] at hl4 ⊢
    omega

theorem Mq_symm (a b : Fin 42) : Mq a b = Mq b a := by
  unfold Mq
  exact sumFin_congr (fun v => Nat.mul_comm _ _)

/-- L5 for the pair (x, w), w placed (first loop of `L5`):
    `dq = 4 - MQ[x][w] - q[w] - Σ_{v ∈ I} q[v] Q[v][w]` is at most both
    `Rx + (h2w ? 0 : 2)` and `Rw + (has2x ? 0 : 2)`, with `Rx = 12 - Σ_{v ∈ I} q[v]`,
    `Rw = 12 - rows[w] - q[w]`.  PROVED (choice-free). -/
theorem l5_xw (h : QuotientSystem Q S) (I : Fin 42 → Bool) (x : Fin 42) (hx : I x = false)
    (w : Fin 42) (hw : I w = true) (h2w has2x : Bool)
    (hh2w : h2w = true → ∃ v, (I v = true ∨ v = x) ∧ Q w v = 2)
    (hhas2x : has2x = true → ∃ v, I v = true ∧ Q x v = 2) :
    ((4 : Int) - (Mq x w : Int) - (Q x w : Int) - (sIn I (fun v => Q x v * Q v w) : Int) ≤
      (12 : Int) - (sIn I (fun v => Q x v) : Int) + (if h2w = true then 0 else 2)) ∧
    ((4 : Int) - (Mq x w : Int) - (Q x w : Int) - (sIn I (fun v => Q x v * Q v w) : Int) ≤
      (12 : Int) - (sIn I (fun v => Q w v) : Int) - (Q w x : Int) +
        (if has2x = true then 0 else 2)) := by
  have hne : x ≠ w := fun e => by rw [e, hw] at hx; cases hx
  refine ⟨l5_pairSupply h I x w hne h2w hh2w, ?_⟩
  have hh' : has2x = true → ∃ v, (ins I x v = true ∨ v = w) ∧ Q x v = 2 := by
    intro ht
    obtain ⟨v, hv, hq⟩ := hhas2x ht
    exact ⟨v, Or.inl (by unfold ins; rw [hv]; rfl), hq⟩
  have hl := l5_pairSupply h (ins I x) w x (fun e => hne e.symm) has2x hh'
  rw [sIn_ins I x hx, sIn_ins I x hx, sys_diag h x, Nat.mul_zero, Nat.add_zero,
    Mq_symm w x, sys_symm h w x] at hl
  have hsw : sIn I (fun v => Q w v * Q v x) = sIn I (fun v => Q x v * Q v w) := by
    dsimp only [sIn]
    apply sumFin_congr
    intro v
    rw [sys_symm h w v, sys_symm h v x, Nat.mul_comm]
  rw [hsw, Int.natCast_add] at hl
  have e1 : (Q w x : Int) = (Q x w : Int) := by rw [sys_symm h w x]
  omega

/-- L5 for a pair (w, w2) of placed orbits (second loop of `L5`):
    `dq = dQ[w][w2] - q[w] q[w2]`, `dQ[w][w2] = 4 - MQ - Q[w][w2] - Σ_{v ∈ I} Q[w][v] Q[v][w2]`
    (as maintained by `St::apply`), is at most `Rw + (h2[w2] ? 0 : 2)` and
    `Rw2 + (h2[w] ? 0 : 2)`.  PROVED (choice-free). -/
theorem l5_ww (h : QuotientSystem Q S) (I : Fin 42 → Bool) (x : Fin 42) (hx : I x = false)
    (w w2 : Fin 42) (hne : w ≠ w2) (h2w h2w2 : Bool)
    (hh2w2 : h2w2 = true → ∃ v, (I v = true ∨ v = x) ∧ Q w2 v = 2)
    (hh2w : h2w = true → ∃ v, (I v = true ∨ v = x) ∧ Q w v = 2) :
    ((4 : Int) - (Mq w w2 : Int) - (Q w w2 : Int) - (sIn I (fun v => Q w v * Q v w2) : Int) -
        (Q x w : Int) * (Q x w2 : Int) ≤
      (12 : Int) - (sIn I (fun v => Q w v) : Int) - (Q w x : Int) +
        (if h2w2 = true then 0 else 2)) ∧
    ((4 : Int) - (Mq w w2 : Int) - (Q w w2 : Int) - (sIn I (fun v => Q w v * Q v w2) : Int) -
        (Q x w : Int) * (Q x w2 : Int) ≤
      (12 : Int) - (sIn I (fun v => Q w2 v) : Int) - (Q w2 x : Int) +
        (if h2w = true then 0 else 2)) := by
  have lift : ∀ (a b : Fin 42) (hb : Bool),
      (hb = true → ∃ v, (I v = true ∨ v = x) ∧ Q b v = 2) →
      hb = true → ∃ v, (ins I x v = true ∨ v = a) ∧ Q b v = 2 := by
    intro a b hb hh ht
    obtain ⟨v, hv, hq⟩ := hh ht
    refine ⟨v, Or.inl ?_, hq⟩
    unfold ins
    rcases hv with hv | hv
    · rw [hv]; rfl
    · rw [hv, (beq_fin_iff x x).mpr rfl, Bool.or_true]
  have hA := l5_pairSupply h (ins I x) w w2 hne h2w2 (lift w w2 h2w2 hh2w2)
  have hB := l5_pairSupply h (ins I x) w2 w (fun e => hne e.symm) h2w (lift w2 w h2w hh2w)
  rw [sIn_ins I x hx, sIn_ins I x hx, Int.natCast_add, Int.natCast_add, Int.natCast_mul]
    at hA hB
  have hsw : sIn I (fun v => Q w2 v * Q v w) = sIn I (fun v => Q w v * Q v w2) := by
    dsimp only [sIn]
    apply sumFin_congr
    intro v
    rw [sys_symm h w2 v, sys_symm h v w, Nat.mul_comm]
  rw [hsw, Mq_symm w2 w] at hB
  have e1 : (Q w2 w : Int) = (Q w w2 : Int) := by rw [sys_symm h w2 w]
  have e2 : (Q w x : Int) = (Q x w : Int) := by rw [sys_symm h w x]
  have e3 : (Q w2 x : Int) = (Q x w2 : Int) := by rw [sys_symm h w2 x]
  have e4 : (Q w x : Int) * (Q x w2 : Int) = (Q x w : Int) * (Q x w2 : Int) := by rw [e2]
  have e5 : (Q w2 x : Int) * (Q x w : Int) = (Q x w : Int) * (Q x w2 : Int) := by
    rw [e3, Int.mul_comm]
  clear lift hh2w hh2w2 hne
  exact ⟨by omega, by omega⟩

end cuts

/-! ## Part B. Signed symmetries of the seven matching edges (Note 80 §3.3) -/

theorem pm_sq {x : Int} (h : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases h with h | h <;> rw [h] <;> decide

theorem pm_mul {x y : Int} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with h | h <;> rcases hy with h' | h' <;> rw [h, h'] <;> decide

theorem unit_cancel (e t X : Int) (he : e * e = 1) (ht : t * t = 1) :
    e * t * (e * t * X) = X := by
  have h : e * t * (e * t * X) = (e * e) * (t * t) * X := by ac_rfl
  rw [h, he, ht, Int.one_mul, Int.one_mul]

theorem bool_eq_of {a b : Bool} (h1 : a = true → b = true) (h2 : b = true → a = true) :
    a = b := by
  cases a <;> cases b
  · rfl
  · exact Bool.noConfusion (h2 rfl)
  · exact Bool.noConfusion (h1 rfl)
  · rfl

/-- A signed symmetry: a permutation `pi` of the seven matching edges with signs `sgn`, and
    the induced orbit permutation `sig` with orbit signs `eta`, tied by the sign matrix `g`
    (`g (pi k) (sig o) = eta o * sgn k * g k o`).  This is what `build_sym_elem` computes:
    `o[w] = sig w`, `eta[w] = eta w`. -/
structure SignedSym where
  pi : Fin 7 → Fin 7
  piInv : Fin 7 → Fin 7
  sgn : Fin 7 → Int
  sig : Fin 42 → Fin 42
  sigInv : Fin 42 → Fin 42
  eta : Fin 42 → Int
  pi_l : ∀ k, piInv (pi k) = k
  pi_r : ∀ k, pi (piInv k) = k
  sig_l : ∀ o, sigInv (sig o) = o
  sig_r : ∀ o, sig (sigInv o) = o
  sgn_pm : ∀ k, sgn k = 1 ∨ sgn k = -1
  eta_pm : ∀ o, eta o = 1 ∨ eta o = -1
  g_eq : ∀ k o, g (pi k) (sig o) = eta o * sgn k * g k o

namespace SignedSym
variable (σ : SignedSym)

theorem sig_inj {a b : Fin 42} (h : σ.sig a = σ.sig b) : a = b := by
  rw [← σ.sig_l a, h, σ.sig_l]

theorem pi_inj {a b : Fin 7} (h : σ.pi a = σ.pi b) : a = b := by
  rw [← σ.pi_l a, h, σ.pi_l]

theorem eta_sq (o : Fin 42) : σ.eta o * σ.eta o = 1 := pm_sq (σ.eta_pm o)
theorem sgn_sq (k : Fin 7) : σ.sgn k * σ.sgn k = 1 := pm_sq (σ.sgn_pm k)

theorem all_sig {p : Fin 42 → Prop} (h : ∀ a, p (σ.sig a)) : ∀ o, p o := by
  intro o
  have h' := h (σ.sigInv o)
  rw [σ.sig_r] at h'
  exact h'

theorem all_pi {p : Fin 7 → Prop} (h : ∀ k, p (σ.pi k)) : ∀ v, p v := by
  intro v
  have h' := h (σ.piInv v)
  rw [σ.pi_r] at h'
  exact h'

theorem sumFin_sig (f : Fin 42 → Nat) : sumFin (fun u => f (σ.sig u)) = sumFin f :=
  sumFin_reindex_bij σ.sig σ.sigInv σ.sig_l σ.sig_r f

theorem sumI_sig (f : Fin 42 → Int) : sumI (fun u => f (σ.sig u)) = sumI f :=
  sumI_reindex_bij σ.sig σ.sigInv σ.sig_l σ.sig_r f

/-- `E` is invariant.  PROVED (choice-free). -/
theorem E_act (k : Fin 7) (o : Fin 42) : E (σ.pi k) (σ.sig o) = E k o := by
  have h1 := (gE (σ.pi k) (σ.sig o)).2
  have h2 := (gE k o).2
  rw [σ.g_eq] at h1
  have h3 : (E (σ.pi k) (σ.sig o) : Int) = (E k o : Int) := by
    rw [h1, h2]
    have h4 : σ.eta o * σ.sgn k * g k o * (σ.eta o * σ.sgn k * g k o) =
        (σ.eta o * σ.eta o) * (σ.sgn k * σ.sgn k) * (g k o * g k o) := by ac_rfl
    rw [h4, σ.eta_sq, σ.sgn_sq, Int.one_mul, Int.one_mul]
  omega

/-- `Mq` is invariant (`sym MQ` self-test of the engine).  PROVED (choice-free). -/
theorem Mq_act (a b : Fin 42) : Mq (σ.sig a) (σ.sig b) = Mq a b := by
  unfold Mq
  rw [← sumFin_reindex_bij σ.pi σ.piInv σ.pi_l σ.pi_r
    (fun v => E v (σ.sig a) * E v (σ.sig b))]
  exact sumFin_congr (fun k => by
    show E (σ.pi k) (σ.sig a) * E (σ.pi k) (σ.sig b) = E k a * E k b
    rw [σ.E_act, σ.E_act])

/-- `G (σa) (σb) = eta a * eta b * G a b` (`sym GM` self-test).  PROVED (choice-free). -/
theorem G_act (a b : Fin 42) : G (σ.sig a) (σ.sig b) = σ.eta a * σ.eta b * G a b := by
  unfold G
  rw [← sumI_reindex_bij σ.pi σ.piInv σ.pi_l σ.pi_r
    (fun i => g i (σ.sig a) * g i (σ.sig b)), ← sumI_mul_left]
  apply sumI_congr
  intro k
  show g (σ.pi k) (σ.sig a) * g (σ.pi k) (σ.sig b) = σ.eta a * σ.eta b * (g k a * g k b)
  rw [σ.g_eq, σ.g_eq]
  have h : σ.eta a * σ.sgn k * g k a * (σ.eta b * σ.sgn k * g k b) =
      σ.eta a * σ.eta b * (g k a * g k b) * (σ.sgn k * σ.sgn k) := by ac_rfl
  rw [h, σ.sgn_sq, Int.mul_one]

/-- The acted `Q`: `actQ Q (σ a) (σ b) = Q a b`. -/
def actQ (Q : Fin 42 → Fin 42 → Nat) (a b : Fin 42) : Nat := Q (σ.sigInv a) (σ.sigInv b)

/-- The acted `S`: `actS S (σ a) (σ b) = eta a * eta b * S a b`. -/
def actS (S : Fin 42 → Fin 42 → Int) (a b : Fin 42) : Int :=
  σ.eta (σ.sigInv a) * σ.eta (σ.sigInv b) * S (σ.sigInv a) (σ.sigInv b)

theorem actQ_sig (Q : Fin 42 → Fin 42 → Nat) (a b : Fin 42) :
    σ.actQ Q (σ.sig a) (σ.sig b) = Q a b := by
  unfold actQ; rw [σ.sig_l, σ.sig_l]

theorem actS_sig (S : Fin 42 → Fin 42 → Int) (a b : Fin 42) :
    σ.actS S (σ.sig a) (σ.sig b) = σ.eta a * σ.eta b * S a b := by
  unfold actS; rw [σ.sig_l, σ.sig_l]

/-- **The signed action preserves `QuotientSystem`.**  PROVED (choice-free). -/
theorem act_preserves {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) : QuotientSystem (σ.actQ Q) (σ.actS S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o o'; exact sys_le2 h _ _
  · intro o; exact sys_diag h _
  · intro o o'; exact sys_symm h _ _
  · refine σ.all_sig (fun a => ?_)
    rw [← σ.sumFin_sig (fun w => σ.actQ Q (σ.sig a) w), ← sys_row h a]
    exact sumFin_congr (fun u => σ.actQ_sig Q a u)
  · refine σ.all_sig (fun a => σ.all_sig (fun b => ?_))
    have e1 : sumFin (fun w => σ.actQ Q (σ.sig a) w * σ.actQ Q w (σ.sig b)) =
        sumFin (fun w => Q a w * Q w b) := by
      rw [← σ.sumFin_sig (fun w => σ.actQ Q (σ.sig a) w * σ.actQ Q w (σ.sig b))]
      exact sumFin_congr (fun u => by
        show σ.actQ Q (σ.sig a) (σ.sig u) * σ.actQ Q (σ.sig u) (σ.sig b) = Q a u * Q u b
        rw [σ.actQ_sig, σ.actQ_sig])
    have hif : (if σ.sig a = σ.sig b then (12 : Nat) else 0) = (if a = b then 12 else 0) := by
      if hab : a = b then rw [hab, if_pos rfl, if_pos rfl]
      else rw [if_neg hab, if_neg (fun e => hab (σ.sig_inj e))]
    rw [e1, σ.actQ_sig, σ.Mq_act, hif]
    exact sys_U h a b
  · refine σ.all_sig (fun a => σ.all_pi (fun k => ?_))
    have e1 : sumFin (fun w => E (σ.pi k) w * σ.actQ Q (σ.sig a) w) =
        sumFin (fun w => E k w * Q a w) := by
      rw [← σ.sumFin_sig (fun w => E (σ.pi k) w * σ.actQ Q (σ.sig a) w)]
      exact sumFin_congr (fun u => by
        show E (σ.pi k) (σ.sig u) * σ.actQ Q (σ.sig a) (σ.sig u) = E k u * Q a u
        rw [σ.E_act, σ.actQ_sig])
    rw [e1, σ.E_act]
    exact sys_Ue h a k
  · refine σ.all_sig (fun a => σ.all_sig (fun b => ?_))
    rw [σ.actS_sig]
    rcases pm_mul (σ.eta_pm a) (σ.eta_pm b) with e | e <;> rw [e] <;>
      rcases sys_Srange h a b with t | t | t <;> rw [t] <;> decide
  · refine σ.all_sig (fun a => σ.all_sig (fun b => ?_))
    rw [σ.actS_sig, σ.actS_sig, sys_Ssymm h a b, Int.mul_comm (σ.eta a) (σ.eta b)]
  · refine σ.all_sig (fun a => σ.all_sig (fun b => ?_))
    have e1 : sumI (fun w => σ.actS S (σ.sig a) w * σ.actS S w (σ.sig b)) =
        σ.eta a * σ.eta b * sumI (fun w => S a w * S w b) := by
      rw [← σ.sumI_sig (fun w => σ.actS S (σ.sig a) w * σ.actS S w (σ.sig b)),
        ← sumI_mul_left]
      apply sumI_congr
      intro u
      show σ.actS S (σ.sig a) (σ.sig u) * σ.actS S (σ.sig u) (σ.sig b) =
        σ.eta a * σ.eta b * (S a u * S u b)
      rw [σ.actS_sig, σ.actS_sig]
      have hh : σ.eta a * σ.eta u * S a u * (σ.eta u * σ.eta b * S u b) =
          σ.eta a * σ.eta b * (S a u * S u b) * (σ.eta u * σ.eta u) := by ac_rfl
      rw [hh, σ.eta_sq, Int.mul_one]
    rw [e1, σ.actS_sig, σ.G_act, ← Int.mul_add, sys_S h a b]
    if hab : a = b then
      subst hab
      rw [if_pos rfl, if_pos rfl, σ.eta_sq, Int.one_mul, Int.one_mul]
    else
      rw [if_neg hab, if_neg (fun e => hab (σ.sig_inj e)), Int.mul_sub, Int.mul_zero]
  · refine σ.all_sig (fun a => σ.all_pi (fun k => ?_))
    have e1 : sumI (fun w => g (σ.pi k) w * σ.actS S (σ.sig a) w) =
        σ.sgn k * σ.eta a * sumI (fun u => g k u * S a u) := by
      rw [← σ.sumI_sig (fun w => g (σ.pi k) w * σ.actS S (σ.sig a) w), ← sumI_mul_left]
      apply sumI_congr
      intro u
      show g (σ.pi k) (σ.sig u) * σ.actS S (σ.sig a) (σ.sig u) =
        σ.sgn k * σ.eta a * (g k u * S a u)
      rw [σ.g_eq, σ.actS_sig]
      have hh : σ.eta u * σ.sgn k * g k u * (σ.eta a * σ.eta u * S a u) =
          σ.sgn k * σ.eta a * (g k u * S a u) * (σ.eta u * σ.eta u) := by ac_rfl
      rw [hh, σ.eta_sq, Int.mul_one]
    rw [e1, sys_So h a k, Int.mul_zero]
  · refine σ.all_sig (fun a => σ.all_sig (fun b => ?_))
    rw [σ.actQ_sig, σ.actS_sig]
    have hq1 := (sys_QS h a b).mp
    have hq2 := (sys_QS h a b).mpr
    rcases pm_mul (σ.eta_pm a) (σ.eta_pm b) with e | e <;> rw [e]
    · rw [Int.one_mul]; exact ⟨hq1, hq2⟩
    · refine ⟨fun h1 h2 => hq1 h1 ?_, fun h1 => hq2 (fun h2 => h1 ?_)⟩
      · have h3 : -S a b = 0 := by rw [← Int.neg_one_mul]; exact h2
        exact Int.neg_eq_zero.mp h3
      · rw [h2, Int.mul_zero]

end SignedSym

/-- `K = ∅` (`r00`) at quotient level: the shape of `Z2GridFree.KEmpty` with `Q X` replaced by
    a quotient matrix `Q`. -/
def KEmptyQ (Q : Fin 42 → Fin 42 → Nat) : Prop :=
  ∀ o1 o2 : Fin 42, Mq o1 o2 = 2 → o1 ≠ o2 → Q o1 o2 ≠ 2

/-- Mates are the pairs with `Mq = 2`.  PROVED (choice-free). -/
theorem mate_char : ∀ o o' : Fin 42, Mq o o' = 2 → o ≠ o' → o' = mate o := by decide +kernel

theorem Mq_mate : ∀ o : Fin 42, Mq o (mate o) = 2 := by decide +kernel

namespace SignedSym
variable (σ : SignedSym)

/-- The action preserves `K = ∅`.  PROVED (choice-free). -/
theorem kEmpty_act {Q : Fin 42 → Fin 42 → Nat} (hK : KEmptyQ Q) : KEmptyQ (σ.actQ Q) := by
  refine σ.all_sig (fun a => σ.all_sig (fun b => ?_))
  intro hm hne
  rw [σ.Mq_act] at hm
  rw [σ.actQ_sig]
  exact hK a b hm (fun e => hne (by rw [e]))

/-- `sig` commutes with `mate`.  PROVED (choice-free). -/
theorem sig_mate (o : Fin 42) : σ.sig (mate o) = mate (σ.sig o) :=
  mate_char _ _ (by rw [σ.Mq_act]; exact Mq_mate o)
    (fun e => mate_ne o (σ.sig_inj e).symm)

/-- The inverse symmetry. -/
def inv : SignedSym where
  pi := σ.piInv
  piInv := σ.pi
  sgn := fun k => σ.sgn (σ.piInv k)
  sig := σ.sigInv
  sigInv := σ.sig
  eta := fun o => σ.eta (σ.sigInv o)
  pi_l := σ.pi_r
  pi_r := σ.pi_l
  sig_l := σ.sig_r
  sig_r := σ.sig_l
  sgn_pm := fun k => σ.sgn_pm _
  eta_pm := fun o => σ.eta_pm _
  g_eq := by
    intro k o
    have h := σ.g_eq (σ.piInv k) (σ.sigInv o)
    rw [σ.pi_r, σ.sig_r] at h
    rw [h, unit_cancel _ _ _ (σ.eta_sq _) (σ.sgn_sq _)]

theorem actQ_inv (Q : Fin 42 → Fin 42 → Nat) : σ.inv.actQ (σ.actQ Q) = Q := by
  funext a b
  exact σ.actQ_sig Q a b

theorem hasStar_act (Q : Fin 42 → Fin 42 → Nat) (k : Fin 7) (h : hasStar Q k = true) :
    hasStar (σ.actQ Q) (σ.pi k) = true := by
  obtain ⟨o1, o2, h1, h2, h3, h4⟩ := (hasStar_iff Q k).mp h
  refine (hasStar_iff _ _).mpr ⟨σ.sig o1, σ.sig o2, ?_, ?_, ?_, ?_⟩
  · rw [σ.E_act]; exact h1
  · rw [σ.E_act]; exact h2
  · rw [← σ.sig_mate]; exact fun e => h3 (σ.sig_inj e)
  · rw [σ.actQ_sig]; exact h4

theorem hasK1_act (Q : Fin 42 → Fin 42 → Nat) (k : Fin 7) (h : hasK1 Q k = true) :
    hasK1 (σ.actQ Q) (σ.pi k) = true := by
  obtain ⟨o, h1, h2⟩ := (hasK1_iff Q k).mp h
  refine (hasK1_iff _ _).mpr ⟨σ.sig o, ?_, ?_⟩
  · rw [σ.E_act]; exact h1
  · rw [← σ.sig_mate, σ.actQ_sig]; exact h2

theorem hasC4_act (Q : Fin 42 → Fin 42 → Nat) (k : Fin 7) (h : hasC4 Q k = true) :
    hasC4 (σ.actQ Q) (σ.pi k) = true := by
  obtain ⟨a, b, c, d, ea, eb, ec, ed, n1, n2, n3, n4, n5, n6, q1, q2, q3, q4⟩ :=
    (hasC4_iff Q k).mp h
  refine (hasC4_iff _ _).mpr ⟨σ.sig a, σ.sig b, σ.sig c, σ.sig d, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [σ.E_act]; exact ea
  · rw [σ.E_act]; exact eb
  · rw [σ.E_act]; exact ec
  · rw [σ.E_act]; exact ed
  · exact fun e => n1 (σ.sig_inj e)
  · exact fun e => n2 (σ.sig_inj e)
  · exact fun e => n3 (σ.sig_inj e)
  · exact fun e => n4 (σ.sig_inj e)
  · exact fun e => n5 (σ.sig_inj e)
  · exact fun e => n6 (σ.sig_inj e)
  · rw [σ.actQ_sig]; exact q1
  · rw [σ.actQ_sig]; exact q2
  · rw [σ.actQ_sig]; exact q3
  · rw [σ.actQ_sig]; exact q4

theorem hasStar_act_eq (Q : Fin 42 → Fin 42 → Nat) (k : Fin 7) :
    hasStar (σ.actQ Q) (σ.pi k) = hasStar Q k := by
  apply bool_eq_of
  · intro h
    have h' := σ.inv.hasStar_act (σ.actQ Q) (σ.pi k) h
    rw [σ.actQ_inv] at h'
    exact (σ.pi_l k) ▸ h'
  · exact σ.hasStar_act Q k

theorem hasK1_act_eq (Q : Fin 42 → Fin 42 → Nat) (k : Fin 7) :
    hasK1 (σ.actQ Q) (σ.pi k) = hasK1 Q k := by
  apply bool_eq_of
  · intro h
    have h' := σ.inv.hasK1_act (σ.actQ Q) (σ.pi k) h
    rw [σ.actQ_inv] at h'
    exact (σ.pi_l k) ▸ h'
  · exact σ.hasK1_act Q k

theorem hasC4_act_eq (Q : Fin 42 → Fin 42 → Nat) (k : Fin 7) :
    hasC4 (σ.actQ Q) (σ.pi k) = hasC4 Q k := by
  apply bool_eq_of
  · intro h
    have h' := σ.inv.hasC4_act (σ.actQ Q) (σ.pi k) h
    rw [σ.actQ_inv] at h'
    exact (σ.pi_l k) ▸ h'
  · exact σ.hasC4_act Q k

/-- **Line tiers are transported:** the tier of line `pi k` after the action is the tier of
    line `k` before it.  PROVED (choice-free). -/
theorem lineTier_act (Q : Fin 42 → Fin 42 → Nat) (k : Fin 7) :
    lineTier (σ.actQ Q) (σ.pi k) = lineTier Q k := by
  unfold lineTier
  rw [σ.hasStar_act_eq, σ.hasK1_act_eq, σ.hasC4_act_eq]

/-- With `pi 0 = 0`, line-0 minimality of the tier is preserved.  PROVED (choice-free). -/
theorem min_act (hp : σ.pi 0 = 0) {Q : Fin 42 → Fin 42 → Nat}
    (hmin : ∀ v, lineTier Q 0 ≤ lineTier Q v) :
    ∀ v, lineTier (σ.actQ Q) 0 ≤ lineTier (σ.actQ Q) v := by
  have h0 : lineTier (σ.actQ Q) 0 = lineTier Q 0 := by
    have h := σ.lineTier_act Q 0
    rw [hp] at h
    exact h
  refine σ.all_pi (fun k => ?_)
  rw [h0, σ.lineTier_act]
  exact hmin k

theorem inv_pi0 (hp : σ.pi 0 = 0) : σ.inv.pi 0 = 0 := by
  show σ.piInv 0 = 0
  have h := σ.pi_l 0
  rw [hp] at h
  exact h

end SignedSym

/-! ### The engine formula (`build_sym_elem`) gives a `SignedSym` for every `(π, signs)` -/

theorem bIJ_ne : ∀ o : Fin 42, bI o ≠ bJ o := by decide +kernel
theorem par_pm : ∀ o : Fin 42, par o = 1 ∨ par o = -1 := by decide +kernel

/-- `+1` for `true`, `-1` for `false` (the engine's `fl` bit is the negation). -/
def sgnOf (b : Bool) : Int := if b = true then 1 else -1

theorem pm_sgnOf {x : Int} (h : x = 1 ∨ x = -1) : x = sgnOf (decide (x = 1)) := by
  rcases h with h | h <;> rw [h] <;> decide

/-- The engine's `cidx7(a, b)` for `a < b`. -/
def cidx (a b : Nat) : Nat := a * 7 - a * (a + 1) / 2 + (b - a - 1)

theorem cidx_tab : ∀ a b : Fin 7, a.val < b.val →
    baseTab.getD (cidx a.val b.val) (0, 1) = (a.val, b.val) := by decide +kernel

/-- The orbit whose `g`-column is `±(x e_a + y e_b)`: the `if (a < b) … else …` and
    `if (u == v) 2cp else 2cp+1` branches of `build_sym_elem`. -/
def placeO (a b : Fin 7) (x y : Int) : Fin 42 :=
  if a.val < b.val then
    ⟨(2 * cidx a.val b.val + (if x = y then 0 else 1)) % 42, Nat.mod_lt _ (by decide)⟩
  else
    ⟨(2 * cidx b.val a.val + (if y = x then 0 else 1)) % 42, Nat.mod_lt _ (by decide)⟩

/-- The sign `eta = u` of `build_sym_elem` (the coefficient at the smaller edge). -/
def placeEta (a b : Fin 7) (x y : Int) : Int := if a.val < b.val then x else y

/-- Correctness of `placeO`.  PROVED (choice-free). -/
theorem place_g : ∀ a b : Fin 7, a ≠ b → ∀ bx by_ : Bool, ∀ m : Fin 7,
    g m (placeO a b (sgnOf bx) (sgnOf by_)) =
      placeEta a b (sgnOf bx) (sgnOf by_) *
        ((if m = a then sgnOf bx else 0) + (if m = b then sgnOf by_ else 0)) := by
  decide +kernel

/-- An orbit is determined by its `g`-column up to sign.  PROVED (choice-free). -/
theorem col_sign : ∀ b : Bool, ∀ o o' : Fin 42,
    (∀ k : Fin 7, gT k o = sgnOf b * gT k o') → o = o' := by decide +kernel

theorem col_pm {o o' : Fin 42} {c : Int} (hc : c = 1 ∨ c = -1)
    (h : ∀ k, g k o = c * g k o') : o = o' :=
  col_sign (decide (c = 1)) o o' (fun k => by
    rw [← g_eq_gT, ← g_eq_gT, h k, ← pm_sgnOf hc])

/-- A permutation of the seven matching edges. -/
structure Perm7 where
  f : Fin 7 → Fin 7
  inv : Fin 7 → Fin 7
  l : ∀ k, inv (f k) = k
  r : ∀ k, f (inv k) = k

def Perm7.symm (p : Perm7) : Perm7 := ⟨p.inv, p.f, p.r, p.l⟩

/-- `build_sym_elem(pi, fl)`: orbit `o` with base `(i, j)` and column `e_i + par e_j` goes to
    the orbit with column `±(s_i e_{πi} + par s_j e_{πj})`. -/
def mkSig (p : Perm7) (s : Fin 7 → Int) (o : Fin 42) : Fin 42 :=
  placeO (p.f (bI o)) (p.f (bJ o)) (s (bI o)) (par o * s (bJ o))

def mkEta (p : Perm7) (s : Fin 7 → Int) (o : Fin 42) : Int :=
  placeEta (p.f (bI o)) (p.f (bJ o)) (s (bI o)) (par o * s (bJ o))

theorem mkEta_pm (p : Perm7) {s : Fin 7 → Int} (hs : ∀ k, s k = 1 ∨ s k = -1) (o : Fin 42) :
    mkEta p s o = 1 ∨ mkEta p s o = -1 := by
  unfold mkEta placeEta
  if h : (p.f (bI o)).val < (p.f (bJ o)).val then
    rw [if_pos h]; exact hs _
  else
    rw [if_neg h]; exact pm_mul (par_pm o) (hs _)

/-- The engine formula satisfies the `g`-relation.  PROVED (choice-free). -/
theorem mk_g_eq (p : Perm7) {s : Fin 7 → Int} (hs : ∀ k, s k = 1 ∨ s k = -1) :
    ∀ k o, g (p.f k) (mkSig p s o) = mkEta p s o * s k * g k o := by
  intro k o
  have pinj : ∀ {a b : Fin 7}, p.f a = p.f b → a = b := fun {a b} e => by
    rw [← p.l a, e, p.l]
  have hne : p.f (bI o) ≠ p.f (bJ o) := fun e => bIJ_ne o (pinj e)
  obtain ⟨bx, hx⟩ : ∃ b, s (bI o) = sgnOf b := ⟨_, pm_sgnOf (hs (bI o))⟩
  obtain ⟨by_, hy⟩ : ∃ b, par o * s (bJ o) = sgnOf b :=
    ⟨_, pm_sgnOf (pm_mul (par_pm o) (hs (bJ o)))⟩
  unfold mkSig mkEta
  rw [hx, hy, place_g _ _ hne, ← hx, ← hy, g_eq_gT k o]
  unfold gT
  if hk : k = bI o then
    subst hk
    rw [if_pos rfl, if_neg (fun e => hne e), if_pos rfl, if_neg (bIJ_ne o), Int.add_zero,
      Int.add_zero, Int.mul_one]
  else if hk2 : k = bJ o then
    subst hk2
    rw [if_neg (fun e => hne e.symm), if_pos rfl, if_neg (fun e => bIJ_ne o e.symm), if_pos rfl,
      Int.zero_add, Int.zero_add]
    ac_rfl
  else
    rw [if_neg (fun e => hk (pinj e)), if_neg (fun e => hk2 (pinj e)), if_neg hk, if_neg hk2,
      Int.add_zero, Int.mul_zero, Int.mul_zero]

/-- Two `g`-relations with inverse permutations give inverse orbit maps.
    PROVED (choice-free). -/
theorem inv_of_geq {pi piInv : Fin 7 → Fin 7} (pl : ∀ k, piInv (pi k) = k)
    (pr : ∀ k, pi (piInv k) = k) {s : Fin 7 → Int} (hs : ∀ k, s k = 1 ∨ s k = -1)
    {sig sig' : Fin 42 → Fin 42} {eta eta' : Fin 42 → Int}
    (he : ∀ o, eta o = 1 ∨ eta o = -1) (he' : ∀ o, eta' o = 1 ∨ eta' o = -1)
    (h1 : ∀ k o, g (pi k) (sig o) = eta o * s k * g k o)
    (h2 : ∀ k o, g (piInv k) (sig' o) = eta' o * s (piInv k) * g k o) :
    (∀ o, sig' (sig o) = o) ∧ (∀ o, sig (sig' o) = o) := by
  refine ⟨fun o => col_pm (pm_mul (he' (sig o)) (he o)) (fun m => ?_),
    fun o => col_pm (pm_mul (he (sig' o)) (he' o)) (fun m => ?_)⟩
  · have h := h2 (pi m) (sig o)
    rw [pl m, h1] at h
    rw [h]
    have hh : eta' (sig o) * s m * (eta o * s m * g m o) =
        eta' (sig o) * eta o * g m o * (s m * s m) := by ac_rfl
    rw [hh, pm_sq (hs m), Int.mul_one]
  · have h := h1 (piInv m) (sig' o)
    rw [pr m, h2] at h
    rw [h]
    have hh : eta (sig' o) * s (piInv m) * (eta' o * s (piInv m) * g m o) =
        eta (sig' o) * eta' o * g m o * (s (piInv m) * s (piInv m)) := by ac_rfl
    rw [hh, pm_sq (hs _), Int.mul_one]

/-- **`build_sym_elem` as a `SignedSym`**, for every permutation and every sign vector. -/
def mkSym (p : Perm7) (s : Fin 7 → Int) (hs : ∀ k, s k = 1 ∨ s k = -1) : SignedSym where
  pi := p.f
  piInv := p.inv
  sgn := s
  sig := mkSig p s
  sigInv := mkSig p.symm (fun k => s (p.inv k))
  eta := mkEta p s
  pi_l := p.l
  pi_r := p.r
  sig_l := (inv_of_geq p.l p.r hs (mkEta_pm p hs) (mkEta_pm p.symm (fun k => hs (p.inv k)))
    (mk_g_eq p hs) (mk_g_eq p.symm (fun k => hs (p.inv k)))).1
  sig_r := (inv_of_geq p.l p.r hs (mkEta_pm p hs) (mkEta_pm p.symm (fun k => hs (p.inv k)))
    (mk_g_eq p hs) (mk_g_eq p.symm (fun k => hs (p.inv k)))).2
  sgn_pm := hs
  eta_pm := mkEta_pm p hs
  g_eq := mk_g_eq p hs

theorem g_bI : ∀ o : Fin 42, g (bI o) o = 1 := by decide +kernel

/-- `sig` and `eta` are determined by `pi` and `sgn`: every `SignedSym` with the engine's
    `(pi, fl)` equals `mkSym`.  PROVED (choice-free). -/
theorem sym_unique (σ τ : SignedSym) (hp : ∀ k, σ.pi k = τ.pi k) (hs : ∀ k, σ.sgn k = τ.sgn k)
    (o : Fin 42) : σ.sig o = τ.sig o ∧ σ.eta o = τ.eta o := by
  have hsig : σ.sig o = τ.sig o := by
    refine col_pm (pm_mul (σ.eta_pm o) (τ.eta_pm o)) (fun m => ?_)
    have h1 := σ.g_eq (σ.piInv m) o
    have h2 := τ.g_eq (σ.piInv m) o
    rw [σ.pi_r] at h1
    rw [← hp, σ.pi_r, ← hs] at h2
    rw [h1, h2]
    have hh : σ.eta o * τ.eta o * (τ.eta o * σ.sgn (σ.piInv m) * g (σ.piInv m) o) =
        σ.eta o * σ.sgn (σ.piInv m) * g (σ.piInv m) o * (τ.eta o * τ.eta o) := by ac_rfl
    rw [hh, τ.eta_sq, Int.mul_one]
  refine ⟨hsig, ?_⟩
  have h1 := σ.g_eq (bI o) o
  have h2 := τ.g_eq (bI o) o
  rw [g_bI, Int.mul_one] at h1 h2
  rw [← hp, ← hsig, ← hs, h1] at h2
  have h3 : σ.eta o * σ.sgn (bI o) * σ.sgn (bI o) = τ.eta o * σ.sgn (bI o) * σ.sgn (bI o) := by
    rw [h2]
  rw [Int.mul_assoc, Int.mul_assoc, σ.sgn_sq, Int.mul_one, Int.mul_one] at h3
  exact h3

/-! ### Moving a minimizing line to line 0 (gap of `Conway/Z2D1Reduction.lean`) -/

def swapF (v k : Fin 7) : Fin 7 := if k = 0 then v else if k = v then 0 else k

theorem swapF_inv : ∀ v k : Fin 7, swapF v (swapF v k) = k := by decide +kernel
theorem swapF_self : ∀ v : Fin 7, swapF v v = 0 := by decide +kernel

def swapP (v : Fin 7) : Perm7 := ⟨swapF v, swapF v, swapF_inv v, swapF_inv v⟩

/-- **Every `K = ∅` system has a signed relabelling with line 0 of minimal tier.**
    PROVED (choice-free). -/
theorem exists_line0_min {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (hK : KEmptyQ Q) :
    ∃ σ : SignedSym, QuotientSystem (σ.actQ Q) (σ.actS S) ∧ KEmptyQ (σ.actQ Q) ∧
      ∀ v, lineTier (σ.actQ Q) 0 ≤ lineTier (σ.actQ Q) v := by
  obtain ⟨v0, hv0⟩ := exists_min_lineTier Q
  let σ := mkSym (swapP v0) (fun _ => 1) (fun _ => Or.inl rfl)
  refine ⟨σ, σ.act_preserves h, σ.kEmpty_act hK, ?_⟩
  have h0 : lineTier (σ.actQ Q) 0 = lineTier Q v0 := by
    have h1 := σ.lineTier_act Q v0
    have h2 : σ.pi v0 = 0 := swapF_self v0
    rw [h2] at h1
    exact h1
  refine σ.all_pi (fun k => ?_)
  rw [h0, σ.lineTier_act]
  exact hv0 k

/-! ### Blocks, stabilizers and the `reduce_by` step -/

/-- The solution agrees with the block `(Qb, Sb)` on the placed set `I`. -/
def Extends (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) (I : Fin 42 → Bool)
    (Qb : Fin 42 → Fin 42 → Nat) (Sb : Fin 42 → Fin 42 → Int) : Prop :=
  ∀ a b, I a = true → I b = true → Q a b = Qb a b ∧ S a b = Sb a b

/-- `σ` maps `I` onto itself and fixes the block (`compute_stab_r0`'s test, all pairs). -/
def InStab (σ : SignedSym) (I : Fin 42 → Bool) (Qb : Fin 42 → Fin 42 → Nat)
    (Sb : Fin 42 → Fin 42 → Int) : Prop :=
  (∀ o, I (σ.sig o) = I o) ∧
    ∀ a b, I a = true → I b = true →
      Qb (σ.sig a) (σ.sig b) = Qb a b ∧ σ.eta a * σ.eta b * Sb (σ.sig a) (σ.sig b) = Sb a b

/-- A search target: a `K = ∅` quotient system with line 0 of minimal tier, extending the
    block. -/
def Good (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) (I : Fin 42 → Bool)
    (Qb : Fin 42 → Fin 42 → Nat) (Sb : Fin 42 → Fin 42 → Int) : Prop :=
  QuotientSystem Q S ∧ KEmptyQ Q ∧ (∀ v, lineTier Q 0 ≤ lineTier Q v) ∧ Extends Q S I Qb Sb

namespace SignedSym
variable (σ : SignedSym)

theorem extends_act {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    {I : Fin 42 → Bool} {Qb : Fin 42 → Fin 42 → Nat} {Sb : Fin 42 → Fin 42 → Int}
    (hst : InStab σ I Qb Sb) (hx : Extends Q S I Qb Sb) :
    Extends (σ.actQ Q) (σ.actS S) I Qb Sb := by
  refine σ.all_sig (fun a => σ.all_sig (fun b => ?_))
  intro ha hb
  rw [hst.1] at ha hb
  obtain ⟨hq, hs⟩ := hx a b ha hb
  obtain ⟨sq, ss⟩ := hst.2 a b ha hb
  refine ⟨?_, ?_⟩
  · rw [σ.actQ_sig, hq, sq]
  · rw [σ.actS_sig, hs, ← ss, unit_cancel _ _ _ (σ.eta_sq a) (σ.eta_sq b)]

theorem inStab_inv {I : Fin 42 → Bool} {Qb : Fin 42 → Fin 42 → Nat}
    {Sb : Fin 42 → Fin 42 → Int} (hst : InStab σ I Qb Sb) : InStab σ.inv I Qb Sb := by
  have hI : ∀ o, I (σ.sigInv o) = I o := fun o => by
    have h := hst.1 (σ.sigInv o)
    rw [σ.sig_r] at h
    exact h.symm
  refine ⟨hI, fun a b ha hb => ?_⟩
  have ha' : I (σ.sigInv a) = true := by rw [hI]; exact ha
  have hb' : I (σ.sigInv b) = true := by rw [hI]; exact hb
  obtain ⟨sq, ss⟩ := hst.2 _ _ ha' hb'
  rw [σ.sig_r, σ.sig_r] at sq ss
  refine ⟨sq.symm, ?_⟩
  show σ.eta (σ.sigInv a) * σ.eta (σ.sigInv b) * Sb (σ.sigInv a) (σ.sigInv b) = Sb a b
  rw [← ss, unit_cancel _ _ _ (σ.eta_sq _) (σ.eta_sq _)]

/-- The action preserves every search target condition.  PROVED (choice-free). -/
theorem good_act (hp : σ.pi 0 = 0) {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    {I : Fin 42 → Bool} {Qb : Fin 42 → Fin 42 → Nat} {Sb : Fin 42 → Fin 42 → Int}
    (hst : InStab σ I Qb Sb) (h : Good Q S I Qb Sb) :
    Good (σ.actQ Q) (σ.actS S) I Qb Sb :=
  ⟨σ.act_preserves h.1, σ.kEmpty_act h.2.1, σ.min_act hp h.2.2.1, σ.extends_act hst h.2.2.2⟩

/-- `reduce_by` key, `q`-half: `key[g.o[w]] = q[w]`. -/
def keyQ (q : Fin 42 → Nat) (w : Fin 42) : Nat := q (σ.sigInv w)

/-- `reduce_by` key, `s`-half: `key[42 + g.o[w]] = eta[x] * eta[w] * s[w]`. -/
def keyS (x : Fin 42) (s : Fin 42 → Int) (w : Fin 42) : Int :=
  σ.eta x * σ.eta (σ.sigInv w) * s (σ.sigInv w)

end SignedSym

/-- Equal `reduce_by` keys of two child rows of `x` on the placed set `I`
    (both symmetries map `I` onto itself, so the keys live on the same positions). -/
def KeyEq (σ1 σ2 : SignedSym) (I : Fin 42 → Bool) (x : Fin 42) (q : Fin 42 → Nat)
    (s : Fin 42 → Int) (q' : Fin 42 → Nat) (s' : Fin 42 → Int) : Prop :=
  ∀ w, I w = true → σ1.keyQ q w = σ2.keyQ q' w ∧ σ1.keyS x s w = σ2.keyS x s' w

/-- **Orbit step of `reduce_by`.**  If `key_{σ1}(row of x) = key_{σ2}(q', s')` with σ1, σ2 in
    the stabilizer of the block and fixing `x`, then `σ2⁻¹ σ1` maps the target to a target whose
    `x`-row is `(q', s')` on `I`.  PROVED (choice-free). -/
theorem reduce_step (σ1 σ2 : SignedSym) {I : Fin 42 → Bool} {Qb : Fin 42 → Fin 42 → Nat}
    {Sb : Fin 42 → Fin 42 → Int} {x : Fin 42}
    (hp1 : σ1.pi 0 = 0) (hp2 : σ2.pi 0 = 0)
    (hs1 : InStab σ1 I Qb Sb) (hs2 : InStab σ2 I Qb Sb)
    (hx1 : σ1.sig x = x) (hx2 : σ2.sig x = x)
    {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int} (hgood : Good Q S I Qb Sb)
    (q' : Fin 42 → Nat) (s' : Fin 42 → Int) (hkey : KeyEq σ1 σ2 I x (Q x) (S x) q' s') :
    ∃ Q2 S2, Good Q2 S2 I Qb Sb ∧ ∀ w, I w = true → Q2 x w = q' w ∧ S2 x w = s' w := by
  refine ⟨σ2.inv.actQ (σ1.actQ Q), σ2.inv.actS (σ1.actS S),
    σ2.inv.good_act (σ2.inv_pi0 hp2) (σ2.inStab_inv hs2) (σ1.good_act hp1 hs1 hgood),
    fun w hw => ?_⟩
  have hx1' : σ1.sigInv x = x := by
    have h := σ1.sig_l x
    rw [hx1] at h
    exact h
  have hw2 : I (σ2.sig w) = true := by rw [hs2.1]; exact hw
  obtain ⟨kq, ks⟩ := hkey (σ2.sig w) hw2
  unfold SignedSym.keyQ at kq
  unfold SignedSym.keyS at ks
  rw [σ2.sig_l] at kq
  rw [σ2.sig_l] at ks
  refine ⟨?_, ?_⟩
  · show σ1.actQ Q (σ2.sig x) (σ2.sig w) = q' w
    rw [hx2]
    unfold SignedSym.actQ
    rw [hx1']
    exact kq
  · show σ2.eta (σ2.sigInv (σ2.sig x)) * σ2.eta (σ2.sigInv (σ2.sig w)) *
        σ1.actS S (σ2.sig x) (σ2.sig w) = s' w
    rw [σ2.sig_l, σ2.sig_l, hx2]
    unfold SignedSym.actS
    rw [hx1', ks]
    exact unit_cancel _ _ _ (σ2.eta_sq x) (σ2.eta_sq w)

/-- **`reduce_by` is sound** for any symmetry set `M` in the block stabilizer fixing `x`:
    if every child row `Ch` has equal keys with some kept row, a target with any child row
    gives a target whose `x`-row is kept.  `hch` (the target's row is a child, i.e. the
    filters of `expand_orbit` are sound) and `hcov` (what `reduce_by` computes) are
    hypotheses.  PROVED (choice-free). -/
theorem reduce_cover (M : SignedSym → Prop) {I : Fin 42 → Bool}
    {Qb : Fin 42 → Fin 42 → Nat} {Sb : Fin 42 → Fin 42 → Int} {x : Fin 42}
    (hM : ∀ σ, M σ → σ.pi 0 = 0 ∧ InStab σ I Qb Sb ∧ σ.sig x = x)
    (Ch Kept : (Fin 42 → Nat) → (Fin 42 → Int) → Prop)
    (hcov : ∀ q s, Ch q s → ∃ σ1 σ2 q' s', M σ1 ∧ M σ2 ∧ Kept q' s' ∧
      KeyEq σ1 σ2 I x q s q' s')
    (hch : ∀ Q S, Good Q S I Qb Sb → Ch (Q x) (S x))
    (hex : ∃ Q S, Good Q S I Qb Sb) :
    ∃ Q S q' s', Good Q S I Qb Sb ∧ Kept q' s' ∧
      ∀ w, I w = true → Q x w = q' w ∧ S x w = s' w := by
  obtain ⟨Q, S, hg⟩ := hex
  obtain ⟨σ1, σ2, q', s', m1, m2, hk, hkey⟩ := hcov _ _ (hch Q S hg)
  obtain ⟨p1, st1, f1⟩ := hM σ1 m1
  obtain ⟨p2, st2, f2⟩ := hM σ2 m2
  obtain ⟨Q2, S2, hg2, hrow⟩ := reduce_step σ1 σ2 p1 p2 st1 st2 f1 f2 hg q' s' hkey
  exact ⟨Q2, S2, q', s', hg2, hk, hrow⟩

/-! ### Depth 0 (`sym_max_d0`): the line-0 block -/

/-- The engine's placed set at depth 0: orbits 0..11 (= line 0, `line0_iff`). -/
def L0 (o : Fin 42) : Bool := decide (o.val < 12)

/-- With `pi 0 = 0` the orbit map preserves line 0.  PROVED (choice-free). -/
theorem L0_act (σ : SignedSym) (hp : σ.pi 0 = 0) (o : Fin 42) : L0 (σ.sig o) = L0 o := by
  have he : E 0 (σ.sig o) = E 0 o := by
    have h := σ.E_act 0 o
    rw [hp] at h
    exact h
  unfold L0
  apply bool_eq_of
  · intro h
    have h1 := (line0_iff (σ.sig o)).mpr (of_decide_eq_true h)
    rw [he] at h1
    exact decide_eq_true ((line0_iff o).mp h1)
  · intro h
    have h1 := (line0_iff o).mpr (of_decide_eq_true h)
    rw [← he] at h1
    exact decide_eq_true ((line0_iff (σ.sig o)).mp h1)

/-- `compute_stab_r0` tests only pairs `i < j`; with a symmetric block with zero diagonal on
    `I` this is the full stabilizer condition.  PROVED (choice-free). -/
theorem inStab_of_lt (σ : SignedSym) {I : Fin 42 → Bool} {Qb : Fin 42 → Fin 42 → Nat}
    {Sb : Fin 42 → Fin 42 → Int} (hI : ∀ o, I (σ.sig o) = I o)
    (hQs : ∀ a b, I a = true → I b = true → Qb a b = Qb b a)
    (hSs : ∀ a b, I a = true → I b = true → Sb a b = Sb b a)
    (hQd : ∀ a, I a = true → Qb a a = 0) (hSd : ∀ a, I a = true → Sb a a = 0)
    (hlt : ∀ a b, I a = true → I b = true → a.val < b.val →
      Qb (σ.sig a) (σ.sig b) = Qb a b ∧ σ.eta a * σ.eta b * Sb (σ.sig a) (σ.sig b) = Sb a b) :
    InStab σ I Qb Sb := by
  refine ⟨hI, fun a b ha hb => ?_⟩
  have ha' : I (σ.sig a) = true := by rw [hI]; exact ha
  have hb' : I (σ.sig b) = true := by rw [hI]; exact hb
  if h1 : a.val < b.val then exact hlt a b ha hb h1
  else if h2 : b.val < a.val then
    obtain ⟨q, s⟩ := hlt b a hb ha h2
    refine ⟨?_, ?_⟩
    · rw [hQs _ _ ha' hb', q, hQs _ _ hb ha]
    · rw [hSs _ _ ha' hb', Int.mul_comm (σ.eta a), s, hSs _ _ hb ha]
  else
    have hab : a = b := Fin.ext (by omega)
    subst hab
    refine ⟨?_, ?_⟩
    · rw [hQd _ ha', hQd _ ha]
    · rw [hSd _ ha', hSd _ ha, Int.mul_zero]

/-- **`sym_max_d0`.**  M0 = {σ ∈ Stab(R0) : σ x0 = x0} with `pi 0 = 0`.  If some target
    extends the line-0 block, then some target has its `x0`-row among the rows kept by
    `reduce_by`.  PROVED (choice-free). -/
theorem d0_reduce (M0 : SignedSym → Prop) {Qb : Fin 42 → Fin 42 → Nat}
    {Sb : Fin 42 → Fin 42 → Int} {x0 : Fin 42}
    (hM : ∀ σ, M0 σ → σ.pi 0 = 0 ∧ InStab σ L0 Qb Sb ∧ σ.sig x0 = x0)
    (Ch Kept : (Fin 42 → Nat) → (Fin 42 → Int) → Prop)
    (hcov : ∀ q s, Ch q s → ∃ σ1 σ2 q' s', M0 σ1 ∧ M0 σ2 ∧ Kept q' s' ∧
      KeyEq σ1 σ2 L0 x0 q s q' s')
    (hch : ∀ Q S, Good Q S L0 Qb Sb → Ch (Q x0) (S x0))
    (hex : ∃ Q S, Good Q S L0 Qb Sb) :
    ∃ Q S q' s', Good Q S L0 Qb Sb ∧ Kept q' s' ∧
      ∀ w, L0 w = true → Q x0 w = q' w ∧ S x0 w = s' w :=
  reduce_cover M0 hM Ch Kept hcov hch hex

/-! ### Depth 1 (`sym_d1`): the block glued with the kept row of `x0` -/

def glueQ (Qb : Fin 42 → Fin 42 → Nat) (x0 : Fin 42) (q0 : Fin 42 → Nat) (a b : Fin 42) :
    Nat :=
  if a = x0 then (if b = x0 then 0 else q0 b) else if b = x0 then q0 a else Qb a b

def glueS (Sb : Fin 42 → Fin 42 → Int) (x0 : Fin 42) (s0 : Fin 42 → Int) (a b : Fin 42) :
    Int :=
  if a = x0 then (if b = x0 then 0 else s0 b) else if b = x0 then s0 a else Sb a b

theorem ins_true {I : Fin 42 → Bool} {x0 a : Fin 42} (h : ins I x0 a = true) (hne : a ≠ x0) :
    I a = true := by
  unfold ins at h
  have hb : (a == x0) = false := by
    cases hh : (a == x0) with
    | false => rfl
    | true => exact absurd ((beq_fin_iff a x0).mp hh) hne
  rw [hb, Bool.or_false] at h
  exact h

theorem S_diag {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) : S o o = 0 := by
  have hq := sys_QS h o o
  rw [sys_diag h o] at hq
  if hs : S o o = 0 then exact hs
  else exact absurd (hq.mpr hs) (by decide)

/-- A target with `x0`-row `(q0, s0)` on `I` extends the glued block on `I ∪ {x0}`, and
    conversely.  PROVED (choice-free). -/
theorem extends_glue_iff {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {I : Fin 42 → Bool} {Qb : Fin 42 → Fin 42 → Nat}
    {Sb : Fin 42 → Fin 42 → Int} {x0 : Fin 42} (hx0 : I x0 = false)
    (q0 : Fin 42 → Nat) (s0 : Fin 42 → Int) :
    Extends Q S (ins I x0) (glueQ Qb x0 q0) (glueS Sb x0 s0) ↔
      (Extends Q S I Qb Sb ∧ ∀ w, I w = true → Q x0 w = q0 w ∧ S x0 w = s0 w) := by
  have hne : ∀ w, I w = true → w ≠ x0 := fun w hw e => by rw [e, hx0] at hw; cases hw
  have hinsI : ∀ w, I w = true → ins I x0 w = true := fun w hw => by
    unfold ins; rw [hw]; rfl
  have hinsx : ins I x0 x0 = true := by
    unfold ins; rw [(beq_fin_iff x0 x0).mpr rfl, Bool.or_true]
  constructor
  · intro he
    refine ⟨fun a b ha hb => ?_, fun w hw => ?_⟩
    · have h1 := he a b (hinsI a ha) (hinsI b hb)
      unfold glueQ glueS at h1
      rw [if_neg (hne a ha), if_neg (hne b hb), if_neg (hne a ha), if_neg (hne b hb)] at h1
      exact h1
    · have h1 := he x0 w hinsx (hinsI w hw)
      unfold glueQ glueS at h1
      rw [if_pos rfl, if_neg (hne w hw), if_pos rfl, if_neg (hne w hw)] at h1
      exact h1
  · intro ⟨he, hrow⟩ a b ha hb
    unfold glueQ glueS
    if hax : a = x0 then
      subst hax
      if hbx : b = a then
        subst hbx
        rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
        exact ⟨sys_diag h b, S_diag h b⟩
      else
        rw [if_pos rfl, if_neg hbx, if_pos rfl, if_neg hbx]
        exact hrow b (ins_true hb hbx)
    else
      have ha' := ins_true ha hax
      if hbx : b = x0 then
        subst hbx
        rw [if_neg hax, if_pos rfl, if_neg hax, if_pos rfl, sys_symm h a b, sys_Ssymm h a b]
        exact hrow a ha'
      else
        rw [if_neg hax, if_neg hbx, if_neg hax, if_neg hbx]
        exact he a b ha' (ins_true hb hbx)

/-- The engine's `M1` test (`sym_d1`): σ fixes `x0` and the `x0`-row `(q0, s0)` on line 0. -/
def H1 (σ : SignedSym) (x0 : Fin 42) (q0 : Fin 42 → Nat) (s0 : Fin 42 → Int) : Prop :=
  ∀ w, L0 w = true → q0 (σ.sig w) = q0 w ∧ σ.eta x0 * σ.eta w * s0 (σ.sig w) = s0 w

/-- `H1` elements stabilize the glued block.  PROVED (choice-free). -/
theorem inStab_glue (σ : SignedSym) {Qb : Fin 42 → Fin 42 → Nat} {Sb : Fin 42 → Fin 42 → Int}
    {x0 : Fin 42} {q0 : Fin 42 → Nat} {s0 : Fin 42 → Int}
    (hst : InStab σ L0 Qb Sb) (hfix : σ.sig x0 = x0) (hinv : H1 σ x0 q0 s0) :
    InStab σ (ins L0 x0) (glueQ Qb x0 q0) (glueS Sb x0 s0) := by
  have hsx : ∀ o, (σ.sig o = x0) ↔ (o = x0) := fun o =>
    ⟨fun e => σ.sig_inj (by rw [e, hfix]), fun e => by rw [e, hfix]⟩
  refine ⟨fun o => ?_, fun a b ha hb => ?_⟩
  · unfold ins
    rw [hst.1 o]
    have hb : (σ.sig o == x0) = (o == x0) :=
      bool_eq_of (fun h => (beq_fin_iff o x0).mpr ((hsx o).mp ((beq_fin_iff _ _).mp h)))
        (fun h => (beq_fin_iff _ _).mpr ((hsx o).mpr ((beq_fin_iff o x0).mp h)))
    rw [hb]
  · unfold glueQ glueS
    if hax : a = x0 then
      subst hax
      rw [hfix]
      if hbx : b = a then
        subst hbx
        rw [hfix, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, Int.mul_zero]
        exact ⟨rfl, rfl⟩
      else
        have hb' := ins_true hb hbx
        have hsb : σ.sig b ≠ a := fun e => hbx ((hsx b).mp e)
        rw [if_pos rfl, if_neg hsb, if_pos rfl, if_neg hbx, if_pos rfl, if_neg hsb, if_pos rfl,
          if_neg hbx]
        exact hinv b hb'
    else
      have ha' := ins_true ha hax
      have hsa : σ.sig a ≠ x0 := fun e => hax ((hsx a).mp e)
      if hbx : b = x0 then
        subst hbx
        rw [hfix, if_neg hsa, if_pos rfl, if_neg hax, if_pos rfl, if_neg hsa, if_pos rfl,
          if_neg hax, if_pos rfl]
        obtain ⟨hq, hs⟩ := hinv a ha'
        refine ⟨hq, ?_⟩
        rw [Int.mul_comm (σ.eta a)]
        exact hs
      else
        have hb' := ins_true hb hbx
        have hsb : σ.sig b ≠ x0 := fun e => hbx ((hsx b).mp e)
        rw [if_neg hsa, if_neg hsb, if_neg hax, if_neg hbx, if_neg hsa, if_neg hsb, if_neg hax,
          if_neg hbx]
        exact hst.2 a b ha' hb'

/-- **`sym_d1`.**  At depth 1 the node carries a kept `x0`-row `(q0, s0)`; M1 = elements of
    Stab(R0) with `pi 0 = 0` fixing `x0` and `x1` and passing `H1`.  If some target extends
    the line-0 block with `x0`-row `(q0, s0)`, then some target does so and has its `x1`-row
    (on `L0 ∪ {x0}`) among the rows kept by `reduce_by`.  PROVED (choice-free). -/
theorem d1_reduce (M1 : SignedSym → Prop) {Qb : Fin 42 → Fin 42 → Nat}
    {Sb : Fin 42 → Fin 42 → Int} {x0 x1 : Fin 42} (hx0 : L0 x0 = false)
    (q0 : Fin 42 → Nat) (s0 : Fin 42 → Int)
    (hM : ∀ σ, M1 σ → σ.pi 0 = 0 ∧ InStab σ L0 Qb Sb ∧ σ.sig x0 = x0 ∧
      H1 σ x0 q0 s0 ∧ σ.sig x1 = x1)
    (Ch Kept : (Fin 42 → Nat) → (Fin 42 → Int) → Prop)
    (hcov : ∀ q s, Ch q s → ∃ σ1 σ2 q' s', M1 σ1 ∧ M1 σ2 ∧ Kept q' s' ∧
      KeyEq σ1 σ2 (ins L0 x0) x1 q s q' s')
    (hch : ∀ Q S, Good Q S L0 Qb Sb → (∀ w, L0 w = true → Q x0 w = q0 w ∧ S x0 w = s0 w) →
      Ch (Q x1) (S x1))
    (hex : ∃ Q S, Good Q S L0 Qb Sb ∧ ∀ w, L0 w = true → Q x0 w = q0 w ∧ S x0 w = s0 w) :
    ∃ Q S q' s', Good Q S L0 Qb Sb ∧ (∀ w, L0 w = true → Q x0 w = q0 w ∧ S x0 w = s0 w) ∧
      Kept q' s' ∧ ∀ w, ins L0 x0 w = true → Q x1 w = q' w ∧ S x1 w = s' w := by
  have toG : ∀ Q S, Good Q S L0 Qb Sb → (∀ w, L0 w = true → Q x0 w = q0 w ∧ S x0 w = s0 w) →
      Good Q S (ins L0 x0) (glueQ Qb x0 q0) (glueS Sb x0 s0) := fun Q S hg hr =>
    ⟨hg.1, hg.2.1, hg.2.2.1, (extends_glue_iff hg.1 hx0 q0 s0).mpr ⟨hg.2.2.2, hr⟩⟩
  have ofG : ∀ Q S, Good Q S (ins L0 x0) (glueQ Qb x0 q0) (glueS Sb x0 s0) →
      Good Q S L0 Qb Sb ∧ ∀ w, L0 w = true → Q x0 w = q0 w ∧ S x0 w = s0 w := fun Q S hg =>
    ⟨⟨hg.1, hg.2.1, hg.2.2.1, ((extends_glue_iff hg.1 hx0 q0 s0).mp hg.2.2.2).1⟩,
      ((extends_glue_iff hg.1 hx0 q0 s0).mp hg.2.2.2).2⟩
  have hM' : ∀ σ, M1 σ → σ.pi 0 = 0 ∧
      InStab σ (ins L0 x0) (glueQ Qb x0 q0) (glueS Sb x0 s0) ∧ σ.sig x1 = x1 := fun σ hσ => by
    obtain ⟨p, st, f0, h1, f1⟩ := hM σ hσ
    exact ⟨p, inStab_glue σ st f0 h1, f1⟩
  obtain ⟨Q, S, hg, hr⟩ := hex
  obtain ⟨Q2, S2, q', s', hg2, hk, hrow⟩ := reduce_cover M1 hM' Ch Kept hcov
    (fun Q S hg => (ofG Q S hg).elim (fun a b => hch Q S a b)) ⟨Q, S, toG Q S hg hr⟩
  exact ⟨Q2, S2, q', s', (ofG Q2 S2 hg2).1, (ofG Q2 S2 hg2).2, hk, hrow⟩

/-! ### The fast filter of `compute_stab_r0` agrees with `build_sym_elem` on line 0 -/

theorem line0_base : ∀ o : Fin 42, o.val < 12 →
    bI o = 0 ∧ (bJ o).val = o.val / 2 + 1 ∧ par o = (if o.val % 2 = 0 then 1 else -1) := by
  decide +kernel

/-- For an orbit `o < 12` (`c = o/2`, `j = c+1`), `b = pi[j] ≠ 0`, `s0 = sgnOf x`,
    `sj = sgnOf y`: `placeO` gives `2 (b-1)` or `2 (b-1) + 1` exactly as the `o12` table of
    `compute_stab_r0`, and `eta = s0`.  PROVED (choice-free). -/
theorem stab_filter_agree : ∀ o : Fin 42, o.val < 12 → ∀ b : Fin 7, b ≠ 0 → ∀ x y : Bool,
    (placeO 0 b (sgnOf x) (par o * sgnOf y)).val =
        2 * (b.val - 1) + (if (decide (o.val % 2 = 0)) = (x == y) then 0 else 1) ∧
      placeEta 0 b (sgnOf x) (par o * sgnOf y) = sgnOf x := by
  decide +kernel

theorem decide_sgnOf (b : Bool) : decide (sgnOf b = 1) = b := by cases b <;> decide

/-- **`compute_stab_r0` tests the same orbit map as `build_sym_elem`.**  For `pi 0 = 0` and an
    orbit `o < 12`, `mkSym` sends `o` to the entry `o12[o]` of the fast filter
    (`cp = pi[j] - 1`, offset `0` iff `(o even) == (s0 == sj)`) with `eta = s0 = e12[o]`.
    PROVED (choice-free). -/
theorem mkSym_line0 (p : Perm7) {s : Fin 7 → Int} (hs : ∀ k, s k = 1 ∨ s k = -1)
    (hp : p.f 0 = 0) (o : Fin 42) (ho : o.val < 12) :
    (mkSig p s o).val = 2 * ((p.f (bJ o)).val - 1) +
        (if (decide (o.val % 2 = 0)) = (decide (s 0 = 1) == decide (s (bJ o) = 1)) then 0 else 1) ∧
      mkEta p s o = s 0 := by
  obtain ⟨hb0, -, -⟩ := line0_base o ho
  have pinj : ∀ {a b : Fin 7}, p.f a = p.f b → a = b := fun {a b} e => by
    rw [← p.l a, e, p.l]
  have hne : p.f (bJ o) ≠ 0 := fun e => by
    rw [← hp] at e
    exact bIJ_ne o (by rw [hb0]; exact (pinj e).symm)
  obtain ⟨bx, hx⟩ : ∃ b, s 0 = sgnOf b := ⟨_, pm_sgnOf (hs 0)⟩
  obtain ⟨by_, hy⟩ : ∃ b, s (bJ o) = sgnOf b := ⟨_, pm_sgnOf (hs (bJ o))⟩
  unfold mkSig mkEta
  rw [hb0, hp, hx, hy, decide_sgnOf, decide_sgnOf]
  exact stab_filter_agree o ho (p.f (bJ o)) hne bx by_

/-- **Depth 0 then depth 1.**  If some target extends the line-0 block, then some target has a
    kept `x0`-row `(q0, s0)` and, for that row, a kept `x1`-row.  The symmetry sets, child sets
    and kept sets of depth 1 may depend on `(q0, s0)`, as in the engine.
    PROVED (choice-free). -/
theorem d01_chain {Qb : Fin 42 → Fin 42 → Nat} {Sb : Fin 42 → Fin 42 → Int} {x0 x1 : Fin 42}
    (hx0 : L0 x0 = false)
    (M0 : SignedSym → Prop)
    (hM0 : ∀ σ, M0 σ → σ.pi 0 = 0 ∧ InStab σ L0 Qb Sb ∧ σ.sig x0 = x0)
    (Ch0 Kept0 : (Fin 42 → Nat) → (Fin 42 → Int) → Prop)
    (hcov0 : ∀ q s, Ch0 q s → ∃ σ1 σ2 q' s', M0 σ1 ∧ M0 σ2 ∧ Kept0 q' s' ∧
      KeyEq σ1 σ2 L0 x0 q s q' s')
    (hch0 : ∀ Q S, Good Q S L0 Qb Sb → Ch0 (Q x0) (S x0))
    (M1 : (Fin 42 → Nat) → (Fin 42 → Int) → SignedSym → Prop)
    (hM1 : ∀ q0 s0 σ, M1 q0 s0 σ → σ.pi 0 = 0 ∧ InStab σ L0 Qb Sb ∧ σ.sig x0 = x0 ∧
      H1 σ x0 q0 s0 ∧ σ.sig x1 = x1)
    (Ch1 Kept1 : (Fin 42 → Nat) → (Fin 42 → Int) → (Fin 42 → Nat) → (Fin 42 → Int) → Prop)
    (hcov1 : ∀ q0 s0 q s, Ch1 q0 s0 q s → ∃ σ1 σ2 q' s', M1 q0 s0 σ1 ∧ M1 q0 s0 σ2 ∧
      Kept1 q0 s0 q' s' ∧ KeyEq σ1 σ2 (ins L0 x0) x1 q s q' s')
    (hch1 : ∀ q0 s0 Q S, Good Q S L0 Qb Sb →
      (∀ w, L0 w = true → Q x0 w = q0 w ∧ S x0 w = s0 w) → Ch1 q0 s0 (Q x1) (S x1))
    (hex : ∃ Q S, Good Q S L0 Qb Sb) :
    ∃ Q S q0 s0 q1 s1, Good Q S L0 Qb Sb ∧ Kept0 q0 s0 ∧
      (∀ w, L0 w = true → Q x0 w = q0 w ∧ S x0 w = s0 w) ∧ Kept1 q0 s0 q1 s1 ∧
      ∀ w, ins L0 x0 w = true → Q x1 w = q1 w ∧ S x1 w = s1 w := by
  obtain ⟨Q, S, q0, s0, hg, hk0, hr0⟩ := d0_reduce M0 hM0 Ch0 Kept0 hcov0 hch0 hex
  obtain ⟨Q2, S2, q1, s1, hg2, hr0', hk1, hr1⟩ :=
    d1_reduce (M1 q0 s0) hx0 q0 s0 (hM1 q0 s0) (Ch1 q0 s0) (Kept1 q0 s0) (hcov1 q0 s0)
      (hch1 q0 s0) ⟨Q, S, hg, hr0⟩
  exact ⟨Q2, S2, q0, s0, q1, s1, hg2, hk0, hr0', hk1, hr1⟩

end Z2R00CombCuts
end Matrix99

/-! ## Axiom audit (kept in the file, AGENTS.md §2) -/

#print axioms Matrix99.Z2R00CombCuts.sIn
#print axioms Matrix99.Z2R00CombCuts.sOut
#print axioms Matrix99.Z2R00CombCuts.sInI
#print axioms Matrix99.Z2R00CombCuts.ins
#print axioms Matrix99.Z2R00CombCuts.split_in_out
#print axioms Matrix99.Z2R00CombCuts.lsumI_add
#print axioms Matrix99.Z2R00CombCuts.lsumI_mul_left
#print axioms Matrix99.Z2R00CombCuts.lsumI_bound
#print axioms Matrix99.Z2R00CombCuts.sumI_add
#print axioms Matrix99.Z2R00CombCuts.sumI_mul_left
#print axioms Matrix99.Z2R00CombCuts.sumI_bound
#print axioms Matrix99.Z2R00CombCuts.sumI_split
#print axioms Matrix99.Z2R00CombCuts.sumI_eq_sub
#print axioms Matrix99.Z2R00CombCuts.sumFin_reindex_bij
#print axioms Matrix99.Z2R00CombCuts.sumI_reindex_bij
#print axioms Matrix99.Z2R00CombCuts.sumI_single
#print axioms Matrix99.Z2R00CombCuts.beq_fin_iff
#print axioms Matrix99.Z2R00CombCuts.sIn_ins
#print axioms Matrix99.Z2R00CombCuts.sInI_ins
#print axioms Matrix99.Z2R00CombCuts.sys_le2
#print axioms Matrix99.Z2R00CombCuts.sys_diag
#print axioms Matrix99.Z2R00CombCuts.sys_symm
#print axioms Matrix99.Z2R00CombCuts.sys_row
#print axioms Matrix99.Z2R00CombCuts.sys_U
#print axioms Matrix99.Z2R00CombCuts.sys_Ue
#print axioms Matrix99.Z2R00CombCuts.sys_Srange
#print axioms Matrix99.Z2R00CombCuts.sys_Ssymm
#print axioms Matrix99.Z2R00CombCuts.sys_S
#print axioms Matrix99.Z2R00CombCuts.sys_So
#print axioms Matrix99.Z2R00CombCuts.sys_QS
#print axioms Matrix99.Z2R00CombCuts.S_bound
#print axioms Matrix99.Z2R00CombCuts.two_count
#print axioms Matrix99.Z2R00CombCuts.two_unique
#print axioms Matrix99.Z2R00CombCuts.baseTab
#print axioms Matrix99.Z2R00CombCuts.bI
#print axioms Matrix99.Z2R00CombCuts.bJ
#print axioms Matrix99.Z2R00CombCuts.par
#print axioms Matrix99.Z2R00CombCuts.gT
#print axioms Matrix99.Z2R00CombCuts.g_eq_gT
#print axioms Matrix99.Z2R00CombCuts.gE
#print axioms Matrix99.Z2R00CombCuts.line_card
#print axioms Matrix99.Z2R00CombCuts.line0_iff
#print axioms Matrix99.Z2R00CombCuts.E_le_one
#print axioms Matrix99.Z2R00CombCuts.gS_bound
#print axioms Matrix99.Z2R00CombCuts.need_eq
#print axioms Matrix99.Z2R00CombCuts.l3_partialSo
#print axioms Matrix99.Z2R00CombCuts.unplCount
#print axioms Matrix99.Z2R00CombCuts.unpl_identity
#print axioms Matrix99.Z2R00CombCuts.l4_edgeSupply
#print axioms Matrix99.Z2R00CombCuts.l5_pairSupply
#print axioms Matrix99.Z2R00CombCuts.l3_x
#print axioms Matrix99.Z2R00CombCuts.l4_x
#print axioms Matrix99.Z2R00CombCuts.l3_w
#print axioms Matrix99.Z2R00CombCuts.l4_w
#print axioms Matrix99.Z2R00CombCuts.Mq_symm
#print axioms Matrix99.Z2R00CombCuts.l5_xw
#print axioms Matrix99.Z2R00CombCuts.l5_ww
#print axioms Matrix99.Z2R00CombCuts.pm_sq
#print axioms Matrix99.Z2R00CombCuts.pm_mul
#print axioms Matrix99.Z2R00CombCuts.unit_cancel
#print axioms Matrix99.Z2R00CombCuts.bool_eq_of
#print axioms Matrix99.Z2R00CombCuts.SignedSym.sig_inj
#print axioms Matrix99.Z2R00CombCuts.SignedSym.pi_inj
#print axioms Matrix99.Z2R00CombCuts.SignedSym.eta_sq
#print axioms Matrix99.Z2R00CombCuts.SignedSym.sgn_sq
#print axioms Matrix99.Z2R00CombCuts.SignedSym.all_sig
#print axioms Matrix99.Z2R00CombCuts.SignedSym.all_pi
#print axioms Matrix99.Z2R00CombCuts.SignedSym.sumFin_sig
#print axioms Matrix99.Z2R00CombCuts.SignedSym.sumI_sig
#print axioms Matrix99.Z2R00CombCuts.SignedSym.E_act
#print axioms Matrix99.Z2R00CombCuts.SignedSym.Mq_act
#print axioms Matrix99.Z2R00CombCuts.SignedSym.G_act
#print axioms Matrix99.Z2R00CombCuts.SignedSym.actQ
#print axioms Matrix99.Z2R00CombCuts.SignedSym.actS
#print axioms Matrix99.Z2R00CombCuts.SignedSym.actQ_sig
#print axioms Matrix99.Z2R00CombCuts.SignedSym.actS_sig
#print axioms Matrix99.Z2R00CombCuts.SignedSym.act_preserves
#print axioms Matrix99.Z2R00CombCuts.KEmptyQ
#print axioms Matrix99.Z2R00CombCuts.mate_char
#print axioms Matrix99.Z2R00CombCuts.Mq_mate
#print axioms Matrix99.Z2R00CombCuts.SignedSym.kEmpty_act
#print axioms Matrix99.Z2R00CombCuts.SignedSym.sig_mate
#print axioms Matrix99.Z2R00CombCuts.SignedSym.inv
#print axioms Matrix99.Z2R00CombCuts.SignedSym.actQ_inv
#print axioms Matrix99.Z2R00CombCuts.SignedSym.hasStar_act
#print axioms Matrix99.Z2R00CombCuts.SignedSym.hasK1_act
#print axioms Matrix99.Z2R00CombCuts.SignedSym.hasC4_act
#print axioms Matrix99.Z2R00CombCuts.SignedSym.hasStar_act_eq
#print axioms Matrix99.Z2R00CombCuts.SignedSym.hasK1_act_eq
#print axioms Matrix99.Z2R00CombCuts.SignedSym.hasC4_act_eq
#print axioms Matrix99.Z2R00CombCuts.SignedSym.lineTier_act
#print axioms Matrix99.Z2R00CombCuts.SignedSym.min_act
#print axioms Matrix99.Z2R00CombCuts.SignedSym.inv_pi0
#print axioms Matrix99.Z2R00CombCuts.bIJ_ne
#print axioms Matrix99.Z2R00CombCuts.par_pm
#print axioms Matrix99.Z2R00CombCuts.sgnOf
#print axioms Matrix99.Z2R00CombCuts.pm_sgnOf
#print axioms Matrix99.Z2R00CombCuts.cidx
#print axioms Matrix99.Z2R00CombCuts.cidx_tab
#print axioms Matrix99.Z2R00CombCuts.placeO
#print axioms Matrix99.Z2R00CombCuts.placeEta
#print axioms Matrix99.Z2R00CombCuts.place_g
#print axioms Matrix99.Z2R00CombCuts.col_sign
#print axioms Matrix99.Z2R00CombCuts.col_pm
#print axioms Matrix99.Z2R00CombCuts.Perm7.symm
#print axioms Matrix99.Z2R00CombCuts.mkSig
#print axioms Matrix99.Z2R00CombCuts.mkEta
#print axioms Matrix99.Z2R00CombCuts.mkEta_pm
#print axioms Matrix99.Z2R00CombCuts.mk_g_eq
#print axioms Matrix99.Z2R00CombCuts.inv_of_geq
#print axioms Matrix99.Z2R00CombCuts.mkSym
#print axioms Matrix99.Z2R00CombCuts.g_bI
#print axioms Matrix99.Z2R00CombCuts.sym_unique
#print axioms Matrix99.Z2R00CombCuts.swapF
#print axioms Matrix99.Z2R00CombCuts.swapF_inv
#print axioms Matrix99.Z2R00CombCuts.swapF_self
#print axioms Matrix99.Z2R00CombCuts.swapP
#print axioms Matrix99.Z2R00CombCuts.exists_line0_min
#print axioms Matrix99.Z2R00CombCuts.Extends
#print axioms Matrix99.Z2R00CombCuts.InStab
#print axioms Matrix99.Z2R00CombCuts.Good
#print axioms Matrix99.Z2R00CombCuts.SignedSym.extends_act
#print axioms Matrix99.Z2R00CombCuts.SignedSym.inStab_inv
#print axioms Matrix99.Z2R00CombCuts.SignedSym.good_act
#print axioms Matrix99.Z2R00CombCuts.SignedSym.keyQ
#print axioms Matrix99.Z2R00CombCuts.SignedSym.keyS
#print axioms Matrix99.Z2R00CombCuts.KeyEq
#print axioms Matrix99.Z2R00CombCuts.reduce_step
#print axioms Matrix99.Z2R00CombCuts.reduce_cover
#print axioms Matrix99.Z2R00CombCuts.L0
#print axioms Matrix99.Z2R00CombCuts.L0_act
#print axioms Matrix99.Z2R00CombCuts.inStab_of_lt
#print axioms Matrix99.Z2R00CombCuts.d0_reduce
#print axioms Matrix99.Z2R00CombCuts.glueQ
#print axioms Matrix99.Z2R00CombCuts.glueS
#print axioms Matrix99.Z2R00CombCuts.ins_true
#print axioms Matrix99.Z2R00CombCuts.S_diag
#print axioms Matrix99.Z2R00CombCuts.extends_glue_iff
#print axioms Matrix99.Z2R00CombCuts.H1
#print axioms Matrix99.Z2R00CombCuts.inStab_glue
#print axioms Matrix99.Z2R00CombCuts.d1_reduce
#print axioms Matrix99.Z2R00CombCuts.line0_base
#print axioms Matrix99.Z2R00CombCuts.stab_filter_agree
#print axioms Matrix99.Z2R00CombCuts.decide_sgnOf
#print axioms Matrix99.Z2R00CombCuts.mkSym_line0
#print axioms Matrix99.Z2R00CombCuts.d01_chain

