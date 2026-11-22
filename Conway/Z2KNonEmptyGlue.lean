/-
  Conway/Z2KNonEmptyGlue.lean

  Hueco 1 closure (Gap 1 + Gap 2 end-to-end gluing):
  Links `FlipConway X` / `QuotientSystem Q S` directly to the 9 canonical `(A(10), η)` cases
  of `indep_cat_B/cases9.json` (`cases9Data`) with zero `sorry`, zero `Classical.choice`,
  and zero warnings.

  Main theorems (all PROVED (choice-free), axioms ⊆ `[propext, Quot.sound]`):
  1. `exists_canA9`: any `FlipConway X` with `Q X 0 1 = 2` relabels via `W(B_7)` into one
     of the 9 canonical `A(10)` classes `canA9[c_id]`.
  2. `isSoValidMask_of_canA9`: for any `FlipConway X` in `canA9[c_id]`, its sign vector `η`
     satisfies `isSoValidMask c_id (mkEtaMask (Sg X) (canA9[c_id])) = true`, eliminating the
     5 dead classes `{0, 1, 4, 6, 8}` via `canA_so_*_dead`.
  3. `exists_canonical_case9`: **Master Theorem** — every `FlipConway X` with ANY `K`-edge
     (`∃ c : Fin 21, Q X (lo c) (hi c) = 2`) relabels via `W(B_7)` to a `FlipConway X'`
     with `Q X' 0 1 = 2`, `Sg X' 0 1 = 0`, `A(X') = canA9[(cases9Data[c9]).1]`, and
     `η(X') = (cases9Data[c9]).2` for some `c9 : Fin 9`.
-/
import Conway.Z2KNonEmptyReduction

namespace Matrix99
namespace Z2KNonEmptyGlue
open Z2Quotient Z2QuotientSpectrum Z2AnchorC2 Z2CD08 Z2R02Reduction Z2KNonEmptyData
open Z2KNonEmptyReduction ConwayOrbit Z2Block Z2NoTwin Z2TwoTwin Z2Q0Deg3

/-! ## 1. Choice-free list & geometry helpers -/

theorem getD_eq_getElem_cf {α : Type} : ∀ (L : List α) (d : α) (i : Nat) (h : i < L.length),
    L.getD i d = L[i]
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, d, i + 1, h => getD_eq_getElem_cf xs d i (Nat.lt_of_succ_lt_succ h)

theorem E_D01_eq_base5 : ∀ (v : Fin 5) (i : Fin 20),
    E ⟨v.val + 2, by omega⟩ ⟨22 + i.val, by omega⟩ =
      if base5U (i.val / 2) == v.val || base5V (i.val / 2) == v.val then 1 else 0 := by
  decide +kernel

theorem finRange42_split :
    List.finRange 42 =
      (List.finRange 22).map (fun i => ⟨i.val, by omega⟩) ++
      (List.finRange 20).map (fun i => ⟨22 + i.val, by omega⟩) := by decide +kernel

/-- Sum over `z : Fin 42` with `22 ≤ z.val` equals the sum over `i : Fin 20`.
    PROVED (choice-free), axioms `[propext]`. -/
theorem sumFin_D01_eq_20 (f : Fin 42 → Nat) :
    sumFin (fun z : Fin 42 => if 22 ≤ z.val then f z else 0) =
      ((List.finRange 20).map (fun i => f ⟨22 + i.val, by omega⟩)).sum := by
  unfold sumFin
  rw [finRange42_split, List.map_append, List.sum_append, List.map_map, List.map_map]
  have h0 : ∀ (l : List (Fin 22)),
      (l.map ((fun z : Fin 42 => if 22 ≤ z.val then f z else 0) ∘ fun i => ⟨i.val, by omega⟩)).sum = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      rw [if_neg (by omega), Nat.zero_add, ih]
  rw [h0, Nat.zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, if_pos (show 22 ≤ 22 + i.val by omega)]

/-- `degFrom A 10 v` equals the line-`v` count over `Fin 20`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem degFrom_eq_sum20 (A : Fin 20 → Bool) (v : Fin 5) :
    degFrom A 10 v.val =
      ((List.finRange 20).map (fun i =>
        E ⟨v.val + 2, by omega⟩ ⟨22 + i.val, by omega⟩ * (if A i then 1 else 0))).sum := by
  have hE := fun i : Fin 20 => E_D01_eq_base5 v i
  have hfin20 : List.finRange 20 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
       ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
       ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩,
       ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩] := by
    decide +kernel
  rw [hfin20]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hE]
  have hpair : ∀ (c : Bool) (a b : Nat),
      (if c = true then a + b else 0) =
      (if c = true then 1 else 0) * a + (if c = true then 1 else 0) * b := by
    intro c a b; cases c <;> simp
  have hdb : ∀ (n : Nat) (hn : n < 20),
      (if h' : n < 20 then (if A ⟨n, h'⟩ = true then 1 else 0) else 0) =
        (if A ⟨n, hn⟩ = true then 1 else 0) := fun n hn => dif_pos hn
  simp only [degFrom, base5U, base5V, hpair, Nat.add_zero, Nat.zero_add, hdb,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv]
  simp only [hdb 0 (by decide), hdb 1 (by decide), hdb 2 (by decide), hdb 3 (by decide), hdb 4 (by decide), hdb 5 (by decide), hdb 6 (by decide), hdb 7 (by decide), hdb 8 (by decide), hdb 9 (by decide), hdb 10 (by decide), hdb 11 (by decide), hdb 12 (by decide), hdb 13 (by decide), hdb 14 (by decide), hdb 15 (by decide), hdb 16 (by decide), hdb 17 (by decide), hdb 18 (by decide), hdb 19 (by decide)]
  omega

/-- Direct 20-bit extraction from `maskOf20 A`.
    PROVED (choice-free), axioms `[propext]`. -/
theorem maskOf20_bit (A : Fin 20 → Bool) (j : Fin 20) :
    (maskOf20 A / (1 <<< j.val)) % 2 = if A j then 1 else 0 := by
  have haux : ∀ (rem : Nat) (hr : rem ≤ 10) (acc : Nat),
      acc < 2 ^ (2 * (10 - rem)) →
      (maskFrom A rem acc / 2 ^ j.val) % 2 =
        if j.val < 2 * (10 - rem) then (acc / 2 ^ j.val) % 2 else (if A j then 1 else 0) := by
    intro rem
    induction rem with
    | zero =>
      intro _ acc _
      unfold maskFrom
      rw [show 2 * (10 - 0) = 20 by decide, if_pos j.isLt]
    | succ rem ih =>
      intro hr acc hacc
      unfold maskFrom
      have hk0 : 2 * (9 - rem) < 20 := by omega
      have hk1 : 2 * (9 - rem) + 1 < 20 := by omega
      simp only [hk0, hk1, ↓reduceDIte]
      have hsub1 : 10 - (rem + 1) = 9 - rem := by omega
      have hsub2 : 10 - rem = (9 - rem) + 1 := by omega
      rw [hsub1] at hacc
      have hs0 : 1 <<< (2 * (9 - rem)) = 2 ^ (2 * (9 - rem)) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hs1 : 1 <<< (2 * (9 - rem) + 1) = 2 * 2 ^ (2 * (9 - rem)) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      rw [hs0, hs1]
      let p := 2 ^ (2 * (9 - rem))
      let b0 := if A ⟨2 * (9 - rem), hk0⟩ = true then p else 0
      let b1 := if A ⟨2 * (9 - rem) + 1, hk1⟩ = true then 2 * p else 0
      have hp_pos : 0 < p := Nat.two_pow_pos _
      have hinc_lt : acc + (b0 + b1) < 2 ^ (2 * (10 - rem)) := by
        rw [hsub2, show 2 * (9 - rem + 1) = 2 * (9 - rem) + 2 by omega, Nat.pow_succ, Nat.pow_succ]
        dsimp only [b0, b1, p]
        cases A ⟨2 * (9 - rem), hk0⟩ <;> cases A ⟨2 * (9 - rem) + 1, hk1⟩ <;> simp <;> omega
      rw [ih (by omega) (acc + (b0 + b1)) hinc_lt, hsub1, hsub2]
      if hj : j.val < 2 * (9 - rem) then
        rw [if_pos (by omega), if_pos hj]
        have h2d : (2 * 2 ^ j.val) ∣ p := by
          dsimp only [p]; rw [← Nat.pow_succ']; exact Nat.pow_dvd_pow 2 (by omega)
        have hd0 : (2 * 2 ^ j.val) ∣ b0 := by
          dsimp only [b0]; cases A ⟨2 * (9 - rem), hk0⟩
          · exact Nat.dvd_zero _
          · exact h2d
        have hd1 : (2 * 2 ^ j.val) ∣ b1 := by
          dsimp only [b1]; cases A ⟨2 * (9 - rem) + 1, hk1⟩
          · exact Nat.dvd_zero _
          · exact Nat.dvd_trans h2d (Nat.dvd_mul_left p 2)
        obtain ⟨r, hr⟩ := Nat.dvd_add hd0 hd1
        have hr_eq : b0 + b1 = 2 ^ j.val * (2 * r) := by
          rw [hr, ← Nat.mul_assoc, Nat.mul_comm (2 ^ j.val) 2]
        rw [hr_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]; omega
      else if hj0 : j.val = 2 * (9 - rem) then
        rw [if_pos (by omega), if_neg hj]
        have hj_eq : j = ⟨2 * (9 - rem), hk0⟩ := Fin.ext hj0
        rw [hj_eq]; dsimp only [b0, b1]
        cases A ⟨2 * (9 - rem), hk0⟩ <;> cases A ⟨2 * (9 - rem) + 1, hk1⟩ <;> simp
        · rw [Nat.div_eq_of_lt hacc]
        · rw [show 2 * p = p * 2 by omega, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hacc]
        · rw [Nat.add_div_right _ hp_pos, Nat.div_eq_of_lt hacc]
        · rw [show acc + (p + 2 * p) = acc + p * 3 by omega,
              Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hacc]
      else if hj1 : j.val = 2 * (9 - rem) + 1 then
        rw [if_pos (by omega), if_neg hj]
        have hj_eq : j = ⟨2 * (9 - rem) + 1, hk1⟩ := Fin.ext hj1
        rw [hj_eq]; dsimp only [b0, b1]
        have h2p : 2 ^ (2 * (9 - rem) + 1) = 2 * p := by dsimp only [p]; rw [Nat.pow_succ]; omega
        rw [h2p]
        have h2p_pos : 0 < 2 * p := by omega
        cases A ⟨2 * (9 - rem), hk0⟩ <;> cases A ⟨2 * (9 - rem) + 1, hk1⟩ <;> simp
        · rw [Nat.div_eq_of_lt (by omega)]
        · rw [Nat.add_div_right _ h2p_pos, Nat.div_eq_of_lt (by omega)]
        · rw [Nat.div_eq_of_lt (by omega)]
        · rw [← Nat.add_assoc, Nat.add_div_right _ h2p_pos, Nat.div_eq_of_lt (by omega)]
      else
        rw [if_neg (by omega), if_neg hj]
  have h10 := haux 10 (Nat.le_refl 10) 0 (by decide)
  rw [show 2 * (10 - 10) = 0 by decide, if_neg (by omega)] at h10
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact h10

theorem pair5Base_inj : ∀ (u1 v1 u2 v2 : Fin 5), u1 ≠ v1 → u2 ≠ v2 →
    pair5Base u1.val v1.val = pair5Base u2.val v2.val →
    (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2) := by decide +kernel

theorem base5UV_inj : ∀ (k1 k2 : Fin 10),
    (base5U k1.val = base5U k2.val ∧ base5V k1.val = base5V k2.val) ∨
    (base5U k1.val = base5V k2.val ∧ base5V k1.val = base5U k2.val) → k1 = k2 := by decide +kernel

theorem fastActOrb_inj (p_idx f_mask : Nat) (hp : p_idx < 120) (i1 i2 : Fin 20)
    (heq : fastActOrb p_idx f_mask i1.val = fastActOrb p_idx f_mask i2.val) : i1 = i2 := by
  unfold fastActOrb at heq
  dsimp only at heq
  have hbp : ∀ k : Fin 10, base5U k.val < 5 ∧ base5V k.val < 5 ∧ base5U k.val ≠ base5V k.val := by
    decide +kernel
  have hb1 := hbp ⟨i1.val / 2, by omega⟩
  have hb2 := hbp ⟨i2.val / 2, by omega⟩
  have hu1 := perms5_bij ⟨p_idx, hp⟩ ⟨base5U (i1.val / 2), hb1.1⟩
  have hv1 := perms5_bij ⟨p_idx, hp⟩ ⟨base5V (i1.val / 2), hb1.2.1⟩
  have hu2 := perms5_bij ⟨p_idx, hp⟩ ⟨base5U (i2.val / 2), hb2.1⟩
  have hv2 := perms5_bij ⟨p_idx, hp⟩ ⟨base5V (i2.val / 2), hb2.2.1⟩
  dsimp only at hu1 hv1 hu2 hv2
  have hne1 : (⟨(perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5U (i1.val / 2)) 0, hu1.1⟩ : Fin 5) ≠
              ⟨(perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5V (i1.val / 2)) 0, hv1.1⟩ := by
    intro e; have ev := congrArg Fin.val e; dsimp only at ev
    have := hu1.2.1; rw [ev] at this; exact hb1.2.2 (this.symm.trans hv1.2.1)
  have hne2 : (⟨(perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5U (i2.val / 2)) 0, hu2.1⟩ : Fin 5) ≠
              ⟨(perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5V (i2.val / 2)) 0, hv2.1⟩ := by
    intro e; have ev := congrArg Fin.val e; dsimp only at ev
    have := hu2.2.1; rw [ev] at this; exact hb2.2.2 (this.symm.trans hv2.2.1)
  have hbase_eq : pair5Base ((perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5U (i1.val / 2)) 0)
                            ((perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5V (i1.val / 2)) 0) =
                  pair5Base ((perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5U (i2.val / 2)) 0)
                            ((perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5V (i2.val / 2)) 0) := by omega
  have hpair := pair5Base_inj _ _ _ _ hne1 hne2 hbase_eq
  have hk_eq : i1.val / 2 = i2.val / 2 := by
    have huv : (base5U (i1.val / 2) = base5U (i2.val / 2) ∧ base5V (i1.val / 2) = base5V (i2.val / 2)) ∨
               (base5U (i1.val / 2) = base5V (i2.val / 2) ∧ base5V (i1.val / 2) = base5U (i2.val / 2)) := by
      rcases hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have ev1 := congrArg Fin.val e1; have ev2 := congrArg Fin.val e2; dsimp only at ev1 ev2
        exact Or.inl ⟨by rw [← hu1.2.1, ev1, hu2.2.1], by rw [← hv1.2.1, ev2, hv2.2.1]⟩
      · have ev1 := congrArg Fin.val e1; have ev2 := congrArg Fin.val e2; dsimp only at ev1 ev2
        exact Or.inr ⟨by rw [← hu1.2.1, ev1, hv2.2.1], by rw [← hv1.2.1, ev2, hu2.2.1]⟩
    exact congrArg Fin.val (base5UV_inj ⟨i1.val / 2, by omega⟩ ⟨i2.val / 2, by omega⟩ huv)
  rw [hk_eq] at heq
  exact Fin.ext (by omega)

theorem fastActOrb_lt20 (p_idx f_mask : Nat) (hp : p_idx < 120) (i : Nat) (hi : i < 20) :
    fastActOrb p_idx f_mask i < 20 := by
  have hact := actOrb_piOf_D01 p_idx f_mask 0 0 hp ⟨i, hi⟩
  have hlt42 := (actOrb (piOf p_idx f_mask 0 0) ⟨22 + i, by omega⟩).isLt
  dsimp only at hact
  omega

/-- Bit `k` of the 20-bit complement `2^20 - 1 - x`.  PROVED (choice-free). -/
theorem compl20_bit : ∀ (x k : Nat), x < 2 ^ 20 → k < 20 →
    ((1048575 - x) / (1 <<< k)) % 2 = 1 - (x / (1 <<< k)) % 2 := by
  intro x k hx hk
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hP : 2 ^ k * (2 * 2 ^ (19 - k)) = 1048576 := by
    rw [← Nat.pow_succ', ← Nat.pow_add, show k + (19 - k + 1) = 20 by omega]
  have h20 : (2 : Nat) ^ 20 = 1048576 := by decide
  generalize 2 ^ (19 - k) = P at hP
  generalize 2 ^ k = T at hP hpos ⊢
  rw [h20] at hx
  have hdm := Nat.div_add_mod x T
  have hr : x % T < T := Nat.mod_lt x hpos
  generalize x / T = a at hdm ⊢
  generalize x % T = r at hdm hr
  have ha : a < 2 * P := by
    if hle : 2 * P ≤ a then
      have := Nat.mul_le_mul_left T hle; omega
    else omega
  have hle : T * (a + 1) ≤ T * (2 * P) := Nat.mul_le_mul_left T ha
  rw [Nat.mul_succ] at hle
  have hms : T * (2 * P - 1 - a) = T * (2 * P) - T - T * a := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
  have h104 : 1048575 - x = (T - 1 - r) + T * (2 * P - 1 - a) := by omega
  rw [h104, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  omega

theorem imageMask_bit (w : Nat) (hc : w % 16 < 9) (hp : w / 1024 < 120) (j : Fin 20) :
    let c_id := w % 16
    let sw := (w / 16) % 2
    let f_mask := (w / 32) % 32
    let p_idx := w / 1024
    (imageMask w / (1 <<< fastActOrb p_idx f_mask j.val)) % 2 =
      if sw = 1 then (if (22 + j.val) ∈ canA9.getD c_id [] then 0 else 1)
      else (if (22 + j.val) ∈ canA9.getD c_id [] then 1 else 0) := by
  intro c_id sw f_mask p_idx
  have hbit_eq : ∀ n s : Nat, (n / (1 <<< s)) % 2 = if n.testBit s then 1 else 0 := by
    intro n s
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ s) with h | h
    · rw [h]; decide
    · rw [h]; decide
  have hfold_tb : ∀ (L : List Nat) (acc : Nat) (k : Nat),
      (L.foldl (fun a o => a ||| (1 <<< fastActOrb p_idx f_mask (o - 22))) acc).testBit k =
      (acc.testBit k || L.any (fun o => fastActOrb p_idx f_mask (o - 22) == k)) := by
    intro L
    induction L with
    | nil => intro acc k; exact (Bool.or_false _).symm
    | cons x xs ih =>
      intro acc k
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1 : (decide (fastActOrb p_idx f_mask (x - 22) ≤ k) && Nat.testBit 1 (k - fastActOrb p_idx f_mask (x - 22))) =
          (fastActOrb p_idx f_mask (x - 22) == k) := by
        if heq : fastActOrb p_idx f_mask (x - 22) = k then
          rw [heq, Nat.sub_self, decide_eq_true (Nat.le_refl k), Bool.true_and, beq_iff_eq.mpr rfl]; rfl
        else
          have hbf : (fastActOrb p_idx f_mask (x - 22) == k) = false := beq_false_of_ne heq
          rw [hbf]
          if hle : fastActOrb p_idx f_mask (x - 22) ≤ k then
            have hpos : 1 ≤ k - fastActOrb p_idx f_mask (x - 22) := by omega
            have htb0 : Nat.testBit 1 (k - fastActOrb p_idx f_mask (x - 22)) = false := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have hlt : 1 < 2 ^ (k - fastActOrb p_idx f_mask (x - 22)) := by
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpos; omega
              rw [Nat.div_eq_of_lt hlt]; decide
            rw [htb0, Bool.and_false]
          else
            rw [decide_eq_false hle, Bool.false_and]
      rw [h1, Bool.or_assoc]
  have hcan_bounds : ∀ c : Fin 9, ∀ o ∈ canA9.getD c.val [], 22 ≤ o ∧ o < 42 := by decide +kernel
  have hfast_lt : fastActOrb p_idx f_mask j.val < 20 := fastActOrb_lt20 p_idx f_mask hp j.val j.isLt
  have hany_iff : (canA9.getD c_id []).any (fun o => fastActOrb p_idx f_mask (o - 22) == fastActOrb p_idx f_mask j.val) = true ↔
      (22 + j.val) ∈ canA9.getD c_id [] := by
    constructor
    · intro h
      have hmem : ∀ (L : List Nat), (∀ o ∈ L, 22 ≤ o ∧ o < 42) →
          L.any (fun o => fastActOrb p_idx f_mask (o - 22) == fastActOrb p_idx f_mask j.val) = true →
          (22 + j.val) ∈ L := by
        intro L hLb ha
        induction L with
        | nil => exact Bool.noConfusion ha
        | cons x xs ih =>
          simp only [List.any_cons, Bool.or_eq_true] at ha
          rcases ha with hx | hxs
          · have hxb := hLb x (List.Mem.head _)
            have hij := fastActOrb_inj p_idx f_mask hp ⟨x - 22, by omega⟩ j (beq_iff_eq.mp hx)
            have hjv := congrArg Fin.val hij
            dsimp only at hjv
            have : x = 22 + j.val := by omega
            rw [this]; exact List.Mem.head _
          · exact List.Mem.tail _ (ih (fun o ho => hLb o (List.Mem.tail _ ho)) hxs)
      exact hmem _ (hcan_bounds ⟨c_id, hc⟩) h
    · intro h
      have hmem : ∀ (L : List Nat), (22 + j.val) ∈ L →
          L.any (fun o => fastActOrb p_idx f_mask (o - 22) == fastActOrb p_idx f_mask j.val) = true := by
        intro L hm
        induction L with
        | nil => exact nomatch hm
        | cons x xs ih =>
          cases hm with
          | head =>
            simp only [List.any_cons, Bool.or_eq_true]
            exact Or.inl (beq_iff_eq.mpr (by rw [show 22 + j.val - 22 = j.val by omega]))
          | tail _ htl => simp only [List.any_cons, Bool.or_eq_true]; exact Or.inr (ih htl)
      exact hmem _ h
  let m := (canA9.getD c_id []).foldl (fun acc o => acc ||| (1 <<< fastActOrb p_idx f_mask (o - 22))) 0
  have hm_bit : (m / (1 <<< fastActOrb p_idx f_mask j.val)) % 2 =
      if (22 + j.val) ∈ canA9.getD c_id [] then 1 else 0 := by
    rw [hbit_eq, hfold_tb, Nat.zero_testBit, Bool.false_or]
    cases ha : (canA9.getD c_id []).any (fun o => fastActOrb p_idx f_mask (o - 22) == fastActOrb p_idx f_mask j.val)
    · rw [if_neg (by decide), if_neg (fun hm => by rw [hany_iff.mpr hm] at ha; exact Bool.noConfusion ha)]
    · rw [if_pos rfl, if_pos (hany_iff.mp ha)]
  have hm_lt : m < 2 ^ 20 := by
    have hlt : ∀ (L : List Nat) (acc : Nat), acc < 2 ^ 20 → (∀ o ∈ L, 22 ≤ o ∧ o < 42) →
        L.foldl (fun a o => a ||| (1 <<< fastActOrb p_idx f_mask (o - 22))) acc < 2 ^ 20 := by
      intro L
      induction L with
      | nil => intro acc ha _; exact ha
      | cons x xs ih =>
        intro acc ha hLb
        simp only [List.foldl_cons]
        apply ih _ _ (fun o ho => hLb o (List.Mem.tail _ ho))
        have hxb := hLb x (List.Mem.head _)
        have hfx : fastActOrb p_idx f_mask (x - 22) < 20 :=
          fastActOrb_lt20 p_idx f_mask hp (x - 22) (by omega)
        have h1lt : 1 <<< fastActOrb p_idx f_mask (x - 22) < 2 ^ 20 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          have hle := Nat.pow_le_pow_right (show 0 < 2 by decide) (show fastActOrb p_idx f_mask (x - 22) + 1 ≤ 20 by omega)
          rw [Nat.pow_succ] at hle; omega
        exact Nat.or_lt_two_pow ha h1lt
    exact hlt _ 0 (by decide) (hcan_bounds ⟨c_id, hc⟩)
  unfold imageMask
  dsimp only
  have hr2 : (w / 16 / 2) % 32 = f_mask := by dsimp only [f_mask]; rw [Nat.div_div_eq_div_mul]
  have hr3 : w / 16 / 2 / 32 = p_idx := by dsimp only [p_idx]; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [hr2, hr3]
  if hsw : sw = 1 then
    rw [if_pos (beq_iff_eq.mpr hsw), if_pos hsw]
    have hcomp := compl20_bit
    rw [hcomp m (fastActOrb p_idx f_mask j.val) hm_lt hfast_lt, hm_bit]
    if hmem : (22 + j.val) ∈ canA9.getD c_id [] then rw [if_pos hmem, if_pos hmem]
    else rw [if_neg hmem, if_neg hmem]
  else
    rw [if_neg (fun e => hsw (beq_iff_eq.mp e)), if_neg hsw]
    exact hm_bit

/-! ## 2. Step 1: Reduction of any `FlipConway` with `Q 0 1 = 2` to `canA9` -/

theorem bit_iff : ∀ (b : Bool) (n : Nat), (if b = true then 1 else 0) = n → (b = true ↔ n = 1)
  | false, n, h => by
      have h' : n = 0 := h.symm
      subst h'; exact ⟨fun e => Bool.noConfusion e, fun e => Nat.noConfusion e⟩
  | true, n, h => by
      have h' : n = 1 := h.symm
      subst h'; exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem exists_canA9 {X : Matrix 84 84} (hC : FlipConway X) (hK : Z2Quotient.Q X o0 o1 = 2) :
    ∃ (X' : Matrix 84 84) (c_id : Fin 9),
      FlipConway X' ∧ Z2Quotient.Q X' o0 o1 = 2 ∧
      (∀ i : Fin 20, Z2Quotient.Q X' o0 ⟨22 + i.val, by omega⟩ = 1 ↔
        (22 + i.val) ∈ canA9.getD c_id.val []) := by
  have hQ := quotient_forward hC.1 hC.2
  let A20 : Fin 20 → Bool := fun i => Z2Quotient.Q X o0 ⟨22 + i.val, by omega⟩ == 1
  have hdeg : ∀ v : Fin 5, degFrom A20 10 v.val = 4 := by
    intro v
    have hv5 := v.isLt
    rw [degFrom_eq_sum20]
    have hAB := (AB_line_count hQ hK ⟨v.val + 2, by omega⟩ (by show 2 ≤ v.val + 2; omega)).1
    rw [sumFin_D01_eq_20] at hAB
    rw [← hAB]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have hi20 := i.isLt
    have hle := (Q01_le_one_D01 hQ hK ⟨22 + i.val, by omega⟩ (by show 22 ≤ 22 + i.val; omega)).1
    dsimp only [A20]
    have h01 : Z2Quotient.Q X o0 ⟨22 + i.val, by omega⟩ = 0 ∨
               Z2Quotient.Q X o0 ⟨22 + i.val, by omega⟩ = 1 := by omega
    rcases h01 with h0 | h1
    · simp only [h0]; rfl
    · simp only [h1]; rfl
  have h0 : 0 + degFrom A20 10 0 = 4 := by rw [Nat.zero_add]; exact hdeg ⟨0, by decide⟩
  have h1 : 0 + degFrom A20 10 1 = 4 := by rw [Nat.zero_add]; exact hdeg ⟨1, by decide⟩
  have h2 : 0 + degFrom A20 10 2 = 4 := by rw [Nat.zero_add]; exact hdeg ⟨2, by decide⟩
  have h3 : 0 + degFrom A20 10 3 = 4 := by rw [Nat.zero_add]; exact hdeg ⟨3, by decide⟩
  have h4 : 0 + degFrom A20 10 4 = 4 := by rw [Nat.zero_add]; exact hdeg ⟨4, by decide⟩
  have hmem : maskOf20 A20 ∈ allValidA :=
    maskFrom_mem_walkA A20 10 (Nat.le_refl 10) 0 0 0 0 0 0 h0 h1 h2 h3 h4
  obtain ⟨w, hc, hp, himg⟩ := allValidA_witness (maskOf20 A20) hmem
  let c_id : Fin 9 := ⟨w % 16, hc⟩
  let sw := (w / 16) % 2
  let f_mask := (w / 32) % 32
  let p_idx := w / 1024
  let π := piOf p_idx f_mask sw 0
  have hl := piOf_left p_idx f_mask sw 0 hp
  have hr := piOf_right p_idx f_mask sw 0 hp
  have htw := piOf_tw p_idx f_mask sw 0
  have hinj : Function.Injective π := fun a b e => by
    have h1 := congrArg (piOfInv p_idx f_mask sw 0) e
    dsimp only [π] at h1; rw [hl a, hl b] at h1; exact h1
  let X' := pullX X (rhoP π)
  have hC' : FlipConway X' := r02_relabel_preserves hl hr htw hC
  have hK' : Z2Quotient.Q X' o0 o1 = 2 := by
    rw [Q_pullX hinj htw hC.2 o0 o1]
    if hsw : sw = 0 then
      have h01 := (actOrb_piOf_01 p_idx f_mask sw 0).1 (by omega)
      rw [h01.1, h01.2]; exact hK
    else
      have h01 := (actOrb_piOf_01 p_idx f_mask sw 0).2 (by omega)
      rw [h01.1, h01.2, Q_symm hC.1 hC.2]; exact hK
  refine ⟨X', c_id, hC', hK', ?_⟩
  intro j
  rw [Q_pullX hinj htw hC.2 o0 ⟨22 + j.val, by omega⟩]
  have hact := actOrb_piOf_D01 p_idx f_mask sw 0 hp j
  have hfast_lt : fastActOrb p_idx f_mask j.val < 20 := by
    have hlt42 : (actOrb π ⟨22 + j.val, by omega⟩).val < 42 := (actOrb π ⟨22 + j.val, by omega⟩).isLt
    omega
  have hbit_img : (maskOf20 A20 / (1 <<< fastActOrb p_idx f_mask j.val)) % 2 =
      if sw = 1 then (if (22 + j.val) ∈ canA9.getD c_id.val [] then 0 else 1)
      else (if (22 + j.val) ∈ canA9.getD c_id.val [] then 1 else 0) := by
    rw [← himg]; exact imageMask_bit w hc hp j
  have hb20 := maskOf20_bit A20 ⟨fastActOrb p_idx f_mask j.val, hfast_lt⟩
  dsimp only at hb20
  rw [hb20] at hbit_img
  have heq_orb : actOrb π ⟨22 + j.val, by omega⟩ = ⟨22 + fastActOrb p_idx f_mask j.val, by omega⟩ :=
    Fin.ext hact
  rw [heq_orb]
  have hz22 : 22 ≤ 22 + fastActOrb p_idx f_mask j.val := Nat.le_add_right _ _
  have hS1 := S1_D01 hQ hK ⟨22 + fastActOrb p_idx f_mask j.val, by omega⟩ hz22
  have hle0 := (Q01_le_one_D01 hQ hK ⟨22 + fastActOrb p_idx f_mask j.val, by omega⟩ hz22).1
  have hA : A20 ⟨fastActOrb p_idx f_mask j.val, hfast_lt⟩ = true ↔
      Z2Quotient.Q X o0 ⟨22 + fastActOrb p_idx f_mask j.val, by omega⟩ = 1 := beq_iff_eq
  have hbi := bit_iff _ _ hbit_img
  if hsw : sw = 1 then
    have h01 := (actOrb_piOf_01 p_idx f_mask sw 0).2 (by omega)
    rw [h01.1]
    rw [if_pos hsw] at hbi
    if hm : (22 + j.val) ∈ canA9.getD c_id.val [] then
      rw [if_pos hm] at hbi
      have hq0 : Z2Quotient.Q X o0 ⟨22 + fastActOrb p_idx f_mask j.val, by omega⟩ ≠ 1 :=
        fun e => absurd (hbi.mp (hA.mpr e)) (by decide)
      exact ⟨fun _ => hm, fun _ => by omega⟩
    else
      rw [if_neg hm] at hbi
      have hq0 := hA.mp (hbi.mpr rfl)
      exact ⟨fun _ => by omega, fun e => absurd e hm⟩
  else
    have h01 := (actOrb_piOf_01 p_idx f_mask sw 0).1 (by omega)
    rw [h01.1]
    rw [if_neg hsw] at hbi
    if hm : (22 + j.val) ∈ canA9.getD c_id.val [] then
      rw [if_pos hm] at hbi
      exact ⟨fun _ => hm, fun _ => hA.mp (hbi.mpr rfl)⟩
    else
      rw [if_neg hm] at hbi
      exact ⟨fun e => absurd (hbi.mp (hA.mpr e)) (by decide), fun e => absurd e hm⟩

/-! ## 3. Step 2: Linking `(So)` to `isSoValidMask` and `eta_ok_{2,3,5,7}` -/

/-- Bit of the sign of `S o0 o` (1 for `+1`). -/
def etaBit (S : Fin 42 → Fin 42 → Int) (o : Nat) : Nat :=
  if h : o < 42 then (if S o0 ⟨o, h⟩ == 1 then 1 else 0) else 0

/-- Sign vector of `S o0` on the list `A`, as a bit mask (bit `pos` = sign at `A[pos]`). -/
def mkEtaMask (S : Fin 42 → Fin 42 → Int) : List Nat → Nat
  | [] => 0
  | o :: os => etaBit S o + 2 * mkEtaMask S os

theorem etaBit_le (S : Fin 42 → Fin 42 → Int) (o : Nat) : etaBit S o ≤ 1 := by
  unfold etaBit
  if h : o < 42 then
    rw [dif_pos h]; cases (S o0 ⟨o, h⟩ == 1) <;> decide
  else rw [dif_neg h]; decide

theorem mkEtaMask_lt_pow (S : Fin 42 → Fin 42 → Int) : ∀ L : List Nat, mkEtaMask S L < 2 ^ L.length
  | [] => by unfold mkEtaMask; exact Nat.one_pos
  | o :: os => by
      have h1 := mkEtaMask_lt_pow S os
      have h2 := etaBit_le S o
      unfold mkEtaMask; rw [List.length_cons, Nat.pow_succ]; omega

theorem mkEtaMask_lt (S : Fin 42 → Fin 42 → Int) (A : List Nat) (hlen : A.length = 10) :
    mkEtaMask S A < 1024 := by
  have h := mkEtaMask_lt_pow S A; rw [hlen] at h; exact h

theorem mkEtaMask_bit (S : Fin 42 → Fin 42 → Int) :
    ∀ (L : List Nat) (pos : Nat), pos < L.length →
      (mkEtaMask S L / 2 ^ pos) % 2 = etaBit S (L.getD pos 0)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | o :: os, 0, _ => by
      have h2 := etaBit_le S o
      unfold mkEtaMask; rw [Nat.pow_zero, Nat.div_one, List.getD_cons_zero]; omega
  | o :: os, p + 1, h => by
      have h2 := etaBit_le S o
      have hdiv : (etaBit S o + 2 * mkEtaMask S os) / 2 = mkEtaMask S os := by omega
      unfold mkEtaMask
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, hdiv, List.getD_cons_succ]
      exact mkEtaMask_bit S os p (by rw [List.length_cons] at h; omega)

theorem etaValOfMask_mkEtaMask (S : Fin 42 → Fin 42 → Int) (A : List Nat) (hlen : A.length = 10)
    (pos : Fin 10) (hbo : A.getD pos.val 0 < 42)
    (hpm : S o0 ⟨A.getD pos.val 0, hbo⟩ = 1 ∨ S o0 ⟨A.getD pos.val 0, hbo⟩ = -1) :
    etaValOfMask (mkEtaMask S A) pos.val = S o0 ⟨A.getD pos.val 0, hbo⟩ := by
  unfold etaValOfMask
  rw [Nat.shiftLeft_eq, Nat.one_mul, mkEtaMask_bit S A pos.val (by rw [hlen]; exact pos.isLt)]
  unfold etaBit
  rw [dif_pos hbo]
  rcases hpm with e | e <;> rw [e] <;> decide

/-- `rowSumMask` of a row indexed by `A` against the sign mask of `A`. -/
theorem rowSum_mkEta (S : Fin 42 → Fin 42 → Int) (f : Nat → Int) : ∀ L : List Nat,
    rowSumMask (L.map f) (mkEtaMask S L) =
      (L.map (fun o => f o * (if etaBit S o = 1 then 1 else -1))).sum
  | [] => rfl
  | o :: os => by
      have hb := etaBit_le S o
      have hmod : (etaBit S o + 2 * mkEtaMask S os) % 2 = etaBit S o := by omega
      have hdiv : (etaBit S o + 2 * mkEtaMask S os) / 2 = mkEtaMask S os := by omega
      rw [List.map_cons, List.map_cons, List.sum_cons]
      unfold rowSumMask mkEtaMask
      rw [hmod, hdiv, rowSum_mkEta S f os]
      have h01 : etaBit S o = 0 ∨ etaBit S o = 1 := by omega
      rcases h01 with h | h
      · rw [h]; show -f o + _ = f o * -1 + _; rw [Int.mul_neg_one]
      · rw [h]; show f o + _ = f o * 1 + _; rw [Int.mul_one]

theorem take_succ_finRange (n k : Nat) (hk : k < n) :
    (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
  have hlen : (List.finRange n).length = n := List.length_finRange
  rw [List.take_succ_eq_append_getElem (by omega), List.getElem_finRange]
  rfl

theorem canA9_wf : ∀ c : Fin 9,
    (canA9.getD c.val []).length = 10 ∧
    (canA9.getD c.val []).Nodup ∧
    (∀ o ∈ canA9.getD c.val [], 22 ≤ o ∧ o < 42) := by decide +kernel

theorem isSoValidMask_of_canA9 {X : Matrix 84 84} (hC : FlipConway X) (hK : Z2Quotient.Q X o0 o1 = 2)
    (cid : Fin 9)
    (hA : ∀ i : Fin 20, Z2Quotient.Q X o0 ⟨22 + i.val, by omega⟩ = 1 ↔
      (22 + i.val) ∈ canA9.getD cid.val []) :
    isSoValidMask cid.val (mkEtaMask (Z2Quotient.Sg X) (canA9.getD cid.val [])) = true := by
  have hQ := quotient_forward hC.1 hC.2
  have hwf := canA9_wf cid
  let A := canA9.getD cid.val []
  let mask := mkEtaMask (Z2Quotient.Sg X) A
  unfold isSoValidMask
  rw [List.all_eq_true]
  intro v hv_mem
  have hv2 : 2 ≤ v.val := by
    have : v = ⟨2, by decide⟩ ∨ v = ⟨3, by decide⟩ ∨ v = ⟨4, by decide⟩ ∨
           v = ⟨5, by decide⟩ ∨ v = ⟨6, by decide⟩ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem; exact hv_mem
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  apply beq_iff_eq.mpr
  let row := A.map (fun o => if h : o < 42 then g v ⟨o, h⟩ else 0)
  have hrow_len : row.length = 10 := by dsimp only [row]; rw [List.length_map]; exact hwf.1
  have hterm : ∀ o ∈ A,
      (if h : o < 42 then g v ⟨o, h⟩ else 0) * (if etaBit (Z2Quotient.Sg X) o = 1 then 1 else -1) =
      (if h : o < 42 then g v ⟨o, h⟩ * Z2Quotient.Sg X o0 ⟨o, h⟩ else 0) := by
    intro o hmem_o
    have hob := hwf.2.2 o hmem_o
    have hq1 : Z2Quotient.Q X o0 ⟨o, hob.2⟩ = 1 := by
      have h := (hA ⟨o - 22, by omega⟩).mpr
        (by rw [show 22 + (o - 22) = o by omega]; exact hmem_o)
      have hfeq : (⟨22 + (o - 22), by omega⟩ : Fin 42) = ⟨o, hob.2⟩ := Fin.ext (by dsimp only; omega)
      rw [hfeq] at h; exact h
    have hne0 := (hQ.2.2.2.2.2.2.2.2.2.2 o0 _).mp hq1
    rw [dif_pos hob.2, dif_pos hob.2]
    unfold etaBit
    rw [dif_pos hob.2]
    rcases hQ.2.2.2.2.2.2.1 o0 ⟨o, hob.2⟩ with e | e | e
    · rw [e]; show _ * -1 = _ * -1; rfl
    · exact absurd e hne0
    · rw [e]; show _ * 1 = _ * 1; rfl
  have hsum_eq : rowSumMask row mask =
      sumI (fun w : Fin 42 => g v w * Z2Quotient.Sg X o0 w) := by
    have h1 : rowSumMask row mask =
        (A.map (fun o => if h : o < 42 then g v ⟨o, h⟩ * Z2Quotient.Sg X o0 ⟨o, h⟩ else 0)).sum := by
      dsimp only [row, mask]
      rw [rowSum_mkEta, List.map_congr_left hterm]
    rw [h1]
    have hnodup_sum : ∀ (L : List Nat), L.Nodup → (∀ o ∈ L, o < 42) →
        ∀ (f : Fin 42 → Int),
        (L.map (fun o => if h : o < 42 then f ⟨o, h⟩ else 0)).sum =
        sumI (fun w : Fin 42 => if w.val ∈ L then f w else 0) := by
      intro L hnd hLb f
      induction L with
      | nil =>
        simp only [List.map_nil, List.sum_nil, List.not_mem_nil, ↓reduceIte]
        exact (by decide +kernel : sumI (fun _ : Fin 42 => (0 : Int)) = 0).symm
      | cons x xs ih =>
        have hnd_x : x ∉ xs := (List.nodup_cons.mp hnd).1
        have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
        have hx42 : x < 42 := hLb x (List.Mem.head _)
        simp only [List.map_cons, List.sum_cons, dif_pos hx42]
        rw [ih hnd_xs (fun o ho => hLb o (List.Mem.tail _ ho))]
        have hsingle : sumI (fun w : Fin 42 => if w = ⟨x, hx42⟩ then f w else 0) = f ⟨x, hx42⟩ := by
          have h : ∀ (l : List (Fin 42)) (a : Fin 42), l.Nodup → a ∈ l →
              (l.map (fun w => if w = a then f w else 0)).sum = f a := by
            intro l a hnl hal
            induction l with
            | nil => exact nomatch hal
            | cons y ys ihl =>
              simp only [List.map_cons, List.sum_cons]
              cases hal with
              | head =>
                rw [if_pos rfl]
                have hz : (ys.map (fun w => if w = a then f w else 0)).sum = 0 := by
                  have hy_not : a ∉ ys := (List.nodup_cons.mp hnl).1
                  clear ihl hnl
                  induction ys with
                  | nil => rfl
                  | cons z zs ihz =>
                    simp only [List.map_cons, List.sum_cons]
                    have hne : z ≠ a := fun e => hy_not (by rw [e]; exact List.Mem.head _)
                    rw [if_neg hne, Int.zero_add]
                    exact ihz (fun hm => hy_not (List.Mem.tail _ hm))
                rw [hz, Int.add_zero]
              | tail _ htl =>
                have hne : y ≠ a := fun e => (List.nodup_cons.mp hnl).1 (by rw [e]; exact htl)
                rw [if_neg hne, Int.zero_add]
                exact ihl (List.nodup_cons.mp hnl).2 htl
          exact h (List.finRange 42) ⟨x, hx42⟩ (List.nodup_finRange 42) (List.mem_finRange _)
        rw [← hsingle, ← sumI_add42]
        apply sumI_congr; intro w
        if hw : w = ⟨x, hx42⟩ then
          subst hw
          simp only [↓reduceIte, List.mem_cons, true_or]
          rw [if_neg hnd_x, Int.add_zero]
        else
          have hne : w.val ≠ x := fun e => hw (Fin.ext e)
          rw [if_neg hw, Int.zero_add]
          if hxs : w.val ∈ xs then
            rw [if_pos hxs, if_pos (List.mem_cons_of_mem x hxs)]
          else
            rw [if_neg hxs, if_neg (fun hm => by cases hm with | head => exact hne rfl | tail _ htl => exact hxs htl)]
    rw [hnodup_sum A hwf.2.1 (fun o ho => (hwf.2.2 o ho).2) (fun w => g v w * Z2Quotient.Sg X o0 w)]
    apply sumI_congr; intro w
    have hl := lines26_on_01 v hv2
    if h0 : w = o0 then
      subst h0; rw [hl.2.2.1, Int.zero_mul]; split <;> rfl
    else if h1 : w = o1 then
      subst h1; rw [hl.2.2.2, Int.zero_mul]; split <;> rfl
    else if h22 : 22 ≤ w.val then
      have hw42 := w.isLt
      if hm : w.val ∈ A then rw [if_pos hm]
      else
        rw [if_neg hm]
        have hqne1 : Z2Quotient.Q X o0 w ≠ 1 := fun h1 =>
          hm (by
            have hfeq : (⟨22 + (w.val - 22), by omega⟩ : Fin 42) = w := Fin.ext (by dsimp only; omega)
            have := (hA ⟨w.val - 22, by omega⟩).mp (by rw [hfeq]; exact h1)
            rw [show 22 + (w.val - 22) = w.val by omega] at this; exact this)
        rw [S_eq_zero_of_Q_ne_one hQ o0 w hqne1, Int.mul_zero]
    else
      have hx1 : 2 ≤ w.val := by
        have a : w.val ≠ 0 := fun e => h0 (Fin.ext e)
        have b : w.val ≠ 1 := fun e => h1 (Fin.ext e)
        omega
      rw [(Q01_R_zero hQ hK w hx1 (by omega)).2.2.1, Int.mul_zero]; split <;> rfl
  rw [hsum_eq]
  exact hQ.2.2.2.2.2.2.2.2.2.1 o0 v

theorem countSoEtas_pos_of_valid (cid : Fin 9) (mask : Nat) (hmask : mask < 1024)
    (hv : isSoValidMask cid.val mask = true) :
    0 < countSoEtas (canA9.getD cid.val []) := by
  have haux : ∀ (rows : List (List Int)) (n acc : Nat),
      acc ≤ countSoLoop rows n acc ∧
      (∀ k, k < n → (rows.all fun r => rowSumMask r k == 0) = true → acc < countSoLoop rows n acc) := by
    intro rows n
    induction n with
    | zero => intro acc; exact ⟨Nat.le_refl _, fun k hk _ => absurd hk (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro acc
      unfold countSoLoop
      cases hok_n : (rows.all fun r => rowSumMask r n == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨(ih acc).1, fun k hk hok =>
          if hkn : k = n then by rw [hkn, hok_n] at hok; exact Bool.noConfusion hok
          else (ih acc).2 k (by omega) hok⟩
      · simp only [↓reduceIte]
        have h1 := (ih (acc + 1)).1
        exact ⟨by omega, fun k hk hok =>
          if hkn : k = n then by omega
          else by have := (ih (acc + 1)).2 k (by omega) hok; omega⟩
  unfold countSoEtas
  apply (haux _ 1024 0).2 mask hmask
  unfold isSoValidMask at hv
  rw [List.all_eq_true] at hv ⊢
  intro r hr
  have hmem : ∀ (L : List (Fin 7)) (f : Fin 7 → List Int), r ∈ L.map f → ∃ v ∈ L, f v = r := by
    intro L f h
    induction L with
    | nil => exact nomatch h
    | cons x xs ih =>
      cases h with
      | head => exact ⟨x, List.Mem.head _, rfl⟩
      | tail _ htl => obtain ⟨v, hv1, hv2⟩ := ih htl; exact ⟨v, List.Mem.tail _ hv1, hv2⟩
  obtain ⟨v, hv1, hv2⟩ := hmem _ _ hr
  rw [← hv2]; exact hv v hv1

theorem checkEtaAllLoop_sound (cid : Nat) (ws : List (Nat × Nat)) :
    ∀ (n : Nat), checkEtaAllLoop cid ws n = true →
    ∀ mask < n, isSoValidMask cid mask = true →
    ∃ w, checkOneEtaWitness cid mask w = true
  | 0, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, h, mask, hm, hv => by
      unfold checkEtaAllLoop at h
      rw [Bool.and_eq_true] at h
      if hmn : mask = n then
        subst hmn
        have h1 := h.1
        rw [if_pos hv] at h1
        have hany : ∀ (l : List (Nat × Nat)),
            l.any (fun p => (p.1 == mask) && checkOneEtaWitness cid mask p.2) = true →
            ∃ w, checkOneEtaWitness cid mask w = true := by
          intro l ha
          induction l with
          | nil => exact Bool.noConfusion ha
          | cons x xs ih =>
            simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true] at ha
            rcases ha with ⟨_, hw⟩ | htl
            · exact ⟨x.2, hw⟩
            · exact ih htl
        exact hany ws h1
      else
        exact checkEtaAllLoop_sound cid ws n h.2 mask (by omega) hv

theorem idxInList_ge (v : Nat) : ∀ (l : List Nat) (k : Nat), k ≤ 99 → k ≤ idxInList l v k
  | [], _, hk => by unfold idxInList; omega
  | a :: as, k, hk => by
      unfold idxInList
      cases (a == v)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        if hk99 : k + 1 ≤ 99 then
          have := idxInList_ge v as (k + 1) hk99; omega
        else
          have hge99 : ∀ (m : List Nat) (j : Nat), 99 ≤ j → 99 ≤ idxInList m v j := by
            intro m
            induction m with
            | nil => intro j _; unfold idxInList; omega
            | cons b bs ihb =>
              intro j hj; unfold idxInList
              cases (b == v)
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihb (j + 1) (by omega)
              · simp only [↓reduceIte]; omega
          have := hge99 as (k + 1) (by omega); omega
      · simp

theorem idxInList_sound : ∀ (L : List Nat) (v idx : Nat),
    idx + L.length ≤ 99 → idxInList L v idx < idx + L.length →
    L.getD (idxInList L v idx - idx) 0 = v
  | [], _, idx, h99, h => by unfold idxInList at h; simp at h99 h; omega
  | x :: xs, v, idx, h99, h => by
      unfold idxInList at h ⊢
      cases hx : (x == v)
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have h99' : (idx + 1) + xs.length ≤ 99 := by simp at h99; omega
        have hlt : idxInList xs v (idx + 1) < (idx + 1) + xs.length := by simp at h; omega
        have hge : idx + 1 ≤ idxInList xs v (idx + 1) := idxInList_ge v xs (idx + 1) (by omega)
        have hih := idxInList_sound xs v (idx + 1) h99' hlt
        have hsub : idxInList xs v (idx + 1) - idx = (idxInList xs v (idx + 1) - (idx + 1)) + 1 := by omega
        rw [hsub, List.getD_cons_succ]; exact hih
      · simp only [hx, ↓reduceIte, Nat.sub_self]; exact beq_iff_eq.mp hx

/-- Choice-free pigeonhole on `List Nat`: if `L1.Nodup` and `L1 ⊆ L2`, then `L1.length ≤ L2.length`.
    PROVED (choice-free), axioms `[propext]`. -/
def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y == x then ys else y :: eraseNat x ys

theorem mem_eraseNat_of_ne {x y : Nat} (hne : y ≠ x) : ∀ {L : List Nat}, y ∈ L → y ∈ eraseNat x L
  | [], h => nomatch h
  | z :: zs, h => by
      unfold eraseNat
      cases hz : (z == x)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h with
        | head => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail _ (mem_eraseNat_of_ne hne htl)
      · simp only [↓reduceIte]
        have hzx : z = x := beq_iff_eq.mp hz
        cases h with
        | head => exact absurd hzx hne
        | tail _ htl => exact htl

theorem length_eraseNat_of_mem {x : Nat} : ∀ {L : List Nat}, x ∈ L → (eraseNat x L).length + 1 = L.length
  | [], h => nomatch h
  | z :: zs, h => by
      unfold eraseNat
      cases hz : (z == x)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        cases h with
        | head => exact absurd (beq_iff_eq.mpr rfl) (by rw [hz]; decide)
        | tail _ htl => have := length_eraseNat_of_mem htl; omega
      · simp only [↓reduceIte, List.length_cons]

theorem nodup_sub_len_le : ∀ (L1 L2 : List Nat), L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, L2, hnd, hsub => by
      have hx2 : x ∈ L2 := hsub x (List.Mem.head _)
      have hnd_x : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hsub' : ∀ y ∈ xs, y ∈ eraseNat x L2 := fun y hy =>
        mem_eraseNat_of_ne (fun e => hnd_x (by rw [← e]; exact hy)) (hsub y (List.Mem.tail _ hy))
      have ih := nodup_sub_len_le xs (eraseNat x L2) hnd_xs hsub'
      have hlen := length_eraseNat_of_mem hx2
      simp only [List.length_cons]; omega

theorem mem_map_cf {α β : Type} {f : α → β} {b : β} : ∀ {l : List α}, b ∈ l.map f → ∃ a ∈ l, f a = b
  | [], h => nomatch h
  | a :: as, h => by
      rw [List.map_cons] at h
      rcases List.mem_cons.mp h with e | e
      · exact ⟨a, List.Mem.head _, e.symm⟩
      · obtain ⟨c, hc, hc2⟩ := mem_map_cf e; exact ⟨c, List.Mem.tail _ hc, hc2⟩

/-- **Master Gluing Theorem (Gap 1 + Gap 2, end-to-end):**
    Every `flip84`-invariant Conway residual `X` with ANY `K`-edge (`∃ c : Fin 21, Q X (lo c) (hi c) = 2`)
    relabels via `W(B_7)` to a `flip84`-invariant Conway residual `X'` satisfying:
    - `Q X' 0 1 = 2` and `Sg X' 0 1 = 0`,
    - `A(X') = {z ∈ D₀₁ : Q X' 0 z = 1}` equals `canA9[(cases9Data[c9]).1]`, and
    - the sign vector `η(X')` on `A(X')` equals `(cases9Data[c9]).2`,
    for one of the exact 9 canonical cases `c9 : Fin 9` of `indep_cat_B/cases9.json`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem exists_canonical_case9 {X : Matrix 84 84} (hC : FlipConway X)
    (hK : ∃ c : Fin 21, Z2Quotient.Q X (lo c) (hi c) = 2) :
    ∃ (X' : Matrix 84 84) (c9 : Fin 9),
      FlipConway X' ∧
      Z2Quotient.Q X' o0 o1 = 2 ∧
      Z2Quotient.Sg X' o0 o1 = 0 ∧
      (∀ i : Fin 20, Z2Quotient.Q X' o0 ⟨22 + i.val, (Nat.add_lt_add_left i.isLt 22 : 22 + i.val < 22 + 20)⟩ = 1 ↔
        (22 + i.val) ∈ canA9.getD (cases9Data.getD c9.val (0, [])).1 []) ∧
      ((canA9.getD (cases9Data.getD c9.val (0, [])).1 []).map
        (fun o => if h : o < 42 then Z2Quotient.Sg X' o0 ⟨o, h⟩ else 0) =
        (cases9Data.getD c9.val (0, [])).2) := by
  obtain ⟨X1, hC1, hK1, _⟩ := WLOG_K_edge_to_01 hC hK
  clear hK
  obtain ⟨X2, cid, hC2, hK2, hA2⟩ := exists_canA9 hC1 hK1
  have hQ2 := quotient_forward hC2.1 hC2.2
  have hwf := canA9_wf cid
  let A := canA9.getD cid.val []
  let mask := mkEtaMask (Z2Quotient.Sg X2) A
  have hmask_lt : mask < 1024 := mkEtaMask_lt (Z2Quotient.Sg X2) A hwf.1
  have hso_valid : isSoValidMask cid.val mask = true := isSoValidMask_of_canA9 hC2 hK2 cid hA2
  have hpos := countSoEtas_pos_of_valid cid mask hmask_lt hso_valid
  have hlive : cid.val = 2 ∨ cid.val = 3 ∨ cid.val = 5 ∨ cid.val = 7 := by
    have hlt9 : cid.val < 9 := cid.isLt
    match hcv : cid.val with
    | 0 => rw [hcv] at hpos; have hd : countSoEtas (canA9.getD 0 []) = 0 := canA_so_0_dead; omega
    | 1 => rw [hcv] at hpos; have hd : countSoEtas (canA9.getD 1 []) = 0 := canA_so_1_dead; omega
    | 2 => exact Or.inl rfl
    | 3 => exact Or.inr (Or.inl rfl)
    | 4 => rw [hcv] at hpos; have hd : countSoEtas (canA9.getD 4 []) = 0 := canA_so_4_dead; omega
    | 5 => exact Or.inr (Or.inr (Or.inl rfl))
    | 6 => rw [hcv] at hpos; have hd : countSoEtas (canA9.getD 6 []) = 0 := canA_so_6_dead; omega
    | 7 => exact Or.inr (Or.inr (Or.inr rfl))
    | 8 => rw [hcv] at hpos; have hd : countSoEtas (canA9.getD 8 []) = 0 := canA_so_8_dead; omega
    | n + 9 => omega
  have hw_ex : ∃ w, checkOneEtaWitness cid.val mask w = true := by
    rcases hlive with hc | hc | hc | hc
    · rw [hc] at hso_valid ⊢; exact checkEtaAllLoop_sound 2 witnessEta2 1024 eta_ok_2 mask hmask_lt hso_valid
    · rw [hc] at hso_valid ⊢; exact checkEtaAllLoop_sound 3 witnessEta3 1024 eta_ok_3 mask hmask_lt hso_valid
    · rw [hc] at hso_valid ⊢; exact checkEtaAllLoop_sound 5 witnessEta5 1024 eta_ok_5 mask hmask_lt hso_valid
    · rw [hc] at hso_valid ⊢; exact checkEtaAllLoop_sound 7 witnessEta7 1024 eta_ok_7 mask hmask_lt hso_valid
  obtain ⟨w, hw⟩ := hw_ex
  unfold checkOneEtaWitness at hw
  dsimp only at hw
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨hc9_lt, hp_lt⟩, htarget_cid⟩, hall_pos⟩ := hw
  have hc9_lt' : w % 16 < 9 := of_decide_eq_true hc9_lt
  have hp_lt' : w / 16 / 2 / 32 < 120 := of_decide_eq_true hp_lt
  have htarget_cid' : (cases9Data.getD (w % 16) (99, [])).1 = cid.val := beq_iff_eq.mp htarget_cid
  have htarget_eq : cases9Data.getD (w % 16) (99, []) = cases9Data.getD (w % 16) (0, []) := by
    have hlen9 : (cases9Data).length = 9 := by decide
    rw [getD_eq_getElem_cf _ _ _ (by omega), getD_eq_getElem_cf _ _ _ (by omega)]
  rw [htarget_eq] at htarget_cid' hall_pos
  let c9 : Fin 9 := ⟨w % 16, hc9_lt'⟩
  let flip01 := (w / 16) % 2
  let f_mask := (w / 16 / 2) % 32
  let p_idx := w / 16 / 2 / 32
  let π := piOf p_idx f_mask flip01 flip01
  have hl := piOf_left p_idx f_mask flip01 flip01 hp_lt'
  have hr := piOf_right p_idx f_mask flip01 flip01 hp_lt'
  have htw := piOf_tw p_idx f_mask flip01 flip01
  have hinj : Function.Injective π := fun a b e => by
    have h1 := congrArg (piOfInv p_idx f_mask flip01 flip01) e
    dsimp only [π] at h1; rw [hl a, hl b] at h1; exact h1
  let X' := pullX X2 (rhoP π)
  have hC' : FlipConway X' := r02_relabel_preserves hl hr htw hC2
  have h01 := (actOrb_piOf_01 p_idx f_mask flip01 flip01).1 rfl
  have hK' : Z2Quotient.Q X' o0 o1 = 2 := by
    rw [Q_pullX hinj htw hC2.2 o0 o1, h01.1, h01.2]; exact hK2
  have hS01' : Z2Quotient.Sg X' o0 o1 = 0 :=
    S_eq_zero_of_Q_ne_one (quotient_forward hC'.1 hC'.2) o0 o1 (by omega)
  have hpos_all := List.all_eq_true.mp hall_pos
  have hA_stab : ∀ (o : Nat) (ho : o ∈ A), (actOrb π ⟨o, (hwf.2.2 o ho).2⟩).val ∈ A := by
    intro o ho
    have hex_pos : ∃ pos : Fin 10, A.getD pos.val 0 = o := by
      have h : ∀ (l : List Nat), o ∈ l → ∃ k < l.length, l.getD k 0 = o := by
        intro l hm
        induction l with
        | nil => exact nomatch hm
        | cons x xs ih =>
          cases hm with
          | head => exact ⟨0, by rw [List.length_cons]; omega, rfl⟩
          | tail _ htl => obtain ⟨k, hk, heq⟩ := ih htl; exact ⟨k + 1, by rw [List.length_cons]; omega, heq⟩
      obtain ⟨k, hk, heq⟩ := h A ho
      exact ⟨⟨k, by rw [hwf.1] at hk; exact hk⟩, heq⟩
    obtain ⟨pos, hpos_eq⟩ := hex_pos
    have hp_ok := hpos_all pos (List.mem_finRange pos)
    have hob := hwf.2.2 o ho
    rw [hpos_eq, dif_pos hob.2, Bool.and_eq_true] at hp_ok
    have hj_lt : idxInList A (actOrb π ⟨o, hob.2⟩).val 0 < 10 := of_decide_eq_true hp_ok.1
    have hj_eq := idxInList_sound A (actOrb π ⟨o, hob.2⟩).val 0 (by rw [hwf.1]; decide) (by rw [hwf.1]; omega)
    rw [Nat.sub_zero] at hj_eq
    have hj_len : idxInList A (actOrb π ⟨o, hob.2⟩).val 0 < A.length := by rw [hwf.1]; exact hj_lt
    rw [← hj_eq, getD_eq_getElem_cf _ _ _ hj_len]
    exact List.getElem_mem hj_len
  have hA' : ∀ i : Fin 20, Z2Quotient.Q X' o0 ⟨22 + i.val, by omega⟩ = 1 ↔ (22 + i.val) ∈ A := by
    have hact_inj : ∀ i1 i2 : Fin 20,
        (actOrb π ⟨22 + i1.val, by omega⟩).val = (actOrb π ⟨22 + i2.val, by omega⟩).val → i1 = i2 := by
      intro i1 i2 heq
      rw [actOrb_piOf_D01 p_idx f_mask flip01 flip01 hp_lt' i1,
          actOrb_piOf_D01 p_idx f_mask flip01 flip01 hp_lt' i2] at heq
      exact fastActOrb_inj p_idx f_mask hp_lt' i1 i2 (by omega)
    have hD01_img : ∀ i : Fin 20, 22 ≤ (actOrb π ⟨22 + i.val, by omega⟩).val := by
      intro i; rw [actOrb_piOf_D01 p_idx f_mask flip01 flip01 hp_lt' i]; omega
    have hA_iff_img : ∀ i : Fin 20, (actOrb π ⟨22 + i.val, by omega⟩).val ∈ A ↔ (22 + i.val) ∈ A := by
      intro i
      constructor
      · intro himg
        if hmem_i : (22 + i.val) ∈ A then exact hmem_i
        else
          exfalso
          have hsub : ∀ x ∈ ((22 + i.val) :: A).map (fun o => if h : o < 42 then (actOrb π ⟨o, h⟩).val else 0), x ∈ A := by
            intro x hx
            have hmem_map : ∀ (L : List Nat) (f : Nat → Nat), x ∈ L.map f → ∃ y ∈ L, f y = x := by
              intro L f h
              induction L with
              | nil => exact nomatch h
              | cons y ys ih =>
                cases h with
                | head => exact ⟨y, List.Mem.head _, rfl⟩
                | tail _ htl => obtain ⟨z, hz1, hz2⟩ := ih htl; exact ⟨z, List.Mem.tail _ hz1, hz2⟩
            obtain ⟨y, hy1, hy2⟩ := hmem_map _ _ hx
            cases hy1 with
            | head => rw [← hy2, dif_pos (by omega)]; exact himg
            | tail _ htl =>
              have hyb := hwf.2.2 y htl
              rw [← hy2, dif_pos hyb.2]; exact hA_stab y htl
          have hnd_src : ((22 + i.val) :: A).Nodup := List.nodup_cons.mpr ⟨hmem_i, hwf.2.1⟩
          have hnd_img : (((22 + i.val) :: A).map (fun o => if h : o < 42 then (actOrb π ⟨o, h⟩).val else 0)).Nodup := by
            have hinj_on : ∀ a b, a ∈ (22 + i.val) :: A → b ∈ (22 + i.val) :: A →
                (if h : a < 42 then (actOrb π ⟨a, h⟩).val else 0) =
                (if h : b < 42 then (actOrb π ⟨b, h⟩).val else 0) → a = b := by
              intro a b ha hb heq
              have hab : 22 ≤ a ∧ a < 42 := by
                cases ha with | head => exact ⟨by omega, by omega⟩ | tail _ h => exact hwf.2.2 a h
              have hbb : 22 ≤ b ∧ b < 42 := by
                cases hb with | head => exact ⟨by omega, by omega⟩ | tail _ h => exact hwf.2.2 b h
              rw [dif_pos hab.2, dif_pos hbb.2] at heq
              have hfa : (⟨22 + (a - 22), by omega⟩ : Fin 42) = ⟨a, hab.2⟩ := Fin.ext (by dsimp only; omega)
              have hfb : (⟨22 + (b - 22), by omega⟩ : Fin 42) = ⟨b, hbb.2⟩ := Fin.ext (by dsimp only; omega)
              rw [← hfa, ← hfb] at heq
              have hi := hact_inj ⟨a - 22, by omega⟩ ⟨b - 22, by omega⟩ heq
              have hiv := congrArg Fin.val hi; dsimp only at hiv; omega
            have hmap_nd : ∀ (L : List Nat) (f : Nat → Nat), L.Nodup →
                (∀ a b, a ∈ L → b ∈ L → f a = f b → a = b) → (L.map f).Nodup := by
              intro L f hnd hfi
              induction L with
              | nil => exact List.nodup_nil
              | cons x xs ih =>
                rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, ih (List.nodup_cons.mp hnd).2 (fun a b ha hb => hfi a b (List.Mem.tail _ ha) (List.Mem.tail _ hb))⟩
                obtain ⟨y, hy1, hy2⟩ := mem_map_cf hm
                have hyx := hfi y x (List.Mem.tail _ hy1) (List.Mem.head _) hy2
                exact (List.nodup_cons.mp hnd).1 (hyx ▸ hy1)
            exact hmap_nd _ _ hnd_src hinj_on
          have hle11 := nodup_sub_len_le _ A hnd_img hsub
          rw [List.length_map, List.length_cons, hwf.1] at hle11
          exact absurd hle11 (by decide)
      · intro hmem_i; exact hA_stab (22 + i.val) hmem_i
    intro i
    rw [Q_pullX hinj htw hC2.2 o0 ⟨22 + i.val, by omega⟩, h01.1]
    have h22 := hD01_img i
    have hlt42 : (actOrb π ⟨22 + i.val, by omega⟩).val < 42 := (actOrb π ⟨22 + i.val, by omega⟩).isLt
    have hq_iff := hA2 ⟨(actOrb π ⟨22 + i.val, by omega⟩).val - 22, by omega⟩
    have heq_f : (⟨22 + ((actOrb π ⟨22 + i.val, by omega⟩).val - 22), by omega⟩ : Fin 42) =
        actOrb π ⟨22 + i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq_f, show 22 + ((actOrb π ⟨22 + i.val, by omega⟩).val - 22) = (actOrb π ⟨22 + i.val, by omega⟩).val by omega] at hq_iff
    rw [hq_iff]
    exact hA_iff_img i
  refine ⟨X', c9, hC', hK', hS01', ?_, ?_⟩
  · rw [htarget_cid']; exact hA'
  · rw [htarget_cid']
    have htgt_len : (cases9Data.getD c9.val (0, [])).2.length = 10 := by
      have h : ∀ c : Fin 9, (cases9Data.getD c.val (0, [])).2.length = 10 := by decide +kernel
      exact h c9
    apply List.ext_getElem
    · rw [List.length_map, hwf.1, htgt_len]
    · intro pos hp1 hp2
      rw [List.getElem_map]
      have hp10 : pos < 10 := by rw [htgt_len] at hp2; exact hp2
      have hp_ok := hpos_all ⟨pos, hp10⟩ (List.mem_finRange ⟨pos, hp10⟩)
      have hgetA : A.getD pos 0 = A[pos]'(by rw [hwf.1]; exact hp10) :=
        getD_eq_getElem_cf A 0 pos (by rw [hwf.1]; exact hp10)
      have hob := hwf.2.2 (A[pos]'(by rw [hwf.1]; exact hp10)) (List.getElem_mem _)
      rw [hgetA, dif_pos hob.2, Bool.and_eq_true] at hp_ok
      let j_idx := idxInList A (actOrb π ⟨A[pos]'(by rw [hwf.1]; exact hp10), hob.2⟩).val 0
      have hj_lt : j_idx < 10 := of_decide_eq_true hp_ok.1
      have hj_len : j_idx < A.length := by rw [hwf.1]; exact hj_lt
      have hj_eq : A.getD j_idx 0 = (actOrb π ⟨A[pos]'(by rw [hwf.1]; exact hp10), hob.2⟩).val := by
        have h := idxInList_sound A (actOrb π ⟨A[pos]'(by rw [hwf.1]; exact hp10), hob.2⟩).val 0
          (by rw [Nat.zero_add, hwf.1]; decide) (by rw [Nat.zero_add]; exact hj_len)
        rw [Nat.sub_zero] at h; exact h
      have hj_mem : A.getD j_idx 0 ∈ A := by
        rw [getD_eq_getElem_cf A 0 j_idx hj_len]
        exact List.getElem_mem hj_len
      have hj_b := hwf.2.2 _ hj_mem
      have hj_q1 : Z2Quotient.Q X2 o0 ⟨A.getD j_idx 0, hj_b.2⟩ = 1 := by
        have h := (hA2 ⟨A.getD j_idx 0 - 22, by omega⟩).mpr (by
          rw [show 22 + (A.getD j_idx 0 - 22) = A.getD j_idx 0 by omega]; exact hj_mem)
        have hfeq : (⟨22 + (A.getD j_idx 0 - 22), by omega⟩ : Fin 42) = ⟨A.getD j_idx 0, hj_b.2⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfeq] at h; exact h
      have hj_ne0 := (hQ2.2.2.2.2.2.2.2.2.2.2 o0 _).mp hj_q1
      have hj_pm : Z2Quotient.Sg X2 o0 ⟨A.getD j_idx 0, hj_b.2⟩ = 1 ∨
                   Z2Quotient.Sg X2 o0 ⟨A.getD j_idx 0, hj_b.2⟩ = -1 := by
        rcases hQ2.2.2.2.2.2.2.1 o0 _ with e | e | e
        · exact Or.inr e
        · exact absurd e hj_ne0
        · exact Or.inl e
      have heta_val := etaValOfMask_mkEtaMask (Z2Quotient.Sg X2) A hwf.1 ⟨j_idx, hj_lt⟩ hj_b.2 hj_pm
      have hfin_eq : (⟨A.getD j_idx 0, hj_b.2⟩ : Fin 42) =
          actOrb π ⟨A[pos]'(by rw [hwf.1]; exact hp10), hob.2⟩ := Fin.ext hj_eq
      rw [hfin_eq] at heta_val
      have hsg_eq := beq_iff_eq.mp hp_ok.2
      change actSgn π o0 * actSgn π ⟨A[pos]'(by rw [hwf.1]; exact hp10), hob.2⟩ *
          etaValOfMask mask j_idx = (cases9Data.getD c9.val (0, [])).2.getD pos 0 at hsg_eq
      rw [heta_val] at hsg_eq
      rw [dif_pos hob.2, Sg_pullX hinj htw hC2.2 o0 ⟨A[pos]'(by rw [hwf.1]; exact hp10), hob.2⟩, h01.1]
      rw [getD_eq_getElem_cf _ _ _ hp2] at hsg_eq
      exact hsg_eq

#print axioms getD_eq_getElem_cf
#print axioms E_D01_eq_base5
#print axioms finRange42_split
#print axioms sumFin_D01_eq_20
#print axioms degFrom_eq_sum20
#print axioms maskOf20_bit
#print axioms pair5Base_inj
#print axioms base5UV_inj
#print axioms fastActOrb_inj
#print axioms imageMask_bit
#print axioms exists_canA9
#print axioms mkEtaMask_lt
#print axioms etaValOfMask_mkEtaMask
#print axioms rowSum_mkEta
#print axioms mkEtaMask_bit
#print axioms compl20_bit
#print axioms bit_iff
#print axioms canA9_wf
#print axioms isSoValidMask_of_canA9
#print axioms countSoEtas_pos_of_valid
#print axioms checkEtaAllLoop_sound
#print axioms idxInList_sound
#print axioms nodup_sub_len_le
#print axioms exists_canonical_case9

end Z2KNonEmptyGlue
end Matrix99
