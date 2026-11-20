/-
  Conway/Z2CnfQuotient.lean

  42-Orbit Even Quotient CNF Encoding and Soundness Bridge.

  Formalizes the translation of the 42-orbit Even Quotient identities from
  `QuotientSystem Q S` (Conway/Z2Quotient.lean) into CNF clauses and proves
  the constructive kernel soundness bridge:
    `QuotientSystem Q S → Satisfiable cnfEvenQuotient.2`
  connecting external DRAT refutations of the quotient CNF or its cubes to
  `GrandClassification.NoInvolutionOneFixed` (hZ2).

  Status: PROVED (choice-free); axioms strictly subset of [propext, Quot.sound].
  Zero sorry, zero sorryAx, zero Classical.choice.
-/
import Conway.Z2Quotient
import Conway.Z3FpfCNFIneq
import Conway.GrandClassification
import Conway.CnfCube
import Conway.OrbitQuotient
import Conway.Z2QuotientMate

namespace Matrix99
open Z2Quotient ConwayCNF ConwayOrbit Z2QuotientMate
open Matrix99.Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_split sumFin_le
  sumFin_elem_le)

namespace Z2CnfQuotient

/-! ## Canonical 861 Pair Indexing -/

def pairIdx (a b : Fin 42) : Nat :=
  if a.val < b.val then a.val * (83 - a.val) / 2 + (b.val - a.val - 1)
  else if b.val < a.val then b.val * (83 - b.val) / 2 + (a.val - b.val - 1)
  else 0

def unpairA_aux (k : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 =>
    if (a + 1) * (82 - a) / 2 ≤ k then a + 1
    else unpairA_aux k a

def unpairA (k : Nat) : Nat := unpairA_aux k 41

def unpairB (k : Nat) : Nat :=
  k - (unpairA k) * (83 - unpairA k) / 2 + (unpairA k) + 1

def pairCheck (a b : Fin 42) : Bool :=
  if a.val < b.val then
    let k := pairIdx a b
    unpairA k == a.val && unpairB k == b.val
  else true

theorem pair_check : (List.finRange 42).all (fun a =>
    (List.finRange 42).all (fun b => pairCheck a b)) = true := by
  decide +kernel

theorem unpair_pair {a b : Fin 42} (hab : a.val < b.val) :
    unpairA (pairIdx a b) = a.val ∧ unpairB (pairIdx a b) = b.val := by
  have hall := (List.all_eq_true.mp pair_check) a (List.mem_finRange a)
  have hb := (List.all_eq_true.mp hall) b (List.mem_finRange b)
  unfold pairCheck at hb
  rw [if_pos hab] at hb
  have hand := Bool.and_eq_true _ _ |>.mp hb
  exact ⟨beq_iff_eq.mp hand.1, beq_iff_eq.mp hand.2⟩

def idxOfW (a b w : Nat) : Nat :=
  if w < a then w
  else if w < b then w - 1
  else w - 2

def wOfIdx (a b wIdx : Nat) : Nat :=
  if wIdx < a then wIdx
  else if wIdx < b - 1 then wIdx + 1
  else wIdx + 2

theorem idxOfW_lt (a b w : Nat) (hab : a < b) (hb42 : b < 42) (hw42 : w < 42) (_hwa : w ≠ a) (_hwb : w ≠ b) :
    idxOfW a b w < 40 := by
  unfold idxOfW; split <;> (try split) <;> omega

theorem wOfIdx_idxOfW (a b w : Nat) (hab : a < b) (hwa : w ≠ a) (hwb : w ≠ b) :
    wOfIdx a b (idxOfW a b w) = w := by
  unfold idxOfW wOfIdx
  if h1 : w < a then
    rw [if_pos h1, if_pos h1]
  else
    rw [if_neg h1]
    if h2 : w < b then
      have hwa' : a < w := by omega
      have hle : ¬ (w - 1 < a) := by omega
      have hlt : w - 1 < b - 1 := by omega
      rw [if_pos h2, if_neg hle, if_pos hlt]
      omega
    else
      have hwb' : b < w := by omega
      have h1' : ¬ (w - 2 < a) := by omega
      have h2' : ¬ (w - 2 < b - 1) := by omega
      rw [if_neg h2, if_neg h1', if_neg h2']
      omega

theorem q_val_eq (n : Nat) (hn : n ≤ 2) :
    2 * (if n == 2 then 1 else 0) + (if n == 1 then 1 else 0) = n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

theorem q_prod_eq (x y : Nat) (hx : x ≤ 2) (hy : y ≤ 2) (hne : ¬ (x = 2 ∧ y = 2)) :
    (if x == 1 && y == 1 then 1 else 0) +
    2 * (if x == 2 && y == 1 then 1 else 0) +
    2 * (if x == 1 && y == 2 then 1 else 0) = x * y := by
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
    first | rfl | exfalso; exact hne ⟨rfl, rfl⟩

theorem Q_two_unique_of_QS {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) (o : Fin 42) :
    ∃ w, Q o w = 2 ∧ ∀ w', Q o w' = 2 → w' = w := by
  have hrow := hQ.2.2.2.1 o
  have hle := hQ.1
  have hsymm := hQ.2.2.1
  have hdiag := hQ.2.1
  have hu := hQ.2.2.2.2.1 o o
  have hm := Mq_diag o
  have hsq_row : sumFin (fun w => Q o w * Q o w) = 14 := by
    have heq : sumFin (fun w => Q o w * Q w o) = sumFin (fun w => Q o w * Q o w) :=
      sumFin_congr (fun w => by rw [hsymm w o])
    rw [heq, hdiag o, hm, if_pos rfl] at hu
    omega
  have e : sumFin (fun w => Q o w * Q o w) =
      sumFin (fun w => Q o w) + 2 * sumFin (fun w => if Q o w = 2 then 1 else 0) := by
    rw [← sumFin_mul_left, ← sumFin_add]
    exact sumFin_congr (fun w => sq_of_le_two _ (hle o w))
  have hc : sumFin (fun w => if Q o w = 2 then 1 else 0) = 1 := by omega
  have hex : ∃ w, Q o w = 2 := by
    if h : ∃ w, Q o w = 2 then exact h
    else
      exfalso
      have hz : sumFin (fun w => if Q o w = 2 then 1 else 0) =
          sumFin (fun _ : Fin 42 => 0) :=
        sumFin_congr (fun w => if_neg (fun e => h ⟨w, e⟩))
      have h0 : sumFin (fun _ : Fin 42 => 0) = 0 := by decide
      omega
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, hw, fun w' hw' => ?_⟩
  if hne : w' = w then exact hne
  else
    exfalso
    have := two_le_sum (fun j => if Q o j = 2 then 1 else 0) w' w hne
    rw [if_pos hw', if_pos hw] at this
    omega

def pairIdxLtCheck (a b : Fin 42) : Bool := pairIdx a b < 861

theorem pairIdx_lt_check : (List.finRange 42).all (fun a =>
    (List.finRange 42).all (fun b => pairIdxLtCheck a b)) = true := by
  decide +kernel

theorem pairIdx_lt (a b : Fin 42) : pairIdx a b < 861 := by
  have hall := (List.all_eq_true.mp pairIdx_lt_check) a (List.mem_finRange a)
  have hb := (List.all_eq_true.mp hall) b (List.mem_finRange b)
  unfold pairIdxLtCheck at hb
  exact of_decide_eq_true hb

theorem pairIdx_symm (a b : Fin 42) : pairIdx a b = pairIdx b a := by
  unfold pairIdx
  if h1 : a.val < b.val then
    have h2 : ¬ (b.val < a.val) := by omega
    rw [if_pos h1, if_neg h2, if_pos h1]
  else if h2 : b.val < a.val then
    have h1' : ¬ (a.val < b.val) := by omega
    rw [if_neg h1', if_pos h2, if_pos h2]
  else
    have heq : a.val = b.val := by omega
    rw [if_neg h1, if_neg h2, if_neg (show ¬ (b.val < a.val) by omega),
        if_neg (show ¬ (a.val < b.val) by omega)]

def pvar (a b : Fin 42) : Nat := 2 * pairIdx a b + 1
def bvar (a b : Fin 42) : Nat := 2 * pairIdx a b + 2
def Pl (a b : Fin 42) : Lit := (pvar a b : Int)
def Bl (a b : Fin 42) : Lit := (bvar a b : Int)

theorem pvar_pos (a b : Fin 42) : 0 < pvar a b := by unfold pvar; omega
theorem bvar_pos (a b : Fin 42) : 0 < bvar a b := by unfold bvar; omega
theorem pvar_lt (a b : Fin 42) : pvar a b < 1723 := by
  have := pairIdx_lt a b; unfold pvar; omega
theorem bvar_lt (a b : Fin 42) : bvar a b < 1723 := by
  have := pairIdx_lt a b; unfold bvar; omega

theorem pvar_symm (a b : Fin 42) : pvar a b = pvar b a := by
  unfold pvar; rw [pairIdx_symm]
theorem bvar_symm (a b : Fin 42) : bvar a b = bvar b a := by
  unfold bvar; rw [pairIdx_symm]
theorem Pl_symm (a b : Fin 42) : Pl a b = Pl b a := by
  unfold Pl; rw [pvar_symm]
theorem Bl_symm (a b : Fin 42) : Bl a b = Bl b a := by
  unfold Bl; rw [bvar_symm]

def andvar (t : Nat) (a b w : Fin 42) : Nat :=
  1723 + (pairIdx a b) * 120 + t * 40 + idxOfW a.val b.val w.val

def alBB (a b w : Fin 42) : Lit := (andvar 0 a b w : Int)
def alPB (a b w : Fin 42) : Lit := (andvar 1 a b w : Int)
def alBP (a b w : Fin 42) : Lit := (andvar 2 a b w : Int)

def baseVars : Nat := 105043

theorem andvar_pos (t : Nat) (a b w : Fin 42) : 0 < andvar t a b w := by
  unfold andvar; omega

theorem andvar_lt (t : Nat) (a b w : Fin 42) (ht : t < 3) (hab : a.val < b.val)
    (hwa : w ≠ a) (hwb : w ≠ b) : andvar t a b w < baseVars := by
  have hp := pairIdx_lt a b
  have hw := idxOfW_lt a.val b.val w.val hab b.isLt w.isLt (fun e => hwa (Fin.ext e)) (fun e => hwb (Fin.ext e))
  unfold andvar baseVars; omega

def fin42 (n : Nat) : Fin 42 := ⟨n % 42, Nat.mod_lt _ (by decide)⟩

theorem fin42_eq (n : Nat) (a : Fin 42) (h : n % 42 = a.val) : fin42 n = a := Fin.ext h

theorem fin42_val (a : Fin 42) : fin42 a.val = a := by
  apply fin42_eq; exact Nat.mod_eq_of_lt a.isLt

def baseAssign (Q : Fin 42 → Fin 42 → Nat) (v : Nat) : Bool :=
  if v = 0 then false
  else if v < 1723 then
    let k := (v - 1) / 2
    let a := fin42 (unpairA k)
    let b := fin42 (unpairB k)
    if (v - 1) % 2 = 0 then Q a b == 2
    else Q a b == 1
  else if v < 105043 then
    let d := v - 1723
    let k := d / 120
    let t := (d % 120) / 40
    let wIdx := d % 40
    let a := fin42 (unpairA k)
    let b := fin42 (unpairB k)
    let w := fin42 (wOfIdx a.val b.val wIdx)
    if t = 0 then (Q a w == 1 && Q w b == 1)
    else if t = 1 then (Q a w == 2 && Q w b == 1)
    else (Q a w == 1 && Q w b == 2)
  else false

section EvalLemmas
variable {Q : Fin 42 → Fin 42 → Nat}

theorem base_Pl_lt {a b : Fin 42} (hab : a.val < b.val) :
    baseAssign Q (pvar a b) = (Q a b == 2) := by
  unfold baseAssign
  have hp_pos := pvar_pos a b
  have hp_lt := pvar_lt a b
  rw [if_neg (by omega), if_pos hp_lt]
  have hk : (pvar a b - 1) / 2 = pairIdx a b := by unfold pvar; omega
  have hr : (pvar a b - 1) % 2 = 0 := by unfold pvar; omega
  rw [hk, hr, if_pos rfl]
  obtain ⟨ha, hb⟩ := unpair_pair hab
  rw [ha, hb, fin42_val a, fin42_val b]

theorem base_Bl_lt {a b : Fin 42} (hab : a.val < b.val) :
    baseAssign Q (bvar a b) = (Q a b == 1) := by
  unfold baseAssign
  have hb_pos := bvar_pos a b
  have hb_lt := bvar_lt a b
  rw [if_neg (by omega), if_pos hb_lt]
  have hk : (bvar a b - 1) / 2 = pairIdx a b := by unfold bvar; omega
  have hr : (bvar a b - 1) % 2 = 1 := by unfold bvar; omega
  rw [hk, hr, if_neg (by decide)]
  obtain ⟨ha, hb⟩ := unpair_pair hab
  rw [ha, hb, fin42_val a, fin42_val b]

theorem ev_Pl (hQsymm : ∀ o w, Q o w = Q w o) {a b : Fin 42} (hab : a ≠ b) :
    evalLit (baseAssign Q) (Pl a b) = (Q a b == 2) := by
  unfold Pl
  rw [evalLit_pos _ _ (pvar_pos a b)]
  if hlt : a.val < b.val then
    exact base_Pl_lt hlt
  else
    have hgt : b.val < a.val := by
      have : a.val ≠ b.val := fun e => hab (Fin.ext e)
      omega
    rw [pvar_symm, base_Pl_lt hgt, hQsymm b a]

theorem ev_Bl (hQsymm : ∀ o w, Q o w = Q w o) {a b : Fin 42} (hab : a ≠ b) :
    evalLit (baseAssign Q) (Bl a b) = (Q a b == 1) := by
  unfold Bl
  rw [evalLit_pos _ _ (bvar_pos a b)]
  if hlt : a.val < b.val then
    exact base_Bl_lt hlt
  else
    have hgt : b.val < a.val := by
      have : a.val ≠ b.val := fun e => hab (Fin.ext e)
      omega
    rw [bvar_symm, base_Bl_lt hgt, hQsymm b a]

theorem ev_alBB {a b w : Fin 42} (hab : a.val < b.val) (hwa : w ≠ a) (hwb : w ≠ b) :
    evalLit (baseAssign Q) (alBB a b w) = (Q a w == 1 && Q w b == 1) := by
  unfold alBB
  rw [evalLit_pos _ _ (andvar_pos 0 a b w)]
  unfold baseAssign
  have hpos := andvar_pos 0 a b w
  have hlt := andvar_lt 0 a b w (by decide) hab hwa hwb
  unfold baseVars at hlt
  have hge : ¬ (andvar 0 a b w < 1723) := by unfold andvar; omega
  rw [if_neg (by omega), if_neg hge, if_pos hlt]
  have hw_lt := idxOfW_lt a.val b.val w.val hab b.isLt w.isLt (fun e => hwa (Fin.ext e)) (fun e => hwb (Fin.ext e))
  have hd : andvar 0 a b w - 1723 = (pairIdx a b) * 120 + idxOfW a.val b.val w.val := by
    unfold andvar; omega
  have hk : (andvar 0 a b w - 1723) / 120 = pairIdx a b := by rw [hd]; omega
  have ht : ((andvar 0 a b w - 1723) % 120) / 40 = 0 := by rw [hd]; omega
  have hwIdx : (andvar 0 a b w - 1723) % 40 = idxOfW a.val b.val w.val := by rw [hd]; omega
  dsimp only
  rw [hk, ht, hwIdx, if_pos rfl]
  obtain ⟨ha, hb⟩ := unpair_pair hab
  rw [ha, hb, fin42_val a, fin42_val b]
  have hwinv := wOfIdx_idxOfW a.val b.val w.val hab (fun e => hwa (Fin.ext e)) (fun e => hwb (Fin.ext e))
  rw [hwinv, fin42_val w]

theorem ev_alPB {a b w : Fin 42} (hab : a.val < b.val) (hwa : w ≠ a) (hwb : w ≠ b) :
    evalLit (baseAssign Q) (alPB a b w) = (Q a w == 2 && Q w b == 1) := by
  unfold alPB
  rw [evalLit_pos _ _ (andvar_pos 1 a b w)]
  unfold baseAssign
  have hpos := andvar_pos 1 a b w
  have hlt := andvar_lt 1 a b w (by decide) hab hwa hwb
  unfold baseVars at hlt
  have hge : ¬ (andvar 1 a b w < 1723) := by unfold andvar; omega
  rw [if_neg (by omega), if_neg hge, if_pos hlt]
  have hw_lt := idxOfW_lt a.val b.val w.val hab b.isLt w.isLt (fun e => hwa (Fin.ext e)) (fun e => hwb (Fin.ext e))
  have hd : andvar 1 a b w - 1723 = (pairIdx a b) * 120 + 40 + idxOfW a.val b.val w.val := by
    unfold andvar; omega
  have hk : (andvar 1 a b w - 1723) / 120 = pairIdx a b := by rw [hd]; omega
  have ht : ((andvar 1 a b w - 1723) % 120) / 40 = 1 := by rw [hd]; omega
  have hwIdx : (andvar 1 a b w - 1723) % 40 = idxOfW a.val b.val w.val := by rw [hd]; omega
  dsimp only
  rw [hk, ht, hwIdx, if_neg (by decide), if_pos rfl]
  obtain ⟨ha, hb⟩ := unpair_pair hab
  rw [ha, hb, fin42_val a, fin42_val b]
  have hwinv := wOfIdx_idxOfW a.val b.val w.val hab (fun e => hwa (Fin.ext e)) (fun e => hwb (Fin.ext e))
  rw [hwinv, fin42_val w]

theorem ev_alBP {a b w : Fin 42} (hab : a.val < b.val) (hwa : w ≠ a) (hwb : w ≠ b) :
    evalLit (baseAssign Q) (alBP a b w) = (Q a w == 1 && Q w b == 2) := by
  unfold alBP
  rw [evalLit_pos _ _ (andvar_pos 2 a b w)]
  unfold baseAssign
  have hpos := andvar_pos 2 a b w
  have hlt := andvar_lt 2 a b w (by decide) hab hwa hwb
  unfold baseVars at hlt
  have hge : ¬ (andvar 2 a b w < 1723) := by unfold andvar; omega
  rw [if_neg (by omega), if_neg hge, if_pos hlt]
  have hw_lt := idxOfW_lt a.val b.val w.val hab b.isLt w.isLt (fun e => hwa (Fin.ext e)) (fun e => hwb (Fin.ext e))
  have hd : andvar 2 a b w - 1723 = (pairIdx a b) * 120 + 80 + idxOfW a.val b.val w.val := by
    unfold andvar; omega
  have hk : (andvar 2 a b w - 1723) / 120 = pairIdx a b := by rw [hd]; omega
  have ht : ((andvar 2 a b w - 1723) % 120) / 40 = 2 := by rw [hd]; omega
  have hwIdx : (andvar 2 a b w - 1723) % 40 = idxOfW a.val b.val w.val := by rw [hd]; omega
  dsimp only
  rw [hk, ht, hwIdx, if_neg (by decide), if_neg (by decide)]
  obtain ⟨ha, hb⟩ := unpair_pair hab
  rw [ha, hb, fin42_val a, fin42_val b]
  have hwinv := wOfIdx_idxOfW a.val b.val w.val hab (fun e => hwa (Fin.ext e)) (fun e => hwb (Fin.ext e))
  rw [hwinv, fin42_val w]

end EvalLemmas

theorem countLits_map_eq_sum {α : Type} (τ : Nat → Bool) (l : List α) (f : α → Lit) :
    countLits τ (l.map f) = (l.map (fun x => litVal τ (f x))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, countLits_cons, List.map_cons, List.sum_cons, ih]

theorem countLits_flatMap_eq_sum {α : Type} (τ : Nat → Bool) (l : List α) (g : α → List Lit) :
    countLits τ (l.flatMap g) = (l.map (fun x => countLits τ (g x))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, countLits_append, List.map_cons, List.sum_cons, ih]

/-! ## Formula clauses -/

def pairClauses : CNF :=
  (List.finRange 42).flatMap fun a =>
    ((List.finRange 42).filter fun b => a.val < b.val).map fun b =>
      [-Pl a b, -Bl a b]

def rowAloClauses : CNF :=
  (List.finRange 42).map fun a =>
    ((List.finRange 42).filter (· ≠ a)).map fun w => Pl a w

def rowAmoClauses : CNF :=
  (List.finRange 42).flatMap fun a =>
    ((List.finRange 42).filter (fun w1 => w1 ≠ a)).flatMap fun w1 =>
      ((List.finRange 42).filter (fun w2 => w2 ≠ a ∧ w1.val < w2.val)).map fun w2 =>
        [-Pl a w1, -Pl a w2]

def W (a b : Fin 42) : List (Fin 42) :=
  (List.finRange 42).filter (fun w => w ≠ a && w ≠ b)

def andClauseBlock (a b w : Fin 42) : CNF :=
  [[-alBB a b w, Bl a w], [-alBB a b w, Bl w b], [alBB a b w, -Bl a w, -Bl w b],
   [-alPB a b w, Pl a w], [-alPB a b w, Bl w b], [alPB a b w, -Pl a w, -Bl w b],
   [-alBP a b w, Bl a w], [-alBP a b w, Pl w b], [alBP a b w, -Bl a w, -Pl w b]]

def andClauses : CNF :=
  (List.finRange 42).flatMap fun a =>
    ((List.finRange 42).filter fun b => a.val < b.val).flatMap fun b =>
      (W a b).flatMap fun w => andClauseBlock a b w

/-! ## Specifications for Sequential Counters -/

def degSpec (a : Fin 42) : Nat × List Lit :=
  (10, ((List.finRange 42).filter (· ≠ a)).map fun w => Bl a w)

def degSpecs : List (Nat × List Lit) :=
  (List.finRange 42).map degSpec

def ueSpec (a : Fin 42) (v : Fin 7) : Nat × List Lit :=
  (4 - 2 * E v a,
   ((List.finRange 42).filter (fun w => w ≠ a && E v w == 1)).flatMap fun w =>
     [Pl a w, Pl a w, Bl a w])

def ueSpecs : List (Nat × List Lit) :=
  (List.finRange 42).flatMap fun a =>
    (List.finRange 7).map fun v => ueSpec a v

def uSpec (a b : Fin 42) : Nat × List Lit :=
  (4 - Mq a b,
   (W a b).map (fun w => alBB a b w) ++
   (W a b).flatMap (fun w => [alPB a b w, alPB a b w]) ++
   (W a b).flatMap (fun w => [alBP a b w, alBP a b w]) ++
   [Pl a b, Pl a b, Bl a b])

def uSpecs : List (Nat × List Lit) :=
  (List.finRange 42).flatMap fun a =>
    ((List.finRange 42).filter fun b => a.val < b.val).map fun b => uSpec a b

def specs : List (Nat × List Lit) :=
  degSpecs ++ ueSpecs ++ uSpecs

def counterClauses : CNF :=
  (allocSpecs specs baseVars).flatMap fun sp => eqEncode sp.base sp.lits sp.b

def cnfEvenQuotient : Nat × CNF :=
  (baseVars - 1 + specAux specs,
   pairClauses ++ rowAloClauses ++ rowAmoClauses ++ andClauses ++ counterClauses)

/-! ## Literal validity for sequential counters -/

theorem Pl_natAbs (a b : Fin 42) : (Pl a b).natAbs < baseVars := by
  unfold Pl; rw [Int.natAbs_natCast]
  exact Nat.lt_trans (pvar_lt a b) (by unfold baseVars; omega)

theorem Bl_natAbs (a b : Fin 42) : (Bl a b).natAbs < baseVars := by
  unfold Bl; rw [Int.natAbs_natCast]
  exact Nat.lt_trans (bvar_lt a b) (by unfold baseVars; omega)

theorem Pl_ne_zero (a b : Fin 42) : Pl a b ≠ 0 := by
  unfold Pl; intro h
  have : pvar a b = 0 := Int.ofNat.inj h
  have := pvar_pos a b; omega

theorem Bl_ne_zero (a b : Fin 42) : Bl a b ≠ 0 := by
  unfold Bl; intro h
  have : bvar a b = 0 := Int.ofNat.inj h
  have := bvar_pos a b; omega

theorem alBB_natAbs (a b w : Fin 42) (hab : a.val < b.val) (hwa : w ≠ a) (hwb : w ≠ b) :
    (alBB a b w).natAbs < baseVars := by
  unfold alBB; rw [Int.natAbs_natCast]; exact andvar_lt 0 a b w (by decide) hab hwa hwb

theorem alPB_natAbs (a b w : Fin 42) (hab : a.val < b.val) (hwa : w ≠ a) (hwb : w ≠ b) :
    (alPB a b w).natAbs < baseVars := by
  unfold alPB; rw [Int.natAbs_natCast]; exact andvar_lt 1 a b w (by decide) hab hwa hwb

theorem alBP_natAbs (a b w : Fin 42) (hab : a.val < b.val) (hwa : w ≠ a) (hwb : w ≠ b) :
    (alBP a b w).natAbs < baseVars := by
  unfold alBP; rw [Int.natAbs_natCast]; exact andvar_lt 2 a b w (by decide) hab hwa hwb

theorem al_ne_zero (t : Nat) (a b w : Fin 42) : (andvar t a b w : Int) ≠ 0 := by
  intro h; have : andvar t a b w = 0 := Int.ofNat.inj h
  have := andvar_pos t a b w; omega

theorem spec_lits (pr : Nat × List Lit) (hm : pr ∈ specs) (x : Lit) (hx : x ∈ pr.2) :
    x.natAbs < baseVars ∧ x ≠ 0 := by
  unfold specs at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · unfold degSpecs at hm
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
      dsimp only [degSpec] at hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨Bl_natAbs a w, Bl_ne_zero a w⟩
    · unfold ueSpecs at hm
      obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
      dsimp only [ueSpec] at hx
      obtain ⟨w, _, hwmem⟩ := List.mem_flatMap.mp hx
      rcases List.mem_cons.mp hwmem with rfl | hwmem
      · exact ⟨Pl_natAbs a w, Pl_ne_zero a w⟩
      · rcases List.mem_cons.mp hwmem with rfl | hwmem
        · exact ⟨Pl_natAbs a w, Pl_ne_zero a w⟩
        · rcases List.mem_cons.mp hwmem with rfl | hwmem
          · exact ⟨Bl_natAbs a w, Bl_ne_zero a w⟩
          · nomatch hwmem
  · unfold uSpecs at hm
    obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    have hab : a.val < b.val := of_decide_eq_true (List.mem_filter.mp hb).2
    dsimp only [uSpec] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
          have hwb := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hw).2
          have hwa : w ≠ a := of_decide_eq_true hwb.1
          have hwb' : w ≠ b := of_decide_eq_true hwb.2
          exact ⟨alBB_natAbs a b w hab hwa hwb', al_ne_zero 0 a b w⟩
        · obtain ⟨w, hw, hwmem⟩ := List.mem_flatMap.mp hx
          have hwb := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hw).2
          have hwa : w ≠ a := of_decide_eq_true hwb.1
          have hwb' : w ≠ b := of_decide_eq_true hwb.2
          rcases List.mem_cons.mp hwmem with rfl | hwmem
          · exact ⟨alPB_natAbs a b w hab hwa hwb', al_ne_zero 1 a b w⟩
          · rcases List.mem_cons.mp hwmem with rfl | hwmem
            · exact ⟨alPB_natAbs a b w hab hwa hwb', al_ne_zero 1 a b w⟩
            · nomatch hwmem
      · obtain ⟨w, hw, hwmem⟩ := List.mem_flatMap.mp hx
        have hwb := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hw).2
        have hwa : w ≠ a := of_decide_eq_true hwb.1
        have hwb' : w ≠ b := of_decide_eq_true hwb.2
        rcases List.mem_cons.mp hwmem with rfl | hwmem
        · exact ⟨alBP_natAbs a b w hab hwa hwb', al_ne_zero 2 a b w⟩
        · rcases List.mem_cons.mp hwmem with rfl | hwmem
          · exact ⟨alBP_natAbs a b w hab hwa hwb', al_ne_zero 2 a b w⟩
          · nomatch hwmem
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨Pl_natAbs a b, Pl_ne_zero a b⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨Pl_natAbs a b, Pl_ne_zero a b⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨Bl_natAbs a b, Bl_ne_zero a b⟩
          · nomatch hx

/-! ## Specification Counts -/

theorem map_filter_bool_sum {α : Type} (l : List α) (p : α → Bool) (g : α → Nat) :
    ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x t ih =>
      rw [List.map_cons, List.sum_cons]
      cases hp : p x with
      | false =>
          have hf : List.filter p (x :: t) = List.filter p t := by simp [hp]
          rw [hf, ih]
          have : (if false = true then g x else 0) = 0 := rfl
          rw [this, Nat.zero_add]
      | true =>
          have ht : List.filter p (x :: t) = x :: List.filter p t := by simp [hp]
          rw [ht, List.map_cons, List.sum_cons, ih]
          have : (if true = true then g x else 0) = g x := rfl
          rw [this]

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x t ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

theorem not_both_two {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) {a b w : Fin 42} (hne : a ≠ b) :
    ¬ (Q a w = 2 ∧ Q w b = 2) := by
  intro ⟨h1, h2⟩
  obtain ⟨u, _, hu⟩ := Q_two_unique_of_QS hQ w
  have hwa : Q w a = 2 := by rw [hQ.2.2.1 w a, h1]
  have e1 := hu a hwa
  have e2 := hu b h2
  exact hne (e1.trans e2.symm)

theorem decide_ne_self {α : Type} [DecidableEq α] (x : α) : decide (x ≠ x) = false :=
  decide_eq_false (fun h => h rfl)

theorem deg_counts {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) (a : Fin 42) :
    countLits (baseAssign Q) (degSpec a).2 = 10 := by
  unfold degSpec
  dsimp only
  rw [countLits_map_eq_sum, map_filter_bool_sum]
  have heq : (List.finRange 42).map (fun w => if decide (w ≠ a) then litVal (baseAssign Q) (Bl a w) else 0) =
             (List.finRange 42).map (fun w => if Q a w = 1 then 1 else 0) := by
    apply List.map_congr_left
    intro w _
    cases hwa : (w == a) with
    | true =>
        have e : w = a := of_decide_eq_true hwa
        rw [e, decide_ne_self a]
        have hd := hQ.2.1 a
        rw [hd]
        rfl
    | false =>
        have hne : w ≠ a := of_decide_eq_false hwa
        have h1 : decide (w ≠ a) = true := decide_eq_true hne
        rw [h1]
        have hite : (if true = true then litVal (baseAssign Q) (Bl a w) else 0) =
                    litVal (baseAssign Q) (Bl a w) := rfl
        rw [hite]
        dsimp only [litVal]
        rw [ev_Bl hQ.2.2.1 hne.symm]
        have hq : Q a w = 0 ∨ Q a w = 1 ∨ Q a w = 2 := by
          have := hQ.1 a w; omega
        rcases hq with h | h | h <;> { rw [h]; decide }
  rw [heq]
  exact ones_ten hQ a

theorem ue_counts {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) (a : Fin 42) (v : Fin 7) :
    countLits (baseAssign Q) (ueSpec a v).2 = 4 - 2 * E v a := by
  unfold ueSpec
  dsimp only
  rw [countLits_flatMap_eq_sum]
  have hcnt : ∀ w ∈ (List.finRange 42).filter (fun w => decide (w ≠ a) && (E v w == 1)),
      countLits (baseAssign Q) [Pl a w, Pl a w, Bl a w] = Q a w := by
    intro w hw
    have hwa : w ≠ a := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hw).2).1
    rw [countLits_cons, countLits_cons, countLits_cons, countLits_nil]
    dsimp only [litVal]
    rw [ev_Pl hQ.2.2.1 hwa.symm, ev_Bl hQ.2.2.1 hwa.symm]
    have hq : Q a w = 0 ∨ Q a w = 1 ∨ Q a w = 2 := by
      have := hQ.1 a w; omega
    rcases hq with h | h | h <;> { rw [h]; decide }
  have heq : ((List.finRange 42).filter (fun w => decide (w ≠ a) && (E v w == 1))).map
               (fun w => countLits (baseAssign Q) [Pl a w, Pl a w, Bl a w]) =
             ((List.finRange 42).filter (fun w => decide (w ≠ a) && (E v w == 1))).map
               (fun w => Q a w) := by
    apply List.map_congr_left
    exact hcnt
  rw [heq, map_filter_bool_sum]
  have heq2 : (List.finRange 42).map (fun w => if decide (w ≠ a) && (E v w == 1) then Q a w else 0) =
              (List.finRange 42).map (fun w => E v w * Q a w) := by
    apply List.map_congr_left
    intro w _
    cases hwa : (w == a) with
    | true =>
        have e : w = a := of_decide_eq_true hwa
        rw [e, decide_ne_self a]
        have hd := hQ.2.1 a
        rw [hd, Nat.mul_zero]
        rfl
    | false =>
        have h1 : decide (w ≠ a) = true := by
          have : ¬ w = a := of_decide_eq_false hwa
          simp [this]
        rw [h1, Bool.true_and]
        cases he : (E v w == 1) with
        | true =>
            have he1 : E v w = 1 := of_decide_eq_true he
            rw [he1, Nat.one_mul]
            rfl
        | false =>
            have he0 : E v w = 0 := by
              rcases E_bit v w with h0 | h1'
              · exact h0
              · have : (E v w == 1) = true := by rw [h1']; rfl
                rw [this] at he; cases he
            rw [he0, Nat.zero_mul]
            rfl
  rw [heq2]
  change sumFin (fun w => E v w * Q a w) = 4 - 2 * E v a
  have hu := hQ.2.2.2.2.2.1 a v
  omega

theorem u_counts {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) (a b : Fin 42) (hab : a.val < b.val) :
    countLits (baseAssign Q) (uSpec a b).2 = 4 - Mq a b := by
  have hne : a ≠ b := fun e => by subst e; exact Nat.lt_irrefl _ hab
  unfold uSpec
  dsimp only
  rw [countLits_append, countLits_append, countLits_append]
  rw [countLits_map_eq_sum, countLits_flatMap_eq_sum, countLits_flatMap_eq_sum]
  have hcnt : countLits (baseAssign Q) [Pl a b, Pl a b, Bl a b] = Q a b := by
    rw [countLits_cons, countLits_cons, countLits_cons, countLits_nil]
    dsimp only [litVal]
    rw [ev_Pl hQ.2.2.1 hne, ev_Bl hQ.2.2.1 hne]
    have hq : Q a b = 0 ∨ Q a b = 1 ∨ Q a b = 2 := by
      have := hQ.1 a b; omega
    rcases hq with h | h | h <;> { rw [h]; decide }
  rw [hcnt]
  have h1 : ((W a b).map fun w => countLits (baseAssign Q) [alPB a b w, alPB a b w]) =
            ((W a b).map fun w => 2 * (if Q a w == 2 && Q w b == 1 then 1 else 0)) := by
    apply List.map_congr_left
    intro w hw
    have hwb := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hw).2
    have hwa : w ≠ a := of_decide_eq_true hwb.1
    have hwb' : w ≠ b := of_decide_eq_true hwb.2
    rw [countLits_cons, countLits_cons, countLits_nil]
    dsimp only [litVal]
    rw [ev_alPB hab hwa hwb']
    cases (Q a w == 2 && Q w b == 1) <;> rfl
  have h2 : ((W a b).map fun w => countLits (baseAssign Q) [alBP a b w, alBP a b w]) =
            ((W a b).map fun w => 2 * (if Q a w == 1 && Q w b == 2 then 1 else 0)) := by
    apply List.map_congr_left
    intro w hw
    have hwb := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hw).2
    have hwa : w ≠ a := of_decide_eq_true hwb.1
    have hwb' : w ≠ b := of_decide_eq_true hwb.2
    rw [countLits_cons, countLits_cons, countLits_nil]
    dsimp only [litVal]
    rw [ev_alBP hab hwa hwb']
    cases (Q a w == 1 && Q w b == 2) <;> rfl
  have h0 : ((W a b).map fun w => litVal (baseAssign Q) (alBB a b w)) =
            ((W a b).map fun w => (if Q a w == 1 && Q w b == 1 then 1 else 0)) := by
    apply List.map_congr_left
    intro w hw
    have hwb := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hw).2
    have hwa : w ≠ a := of_decide_eq_true hwb.1
    have hwb' : w ≠ b := of_decide_eq_true hwb.2
    dsimp only [litVal]
    rw [ev_alBB hab hwa hwb']
  rw [h1, h2, h0]
  rw [← sum_map_add, ← sum_map_add]
  have hcomb : ((W a b).map fun w =>
      (if Q a w == 1 && Q w b == 1 then 1 else 0) +
      2 * (if Q a w == 2 && Q w b == 1 then 1 else 0) +
      2 * (if Q a w == 1 && Q w b == 2 then 1 else 0)) =
      ((W a b).map fun w => Q a w * Q w b) := by
    apply List.map_congr_left
    intro w _
    exact q_prod_eq (Q a w) (Q w b) (hQ.1 a w) (hQ.1 w b) (not_both_two hQ hne)
  rw [hcomb]
  unfold W
  rw [map_filter_bool_sum]
  have heq : (List.finRange 42).map (fun w => if decide (w ≠ a) && decide (w ≠ b) then Q a w * Q w b else 0) =
             (List.finRange 42).map (fun w => Q a w * Q w b) := by
    apply List.map_congr_left
    intro w _
    cases hwa : (w == a) with
    | true =>
        have e : w = a := of_decide_eq_true hwa
        rw [e, decide_ne_self a]
        have hd := hQ.2.1 a
        rw [hd, Nat.zero_mul]
        rfl
    | false =>
        cases hwb : (w == b) with
        | true =>
            have e : w = b := of_decide_eq_true hwb
            rw [e, decide_ne_self b]
            have hd := hQ.2.1 b
            rw [hd, Nat.mul_zero, Bool.and_false]
            rfl
        | false =>
            have h1 : decide (w ≠ a) = true := by
              have : ¬ w = a := of_decide_eq_false hwa
              simp [this]
            have h2 : decide (w ≠ b) = true := by
              have : ¬ w = b := of_decide_eq_false hwb
              simp [this]
            rw [h1, h2, Bool.true_and]
            rfl
  rw [heq]
  change sumFin (fun w => Q a w * Q w b) + Q a b = 4 - Mq a b
  have hu := hQ.2.2.2.2.1 a b
  rw [if_neg hne] at hu
  omega

theorem spec_counts {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) (pr : Nat × List Lit) (hm : pr ∈ specs) :
    countLits (baseAssign Q) pr.2 = pr.1 := by
  unfold specs at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · unfold degSpecs at hm
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
      exact deg_counts hQ a
    · unfold ueSpecs at hm
      obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
      exact ue_counts hQ a v
  · unfold uSpecs at hm
    obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    have hab : a.val < b.val := of_decide_eq_true (List.mem_filter.mp hb).2
    exact u_counts hQ a b hab

/-! ## Clause Evaluation -/

theorem evalClause_map {α : Type} (τ : Nat → Bool) (l : List α) (f : α → Lit) :
    evalClause τ (l.map f) = true ↔ ∃ x ∈ l, evalLit τ (f x) = true := by
  induction l with
  | nil =>
      simp [evalClause]
  | cons x t ih =>
      show (evalLit τ (f x) || evalClause τ (t.map f)) = true ↔ _
      rw [Bool.or_eq_true, ih]
      constructor
      · rintro (h | ⟨y, hy, hvy⟩)
        · exact ⟨x, List.Mem.head _, h⟩
        · exact ⟨y, List.Mem.tail _ hy, hvy⟩
      · rintro ⟨y, hy, hvy⟩
        cases hy with
        | head => exact Or.inl hvy
        | tail _ hy' => exact Or.inr ⟨y, hy', hvy⟩

theorem eval_pairClauses {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) (τ : Nat → Bool)
    (hag : ∀ l : Lit, l.natAbs < baseVars → evalLit τ l = evalLit (baseAssign Q) l) :
    evalCNF τ pairClauses = true := by
  unfold pairClauses
  rw [evalCNF_flatMap, List.all_eq_true]
  intro a _
  rw [evalCNF_map, List.all_eq_true]
  intro b hb
  have hab : a.val < b.val := of_decide_eq_true (List.mem_filter.mp hb).2
  have hne : a ≠ b := fun e => by subst e; exact Nat.lt_irrefl _ hab
  show evalClause τ [-Pl a b, -Bl a b] = true
  rw [evalClause_pair, hag _ (by rw [Int.natAbs_neg]; exact Pl_natAbs a b),
      hag _ (by rw [Int.natAbs_neg]; exact Bl_natAbs a b)]
  rw [evalLit_neg (baseAssign Q) (Pl a b) (Pl_ne_zero a b),
      evalLit_neg (baseAssign Q) (Bl a b) (Bl_ne_zero a b),
      ev_Pl hQ.2.2.1 hne, ev_Bl hQ.2.2.1 hne]
  cases h : (Q a b == 2) with
  | true =>
      have h2 : Q a b = 2 := of_decide_eq_true h
      have : (Q a b == 1) = false := by rw [h2]; rfl
      rw [this]; rfl
  | false => rfl

theorem eval_rowAloClauses {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) (τ : Nat → Bool)
    (hag : ∀ l : Lit, l.natAbs < baseVars → evalLit τ l = evalLit (baseAssign Q) l) :
    evalCNF τ rowAloClauses = true := by
  unfold rowAloClauses
  rw [evalCNF_map, List.all_eq_true]
  intro a _
  obtain ⟨w, hw2, _⟩ := Q_two_unique_of_QS hQ a
  have hwa : w ≠ a := fun e => by
    have hd := hQ.2.1 a
    rw [e, hd] at hw2
    revert hw2; decide
  rw [evalClause_map]
  refine ⟨w, ?_, ?_⟩
  · rw [List.mem_filter]
    exact ⟨List.mem_finRange w, by simp [hwa]⟩
  · rw [hag _ (Pl_natAbs a w), ev_Pl hQ.2.2.1 hwa.symm]
    have : (Q a w == 2) = true := by rw [hw2]; rfl
    rw [this]

theorem eval_rowAmoClauses {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) (τ : Nat → Bool)
    (hag : ∀ l : Lit, l.natAbs < baseVars → evalLit τ l = evalLit (baseAssign Q) l) :
    evalCNF τ rowAmoClauses = true := by
  unfold rowAmoClauses
  rw [evalCNF_flatMap, List.all_eq_true]
  intro a _
  rw [evalCNF_flatMap, List.all_eq_true]
  intro w1 hw1
  rw [evalCNF_map, List.all_eq_true]
  intro w2 hw2
  have hw1a : w1 ≠ a := of_decide_eq_true (List.mem_filter.mp hw1).2
  have hw2_and := of_decide_eq_true (List.mem_filter.mp hw2).2
  have hlt : w1.val < w2.val := hw2_and.2
  have hne : w1 ≠ w2 := fun e => by subst e; exact Nat.lt_irrefl _ hlt
  have hw2a : w2 ≠ a := hw2_and.1
  show evalClause τ [-Pl a w1, -Pl a w2] = true
  rw [evalClause_pair, hag _ (by rw [Int.natAbs_neg]; exact Pl_natAbs a w1),
      hag _ (by rw [Int.natAbs_neg]; exact Pl_natAbs a w2)]
  rw [evalLit_neg (baseAssign Q) (Pl a w1) (Pl_ne_zero a w1),
      evalLit_neg (baseAssign Q) (Pl a w2) (Pl_ne_zero a w2),
      ev_Pl hQ.2.2.1 hw1a.symm, ev_Pl hQ.2.2.1 hw2a.symm]
  cases h1 : (Q a w1 == 2) with
  | false => rfl
  | true =>
      have hw1' : Q a w1 = 2 := of_decide_eq_true h1
      obtain ⟨w, _, hu⟩ := Q_two_unique_of_QS hQ a
      have e1 := hu w1 hw1'
      cases h2 : (Q a w2 == 2) with
      | false => rfl
      | true =>
          have hw2' : Q a w2 = 2 := of_decide_eq_true h2
          have e2 := hu w2 hw2'
          exact absurd (e1.trans e2.symm) hne

theorem eval_andClauses {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) (τ : Nat → Bool)
    (hag : ∀ l : Lit, l.natAbs < baseVars → evalLit τ l = evalLit (baseAssign Q) l) :
    evalCNF τ andClauses = true := by
  unfold andClauses
  rw [evalCNF_flatMap, List.all_eq_true]
  intro a _
  rw [evalCNF_flatMap, List.all_eq_true]
  intro b hb
  have hab : a.val < b.val := of_decide_eq_true (List.mem_filter.mp hb).2
  rw [evalCNF_flatMap, List.all_eq_true]
  intro w hw
  have hwb := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hw).2
  have hwa : w ≠ a := of_decide_eq_true hwb.1
  have hwb' : w ≠ b := of_decide_eq_true hwb.2
  unfold andClauseBlock evalCNF
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  have h1 : evalLit τ (alBB a b w) = (Q a w == 1 && Q w b == 1) := by
    rw [hag _ (alBB_natAbs a b w hab hwa hwb'), ev_alBB hab hwa hwb']
  have hn1 : evalLit τ (-alBB a b w) = !(Q a w == 1 && Q w b == 1) := by
    rw [hag _ (by rw [Int.natAbs_neg]; exact alBB_natAbs a b w hab hwa hwb'),
        evalLit_neg (baseAssign Q) (alBB a b w) (al_ne_zero 0 a b w), ev_alBB hab hwa hwb']
  have h2 : evalLit τ (alPB a b w) = (Q a w == 2 && Q w b == 1) := by
    rw [hag _ (alPB_natAbs a b w hab hwa hwb'), ev_alPB hab hwa hwb']
  have hn2 : evalLit τ (-alPB a b w) = !(Q a w == 2 && Q w b == 1) := by
    rw [hag _ (by rw [Int.natAbs_neg]; exact alPB_natAbs a b w hab hwa hwb'),
        evalLit_neg (baseAssign Q) (alPB a b w) (al_ne_zero 1 a b w), ev_alPB hab hwa hwb']
  have h3 : evalLit τ (alBP a b w) = (Q a w == 1 && Q w b == 2) := by
    rw [hag _ (alBP_natAbs a b w hab hwa hwb'), ev_alBP hab hwa hwb']
  have hn3 : evalLit τ (-alBP a b w) = !(Q a w == 1 && Q w b == 2) := by
    rw [hag _ (by rw [Int.natAbs_neg]; exact alBP_natAbs a b w hab hwa hwb'),
        evalLit_neg (baseAssign Q) (alBP a b w) (al_ne_zero 2 a b w), ev_alBP hab hwa hwb']
  have hB1 : evalLit τ (Bl a w) = (Q a w == 1) := by
    rw [hag _ (Bl_natAbs a w), ev_Bl hQ.2.2.1 hwa.symm]
  have hnB1 : evalLit τ (-Bl a w) = !(Q a w == 1) := by
    rw [hag _ (by rw [Int.natAbs_neg]; exact Bl_natAbs a w),
        evalLit_neg (baseAssign Q) (Bl a w) (Bl_ne_zero a w), ev_Bl hQ.2.2.1 hwa.symm]
  have hB2 : evalLit τ (Bl w b) = (Q w b == 1) := by
    rw [hag _ (Bl_natAbs w b), ev_Bl hQ.2.2.1 hwb']
  have hnB2 : evalLit τ (-Bl w b) = !(Q w b == 1) := by
    rw [hag _ (by rw [Int.natAbs_neg]; exact Bl_natAbs w b),
        evalLit_neg (baseAssign Q) (Bl w b) (Bl_ne_zero w b), ev_Bl hQ.2.2.1 hwb']
  have hP1 : evalLit τ (Pl a w) = (Q a w == 2) := by
    rw [hag _ (Pl_natAbs a w), ev_Pl hQ.2.2.1 hwa.symm]
  have hnP1 : evalLit τ (-Pl a w) = !(Q a w == 2) := by
    rw [hag _ (by rw [Int.natAbs_neg]; exact Pl_natAbs a w),
        evalLit_neg (baseAssign Q) (Pl a w) (Pl_ne_zero a w), ev_Pl hQ.2.2.1 hwa.symm]
  have hP2 : evalLit τ (Pl w b) = (Q w b == 2) := by
    rw [hag _ (Pl_natAbs w b), ev_Pl hQ.2.2.1 hwb']
  have hnP2 : evalLit τ (-Pl w b) = !(Q w b == 2) := by
    rw [hag _ (by rw [Int.natAbs_neg]; exact Pl_natAbs w b),
        evalLit_neg (baseAssign Q) (Pl w b) (Pl_ne_zero w b), ev_Pl hQ.2.2.1 hwb']
  have hq1 : Q a w = 0 ∨ Q a w = 1 ∨ Q a w = 2 := by
    have := hQ.1 a w; omega
  have hq2 : Q w b = 0 ∨ Q w b = 1 ∨ Q w b = 2 := by
    have := hQ.1 w b; omega
  rw [evalClause_pair, evalClause_pair, evalClause_triple,
      evalClause_pair, evalClause_pair, evalClause_triple,
      evalClause_pair, evalClause_pair, evalClause_triple]
  simp only [hn1, hB1, hB2, h1, hnB1, hnB2,
             hn2, hP1, h2, hnP1,
             hn3, hP2, h3, hnP2]
  rcases hq1 with h1 | h1 | h1 <;> rcases hq2 with h2 | h2 | h2 <;> { rw [h1, h2]; decide }

theorem eval_counterClauses {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) :
    evalCNF (extAll (baseAssign Q) (allocSpecs specs baseVars)) counterClauses = true := by
  unfold counterClauses
  exact allocBlock_true (baseAssign Q) specs baseVars
    (fun pr hm x hx => (spec_lits pr hm x hx).1)
    (by unfold baseVars; omega)
    (fun pr hm x hx => (spec_lits pr hm x hx).2)
    (fun pr hm => spec_counts hQ pr hm)

theorem cnfEvenQuotient_eval {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) :
    evalCNF (extAll (baseAssign Q) (allocSpecs specs baseVars)) cnfEvenQuotient.2 = true := by
  let τ := extAll (baseAssign Q) (allocSpecs specs baseVars)
  have hag : ∀ l : Lit, l.natAbs < baseVars → evalLit τ l = evalLit (baseAssign Q) l :=
    fun l hl => evalLit_agree _ _ _ (extAll_low _ specs baseVars _ hl)
  unfold cnfEvenQuotient
  dsimp only
  rw [evalCNF_append, evalCNF_append, evalCNF_append, evalCNF_append]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨eval_pairClauses hQ τ hag, eval_rowAloClauses hQ τ hag⟩,
           eval_rowAmoClauses hQ τ hag⟩, eval_andClauses hQ τ hag⟩,
           eval_counterClauses hQ⟩

/-! ## Soundness and hZ2 Bridges -/

/-- The Even Quotient CNF is satisfiable if a quotient system exists. -/
theorem cnfEvenQuotient_sound {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQ : QuotientSystem Q S) : Satisfiable cnfEvenQuotient.2 :=
  ⟨_, cnfEvenQuotient_eval hQ⟩

/-- Any refutation of the Even Quotient CNF discharges hZ2 (`NoInvolutionOneFixed`). -/
theorem noInvolution_of_quotient (hunsat : ¬ Satisfiable cnfEvenQuotient.2) :
    NoInvolutionOneFixed :=
  noInvolutionOneFixed_of_noQuotient fun ⟨_Q, _S, hQ⟩ => hunsat (cnfEvenQuotient_sound hQ)

/-- Any refutation of a complete set of cubes of the Even Quotient CNF discharges hZ2. -/
theorem noInvolution_of_quotient_cubes {T : CubeTree} (hwf : T.wf = true)
    (h : ∀ p ∈ T.cubes, ¬ Satisfiable (cnfEvenQuotient.2 ++ units p)) :
    NoInvolutionOneFixed :=
  noInvolution_of_quotient (unsat_of_cubes cnfEvenQuotient.2 T hwf h)

#print axioms spec_lits
#print axioms spec_counts
#print axioms cnfEvenQuotient_sound
#print axioms noInvolution_of_quotient
#print axioms noInvolution_of_quotient_cubes

end Z2CnfQuotient
end Matrix99

