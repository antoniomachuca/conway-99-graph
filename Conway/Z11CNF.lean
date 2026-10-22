import Conway.Z3FpfCNFT27
import Conway.Z11Relabel

/-!
# Lean-exported CNF for the 9 x 9 orbit matrix of a fixed-point-free order-11 automorphism

Target: hLit's `no_order11_fpf`.  A fixed-point-free automorphism of order 11 of a Conway
99-graph gives a `Z11OrbitMatrix` (Conway/Z11OrbitMatrix.lean), which can be relabelled so
that row 0 is non-increasing on positions 1..8 (Conway/Z11Relabel.lean).  `cnfZ11` encodes
such a matrix; `cnfZ11_sound` shows every row-0-sorted `Z11OrbitMatrix` satisfies it, so a
certified refutation of `cnfZ11` excludes fixed-point-free automorphisms of order 11
(`no_order11_fpf_of_cnf`).

Variables (ranges disjoint and increasing):

* threshold `pvar i j v` (v = 1..5): `1 + 5 (9 i + j) + (v - 1)` (1..405), meaning
  `v ≤ B i j`; only `v ≤ cap i j` is used (cap 4 on the diagonal, 5 off it), larger
  thresholds are the constant-false literal `0`;
* AND variable `andv i j k a b` (a, b = 1..5) for `a ≤ B i k ∧ b ≤ B k j`:
  `406 + 25 (9 (9 i + j) + k) + 5 (a - 1) + (b - 1)` (406..18630);
* sequential-counter blocks (`ConwayCNF.eqEncode`) from `baseVars = 18631` upward.

Constraints (each satisfied by the assignment read off a row-0-sorted `Z11OrbitMatrix`):

* unary monotonicity of thresholds; diagonal in {0, 2, 4} (`diag_cases`): `≥1 → ≥2`,
  `≥3 → ≥4`; symmetry `B i j = B j i`;
* row sums 14; quotient equations `Σ_k B i k B k j + B i j = 12 [i = j] + 22` for `i ≤ j`;
* row 0 sorted: `B 0 (a+1) ≤ B 0 a` for `1 ≤ a ≤ 7`.

Status: PROVED (choice-free) if `#print axioms` below lists only [propext, Quot.sound].
-/

namespace Matrix99
open ConwayOrbit ConwayCNF
open Z3FpfGroupRing.CnfT27 (countLits_map countLits_flatMap countLits_filter_ne evalLit_zero
  map_congr_mem)

namespace Z11OrbitMatrix
namespace Cnf

-- ---------------------------------------------------------------------------
-- Layout

/-- static upper bound of `B i j` -/
def cap (i j : Fin 9) : Nat := if i = j then 4 else 5

theorem cap_le_five (i j : Fin 9) : cap i j ≤ 5 := by
  unfold cap
  if h : i = j then
    rw [if_pos h]
    omega
  else
    rw [if_neg h]
    omega

theorem cap_diag (i : Fin 9) : cap i i = 4 := by
  unfold cap
  rw [if_pos rfl]

theorem cap_off {i j : Fin 9} (h : i ≠ j) : cap i j = 5 := by
  unfold cap
  rw [if_neg h]

theorem B_le_cap (M : Z11OrbitMatrix) (i j : Fin 9) : M.B i j ≤ cap i j := by
  unfold cap
  if h : i = j then
    subst h
    rw [if_pos rfl]
    rcases diag_cases M i with e | e | e <;> omega
  else
    rw [if_neg h]
    exact entry_le_five M i j

def pvar (i j : Fin 9) (v : Nat) : Nat := 1 + 5 * (i.val * 9 + j.val) + (v - 1)

def pvarMax : Nat := 405

def andv (i j k : Fin 9) (a b : Nat) : Nat :=
  406 + 25 * ((i.val * 9 + j.val) * 9 + k.val) + 5 * (a - 1) + (b - 1)

def baseVars : Nat := 18631

theorem pvar_bounds (i j : Fin 9) (v : Nat) (h1 : 1 ≤ v) (h5 : v ≤ 5) :
    1 ≤ pvar i j v ∧ pvar i j v ≤ pvarMax := by
  have hi := i.isLt; have hj := j.isLt
  unfold pvar pvarMax
  constructor <;> omega

theorem andv_bounds (i j k : Fin 9) (a b : Nat) (ha1 : 1 ≤ a) (ha5 : a ≤ 5)
    (hb1 : 1 ≤ b) (hb5 : b ≤ 5) :
    pvarMax < andv i j k a b ∧ andv i j k a b < baseVars := by
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
  unfold andv pvarMax baseVars
  constructor <;> omega

/-- threshold literal `v ≤ B i j`; constant false (`0`) outside `1..cap i j` -/
def tl (i j : Fin 9) (v : Nat) : Lit :=
  if 1 ≤ v ∧ v ≤ cap i j then ((pvar i j v : Nat) : Int) else 0

/-- AND literal; constant false when a factor is -/
def andl (i j k : Fin 9) (a b : Nat) : Lit :=
  if tl i k a = 0 ∨ tl k j b = 0 then 0 else ((andv i j k a b : Nat) : Int)

-- ---------------------------------------------------------------------------
-- Base assignment

def decP (v : Nat) : Fin 9 × Fin 9 × Nat :=
  let w := v - 1
  (⟨w / 5 / 9 % 9, by omega⟩, ⟨w / 5 % 9, by omega⟩, w % 5 + 1)

def decA (v : Nat) : Fin 9 × Fin 9 × Fin 9 × Nat × Nat :=
  let w := v - 406
  (⟨w / 25 / 9 / 9 % 9, by omega⟩, ⟨w / 25 / 9 % 9, by omega⟩, ⟨w / 25 % 9, by omega⟩,
   w / 5 % 5 + 1, w % 5 + 1)

def baseAssign (M : Z11OrbitMatrix) (v : Nat) : Bool :=
  if 1 ≤ v ∧ v ≤ pvarMax then
    decide ((decP v).2.2 ≤ M.B (decP v).1 (decP v).2.1)
  else if pvarMax < v ∧ v < baseVars then
    decide ((decA v).2.2.2.1 ≤ M.B (decA v).1 (decA v).2.2.1) &&
      decide ((decA v).2.2.2.2 ≤ M.B (decA v).2.2.1 (decA v).2.1)
  else false

theorem decP_pvar (i j : Fin 9) (v : Nat) (h1 : 1 ≤ v) (h5 : v ≤ 5) :
    decP (pvar i j v) = (i, j, v) := by
  have hi := i.isLt; have hj := j.isLt
  unfold decP pvar
  have e1 : (1 + 5 * (i.val * 9 + j.val) + (v - 1) - 1) / 5 / 9 % 9 = i.val := by omega
  have e2 : (1 + 5 * (i.val * 9 + j.val) + (v - 1) - 1) / 5 % 9 = j.val := by omega
  have e3 : (1 + 5 * (i.val * 9 + j.val) + (v - 1) - 1) % 5 + 1 = v := by omega
  simp only [e3]
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨Fin.ext e1, Fin.ext e2, rfl⟩

theorem decA_andv (i j k : Fin 9) (a b : Nat) (ha1 : 1 ≤ a) (ha5 : a ≤ 5)
    (hb1 : 1 ≤ b) (hb5 : b ≤ 5) :
    decA (andv i j k a b) = (i, j, k, a, b) := by
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
  unfold decA andv
  have e1 : (406 + 25 * ((i.val * 9 + j.val) * 9 + k.val) + 5 * (a - 1) + (b - 1) - 406)
      / 25 / 9 / 9 % 9 = i.val := by omega
  have e2 : (406 + 25 * ((i.val * 9 + j.val) * 9 + k.val) + 5 * (a - 1) + (b - 1) - 406)
      / 25 / 9 % 9 = j.val := by omega
  have e3 : (406 + 25 * ((i.val * 9 + j.val) * 9 + k.val) + 5 * (a - 1) + (b - 1) - 406)
      / 25 % 9 = k.val := by omega
  have e4 : (406 + 25 * ((i.val * 9 + j.val) * 9 + k.val) + 5 * (a - 1) + (b - 1) - 406)
      / 5 % 5 + 1 = a := by omega
  have e5 : (406 + 25 * ((i.val * 9 + j.val) * 9 + k.val) + 5 * (a - 1) + (b - 1) - 406)
      % 5 + 1 = b := by omega
  simp only [e4, e5]
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, rfl⟩

theorem baseAssign_pvar (M : Z11OrbitMatrix) (i j : Fin 9) (v : Nat)
    (h1 : 1 ≤ v) (h5 : v ≤ 5) :
    baseAssign M (pvar i j v) = decide (v ≤ M.B i j) := by
  unfold baseAssign
  rw [if_pos (pvar_bounds i j v h1 h5), decP_pvar i j v h1 h5]

theorem baseAssign_andv (M : Z11OrbitMatrix) (i j k : Fin 9) (a b : Nat)
    (ha1 : 1 ≤ a) (ha5 : a ≤ 5) (hb1 : 1 ≤ b) (hb5 : b ≤ 5) :
    baseAssign M (andv i j k a b) = (decide (a ≤ M.B i k) && decide (b ≤ M.B k j)) := by
  have hb := andv_bounds i j k a b ha1 ha5 hb1 hb5
  unfold baseAssign
  rw [if_neg (by omega), if_pos hb, decA_andv i j k a b ha1 ha5 hb1 hb5]

-- ---------------------------------------------------------------------------
-- Literal evaluation under the extended assignment

/-- the full assignment: base values plus counter blocks for `l` -/
def fullAssign (M : Z11OrbitMatrix) (l : List (Nat × List Lit)) : Nat → Bool :=
  extAll (baseAssign M) (allocSpecs l baseVars)

theorem evalLit_full (M : Z11OrbitMatrix) (l : List (Nat × List Lit)) (x : Lit)
    (h : x.natAbs < baseVars) : evalLit (fullAssign M l) x = evalLit (baseAssign M) x := by
  apply evalLit_agree
  exact extAll_low _ l baseVars _ h

theorem tl_ne_zero {i j : Fin 9} {v : Nat} (h1 : 1 ≤ v) (hc : v ≤ cap i j) : tl i j v ≠ 0 := by
  unfold tl
  rw [if_pos ⟨h1, hc⟩]
  exact Int.ne_of_gt (Int.natCast_pos.mpr (pvar_bounds i j v h1
    (Nat.le_trans hc (cap_le_five i j))).1)

theorem tl_natAbs (i j : Fin 9) (v : Nat) : (tl i j v).natAbs ≤ pvarMax := by
  unfold tl
  if h : 1 ≤ v ∧ v ≤ cap i j then
    rw [if_pos h, Int.natAbs_natCast]
    exact (pvar_bounds i j v h.1 (Nat.le_trans h.2 (cap_le_five i j))).2
  else
    rw [if_neg h]
    exact Nat.zero_le _

/-- every threshold literal (any `v ≥ 1`) evaluates to `v ≤ B i j` -/
theorem eval_tl (M : Z11OrbitMatrix) (l : List (Nat × List Lit)) (i j : Fin 9) (v : Nat)
    (h1 : 1 ≤ v) : evalLit (fullAssign M l) (tl i j v) = decide (v ≤ M.B i j) := by
  rw [evalLit_full M l _ (Nat.lt_of_le_of_lt (tl_natAbs i j v) (by unfold pvarMax baseVars; omega))]
  unfold tl
  if h : 1 ≤ v ∧ v ≤ cap i j then
    rw [if_pos h]
    have hb := pvar_bounds i j v h.1 (Nat.le_trans h.2 (cap_le_five i j))
    rw [evalLit_pos _ _ (by omega), baseAssign_pvar M i j v h.1
      (Nat.le_trans h.2 (cap_le_five i j))]
  else
    rw [if_neg h, evalLit_zero]
    have hc : cap i j < v := Nat.lt_of_not_le (fun hle => h ⟨h1, hle⟩)
    have hB := B_le_cap M i j
    exact (decide_eq_false (by omega)).symm

theorem eval_neg_tl (M : Z11OrbitMatrix) (l : List (Nat × List Lit)) (i j : Fin 9) (v : Nat)
    (h1 : 1 ≤ v) (hc : v ≤ cap i j) :
    evalLit (fullAssign M l) (-tl i j v) = !decide (v ≤ M.B i j) := by
  rw [evalLit_neg _ _ (tl_ne_zero h1 hc), eval_tl M l i j v h1]

theorem andl_natAbs (i j k : Fin 9) (a b : Nat) (ha1 : 1 ≤ a) (ha5 : a ≤ 5)
    (hb1 : 1 ≤ b) (hb5 : b ≤ 5) : (andl i j k a b).natAbs < baseVars := by
  unfold andl
  if h : tl i k a = 0 ∨ tl k j b = 0 then
    rw [if_pos h]
    unfold baseVars
    exact Nat.zero_lt_succ _
  else
    rw [if_neg h, Int.natAbs_natCast]
    exact (andv_bounds i j k a b ha1 ha5 hb1 hb5).2

/-- the AND literal evaluates to the conjunction of the two thresholds -/
theorem eval_andl (M : Z11OrbitMatrix) (l : List (Nat × List Lit)) (i j k : Fin 9)
    (a b : Nat) (ha1 : 1 ≤ a) (ha5 : a ≤ 5) (hb1 : 1 ≤ b) (hb5 : b ≤ 5) :
    evalLit (fullAssign M l) (andl i j k a b) =
      (decide (a ≤ M.B i k) && decide (b ≤ M.B k j)) := by
  have e1 := eval_tl M l i k a ha1
  have e2 := eval_tl M l k j b hb1
  unfold andl
  if h : tl i k a = 0 ∨ tl k j b = 0 then
    rw [if_pos h, evalLit_zero]
    rcases h with h | h
    · rw [h, evalLit_zero] at e1
      rw [← e1, Bool.false_and]
    · rw [h, evalLit_zero] at e2
      rw [← e2, Bool.and_false]
  else
    rw [if_neg h]
    have hb := andv_bounds i j k a b ha1 ha5 hb1 hb5
    rw [evalLit_full M l _ (by rw [Int.natAbs_natCast]; exact hb.2),
      evalLit_pos _ _ (by omega), baseAssign_andv M i j k a b ha1 ha5 hb1 hb5]

-- ---------------------------------------------------------------------------
-- Small Boolean helpers

theorem all_true {α : Type} {xs : List α} {p : α → Bool} (h : ∀ x, p x = true) :
    xs.all p = true := List.all_eq_true.mpr (fun x _ => h x)

theorem all_mem {α : Type} {xs : List α} {p : α → Bool} (h : ∀ x ∈ xs, p x = true) :
    xs.all p = true := List.all_eq_true.mpr h

theorem imp_true {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (!decide P || decide Q) = true := by
  cases hP : decide P with
  | false => rfl
  | true => rw [decide_eq_true (h (of_decide_eq_true hP))]; rfl

theorem range5 : List.range 5 = [0, 1, 2, 3, 4] := rfl

-- ---------------------------------------------------------------------------
-- Literal lists and their counts

/-- the nonzero threshold literals of the entry `(i, j)` -/
def thrLits (i j : Fin 9) : List Lit :=
  ((List.range 5).map fun v0 => tl i j (v0 + 1)).filter fun x => decide (x ≠ 0)

/-- AND literals of the product `B i k * B k j` (zeros included) -/
def prodLits (i j k : Fin 9) : List Lit :=
  (List.range 5).flatMap fun a0 => (List.range 5).map fun b0 => andl i j k (a0 + 1) (b0 + 1)

theorem unary5 (x : Nat) (hx : x ≤ 5) :
    ((List.range 5).map fun v0 => if decide (v0 + 1 ≤ x) = true then (1 : Nat) else 0).sum = x := by
  rw [range5]
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem unary5x5 (x y : Nat) (hx : x ≤ 5) (hy : y ≤ 5) :
    ((List.range 5).map fun a0 => ((List.range 5).map fun b0 =>
      if (decide (a0 + 1 ≤ x) && decide (b0 + 1 ≤ y)) = true then (1 : Nat) else 0).sum).sum =
      x * y := by
  rw [range5]
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem B_le_five (M : Z11OrbitMatrix) (i j : Fin 9) : M.B i j ≤ 5 :=
  Nat.le_trans (B_le_cap M i j) (cap_le_five i j)

theorem count_thr (M : Z11OrbitMatrix) (l : List (Nat × List Lit)) (i j : Fin 9) :
    countLits (fullAssign M l) (thrLits i j) = M.B i j := by
  unfold thrLits
  rw [countLits_filter_ne, countLits_map]
  have hf : (fun v0 => litVal (fullAssign M l) (tl i j (v0 + 1))) =
      (fun v0 => if decide (v0 + 1 ≤ M.B i j) = true then (1 : Nat) else 0) := by
    funext v0
    unfold litVal
    rw [eval_tl M l i j (v0 + 1) (Nat.succ_pos v0)]
  rw [hf]
  exact unary5 _ (B_le_five M i j)

theorem count_prod (M : Z11OrbitMatrix) (l : List (Nat × List Lit)) (i j k : Fin 9) :
    countLits (fullAssign M l) (prodLits i j k) = M.B i k * M.B k j := by
  unfold prodLits
  rw [countLits_flatMap]
  have hf : ((List.range 5).map fun a0 => countLits (fullAssign M l)
        ((List.range 5).map fun b0 => andl i j k (a0 + 1) (b0 + 1))) =
      ((List.range 5).map fun a0 => ((List.range 5).map fun b0 =>
        if (decide (a0 + 1 ≤ M.B i k) && decide (b0 + 1 ≤ M.B k j)) = true
        then (1 : Nat) else 0).sum) := by
    apply map_congr_mem
    intro a0 ha0
    have ha5 : a0 < 5 := List.mem_range.mp ha0
    rw [countLits_map]
    apply congrArg List.sum
    apply map_congr_mem
    intro b0 hb0
    have hb5 : b0 < 5 := List.mem_range.mp hb0
    unfold litVal
    rw [eval_andl M l i j k (a0 + 1) (b0 + 1) (Nat.succ_pos a0) (by omega)
      (Nat.succ_pos b0) (by omega)]
  rw [hf]
  exact unary5x5 _ _ (B_le_five M i k) (B_le_five M k j)

-- ---------------------------------------------------------------------------
-- Constraint specs `(bound, literals)`

def eqBound (i j : Fin 9) : Nat := 12 * (if i = j then 1 else 0) + 22

/-- product terms `Σ_k B i k B k j` (nonzero AND literals) plus `B i j` (μ − λ = 1) -/
def eqUnits (i j : Fin 9) : List Lit :=
  (((List.finRange 9).flatMap fun k => prodLits i j k).filter fun x => decide (x ≠ 0)) ++
    thrLits i j

def rowLits (i : Fin 9) : List Lit := (List.finRange 9).flatMap fun j => thrLits i j

def eqSpecs : List (Nat × List Lit) :=
  (List.finRange 9).flatMap fun i => (List.finRange 9).flatMap fun j =>
    if i.val ≤ j.val then [(eqBound i j, eqUnits i j)] else []

def rowSpecs : List (Nat × List Lit) := (List.finRange 9).map fun i => (14, rowLits i)

def allSpecs : List (Nat × List Lit) := eqSpecs ++ rowSpecs

-- literal hygiene ------------------------------------------------------------

def LitOK (x : Lit) : Prop := x ≠ 0 ∧ x.natAbs < baseVars

theorem thrLits_ok (i j : Fin 9) (x : Lit) (hx : x ∈ thrLits i j) : LitOK x := by
  unfold thrLits at hx
  obtain ⟨hm, hne⟩ := List.mem_filter.mp hx
  obtain ⟨v0, _, rfl⟩ := List.mem_map.mp hm
  exact ⟨of_decide_eq_true hne,
    Nat.lt_of_le_of_lt (tl_natAbs i j (v0 + 1)) (by unfold pvarMax baseVars; omega)⟩

theorem eqUnits_ok (i j : Fin 9) (x : Lit) (hx : x ∈ eqUnits i j) : LitOK x := by
  unfold eqUnits at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨hm, hne⟩ := List.mem_filter.mp h
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hm
    unfold prodLits at hk
    obtain ⟨a0, ha0, hk2⟩ := List.mem_flatMap.mp hk
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hk2
    have ha5 : a0 < 5 := List.mem_range.mp ha0
    have hb5 : b0 < 5 := List.mem_range.mp hb0
    exact ⟨of_decide_eq_true hne,
      andl_natAbs i j k (a0 + 1) (b0 + 1) (Nat.succ_pos a0) (by omega) (Nat.succ_pos b0) (by omega)⟩
  · exact thrLits_ok i j x h

theorem rowLits_ok (i : Fin 9) (x : Lit) (hx : x ∈ rowLits i) : LitOK x := by
  obtain ⟨j, _, h⟩ := List.mem_flatMap.mp hx
  exact thrLits_ok i j x h

theorem allSpecs_ok (pr : Nat × List Lit) (hpr : pr ∈ allSpecs) : ∀ x ∈ pr.2, LitOK x := by
  intro x hx
  unfold allSpecs at hpr
  rcases List.mem_append.mp hpr with h | h
  · obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp h
    obtain ⟨j, _, h2⟩ := List.mem_flatMap.mp h1
    if hij : i.val ≤ j.val then
      rw [if_pos hij] at h2
      rw [List.mem_singleton.mp h2] at hx
      exact eqUnits_ok i j x hx
    else
      rw [if_neg hij] at h2
      exact absurd h2 List.not_mem_nil
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact rowLits_ok i x hx

-- counts ---------------------------------------------------------------------

theorem count_eqUnits (M : Z11OrbitMatrix) (l : List (Nat × List Lit)) (i j : Fin 9) :
    countLits (fullAssign M l) (eqUnits i j) = eqBound i j := by
  unfold eqUnits
  rw [countLits_append, countLits_filter_ne, countLits_flatMap, count_thr]
  have hf : ((List.finRange 9).map fun k => countLits (fullAssign M l) (prodLits i j k)) =
      (List.finRange 9).map fun k => M.B i k * M.B k j :=
    map_congr_mem (fun k _ => count_prod M l i j k)
  rw [hf]
  exact M.srg_equation i j

theorem count_row (M : Z11OrbitMatrix) (l : List (Nat × List Lit)) (i : Fin 9) :
    countLits (fullAssign M l) (rowLits i) = 14 := by
  unfold rowLits
  rw [countLits_flatMap]
  have hf : ((List.finRange 9).map fun j => countLits (fullAssign M l) (thrLits i j)) =
      (List.finRange 9).map fun j => M.B i j :=
    map_congr_mem (fun j _ => count_thr M l i j)
  rw [hf]
  exact M.row_sum i

theorem allSpecs_count (M : Z11OrbitMatrix) (pr : Nat × List Lit) (hpr : pr ∈ allSpecs) :
    countLits (baseAssign M) pr.2 = pr.1 := by
  show countLits (fullAssign M []) pr.2 = pr.1
  unfold allSpecs at hpr
  rcases List.mem_append.mp hpr with h | h
  · obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp h
    obtain ⟨j, _, h2⟩ := List.mem_flatMap.mp h1
    if hij : i.val ≤ j.val then
      rw [if_pos hij] at h2
      rw [List.mem_singleton.mp h2]
      exact count_eqUnits M [] i j
    else
      rw [if_neg hij] at h2
      exact absurd h2 List.not_mem_nil
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact count_row M [] i

-- ---------------------------------------------------------------------------
-- Clause families

def andGadget (i j k : Fin 9) (a b : Nat) : CNF :=
  if andl i j k a b = 0 then [] else
    [[-andl i j k a b, tl i k a], [-andl i j k a b, tl k j b],
     [andl i j k a b, -tl i k a, -tl k j b]]

def andC : CNF :=
  (List.finRange 9).flatMap fun i => (List.finRange 9).flatMap fun j =>
    if i.val ≤ j.val then
      (List.finRange 9).flatMap fun k => (List.range 5).flatMap fun a0 =>
        (List.range 5).flatMap fun b0 => andGadget i j k (a0 + 1) (b0 + 1)
    else []

/-- unary monotonicity: `v + 2 ≤ B → v + 1 ≤ B` -/
def monoC : CNF :=
  (List.finRange 9).flatMap fun i => (List.finRange 9).flatMap fun j =>
    (List.range 4).flatMap fun v0 =>
      if v0 + 2 ≤ cap i j then [[-tl i j (v0 + 2), tl i j (v0 + 1)]] else []

/-- diagonal in {0, 2, 4}: `1 ≤ B i i → 2 ≤ B i i`, `3 ≤ B i i → 4 ≤ B i i` -/
def parC : CNF :=
  (List.finRange 9).flatMap fun i => [[-tl i i 1, tl i i 2], [-tl i i 3, tl i i 4]]

/-- symmetry `B i j = B j i` (both directions arise from the pairs `(i, j)`, `(j, i)`) -/
def symC : CNF :=
  (List.finRange 9).flatMap fun i => (List.finRange 9).flatMap fun j =>
    if i = j then [] else
      (List.range 5).map fun v0 => [-tl i j (v0 + 1), tl j i (v0 + 1)]

/-- row 0 sorted: `v ≤ B 0 (a+1) → v ≤ B 0 a` for `1 ≤ a ≤ 7` -/
def sortC : CNF :=
  (List.finRange 9).flatMap fun a => (List.finRange 9).flatMap fun b =>
    if b.val = a.val + 1 ∧ 1 ≤ a.val then
      (List.range 5).map fun v0 => [-tl 0 b (v0 + 1), tl 0 a (v0 + 1)]
    else []

/-- the order-11 orbit-matrix CNF, with its number of variables -/
def cnfZ11 : Nat × CNF :=
  (baseVars - 1 + Z3FpfGroupRing.CnfT27.auxTotal allSpecs,
   andC ++ monoC ++ parC ++ symC ++ sortC ++
     (allocSpecs allSpecs baseVars).flatMap fun sp => eqEncode sp.base sp.lits sp.b)

-- ---------------------------------------------------------------------------
-- Soundness of the clause families

section sound
variable (M : Z11OrbitMatrix) (l : List (Nat × List Lit))

theorem andl_factors {i j k : Fin 9} {a b : Nat} (h : andl i j k a b ≠ 0) :
    tl i k a ≠ 0 ∧ tl k j b ≠ 0 := by
  refine ⟨fun hA => h ?_, fun hB => h ?_⟩
  · unfold andl; rw [if_pos (Or.inl hA)]
  · unfold andl; rw [if_pos (Or.inr hB)]

theorem gadget_true (i j k : Fin 9) (a b : Nat) (ha1 : 1 ≤ a) (ha5 : a ≤ 5)
    (hb1 : 1 ≤ b) (hb5 : b ≤ 5) : evalCNF (fullAssign M l) (andGadget i j k a b) = true := by
  unfold andGadget
  if hz : andl i j k a b = 0 then
    rw [if_pos hz]; rfl
  else
    rw [if_neg hz]
    obtain ⟨hA, hB⟩ := andl_factors hz
    rw [evalCNF, List.all_cons, List.all_cons, List.all_cons, List.all_nil, Bool.and_true,
      evalClause_pair, evalClause_pair, evalClause_triple,
      evalLit_neg _ _ hz, evalLit_neg _ _ hA, evalLit_neg _ _ hB,
      eval_andl M l i j k a b ha1 ha5 hb1 hb5, eval_tl M l i k a ha1, eval_tl M l k j b hb1]
    generalize decide (a ≤ M.B i k) = x
    generalize decide (b ≤ M.B k j) = y
    cases x <;> cases y <;> rfl

theorem andC_true : evalCNF (fullAssign M l) andC = true := by
  unfold andC
  rw [evalCNF_flatMap]; apply all_true; intro i
  rw [evalCNF_flatMap]; apply all_true; intro j
  if hij : i.val ≤ j.val then
    rw [if_pos hij, evalCNF_flatMap]; apply all_true; intro k
    rw [evalCNF_flatMap]; apply all_mem; intro a0 ha0
    rw [evalCNF_flatMap]; apply all_mem; intro b0 hb0
    have ha5 : a0 < 5 := List.mem_range.mp ha0
    have hb5 : b0 < 5 := List.mem_range.mp hb0
    exact gadget_true M l i j k (a0 + 1) (b0 + 1) (Nat.succ_pos a0) (by omega)
      (Nat.succ_pos b0) (by omega)
  else
    rw [if_neg hij]; rfl

theorem monoC_true : evalCNF (fullAssign M l) monoC = true := by
  unfold monoC
  rw [evalCNF_flatMap]; apply all_true; intro i
  rw [evalCNF_flatMap]; apply all_true; intro j
  rw [evalCNF_flatMap]; apply all_true; intro v0
  if hc : v0 + 2 ≤ cap i j then
    rw [if_pos hc, evalCNF_single, evalClause_pair, eval_neg_tl M l i j (v0 + 2) (by omega) hc,
      eval_tl M l i j (v0 + 1) (Nat.succ_pos v0)]
    exact imp_true (fun h => by omega)
  else
    rw [if_neg hc]; rfl

theorem parC_true : evalCNF (fullAssign M l) parC = true := by
  unfold parC
  rw [evalCNF_flatMap]; apply all_true; intro i
  have hd := diag_cases M i
  rw [evalCNF, List.all_cons, List.all_cons, List.all_nil, Bool.and_true,
    evalClause_pair, evalClause_pair,
    eval_neg_tl M l i i 1 (Nat.le_refl 1) (by rw [cap_diag]; omega),
    eval_tl M l i i 2 (by omega),
    eval_neg_tl M l i i 3 (by omega) (by rw [cap_diag]; omega),
    eval_tl M l i i 4 (by omega),
    imp_true (fun h => by omega), imp_true (fun h => by omega)]
  rfl

theorem symC_true : evalCNF (fullAssign M l) symC = true := by
  unfold symC
  rw [evalCNF_flatMap]; apply all_true; intro i
  rw [evalCNF_flatMap]; apply all_true; intro j
  if hij : i = j then
    rw [if_pos hij]; rfl
  else
    rw [if_neg hij, evalCNF_map]; apply all_mem; intro v0 hv0
    have hv5 : v0 < 5 := List.mem_range.mp hv0
    rw [evalClause_pair, eval_neg_tl M l i j (v0 + 1) (Nat.succ_pos v0) (by rw [cap_off hij]; omega),
      eval_tl M l j i (v0 + 1) (Nat.succ_pos v0), M.symm i j]
    exact imp_true id

theorem sortC_true (hs : M.RowZeroSorted) : evalCNF (fullAssign M l) sortC = true := by
  unfold sortC
  rw [evalCNF_flatMap]; apply all_true; intro a
  rw [evalCNF_flatMap]; apply all_true; intro b
  if h : b.val = a.val + 1 ∧ 1 ≤ a.val then
    have hb0 : (0 : Fin 9) ≠ b := by
      intro e
      have hv : b.val = 0 := by rw [← e]; rfl
      omega
    have hle : M.B 0 b ≤ M.B 0 a := hs a b h.1 h.2
    rw [if_pos h, evalCNF_map]; apply all_mem; intro v0 hv0
    have hv5 : v0 < 5 := List.mem_range.mp hv0
    rw [evalClause_pair,
      eval_neg_tl M l 0 b (v0 + 1) (Nat.succ_pos v0) (by rw [cap_off hb0]; omega),
      eval_tl M l 0 a (v0 + 1) (Nat.succ_pos v0)]
    exact imp_true (fun h' => Nat.le_trans h' hle)
  else
    rw [if_neg h]; rfl

end sound

/-- Soundness: every row-0-sorted `Z11OrbitMatrix` satisfies `cnfZ11`.
    Status: PROVED (choice-free), see `#print axioms` below. -/
theorem cnfZ11_sound (M : Z11OrbitMatrix) (hs : M.RowZeroSorted) : Satisfiable cnfZ11.2 := by
  refine ⟨fullAssign M allSpecs, ?_⟩
  show evalCNF _ (andC ++ monoC ++ parC ++ symC ++ sortC ++
      ((allocSpecs allSpecs baseVars).flatMap
        fun sp => eqEncode sp.base sp.lits sp.b)) = true
  rw [evalCNF_append, evalCNF_append, evalCNF_append, evalCNF_append, evalCNF_append]
  rw [andC_true, monoC_true, parC_true, symC_true, sortC_true M allSpecs hs,
    Bool.true_and, Bool.true_and, Bool.true_and, Bool.true_and, Bool.true_and]
  exact allocBlock_true (baseAssign M) allSpecs baseVars
    (fun pr hpr x hx => (allSpecs_ok pr hpr x hx).2) (by unfold baseVars; omega)
    (fun pr hpr x hx => (allSpecs_ok pr hpr x hx).1)
    (fun pr hpr => allSpecs_count M pr hpr)

/-- A refutation of `cnfZ11` excludes every `Z11OrbitMatrix`.
    Status: PROVED (choice-free) as an implication. -/
theorem no_z11_orbit_matrix_of_cnf (h : ¬ Satisfiable cnfZ11.2) : ¬ Nonempty Z11OrbitMatrix :=
  no_z11_of_no_sorted (fun M hs => h (cnfZ11_sound M hs))

end Cnf
end Z11OrbitMatrix

/-- hLit's `no_order11_fpf`, reduced to one CNF refutation: if `cnfZ11` is unsatisfiable,
    no Conway adjacency matrix has a fixed-point-free automorphism of order 11.
    Status: PROVED (choice-free) as an implication. -/
theorem no_order11_fpf_of_cnf (h : ¬ ConwayCNF.Satisfiable Z11OrbitMatrix.Cnf.cnfZ11.2)
    {A : Matrix99 Nat} (hA : ConwayAdj A) (g : Fin 99 → Fin 99) (hbij : Function.CBijective g)
    (hiso : ∀ i j, A (g i) (g j) = A i j) (h11 : g^[11] = id) (hfpf : ∀ i, g i ≠ i) : False :=
  conway_no_order11_fpf_of_no_sorted (fun M hs => h (Z11OrbitMatrix.Cnf.cnfZ11_sound M hs))
    hA g hbij hiso h11 hfpf

#print axioms Z11OrbitMatrix.Cnf.cnfZ11_sound
#print axioms Z11OrbitMatrix.Cnf.no_z11_orbit_matrix_of_cnf
#print axioms no_order11_fpf_of_cnf
#print axioms Z11OrbitMatrix.Cnf.allSpecs_ok
#print axioms Z11OrbitMatrix.Cnf.allSpecs_count
#print axioms Z11OrbitMatrix.Cnf.count_thr
#print axioms Z11OrbitMatrix.Cnf.count_prod
#print axioms Z11OrbitMatrix.Cnf.eval_tl
#print axioms Z11OrbitMatrix.Cnf.eval_andl

end Matrix99
