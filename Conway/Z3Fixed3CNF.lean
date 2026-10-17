import Conway.Z3FpfCNFT27
import Conway.Z3Fixed3Trace
import Conway.Z3Fixed3NonExistence

/-!
# Lean-exported CNF for the 35 x 35 orbit matrix of a Z3 action with 3 fixed points

Variables (all ranges disjoint and increasing):

* threshold `pvar i j v` (v = 1..3): `1 + 3 (35 i + j) + (v - 1)` (1..3675),
  meaning `v ≤ B i j`;  only `v ≤ cap i j` is used, larger thresholds are the
  constant-false literal `0`;
* AND variable `andv i j k a b` (a, b = 1..3) for `a ≤ B i k ∧ b ≤ B k j`:
  `3676 + 9 (35 (35 i + j) + k) + 3 (a - 1) + (b - 1)` (3676..389550);
* sequential-counter blocks from `baseVars = 389551` upward.

Constraints (each satisfied by the assignment read off any
`Z3Fixed3OrbitMatrix M` with `tr B = tr`, proved in `cnfFixed3_sound`):

* unary monotonicity and diagonal parity of the thresholds;
* weighted symmetry `n_i B_ij = n_j B_ji`;
* row sums 14, quotient equations for `i ≤ j`, trace `= tr`;
* Lean-proved structure (`Z3Fixed3Trace`): the fixed points form a triangle,
  each fixed point has exactly 4 neighbour orbits, these are pairwise
  disjoint and contain no edge.
-/

namespace Matrix99
open ConwayOrbit ConwayCNF
open Z3FpfGroupRing.CnfT27 (countLits_map countLits_flatMap countLits_filter_ne evalLit_zero
  map_congr_mem)

namespace Z3Fixed3OrbitMatrix
namespace Cnf

-- ---------------------------------------------------------------------------
-- Layout

/-- static upper bound of `B i j` -/
def cap (i j : Fin 35) : Nat :=
  if i = j then (if i.val < 3 then 0 else 2) else z3Fixed3OrbitSizes j

theorem cap_le_three (i j : Fin 35) : cap i j ≤ 3 := by
  unfold cap z3Fixed3OrbitSizes
  if h : i = j then
    rw [if_pos h]
    if h3 : i.val < 3 then rw [if_pos h3]; omega else rw [if_neg h3]; omega
  else
    rw [if_neg h]
    if h3 : j.val < 3 then rw [if_pos h3]; omega else rw [if_neg h3]; omega

theorem B_le_cap (M : Z3Fixed3OrbitMatrix) (i j : Fin 35) : M.B i j ≤ cap i j := by
  unfold cap
  if h : i = j then
    subst h
    rw [if_pos rfl]
    if h3 : i.val < 3 then
      rw [if_pos h3, M.diag_fixed i h3]
      exact Nat.le_refl 0
    else
      rw [if_neg h3]
      have hb := M.entry_bound i i
      rw [size_orbit h3] at hb
      have hp := M.diag_parity i
      omega
  else
    rw [if_neg h]
    exact M.entry_bound i j

def pvar (i j : Fin 35) (v : Nat) : Nat := 1 + 3 * (i.val * 35 + j.val) + (v - 1)

def pvarMax : Nat := 3675

def andv (i j k : Fin 35) (a b : Nat) : Nat :=
  3676 + 9 * ((i.val * 35 + j.val) * 35 + k.val) + 3 * (a - 1) + (b - 1)

def baseVars : Nat := 389551

theorem pvar_bounds (i j : Fin 35) (v : Nat) (h1 : 1 ≤ v) (h3 : v ≤ 3) :
    1 ≤ pvar i j v ∧ pvar i j v ≤ pvarMax := by
  have hi := i.isLt; have hj := j.isLt
  unfold pvar pvarMax
  constructor <;> omega

theorem andv_bounds (i j k : Fin 35) (a b : Nat) (ha1 : 1 ≤ a) (ha3 : a ≤ 3)
    (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
    pvarMax < andv i j k a b ∧ andv i j k a b < baseVars := by
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
  unfold andv pvarMax baseVars
  constructor <;> omega

/-- threshold literal `v ≤ B i j`; constant false (`0`) outside `1..cap i j` -/
def tl (i j : Fin 35) (v : Nat) : Lit :=
  if 1 ≤ v ∧ v ≤ cap i j then ((pvar i j v : Nat) : Int) else 0

/-- AND literal; constant false when a factor is -/
def andl (i j k : Fin 35) (a b : Nat) : Lit :=
  if tl i k a = 0 ∨ tl k j b = 0 then 0 else ((andv i j k a b : Nat) : Int)

-- ---------------------------------------------------------------------------
-- Base assignment

def decP (v : Nat) : Fin 35 × Fin 35 × Nat :=
  let w := v - 1
  (⟨w / 3 / 35 % 35, by omega⟩, ⟨w / 3 % 35, by omega⟩, w % 3 + 1)

def decA (v : Nat) : Fin 35 × Fin 35 × Fin 35 × Nat × Nat :=
  let w := v - 3676
  (⟨w / 9 / 35 / 35 % 35, by omega⟩, ⟨w / 9 / 35 % 35, by omega⟩, ⟨w / 9 % 35, by omega⟩,
   w / 3 % 3 + 1, w % 3 + 1)

def baseAssign (M : Z3Fixed3OrbitMatrix) (v : Nat) : Bool :=
  if 1 ≤ v ∧ v ≤ pvarMax then
    decide ((decP v).2.2 ≤ M.B (decP v).1 (decP v).2.1)
  else if pvarMax < v ∧ v < baseVars then
    decide ((decA v).2.2.2.1 ≤ M.B (decA v).1 (decA v).2.2.1) &&
      decide ((decA v).2.2.2.2 ≤ M.B (decA v).2.2.1 (decA v).2.1)
  else false

theorem decP_pvar (i j : Fin 35) (v : Nat) (h1 : 1 ≤ v) (h3 : v ≤ 3) :
    decP (pvar i j v) = (i, j, v) := by
  have hi := i.isLt; have hj := j.isLt
  unfold decP pvar
  have e1 : (1 + 3 * (i.val * 35 + j.val) + (v - 1) - 1) / 3 / 35 % 35 = i.val := by omega
  have e2 : (1 + 3 * (i.val * 35 + j.val) + (v - 1) - 1) / 3 % 35 = j.val := by omega
  have e3 : (1 + 3 * (i.val * 35 + j.val) + (v - 1) - 1) % 3 + 1 = v := by omega
  simp only [e3]
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨Fin.ext e1, Fin.ext e2, rfl⟩

theorem decA_andv (i j k : Fin 35) (a b : Nat) (ha1 : 1 ≤ a) (ha3 : a ≤ 3)
    (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
    decA (andv i j k a b) = (i, j, k, a, b) := by
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt
  unfold decA andv
  have e1 : (3676 + 9 * ((i.val * 35 + j.val) * 35 + k.val) + 3 * (a - 1) + (b - 1) - 3676)
      / 9 / 35 / 35 % 35 = i.val := by omega
  have e2 : (3676 + 9 * ((i.val * 35 + j.val) * 35 + k.val) + 3 * (a - 1) + (b - 1) - 3676)
      / 9 / 35 % 35 = j.val := by omega
  have e3 : (3676 + 9 * ((i.val * 35 + j.val) * 35 + k.val) + 3 * (a - 1) + (b - 1) - 3676)
      / 9 % 35 = k.val := by omega
  have e4 : (3676 + 9 * ((i.val * 35 + j.val) * 35 + k.val) + 3 * (a - 1) + (b - 1) - 3676)
      / 3 % 3 + 1 = a := by omega
  have e5 : (3676 + 9 * ((i.val * 35 + j.val) * 35 + k.val) + 3 * (a - 1) + (b - 1) - 3676)
      % 3 + 1 = b := by omega
  simp only [e4, e5]
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, rfl⟩

theorem baseAssign_pvar (M : Z3Fixed3OrbitMatrix) (i j : Fin 35) (v : Nat)
    (h1 : 1 ≤ v) (h3 : v ≤ 3) :
    baseAssign M (pvar i j v) = decide (v ≤ M.B i j) := by
  unfold baseAssign
  rw [if_pos (pvar_bounds i j v h1 h3), decP_pvar i j v h1 h3]

theorem baseAssign_andv (M : Z3Fixed3OrbitMatrix) (i j k : Fin 35) (a b : Nat)
    (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
    baseAssign M (andv i j k a b) = (decide (a ≤ M.B i k) && decide (b ≤ M.B k j)) := by
  have hb := andv_bounds i j k a b ha1 ha3 hb1 hb3
  unfold baseAssign
  rw [if_neg (by omega), if_pos hb, decA_andv i j k a b ha1 ha3 hb1 hb3]

-- ---------------------------------------------------------------------------
-- Literal evaluation under the extended assignment

/-- the full assignment: base values plus counter blocks for `l` -/
def fullAssign (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) : Nat → Bool :=
  extAll (baseAssign M) (allocSpecs l baseVars)

theorem evalLit_full (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) (x : Lit)
    (h : x.natAbs < baseVars) : evalLit (fullAssign M l) x = evalLit (baseAssign M) x := by
  apply evalLit_agree
  exact extAll_low _ l baseVars _ h

theorem tl_ne_zero {i j : Fin 35} {v : Nat} (h1 : 1 ≤ v) (hc : v ≤ cap i j) : tl i j v ≠ 0 := by
  unfold tl
  rw [if_pos ⟨h1, hc⟩]
  exact Int.ne_of_gt (Int.natCast_pos.mpr (pvar_bounds i j v h1
    (Nat.le_trans hc (cap_le_three i j))).1)

theorem tl_natAbs (i j : Fin 35) (v : Nat) : (tl i j v).natAbs ≤ pvarMax := by
  unfold tl
  if h : 1 ≤ v ∧ v ≤ cap i j then
    rw [if_pos h, Int.natAbs_natCast]
    exact (pvar_bounds i j v h.1 (Nat.le_trans h.2 (cap_le_three i j))).2
  else
    rw [if_neg h]
    exact Nat.zero_le _

/-- every threshold literal (any `v ≥ 1`) evaluates to `v ≤ B i j` -/
theorem eval_tl (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) (i j : Fin 35) (v : Nat)
    (h1 : 1 ≤ v) : evalLit (fullAssign M l) (tl i j v) = decide (v ≤ M.B i j) := by
  rw [evalLit_full M l _ (Nat.lt_of_le_of_lt (tl_natAbs i j v) (by unfold pvarMax baseVars; omega))]
  unfold tl
  if h : 1 ≤ v ∧ v ≤ cap i j then
    rw [if_pos h]
    have hb := pvar_bounds i j v h.1 (Nat.le_trans h.2 (cap_le_three i j))
    rw [evalLit_pos _ _ (by omega), baseAssign_pvar M i j v h.1
      (Nat.le_trans h.2 (cap_le_three i j))]
  else
    rw [if_neg h, evalLit_zero]
    have hc : cap i j < v := Nat.lt_of_not_le (fun hle => h ⟨h1, hle⟩)
    have hB := B_le_cap M i j
    exact (decide_eq_false (by omega)).symm

theorem eval_neg_tl (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) (i j : Fin 35) (v : Nat)
    (h1 : 1 ≤ v) (hc : v ≤ cap i j) :
    evalLit (fullAssign M l) (-tl i j v) = !decide (v ≤ M.B i j) := by
  rw [evalLit_neg _ _ (tl_ne_zero h1 hc), eval_tl M l i j v h1]

theorem andl_natAbs (i j k : Fin 35) (a b : Nat) (ha1 : 1 ≤ a) (ha3 : a ≤ 3)
    (hb1 : 1 ≤ b) (hb3 : b ≤ 3) : (andl i j k a b).natAbs < baseVars := by
  unfold andl
  if h : tl i k a = 0 ∨ tl k j b = 0 then
    rw [if_pos h]
    unfold baseVars
    exact Nat.zero_lt_succ _
  else
    rw [if_neg h, Int.natAbs_natCast]
    exact (andv_bounds i j k a b ha1 ha3 hb1 hb3).2

/-- the AND literal evaluates to the conjunction of the two thresholds -/
theorem eval_andl (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) (i j k : Fin 35)
    (a b : Nat) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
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
    have hb := andv_bounds i j k a b ha1 ha3 hb1 hb3
    rw [evalLit_full M l _ (by rw [Int.natAbs_natCast]; exact hb.2),
      evalLit_pos _ _ (by omega), baseAssign_andv M i j k a b ha1 ha3 hb1 hb3]


-- ---------------------------------------------------------------------------
-- Small Boolean helpers

theorem all_true {α : Type} {xs : List α} {p : α → Bool} (h : ∀ x, p x = true) :
    xs.all p = true := List.all_eq_true.mpr (fun x _ => h x)

theorem imp_true {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (!decide P || decide Q) = true := by
  cases hP : decide P with
  | false => rfl
  | true => rw [decide_eq_true (h (of_decide_eq_true hP))]; rfl

theorem nand_true {P Q : Prop} [Decidable P] [Decidable Q] (h : P → ¬ Q) :
    (!decide P || !decide Q) = true := by
  cases hP : decide P with
  | false => rfl
  | true => rw [decide_eq_false (h (of_decide_eq_true hP))]; rfl

theorem range3 : List.range 3 = [0, 1, 2] := rfl

-- ---------------------------------------------------------------------------
-- Literal lists and their counts

/-- the nonzero threshold literals of the entry `(i, j)` -/
def thrLits (i j : Fin 35) : List Lit :=
  ((List.range 3).map fun v0 => tl i j (v0 + 1)).filter fun x => decide (x ≠ 0)

/-- AND literals of the product `B i k * B k j` (zeros included) -/
def prodLits (i j k : Fin 35) : List Lit :=
  (List.range 3).flatMap fun a0 => (List.range 3).map fun b0 => andl i j k (a0 + 1) (b0 + 1)

theorem unary3 (x : Nat) (hx : x ≤ 3) :
    ((List.range 3).map fun v0 => if decide (v0 + 1 ≤ x) = true then (1 : Nat) else 0).sum = x := by
  rw [range3]
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

theorem unary3x3 (x y : Nat) (hx : x ≤ 3) (hy : y ≤ 3) :
    ((List.range 3).map fun a0 => ((List.range 3).map fun b0 =>
      if (decide (a0 + 1 ≤ x) && decide (b0 + 1 ≤ y)) = true then (1 : Nat) else 0).sum).sum =
      x * y := by
  rw [range3]
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;> rfl

theorem B_le_three (M : Z3Fixed3OrbitMatrix) (i j : Fin 35) : M.B i j ≤ 3 :=
  Nat.le_trans (B_le_cap M i j) (cap_le_three i j)

theorem count_thr (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) (i j : Fin 35) :
    countLits (fullAssign M l) (thrLits i j) = M.B i j := by
  unfold thrLits
  rw [countLits_filter_ne, countLits_map]
  have hf : (fun v0 => litVal (fullAssign M l) (tl i j (v0 + 1))) =
      (fun v0 => if decide (v0 + 1 ≤ M.B i j) = true then (1 : Nat) else 0) := by
    funext v0
    unfold litVal
    rw [eval_tl M l i j (v0 + 1) (Nat.succ_pos v0)]
  rw [hf]
  exact unary3 _ (B_le_three M i j)

theorem count_prod (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) (i j k : Fin 35) :
    countLits (fullAssign M l) (prodLits i j k) = M.B i k * M.B k j := by
  unfold prodLits
  rw [countLits_flatMap]
  have hf : ((List.range 3).map fun a0 => countLits (fullAssign M l)
        ((List.range 3).map fun b0 => andl i j k (a0 + 1) (b0 + 1))) =
      ((List.range 3).map fun a0 => ((List.range 3).map fun b0 =>
        if (decide (a0 + 1 ≤ M.B i k) && decide (b0 + 1 ≤ M.B k j)) = true
        then (1 : Nat) else 0).sum) := by
    apply map_congr_mem
    intro a0 ha0
    have ha3 : a0 < 3 := List.mem_range.mp ha0
    rw [countLits_map]
    apply congrArg List.sum
    apply map_congr_mem
    intro b0 hb0
    have hb3 : b0 < 3 := List.mem_range.mp hb0
    unfold litVal
    rw [eval_andl M l i j k (a0 + 1) (b0 + 1) (Nat.succ_pos a0) (by omega)
      (Nat.succ_pos b0) (by omega)]
  rw [hf]
  exact unary3x3 _ _ (B_le_three M i k) (B_le_three M k j)



-- ---------------------------------------------------------------------------
-- Constraint specs `(bound, literals)`

def eqBound (i j : Fin 35) : Nat := 12 * delta35 i j + 2 * z3Fixed3OrbitSizes j

/-- product terms `Σ_k B i k B k j` (nonzero AND literals) plus `B i j` (μ − λ = 1) -/
def eqUnits (i j : Fin 35) : List Lit :=
  (((List.finRange 35).flatMap fun k => prodLits i j k).filter fun x => decide (x ≠ 0)) ++
    thrLits i j

def rowLits (i : Fin 35) : List Lit := (List.finRange 35).flatMap fun j => thrLits i j

def traceLits : List Lit := (List.finRange 35).flatMap fun i => thrLits i i

def nbrLits (a : Fin 35) : List Lit :=
  (List.finRange 35).flatMap fun j => if 3 ≤ j.val then [tl a j 1] else []

def eqSpecs : List (Nat × List Lit) :=
  (List.finRange 35).flatMap fun i => (List.finRange 35).flatMap fun j =>
    if i.val ≤ j.val then [(eqBound i j, eqUnits i j)] else []

def rowSpecs : List (Nat × List Lit) := (List.finRange 35).map fun i => (14, rowLits i)

def nbrSpecs : List (Nat × List Lit) :=
  ((List.finRange 35).filter fun a => decide (a.val < 3)).map fun a => (4, nbrLits a)

def allSpecs (tr : Nat) : List (Nat × List Lit) :=
  eqSpecs ++ rowSpecs ++ [(tr, traceLits)] ++ nbrSpecs

-- literal hygiene ------------------------------------------------------------

def LitOK (x : Lit) : Prop := x ≠ 0 ∧ x.natAbs < baseVars

theorem thrLits_ok (i j : Fin 35) (x : Lit) (hx : x ∈ thrLits i j) : LitOK x := by
  unfold thrLits at hx
  obtain ⟨hm, hne⟩ := List.mem_filter.mp hx
  obtain ⟨v0, _, rfl⟩ := List.mem_map.mp hm
  exact ⟨of_decide_eq_true hne,
    Nat.lt_of_le_of_lt (tl_natAbs i j (v0 + 1)) (by unfold pvarMax baseVars; omega)⟩

theorem eqUnits_ok (i j : Fin 35) (x : Lit) (hx : x ∈ eqUnits i j) : LitOK x := by
  unfold eqUnits at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨hm, hne⟩ := List.mem_filter.mp h
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hm
    unfold prodLits at hk
    obtain ⟨a0, ha0, hk2⟩ := List.mem_flatMap.mp hk
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hk2
    have ha3 : a0 < 3 := List.mem_range.mp ha0
    have hb3 : b0 < 3 := List.mem_range.mp hb0
    exact ⟨of_decide_eq_true hne,
      andl_natAbs i j k (a0 + 1) (b0 + 1) (Nat.succ_pos a0) (by omega) (Nat.succ_pos b0) (by omega)⟩
  · exact thrLits_ok i j x h

theorem rowLits_ok (i : Fin 35) (x : Lit) (hx : x ∈ rowLits i) : LitOK x := by
  obtain ⟨j, _, h⟩ := List.mem_flatMap.mp hx
  exact thrLits_ok i j x h

theorem traceLits_ok (x : Lit) (hx : x ∈ traceLits) : LitOK x := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp hx
  exact thrLits_ok i i x h

theorem cap_fixed_orbit {a j : Fin 35} (ha : a.val < 3) (hj : ¬ j.val < 3) : cap a j = 3 := by
  unfold cap
  rw [if_neg (ne_of_val ha hj), size_orbit hj]

theorem cap_orbit_fixed {j a : Fin 35} (ha : a.val < 3) (hj : ¬ j.val < 3) : cap j a = 1 := by
  unfold cap
  rw [if_neg (fun e => ne_of_val ha hj e.symm), size_fixed ha]

theorem cap_diag_orbit {j : Fin 35} (hj : ¬ j.val < 3) : cap j j = 2 := by
  unfold cap
  rw [if_pos rfl, if_neg hj]

theorem cap_fixed_fixed {a b : Fin 35} (hb : b.val < 3) (hab : a ≠ b) : cap a b = 1 := by
  unfold cap
  rw [if_neg hab, size_fixed hb]

theorem nbrLits_ok (a : Fin 35) (ha : a.val < 3) (x : Lit) (hx : x ∈ nbrLits a) : LitOK x := by
  obtain ⟨j, _, h⟩ := List.mem_flatMap.mp hx
  if hj : 3 ≤ j.val then
    rw [if_pos hj] at h
    rw [List.mem_singleton.mp h]
    have hj' : ¬ j.val < 3 := by omega
    exact ⟨tl_ne_zero (Nat.le_refl 1) (by rw [cap_fixed_orbit ha hj']; omega),
      Nat.lt_of_le_of_lt (tl_natAbs a j 1) (by unfold pvarMax baseVars; omega)⟩
  else
    rw [if_neg hj] at h
    exact absurd h List.not_mem_nil

theorem allSpecs_ok (tr : Nat) (pr : Nat × List Lit) (hpr : pr ∈ allSpecs tr) :
    ∀ x ∈ pr.2, LitOK x := by
  intro x hx
  unfold allSpecs at hpr
  rcases List.mem_append.mp hpr with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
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
    · rw [List.mem_singleton.mp h] at hx
      exact traceLits_ok x hx
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact nbrLits_ok a (of_decide_eq_true (List.mem_filter.mp ha).2) x hx

-- counts ---------------------------------------------------------------------

theorem countLits_single (τ : Nat → Bool) (x : Lit) : countLits τ [x] = litVal τ x := by
  rw [countLits_cons, countLits_nil, Nat.add_zero]

theorem count_eqUnits (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) (i j : Fin 35) :
    countLits (fullAssign M l) (eqUnits i j) = eqBound i j := by
  unfold eqUnits
  rw [countLits_append, countLits_filter_ne, countLits_flatMap, count_thr]
  have hf : ((List.finRange 35).map fun k => countLits (fullAssign M l) (prodLits i j k)) =
      (List.finRange 35).map fun k => M.B i k * M.B k j :=
    map_congr_mem (fun k _ => count_prod M l i j k)
  rw [hf]
  exact srg_sf M i j

theorem count_row (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) (i : Fin 35) :
    countLits (fullAssign M l) (rowLits i) = 14 := by
  unfold rowLits
  rw [countLits_flatMap]
  have hf : ((List.finRange 35).map fun j => countLits (fullAssign M l) (thrLits i j)) =
      (List.finRange 35).map fun j => M.B i j :=
    map_congr_mem (fun j _ => count_thr M l i j)
  rw [hf]
  exact row_sf M i

theorem count_trace (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) :
    countLits (fullAssign M l) traceLits = topologicalTrace35 M.B := by
  unfold traceLits
  rw [countLits_flatMap]
  have hf : ((List.finRange 35).map fun i => countLits (fullAssign M l) (thrLits i i)) =
      (List.finRange 35).map fun i => M.B i i :=
    map_congr_mem (fun i _ => count_thr M l i i)
  rw [hf, trace_sf]
  rfl

theorem count_nbr (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) (a : Fin 35)
    (ha : a.val < 3) : countLits (fullAssign M l) (nbrLits a) = 4 := by
  unfold nbrLits
  rw [countLits_flatMap]
  have hf : ((List.finRange 35).map fun j =>
        countLits (fullAssign M l) (if 3 ≤ j.val then [tl a j 1] else [])) =
      (List.finRange 35).map fun j => if j.val < 3 then 0 else adj3 M a j := by
    apply map_congr_mem
    intro j _
    if hj : 3 ≤ j.val then
      have hj' : ¬ j.val < 3 := by omega
      rw [if_pos hj, if_neg hj', countLits_single]
      unfold litVal adj3
      rw [eval_tl M l a j 1 (Nat.le_refl 1)]
      rcases fixed_entry M ha hj' with h | h
      · rw [h, if_neg (by decide), if_neg (by decide)]
      · rw [h, if_pos rfl, if_pos (by decide)]
    else
      have hj' : j.val < 3 := by omega
      rw [if_neg hj, if_pos hj']
      rfl
  rw [hf]
  exact nbr_count M ha

theorem allSpecs_count (M : Z3Fixed3OrbitMatrix) (tr : Nat) (htr : topologicalTrace35 M.B = tr)
    (pr : Nat × List Lit) (hpr : pr ∈ allSpecs tr) :
    countLits (baseAssign M) pr.2 = pr.1 := by
  show countLits (fullAssign M []) pr.2 = pr.1
  unfold allSpecs at hpr
  rcases List.mem_append.mp hpr with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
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
    · rw [List.mem_singleton.mp h]
      exact (count_trace M []).trans htr
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact count_nbr M [] a (of_decide_eq_true (List.mem_filter.mp ha).2)


-- ---------------------------------------------------------------------------
-- Clause families

def andGadget (i j k : Fin 35) (a b : Nat) : CNF :=
  if andl i j k a b = 0 then [] else
    [[-andl i j k a b, tl i k a], [-andl i j k a b, tl k j b],
     [andl i j k a b, -tl i k a, -tl k j b]]

def andC : CNF :=
  (List.finRange 35).flatMap fun i => (List.finRange 35).flatMap fun j =>
    if i.val ≤ j.val then
      (List.finRange 35).flatMap fun k => (List.range 3).flatMap fun a0 =>
        (List.range 3).flatMap fun b0 => andGadget i j k (a0 + 1) (b0 + 1)
    else []

def monoC : CNF :=
  (List.finRange 35).flatMap fun i => (List.finRange 35).flatMap fun j =>
    (List.range 2).flatMap fun v0 =>
      if v0 + 2 ≤ cap i j then [[-tl i j (v0 + 2), tl i j (v0 + 1)]] else []

def parC : CNF :=
  (List.finRange 35).flatMap fun i => if 3 ≤ i.val then [[-tl i i 1, tl i i 2]] else []

def symC : CNF :=
  (List.finRange 35).flatMap fun i => (List.finRange 35).flatMap fun j =>
    if i = j then []
    else if (i.val < 3 ↔ j.val < 3) then
      (List.range 3).flatMap fun v0 =>
        if v0 + 1 ≤ cap i j then [[-tl i j (v0 + 1), tl j i (v0 + 1)]] else []
    else if i.val < 3 then
      (List.range 3).flatMap fun v0 =>
        [[-tl i j (v0 + 1), tl j i 1], [-tl j i 1, tl i j (v0 + 1)]]
    else []

def triC : CNF :=
  (List.finRange 35).flatMap fun a => (List.finRange 35).flatMap fun b =>
    if a.val < 3 ∧ b.val < 3 ∧ a ≠ b then [[tl a b 1]] else []

def disjC : CNF :=
  (List.finRange 35).flatMap fun a => (List.finRange 35).flatMap fun b =>
    (List.finRange 35).flatMap fun j =>
      if a.val < b.val ∧ b.val < 3 ∧ 3 ≤ j.val then [[-tl a j 1, -tl b j 1]] else []

def diagC : CNF :=
  (List.finRange 35).flatMap fun a => (List.finRange 35).flatMap fun j =>
    if a.val < 3 ∧ 3 ≤ j.val then [[-tl a j 1, -tl j j 1]] else []

/-- the CNF for the trace branch `tr`, with its number of variables -/
def cnfFixed3 (tr : Nat) : Nat × CNF :=
  (baseVars - 1 + Z3FpfGroupRing.CnfT27.auxTotal (allSpecs tr),
   andC ++ monoC ++ parC ++ symC ++ triC ++ disjC ++ diagC ++
     (allocSpecs (allSpecs tr) baseVars).flatMap fun sp => eqEncode sp.base sp.lits sp.b)

-- ---------------------------------------------------------------------------
-- Soundness of the clause families

section sound
variable (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit))

theorem all_mem {α : Type} {xs : List α} {p : α → Bool} (h : ∀ x ∈ xs, p x = true) :
    xs.all p = true := List.all_eq_true.mpr h

theorem andl_factors {i j k : Fin 35} {a b : Nat} (h : andl i j k a b ≠ 0) :
    tl i k a ≠ 0 ∧ tl k j b ≠ 0 := by
  refine ⟨fun hA => h ?_, fun hB => h ?_⟩
  · unfold andl; rw [if_pos (Or.inl hA)]
  · unfold andl; rw [if_pos (Or.inr hB)]

theorem gadget_true (i j k : Fin 35) (a b : Nat) (ha1 : 1 ≤ a) (ha3 : a ≤ 3)
    (hb1 : 1 ≤ b) (hb3 : b ≤ 3) : evalCNF (fullAssign M l) (andGadget i j k a b) = true := by
  unfold andGadget
  if hz : andl i j k a b = 0 then
    rw [if_pos hz]; rfl
  else
    rw [if_neg hz]
    obtain ⟨hA, hB⟩ := andl_factors hz
    rw [evalCNF, List.all_cons, List.all_cons, List.all_cons, List.all_nil, Bool.and_true,
      evalClause_pair, evalClause_pair, evalClause_triple,
      evalLit_neg _ _ hz, evalLit_neg _ _ hA, evalLit_neg _ _ hB,
      eval_andl M l i j k a b ha1 ha3 hb1 hb3, eval_tl M l i k a ha1, eval_tl M l k j b hb1]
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
    have ha3 : a0 < 3 := List.mem_range.mp ha0
    have hb3 : b0 < 3 := List.mem_range.mp hb0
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
  if hi : 3 ≤ i.val then
    have hi' : ¬ i.val < 3 := by omega
    rw [if_pos hi, evalCNF_single, evalClause_pair,
      eval_neg_tl M l i i 1 (Nat.le_refl 1) (by rw [cap_diag_orbit hi']; omega),
      eval_tl M l i i 2 (by omega)]
    have hp := M.diag_parity i
    exact imp_true (fun h => by omega)
  else
    rw [if_neg hi]; rfl

theorem B_sym_same {i j : Fin 35} (h : i.val < 3 ↔ j.val < 3) : M.B i j = M.B j i := by
  if hi : i.val < 3 then
    exact fixed_sym M hi (h.mp hi)
  else
    have hj : ¬ j.val < 3 := fun hj => hi (h.mpr hj)
    exact (sym3 M hi hj).symm

theorem symC_true : evalCNF (fullAssign M l) symC = true := by
  unfold symC
  rw [evalCNF_flatMap]; apply all_true; intro i
  rw [evalCNF_flatMap]; apply all_true; intro j
  if hij : i = j then
    rw [if_pos hij]; rfl
  else
    rw [if_neg hij]
    if hs : (i.val < 3 ↔ j.val < 3) then
      rw [if_pos hs, evalCNF_flatMap]; apply all_true; intro v0
      if hc : v0 + 1 ≤ cap i j then
        rw [if_pos hc, evalCNF_single, evalClause_pair,
          eval_neg_tl M l i j (v0 + 1) (Nat.succ_pos v0) hc,
          eval_tl M l j i (v0 + 1) (Nat.succ_pos v0), B_sym_same M hs]
        exact imp_true id
      else
        rw [if_neg hc]; rfl
    else
      rw [if_neg hs]
      if hi : i.val < 3 then
        have hj : ¬ j.val < 3 := fun hj => hs ⟨fun _ => hj, fun _ => hi⟩
        rw [if_pos hi, evalCNF_flatMap]; apply all_mem; intro v0 hv0
        have hv3 : v0 < 3 := List.mem_range.mp hv0
        have hm := fixed_row_mul3 M hi hj
        have hle : M.B j i ≤ 1 := fixed_col_le_one M hi
        rw [evalCNF, List.all_cons, List.all_cons, List.all_nil, Bool.and_true,
          evalClause_pair, evalClause_pair,
          eval_neg_tl M l i j (v0 + 1) (Nat.succ_pos v0) (by rw [cap_fixed_orbit hi hj]; omega),
          eval_tl M l j i 1 (Nat.le_refl 1),
          eval_neg_tl M l j i 1 (Nat.le_refl 1) (by rw [cap_orbit_fixed hi hj]; omega),
          eval_tl M l i j (v0 + 1) (Nat.succ_pos v0),
          imp_true (fun h => by omega), imp_true (fun h => by omega)]
        rfl
      else
        rw [if_neg hi]; rfl

theorem triC_true : evalCNF (fullAssign M l) triC = true := by
  unfold triC
  rw [evalCNF_flatMap]; apply all_true; intro a
  rw [evalCNF_flatMap]; apply all_true; intro b
  if h : a.val < 3 ∧ b.val < 3 ∧ a ≠ b then
    rw [if_pos h, evalCNF_single, evalClause_single, eval_tl M l a b 1 (Nat.le_refl 1),
      fixed_adj M h.1 h.2.1 h.2.2]
    rfl
  else
    rw [if_neg h]; rfl

theorem disjC_true : evalCNF (fullAssign M l) disjC = true := by
  unfold disjC
  rw [evalCNF_flatMap]; apply all_true; intro a
  rw [evalCNF_flatMap]; apply all_true; intro b
  rw [evalCNF_flatMap]; apply all_true; intro j
  if h : a.val < b.val ∧ b.val < 3 ∧ 3 ≤ j.val then
    have ha : a.val < 3 := by omega
    have hj : ¬ j.val < 3 := by omega
    have hab : a ≠ b := fun e => by rw [e] at h; omega
    rw [if_pos h, evalCNF_single, evalClause_pair,
      eval_neg_tl M l a j 1 (Nat.le_refl 1) (by rw [cap_fixed_orbit ha hj]; omega),
      eval_neg_tl M l b j 1 (Nat.le_refl 1) (by rw [cap_fixed_orbit h.2.1 hj]; omega)]
    refine nand_true (fun h1 h2 => ?_)
    have e1 : M.B a j = 3 := by rcases fixed_entry M ha hj with e | e <;> omega
    have e2 : M.B b j = 3 := by rcases fixed_entry M h.2.1 hj with e | e <;> omega
    exact nbr_disjoint M ha h.2.1 hab hj e1 e2
  else
    rw [if_neg h]; rfl

theorem diagC_true : evalCNF (fullAssign M l) diagC = true := by
  unfold diagC
  rw [evalCNF_flatMap]; apply all_true; intro a
  rw [evalCNF_flatMap]; apply all_true; intro j
  if h : a.val < 3 ∧ 3 ≤ j.val then
    have hj : ¬ j.val < 3 := by omega
    rw [if_pos h, evalCNF_single, evalClause_pair,
      eval_neg_tl M l a j 1 (Nat.le_refl 1) (by rw [cap_fixed_orbit h.1 hj]; omega),
      eval_neg_tl M l j j 1 (Nat.le_refl 1) (by rw [cap_diag_orbit hj]; omega)]
    refine nand_true (fun h1 h2 => ?_)
    have e1 : M.B a j = 3 := by rcases fixed_entry M h.1 hj with e | e <;> omega
    have hz := nbr_diag_zero M h.1 hj e1
    omega
  else
    rw [if_neg h]; rfl

end sound

/-- The assignment read off an orbit matrix with trace `tr` satisfies `cnfFixed3 tr`. -/
theorem cnfFixed3_eval (M : Z3Fixed3OrbitMatrix) (tr : Nat)
    (htr : topologicalTrace35 M.B = tr) :
    evalCNF (fullAssign M (allSpecs tr)) (cnfFixed3 tr).2 = true := by
  show evalCNF _ (andC ++ monoC ++ parC ++ symC ++ triC ++ disjC ++ diagC ++
      ((allocSpecs (allSpecs tr) baseVars).flatMap
        fun sp => eqEncode sp.base sp.lits sp.b)) = true
  rw [evalCNF_append, evalCNF_append, evalCNF_append, evalCNF_append, evalCNF_append,
    evalCNF_append, evalCNF_append]
  rw [andC_true, monoC_true, parC_true, symC_true, triC_true, disjC_true, diagC_true,
    Bool.true_and, Bool.true_and, Bool.true_and, Bool.true_and, Bool.true_and,
    Bool.true_and, Bool.true_and]
  exact allocBlock_true (baseAssign M) (allSpecs tr) baseVars
    (fun pr hpr x hx => (allSpecs_ok tr pr hpr x hx).2) (by unfold baseVars; omega)
    (fun pr hpr x hx => (allSpecs_ok tr pr hpr x hx).1)
    (fun pr hpr => allSpecs_count M tr htr pr hpr)

/-- Soundness: every orbit matrix with trace `tr` satisfies `cnfFixed3 tr`. -/
theorem cnfFixed3_sound (M : Z3Fixed3OrbitMatrix) (tr : Nat)
    (htr : topologicalTrace35 M.B = tr) : Satisfiable (cnfFixed3 tr).2 :=
  ⟨fullAssign M (allSpecs tr), cnfFixed3_eval M tr htr⟩

/-- hF3 reduced to two CNF refutations: if neither `cnfFixed3 4` nor
    `cnfFixed3 18` is satisfiable, no 35 x 35 fixed-3 orbit matrix exists. -/
theorem no_fixed3_orbit_matrix_of_cnf
    (h4 : ¬ Satisfiable (cnfFixed3 4).2) (h18 : ¬ Satisfiable (cnfFixed3 18).2) :
    ¬ HasZ3Fixed3OrbitMatrix := by
  intro ⟨M⟩
  rcases trace_cases' M with h | h
  · exact h4 (cnfFixed3_sound M 4 h)
  · exact h18 (cnfFixed3_sound M 18 h)

#print axioms cnfFixed3_eval
#print axioms cnfFixed3_sound
#print axioms no_fixed3_orbit_matrix_of_cnf

#print axioms allSpecs_ok
#print axioms allSpecs_count
#print axioms count_thr
#print axioms count_prod
#print axioms cap_le_three
#print axioms B_le_cap
#print axioms decP_pvar
#print axioms decA_andv
#print axioms baseAssign_pvar
#print axioms evalLit_full
#print axioms tl_ne_zero
#print axioms tl_natAbs
#print axioms eval_tl
#print axioms eval_andl

end Cnf
end Z3Fixed3OrbitMatrix
end Matrix99
