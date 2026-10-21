/-
  Conway/Z3Fixed3CNFNF.lean

  The fixed-3 orbit-matrix CNF for trace 4 with the normal form of
  `Conway/Z3Fixed3Normal.lean` added as unit clauses.

  * `nfVal i j`: the value of `B i j` fixed by `NormalC` (block layout of the
    neighbour orbits, matching {3,4},{5,6} in the first block, identity
    matchings between the first block and the second and third), or `none`.
  * `nfUnits`: the threshold unit clauses `v ≤ B i j` / `¬ (v ≤ B i j)`,
    `1 ≤ v ≤ cap i j`, for every fixed entry.
  * `cnfFixed3NF := cnfFixed3 4 ++ nfUnits` (same variables as `cnfFixed3 4`).
  * `cnfFixed3NF_sound`: a matrix with trace 4 in normal form satisfies it.
  * `no_trace4_of_cnfNF`: if `cnfFixed3NF` is unsatisfiable there is no
    fixed-3 orbit matrix with trace 4 (`exists_normalC`).
  * `conway_no_z3_fixed3_of_cnfNF`: graph-level form (with
    `Z3Fixed3Mod3.induced_trace_four`).

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound];
  the unsatisfiability of `cnfFixed3NF` is NOT established here.
-/
import Conway.Z3Fixed3CNF
import Conway.Z3Fixed3Normal
import Conway.Z3Fixed3Mod3

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z3Fixed3OrbitMatrix
namespace Cnf

/-- The entry value fixed by the normal form `NormalC`, if any. -/
def nfVal (i j : Fin 35) : Option Nat :=
  if i.val < 3 then
    (if 3 ≤ j.val then some (if bpos j = i.val then 3 else 0) else none)
  else if i.val < 7 then
    (if 3 ≤ j.val ∧ j.val < 7 then
      some (if (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) ∨
        (i.val = 5 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 5) then 1 else 0)
     else if 7 ≤ j.val ∧ j.val < 15 then
      some (if j.val = i.val + 4 ∨ j.val = i.val + 8 then 1 else 0)
     else none)
  else if i.val < 15 then
    (if 3 ≤ j.val ∧ j.val < 7 then
      some (if i.val = j.val + 4 ∨ i.val = j.val + 8 then 1 else 0) else none)
  else none

theorem nfVal_sound (M : Z3Fixed3OrbitMatrix) (hN : NormalC M) (i j : Fin 35) (val : Nat)
    (h : nfVal i j = some val) : M.B i j = val := by
  have hBN := hN.1.1
  unfold nfVal at h
  if hi3 : i.val < 3 then
    rw [if_pos hi3] at h
    if hj3 : 3 ≤ j.val then
      rw [if_pos hj3] at h
      rw [← Option.some.inj h]
      exact fixedB_bn M hBN hj3 hi3
    else
      rw [if_neg hj3] at h; cases h
  else if hi7 : i.val < 7 then
    rw [if_neg hi3, if_pos hi7] at h
    if hj7 : 3 ≤ j.val ∧ j.val < 7 then
      rw [if_pos hj7] at h
      rw [← Option.some.inj h]
      exact nf_first M hN i j (by omega) hi7 hj7.1 hj7.2
    else if hj15 : 7 ≤ j.val ∧ j.val < 15 then
      rw [if_neg hj7, if_pos hj15] at h
      rw [← Option.some.inj h]
      exact nf_cross M hN i j (by omega) hi7 hj15.1 hj15.2
    else
      rw [if_neg hj7, if_neg hj15] at h; cases h
  else if hi15 : i.val < 15 then
    rw [if_neg hi3, if_neg hi7, if_pos hi15] at h
    if hj7 : 3 ≤ j.val ∧ j.val < 7 then
      rw [if_pos hj7] at h
      rw [← Option.some.inj h, sym3 M (j := j) (k := i) (by omega) (by omega)]
      exact nf_cross M hN j i hj7.1 hj7.2 (by omega) hi15
    else
      rw [if_neg hj7] at h; cases h
  else
    rw [if_neg hi3, if_neg hi7, if_neg hi15] at h; cases h

/-- Threshold unit clauses forcing `B i j = val`. -/
def unitsOf (i j : Fin 35) (val : Nat) : CNF :=
  (List.range (cap i j)).map fun v0 =>
    if v0 + 1 ≤ val then [tl i j (v0 + 1)] else [-tl i j (v0 + 1)]

def nfUnits : CNF :=
  (List.finRange 35).flatMap fun i => (List.finRange 35).flatMap fun j =>
    match nfVal i j with
    | some val => unitsOf i j val
    | none => []

theorem unitsOf_true (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) (i j : Fin 35)
    (val : Nat) (h : M.B i j = val) : evalCNF (fullAssign M l) (unitsOf i j val) = true := by
  unfold unitsOf
  rw [evalCNF_map, List.all_eq_true]
  intro v0 hv0
  have hv : v0 < cap i j := List.mem_range.mp hv0
  show evalClause _ (if v0 + 1 ≤ val then [tl i j (v0 + 1)] else [-tl i j (v0 + 1)]) = true
  if hle : v0 + 1 ≤ val then
    rw [if_pos hle, evalClause_single, eval_tl M l i j (v0 + 1) (by omega)]
    exact decide_eq_true (by omega)
  else
    rw [if_neg hle, evalClause_single, eval_neg_tl M l i j (v0 + 1) (by omega) (by omega),
      decide_eq_false (by omega)]
    rfl

theorem nfUnits_true (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit)) (hN : NormalC M) :
    evalCNF (fullAssign M l) nfUnits = true := by
  unfold nfUnits
  rw [evalCNF_flatMap, List.all_eq_true]
  intro i _
  rw [evalCNF_flatMap, List.all_eq_true]
  intro j _
  show evalCNF _ (match nfVal i j with
    | some val => unitsOf i j val
    | none => []) = true
  cases h : nfVal i j with
  | none => rfl
  | some val => exact unitsOf_true M l i j val (nfVal_sound M hN i j val h)

/-- `cnfFixed3 4` plus the normal-form units (same variables). -/
def cnfFixed3NF : Nat × CNF := ((cnfFixed3 4).1, (cnfFixed3 4).2 ++ nfUnits)

theorem cnfFixed3NF_sound (M : Z3Fixed3OrbitMatrix) (htr : topologicalTrace35 M.B = 4)
    (hN : NormalC M) : Satisfiable cnfFixed3NF.2 :=
  ⟨fullAssign M (allSpecs 4), by
    show evalCNF _ ((cnfFixed3 4).2 ++ nfUnits) = true
    rw [evalCNF_append, cnfFixed3_eval M 4 htr, nfUnits_true M _ hN]
    rfl⟩

/-- No fixed-3 orbit matrix of trace 4 once `cnfFixed3NF` is refuted. -/
theorem no_trace4_of_cnfNF (h : ¬ Satisfiable cnfFixed3NF.2) (M : Z3Fixed3OrbitMatrix)
    (htr : topologicalTrace35 M.B = 4) : False := by
  obtain ⟨M', htr', hN⟩ := exists_normalC M
  exact h (cnfFixed3NF_sound M' (htr'.trans htr) hN)

end Cnf
end Z3Fixed3OrbitMatrix

/-- Graph level: an order-3 automorphism with three fixed points is excluded by the
    refutation of `cnfFixed3NF`. -/
theorem conway_no_z3_fixed3_of_cnfNF
    (h : ¬ ConwayCNF.Satisfiable Z3Fixed3OrbitMatrix.Cnf.cnfFixed3NF.2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧
      ∃ (g : Fin 99 → Fin 99),
        (Function.CBijective g) ∧
        (g^[3] = id) ∧
        (∃ (f1 f2 f3 : Fin 99), f1 ≠ f2 ∧ f2 ≠ f3 ∧ f1 ≠ f3 ∧
          g f1 = f1 ∧ g f2 = f2 ∧ g f3 = f3 ∧
          (∀ i, g i = i → i = f1 ∨ i = f2 ∨ i = f3)) ∧
        (∀ i j, A (g i) (g j) = A i j) := by
  rintro ⟨A, hA, g, _hb, h3, ⟨f1, f2, f3, h12, h23, h13, hf1, hf2, hf3, hfix⟩, hiso⟩
  exact Z3Fixed3OrbitMatrix.Cnf.no_trace4_of_cnfNF h _
    (Z3Fixed3Mod3.induced_trace_four A hA g h3 hiso f1 f2 f3 h12 h23 h13 hf1 hf2 hf3 hfix)

#print axioms Z3Fixed3OrbitMatrix.Cnf.nfVal_sound
#print axioms Z3Fixed3OrbitMatrix.Cnf.nfUnits_true
#print axioms Z3Fixed3OrbitMatrix.Cnf.cnfFixed3NF_sound
#print axioms Z3Fixed3OrbitMatrix.Cnf.no_trace4_of_cnfNF
#print axioms conway_no_z3_fixed3_of_cnfNF

end Matrix99
