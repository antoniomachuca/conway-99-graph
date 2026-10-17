/-
  Conway/Z3FpfCNFT6L.lean

  The t = 6 CNFs `cnfT6 n` strengthened with the local structure around the
  triangle orbit 0 (Conway/Z3FpfT6Local.lean), as exact counting specs:

  * for every neighbour orbit j ∈ P: Σ_{k ∈ P, k ≠ j} S k j 0 = 1 and
    Σ_{k ∈ P} S k j 1 = 1;
  * for every other orbit j ≠ 0 and every shift s: Σ_{k ∈ P} S k j s = 2.

  `cnfT6L_sound`: `SysT6 n G → Satisfiable (cnfT6L n).2`, so the six formulas
  `cnfT6L n` (n = 0 … 5) being unsatisfiable excludes the t = 6 branch
  (`conway_no_z3_fpf_t6_of_cnfL`).

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound]; the
  unsatisfiability of the six CNFs is NOT established here.
-/
import Conway.Z3FpfT6Local

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z3FpfGroupRing
namespace CnfT6L
open CnfT27 CnfT6 T6 T6L

/-! ## The local specs -/

def Pl (n : Nat) : List (Fin 33) := (List.finRange 33).filter fun k => decide (P n k)
def Fl (n : Nat) : List (Fin 33) :=
  (List.finRange 33).filter fun k => decide (1 ≤ k.val ∧ ¬ P n k)

/-- shift-0 matching column of `j ∈ P` -/
def specA (n : Nat) (j : Fin 33) : Nat × List Lit :=
  (1, ((List.finRange 33).filter fun k => decide (P n k ∧ k ≠ j)).map fun k => litOf k j 0)

/-- column of `j` at shift `s` restricted to `P`, with bound `b` -/
def specS (n b : Nat) (j : Fin 33) (s : Fin 3) : Nat × List Lit :=
  (b, (Pl n).map fun k => litOf k j s)

def localSpecs (n : Nat) : List (Nat × List Lit) :=
  (Pl n).flatMap (fun j => [specA n j, specS n 1 j 1]) ++
  (Fl n).flatMap (fun j => (List.finRange 3).map (specS n 2 j))

def eqSpecsL (n : Nat) : List (Nat × List Lit) := eqSpecs6 n ++ localSpecs n

def cnfT6L (n : Nat) : Nat × CNF :=
  (baseVars - 1 + specAux (eqSpecsL n ++ geSpecs6 n),
   andClauses ++ triUnits6 ++ gaugeClauses ++ row0Clauses6 n ++
     (((allocSpecs (eqSpecsL n) baseVars).flatMap fun sp => eqEncode sp.base sp.lits sp.b) ++
      ((allocSpecs (geSpecs6 n) (baseVars + specAux (eqSpecsL n))).flatMap fun sp =>
        geEncode sp.base sp.lits sp.b)))

/-! ## Literal facts -/

theorem litOf_ne_zero' {k j : Fin 33} {s : Fin 3} (h : k ≠ j ∨ s ≠ 0) : litOf k j s ≠ 0 := by
  rcases h with h | h
  · exact litOf_ne_zero h
  · if hkj : k = j then
      subst hkj
      have e : litOf k k s = ((dvar k : Nat) : Int) := by
        unfold litOf; rw [if_pos rfl, if_neg h]
      rw [e]
      exact Int.ne_of_gt (Int.natCast_pos.mpr (by unfold dvar; omega))
    else exact litOf_ne_zero hkj

theorem mem_specA {n : Nat} {j : Fin 33} {x : Lit} (hx : x ∈ (specA n j).2) :
    ∃ k, k ≠ j ∧ x = litOf k j 0 := by
  rcases List.mem_map.mp hx with ⟨k, hk, e⟩
  exact ⟨k, (of_decide_eq_true (List.mem_filter.mp hk).2).2, e.symm⟩

theorem mem_specS {n b : Nat} {j : Fin 33} {s : Fin 3} {x : Lit} (hx : x ∈ (specS n b j s).2) :
    ∃ k, P n k ∧ x = litOf k j s := by
  rcases List.mem_map.mp hx with ⟨k, hk, e⟩
  exact ⟨k, of_decide_eq_true (List.mem_filter.mp hk).2, e.symm⟩

/-- every literal of a local spec is a nonzero `litOf` -/
theorem local_lit (n : Nat) (pr : Nat × List Lit) (hm : pr ∈ localSpecs n) (x : Lit)
    (hx : x ∈ pr.2) : ∃ k j s, (k ≠ j ∨ s ≠ 0) ∧ x = litOf k j s := by
  unfold localSpecs at hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_flatMap.mp h1 with ⟨j, _, hj⟩
    rcases List.mem_cons.mp hj with e | hj'
    · subst e
      obtain ⟨k, hk, e⟩ := mem_specA hx
      exact ⟨k, j, 0, Or.inl hk, e⟩
    · rw [List.mem_singleton] at hj'
      subst hj'
      obtain ⟨k, _, e⟩ := mem_specS hx
      exact ⟨k, j, 1, Or.inr (by decide), e⟩
  · rcases List.mem_flatMap.mp h2 with ⟨j, hjF, hj⟩
    rcases List.mem_map.mp hj with ⟨s, _, e⟩
    subst e
    obtain ⟨k, hk, e⟩ := mem_specS hx
    have hjP : ¬ P n j := (of_decide_eq_true (List.mem_filter.mp hjF).2).2
    exact ⟨k, j, s, Or.inl (fun hkj => hjP (hkj ▸ hk)), e⟩

theorem allL_ne_zero (n : Nat) (pr : Nat × List Lit) (hm : pr ∈ eqSpecsL n ++ geSpecs6 n)
    (x : Lit) (hx : x ∈ pr.2) : x ≠ 0 := by
  unfold eqSpecsL at hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_append.mp h1 with he | hl
    · exact all_lits_ne_zero n pr (List.mem_append_left _ he) x hx
    · obtain ⟨k, j, s, hks, rfl⟩ := local_lit n pr hl x hx
      exact litOf_ne_zero' hks
  · exact all_lits_ne_zero n pr (List.mem_append_right _ h2) x hx

theorem allL_natAbs (n : Nat) (pr : Nat × List Lit) (hm : pr ∈ eqSpecsL n ++ geSpecs6 n)
    (x : Lit) (hx : x ∈ pr.2) : x.natAbs < baseVars := by
  unfold eqSpecsL at hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_append.mp h1 with he | hl
    · exact all_lits_natAbs n pr (List.mem_append_left _ he) x hx
    · obtain ⟨k, j, s, _, rfl⟩ := local_lit n pr hl x hx
      exact Nat.lt_of_le_of_lt (litOf_natAbs_le k j s) (by unfold baseVars; omega)
  · exact all_lits_natAbs n pr (List.mem_append_right _ h2) x hx

/-! ## Counting -/

theorem count_specS (G : Z3FpfGroupRing) (n b : Nat) (j : Fin 33) (s : Fin 3) :
    countLits (baseAssign G) (specS n b j s).2 =
      sumFin (fun k => if P n k ∧ G.S k j s = true then 1 else 0) := by
  show countLits (baseAssign G) ((Pl n).map fun k => litOf k j s) = _
  unfold Pl
  rw [countLits_map, map_filter_sum]
  unfold sumFin
  apply congrArg List.sum
  apply map_congr_mem
  intro k _
  rw [litVal_litOf]
  if hp : P n k then
    rw [if_pos hp]
    if hs : G.S k j s = true then rw [if_pos hs, if_pos ⟨hp, hs⟩]
    else rw [if_neg hs, if_neg (fun hc : P n k ∧ G.S k j s = true => hs hc.2)]
  else
    rw [if_neg hp, if_neg (fun hc : P n k ∧ G.S k j s = true => hp hc.1)]

theorem count_specA (G : Z3FpfGroupRing) (n : Nat) (j : Fin 33) :
    countLits (baseAssign G) (specA n j).2 =
      sumFin (fun k => if P n k ∧ G.S k j 0 = true then 1 else 0) := by
  show countLits (baseAssign G)
    (((List.finRange 33).filter fun k => decide (P n k ∧ k ≠ j)).map fun k => litOf k j 0) = _
  rw [countLits_map, map_filter_sum]
  unfold sumFin
  apply congrArg List.sum
  apply map_congr_mem
  intro k _
  rw [litVal_litOf]
  if hkj : k = j then
    subst hkj
    rw [if_neg (fun hc : P n k ∧ k ≠ k => hc.2 rfl), G.loopless k,
      if_neg (fun hc : P n k ∧ false = true => Bool.false_ne_true hc.2)]
  else if hp : P n k then
    rw [if_pos ⟨hp, hkj⟩]
    if hs : G.S k j 0 = true then rw [if_pos hs, if_pos ⟨hp, hs⟩]
    else rw [if_neg hs, if_neg (fun hc : P n k ∧ G.S k j 0 = true => hs hc.2)]
  else
    rw [if_neg (fun hc : P n k ∧ k ≠ j => hp hc.1),
      if_neg (fun hc : P n k ∧ G.S k j 0 = true => hp hc.1)]

theorem count_local (G : Z3FpfGroupRing) (n : Nat) (h : SysT6 n G) (pr : Nat × List Lit)
    (hm : pr ∈ localSpecs n) : countLits (baseAssign G) pr.2 = pr.1 := by
  unfold localSpecs at hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_flatMap.mp h1 with ⟨j, hjP, hj⟩
    have hp : P n j := of_decide_eq_true (List.mem_filter.mp hjP).2
    rcases List.mem_cons.mp hj with e | hj'
    · subst e
      rw [count_specA]
      exact lemA h j hp
    · rw [List.mem_singleton] at hj'
      subst hj'
      rw [count_specS]
      exact lemB1 h j hp
  · rcases List.mem_flatMap.mp h2 with ⟨j, hjF, hj⟩
    rcases List.mem_map.mp hj with ⟨s, _, e⟩
    subst e
    have hjF' := of_decide_eq_true (List.mem_filter.mp hjF).2
    rw [count_specS]
    exact lemC h j hjF'.1 hjF'.2 s

/-! ## Soundness -/

/-- The explicit satisfying assignment of `cnfT6L n` built from a frame. -/
theorem cnfT6L_eval (n : Nat) (G : Z3FpfGroupRing) (h : SysT6 n G) :
    evalCNF (extAll (baseAssign G) (allocSpecs (eqSpecsL n ++ geSpecs6 n) baseVars))
      (cnfT6L n).2 = true := by
  obtain ⟨htri, hgauge, hrow, hcnt⟩ := h
  let L := eqSpecsL n ++ geSpecs6 n
  show evalCNF _ (andClauses ++ triUnits6 ++ gaugeClauses ++ row0Clauses6 n ++
      (((allocSpecs (eqSpecsL n) baseVars).flatMap fun sp => eqEncode sp.base sp.lits sp.b) ++
       ((allocSpecs (geSpecs6 n) (baseVars + specAux (eqSpecsL n))).flatMap fun sp =>
         geEncode sp.base sp.lits sp.b))) = true
  rw [evalCNF_append, evalCNF_append, evalCNF_append, evalCNF_append]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨andClauses_true G L, triUnits6_true G L htri⟩,
    gaugeClauses_true G L hgauge⟩, row0Clauses6_true G L n hrow⟩, ?_⟩
  apply allocBlocks_eq_ge_true (baseAssign G) (eqSpecsL n) (geSpecs6 n) baseVars
    (allL_natAbs n) (by unfold baseVars; omega) (allL_ne_zero n)
  · intro pr hpr
    unfold eqSpecsL at hpr
    rcases List.mem_append.mp hpr with he | hl
    · unfold eqSpecs6 at he
      rcases List.mem_append.mp he with he' | ha
      · exact eqSpecs_count G pr he'
      · rw [List.mem_singleton] at ha
        subst ha
        exact count_a0 G n hcnt
    · exact count_local G n ⟨htri, hgauge, hrow, hcnt⟩ pr hl
  · exact count_ge G n hcnt

theorem cnfT6L_sound (n : Nat) (G : Z3FpfGroupRing) (h : SysT6 n G) :
    Satisfiable (cnfT6L n).2 :=
  ⟨_, cnfT6L_eval n G h⟩

end CnfT6L
end Z3FpfGroupRing

/-- The t = 6 branch is excluded once the six strengthened CNFs are refuted. -/
theorem conway_no_z3_fpf_t6_of_cnfL
    (h : ∀ n, n ≤ 5 → ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6L.cnfT6L n).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ g : Fin 99 → Fin 99,
      IsZ3FpfAutomorphism A g ∧
      sumFin (fun x : Fin 99 => if A x (g x) = 1 then (1 : Nat) else 0) = 18 := by
  apply Z3FpfGroupRing.T6.conway_no_z3_fpf_t6
  intro n hn ⟨G, hG⟩
  exact h n hn (Z3FpfGroupRing.CnfT6L.cnfT6L_sound n G hG)

#print axioms Z3FpfGroupRing.CnfT6L.cnfT6L_sound
#print axioms conway_no_z3_fpf_t6_of_cnfL

end Matrix99
