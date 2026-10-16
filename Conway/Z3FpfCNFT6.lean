import Conway.Z3FpfCNFT27
import Conway.Z3FpfCNFIneq
import Conway.Z3FpfT6

/-!
# Concrete CNF generator for the `t = 6` group-ring systems `SysT6 n`

Same variable layout, AND gadgets, gauge clauses and group-ring equation
specs as `Conway/Z3FpfCNFT27.lean`; t = 6 triangle units (`d(i)` iff
`i < 6`) and row-0 units (`Row0T6 n`); the counting cuts of `CountT6 n`:

* exact Eq A₀ of orbit 0 (`eqEncode`);
* `≥ 12 - n` on every triangle-row mass, `≥ 8` on every non-triangle-row
  mass, `≥ 54` on the total triangle-row mass (`geEncode`).

`cnfT6_sound`: `SysT6 n G → Satisfiable (cnfT6 n).2`, so the six formulas
`n = 0 … 5` being unsatisfiable excludes the t = 6 branch
(`conway_no_z3_fpf_t6_of_cnf`).

Status: PROVED if `#print axioms` lists only [propext, Quot.sound]; the
unsatisfiability of the six CNFs is NOT established here.
-/

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z3FpfGroupRing
namespace CnfT6
open CnfT27 T6

-- ---------------------------------------------------------------------------
-- Clauses specific to t = 6

/-- `d(i)` for `i < 6`, `¬d(i)` for `i ≥ 6` -/
def triUnits6 : CNF :=
  (List.finRange 33).map fun i => [if i.val < 6 then (dvar i : Lit) else -(dvar i : Lit)]

/-- row-0 unit clauses fixing `S 0 j s` for `j ≥ 1` (layout of `Row0T6 n`) -/
def row0Clauses6 (n : Nat) : CNF :=
  ((List.finRange 33).filter fun j => decide (1 ≤ j.val)).flatMap fun j =>
    (List.finRange 3).map fun s =>
      [if s = 0 ∧ ((1 ≤ j.val ∧ j.val ≤ n) ∨ (6 ≤ j.val ∧ j.val < 6 + (12 - n)))
        then litOf 0 j s else -litOf 0 j s]

/-- literals of the mass of row `k` on positions `≥ 6` other than `k` -/
def massLits (k : Fin 33) : List Lit :=
  ((List.finRange 33).filter fun j => decide (6 ≤ j.val ∧ j ≠ k)).flatMap fun j =>
    (List.finRange 3).map fun s => litOf k j s

/-- concatenated mass literals of the rows selected by `p` -/
def blockLits (p : Fin 33 → Prop) [DecidablePred p] : List Lit :=
  ((List.finRange 33).filter fun k => decide (p k)).flatMap massLits

def a0Spec (n : Nat) : Nat × List Lit :=
  (162 - 3 * (12 - n),
   blockLits (fun k => 1 ≤ k.val ∧ k.val ≤ n) ++
     blockLits (fun k => 6 ≤ k.val ∧ k.val < 6 + (12 - n)))

/-- exact specs: the group-ring equations and Eq A₀ -/
def eqSpecs6 (n : Nat) : List (Nat × List Lit) := eqSpecs ++ [a0Spec n]

/-- at-least specs: row masses and the total triangle-row mass -/
def geSpecs6 (n : Nat) : List (Nat × List Lit) :=
  (((List.finRange 33).filter fun k => decide (k.val < 6)).map fun k => (12 - n, massLits k)) ++
  (((List.finRange 33).filter fun j => decide (6 ≤ j.val)).map fun j => (8, massLits j)) ++
  [(54, blockLits (fun k => k.val < 6))]

def cnfT6 (n : Nat) : Nat × CNF :=
  (baseVars - 1 + specAux (eqSpecs6 n ++ geSpecs6 n),
   andClauses ++ triUnits6 ++ gaugeClauses ++ row0Clauses6 n ++
     (((allocSpecs (eqSpecs6 n) baseVars).flatMap fun sp => eqEncode sp.base sp.lits sp.b) ++
      ((allocSpecs (geSpecs6 n) (baseVars + specAux (eqSpecs6 n))).flatMap fun sp =>
        geEncode sp.base sp.lits sp.b)))

-- ---------------------------------------------------------------------------
-- Literal facts

theorem mem_massLits {k : Fin 33} {x : Lit} (h : x ∈ massLits k) :
    ∃ j s, j ≠ k ∧ x = litOf k j s := by
  unfold massLits at h
  rcases List.mem_flatMap.mp h with ⟨j, hj, h2⟩
  rcases List.mem_map.mp h2 with ⟨s, _, hs⟩
  have hp := of_decide_eq_true (List.mem_filter.mp hj).2
  exact ⟨j, s, hp.2, hs.symm⟩

theorem mem_blockLits {p : Fin 33 → Prop} [DecidablePred p] {x : Lit}
    (h : x ∈ blockLits p) : ∃ k, x ∈ massLits k := by
  unfold blockLits at h
  rcases List.mem_flatMap.mp h with ⟨k, _, h2⟩
  exact ⟨k, h2⟩

theorem massLits_ne_zero {k : Fin 33} {x : Lit} (h : x ∈ massLits k) : x ≠ 0 := by
  obtain ⟨j, s, hjk, rfl⟩ := mem_massLits h
  exact litOf_ne_zero (fun e => hjk e.symm)

theorem massLits_natAbs {k : Fin 33} {x : Lit} (h : x ∈ massLits k) :
    x.natAbs < baseVars := by
  obtain ⟨j, s, _, rfl⟩ := mem_massLits h
  exact Nat.lt_of_le_of_lt (litOf_natAbs_le k j s) (by unfold baseVars; omega)

/-- every literal of a cut spec is a mass literal -/
theorem cut_lit_mass (n : Nat) (pr : Nat × List Lit)
    (hm : pr ∈ [a0Spec n] ∨ pr ∈ geSpecs6 n) (x : Lit) (hx : x ∈ pr.2) :
    ∃ k, x ∈ massLits k := by
  rcases hm with ha | hg
  · rw [List.mem_singleton] at ha
    subst ha
    rcases List.mem_append.mp hx with h | h
    · exact mem_blockLits h
    · exact mem_blockLits h
  · unfold geSpecs6 at hg
    rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨k, _, hk⟩
        subst hk
        exact ⟨k, hx⟩
      · rcases List.mem_map.mp h2 with ⟨j, _, hj⟩
        subst hj
        exact ⟨j, hx⟩
    · rw [List.mem_singleton] at h3
      subst h3
      exact mem_blockLits hx

theorem all_lits_ne_zero (n : Nat) (pr : Nat × List Lit) (hm : pr ∈ eqSpecs6 n ++ geSpecs6 n)
    (x : Lit) (hx : x ∈ pr.2) : x ≠ 0 := by
  unfold eqSpecs6 at hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_append.mp h1 with he | ha
    · exact eqSpecs_lits_ne_zero pr he x hx
    · obtain ⟨k, hk⟩ := cut_lit_mass n pr (Or.inl ha) x hx
      exact massLits_ne_zero hk
  · obtain ⟨k, hk⟩ := cut_lit_mass n pr (Or.inr h2) x hx
    exact massLits_ne_zero hk

theorem all_lits_natAbs (n : Nat) (pr : Nat × List Lit) (hm : pr ∈ eqSpecs6 n ++ geSpecs6 n)
    (x : Lit) (hx : x ∈ pr.2) : x.natAbs < baseVars := by
  unfold eqSpecs6 at hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_append.mp h1 with he | ha
    · exact eqSpecs_lits_natAbs pr he x hx
    · obtain ⟨k, hk⟩ := cut_lit_mass n pr (Or.inl ha) x hx
      exact massLits_natAbs hk
  · obtain ⟨k, hk⟩ := cut_lit_mass n pr (Or.inr h2) x hx
    exact massLits_natAbs hk

-- ---------------------------------------------------------------------------
-- Counting

theorem countLits_massLits (G : Z3FpfGroupRing) (k : Fin 33) :
    countLits (baseAssign G) (massLits k) = imass G k := by
  unfold massLits imass
  rw [countLits_pred_flatMap3 (baseAssign G) (fun j => 6 ≤ j.val ∧ j ≠ k)
    (fun j s => litOf k j s)]
  apply Z3FpfOrbitMatrix.sumFin_congr
  intro j
  if hj : 6 ≤ j.val ∧ j ≠ k then
    rw [if_pos hj, if_pos hj, toOrbitMatrix_B]
    unfold sumFin
    apply congrArg List.sum
    apply map_congr_mem
    intro s _
    exact litVal_litOf G k j s
  else
    rw [if_neg hj, if_neg hj]

theorem countLits_blockLits (G : Z3FpfGroupRing) (p : Fin 33 → Prop) [DecidablePred p] :
    countLits (baseAssign G) (blockLits p) =
      sumFin (fun k => if p k then imass G k else 0) := by
  unfold blockLits
  rw [countLits_flatMap, map_filter_sum]
  unfold sumFin
  apply congrArg List.sum
  apply map_congr_mem
  intro k _
  if hk : p k then
    rw [if_pos hk, if_pos hk, countLits_massLits]
  else
    rw [if_neg hk, if_neg hk]

theorem count_a0 (G : Z3FpfGroupRing) (n : Nat) (h : CountT6 n G) :
    countLits (baseAssign G) (a0Spec n).2 = (a0Spec n).1 := by
  show countLits (baseAssign G) (blockLits (fun k => 1 ≤ k.val ∧ k.val ≤ n) ++
      blockLits (fun k => 6 ≤ k.val ∧ k.val < 6 + (12 - n))) = 162 - 3 * (12 - n)
  rw [countLits_append, countLits_blockLits, countLits_blockLits]
  exact h.2.2.2

theorem count_ge (G : Z3FpfGroupRing) (n : Nat) (h : CountT6 n G)
    (pr : Nat × List Lit) (hm : pr ∈ geSpecs6 n) :
    pr.1 ≤ countLits (baseAssign G) pr.2 := by
  unfold geSpecs6 at hm
  rcases List.mem_append.mp hm with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨k, hkf, hk⟩
      subst hk
      rw [countLits_massLits]
      exact h.1 k (of_decide_eq_true (List.mem_filter.mp hkf).2)
    · rcases List.mem_map.mp h2 with ⟨j, hjf, hj⟩
      subst hj
      rw [countLits_massLits]
      exact h.2.1 j (of_decide_eq_true (List.mem_filter.mp hjf).2)
  · rw [List.mem_singleton] at h3
    subst h3
    show 54 ≤ countLits (baseAssign G) (blockLits (fun k => k.val < 6))
    rw [countLits_blockLits]
    exact h.2.2.1

-- ---------------------------------------------------------------------------
-- Clause-level truth of the t = 6 units

theorem triUnits6_true (G : Z3FpfGroupRing) (l : List (Nat × List Lit))
    (h : Tri6 G) :
    evalCNF (extAll (baseAssign G) (allocSpecs l baseVars)) triUnits6 = true := by
  rw [evalCNF, List.all_eq_true]
  intro c hm
  unfold triUnits6 at hm
  rcases List.mem_map.mp hm with ⟨i, _, hc⟩
  subst hc
  rw [evalClause, List.any_eq_true]
  have hd : extAll (baseAssign G) (allocSpecs l baseVars) (dvar i) = G.S i i 1 := by
    have e := evalLit_ext G l (dvar i : Int)
      (by rw [Int.natAbs_natCast]
          exact Nat.lt_of_le_of_lt (dvar_bounds i).2 (by unfold dvarMax baseVars; omega))
    rw [evalLit_pos _ _ (by unfold dvar; omega),
        evalLit_pos _ _ (by unfold dvar; omega)] at e
    exact e.trans (baseAssign_dvar G i)
  if hlt : i.val < 6 then
    refine ⟨(dvar i : Int), by rw [if_pos hlt]; exact List.mem_singleton_self _, ?_⟩
    rw [evalLit_pos _ _ (by unfold dvar; omega), hd]
    exact (h i).mpr hlt
  else
    refine ⟨-(dvar i : Int), by rw [if_neg hlt]; exact List.mem_singleton_self _, ?_⟩
    rw [evalLit_neg_nat _ _ (by unfold dvar; omega), hd]
    have hs : G.S i i 1 = false := by
      cases hsv : G.S i i 1
      · rfl
      · exact absurd ((h i).mp hsv) hlt
    rw [hs]
    rfl

theorem row0Clauses6_true (G : Z3FpfGroupRing) (l : List (Nat × List Lit)) (n : Nat)
    (h : Row0T6 n G) :
    evalCNF (extAll (baseAssign G) (allocSpecs l baseVars)) (row0Clauses6 n) = true := by
  rw [evalCNF, List.all_eq_true]
  intro c hm
  unfold row0Clauses6 at hm
  rcases List.mem_flatMap.mp hm with ⟨j, hjf, hm2⟩
  rcases List.mem_filter.mp hjf with ⟨_, hj1⟩
  have hj : 1 ≤ j.val := of_decide_eq_true hj1
  rcases List.mem_map.mp hm2 with ⟨s, _, hc⟩
  subst hc
  rw [evalClause, List.any_eq_true]
  have hS := h j hj s
  have hev : evalLit (extAll (baseAssign G) (allocSpecs l baseVars)) (litOf 0 j s) =
      G.S 0 j s := evalLit_litOf_ext G l 0 j s
  have hj0 : (0 : Fin 33) ≠ j := Fin.ne_of_val_ne (by show 0 ≠ j.val; omega)
  if hm' : s = 0 ∧ ((1 ≤ j.val ∧ j.val ≤ n) ∨ (6 ≤ j.val ∧ j.val < 6 + (12 - n))) then
    refine ⟨litOf 0 j s, by rw [if_pos hm']; exact List.mem_singleton_self _, ?_⟩
    rw [hev]
    exact hS.mpr hm'
  else
    refine ⟨-litOf 0 j s, by rw [if_neg hm']; exact List.mem_singleton_self _, ?_⟩
    rw [evalLit_neg _ _ (litOf_ne_zero hj0), hev]
    have hs : G.S 0 j s = false := by
      cases hsv : G.S 0 j s
      · rfl
      · exact absurd (hS.mp hsv) hm'
    rw [hs]
    rfl

-- ---------------------------------------------------------------------------
-- Soundness

theorem cnfT6_sound (n : Nat) (G : Z3FpfGroupRing) (h : SysT6 n G) :
    Satisfiable (cnfT6 n).2 := by
  obtain ⟨htri, hgauge, hrow, hcnt⟩ := h
  let L := eqSpecs6 n ++ geSpecs6 n
  refine ⟨extAll (baseAssign G) (allocSpecs L baseVars), ?_⟩
  show evalCNF _ (andClauses ++ triUnits6 ++ gaugeClauses ++ row0Clauses6 n ++
      (((allocSpecs (eqSpecs6 n) baseVars).flatMap fun sp => eqEncode sp.base sp.lits sp.b) ++
       ((allocSpecs (geSpecs6 n) (baseVars + specAux (eqSpecs6 n))).flatMap fun sp =>
         geEncode sp.base sp.lits sp.b))) = true
  rw [evalCNF_append, evalCNF_append, evalCNF_append, evalCNF_append]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨andClauses_true G L, triUnits6_true G L htri⟩,
    gaugeClauses_true G L hgauge⟩, row0Clauses6_true G L n hrow⟩, ?_⟩
  apply allocBlocks_eq_ge_true (baseAssign G) (eqSpecs6 n) (geSpecs6 n) baseVars
    (all_lits_natAbs n) (by unfold baseVars; omega) (all_lits_ne_zero n)
  · intro pr hpr
    unfold eqSpecs6 at hpr
    rcases List.mem_append.mp hpr with he | ha
    · exact eqSpecs_count G pr he
    · rw [List.mem_singleton] at ha
      subst ha
      exact count_a0 G n hcnt
  · exact count_ge G n hcnt

/-- Six cases `n = 0 … 5` of a predicate cover every `n ≤ 5`. -/
theorem le5_cases (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) : ∀ n, n ≤ 5 → P n
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | 3, _ => h3
  | 4, _ => h4
  | 5, _ => h5
  | m + 6, hn => absurd hn (by omega)

/-- Conditional exclusion of the `t = 6` fixed-point-free order-3 branch,
    reduced to the non-satisfiability of the six exported CNFs `cnfT6 n`,
    `n = 0 … 5`. -/
theorem conway_no_z3_fpf_t6_of_cnf
    (h0 : ¬ Satisfiable (cnfT6 0).2) (h1 : ¬ Satisfiable (cnfT6 1).2)
    (h2 : ¬ Satisfiable (cnfT6 2).2) (h3 : ¬ Satisfiable (cnfT6 3).2)
    (h4 : ¬ Satisfiable (cnfT6 4).2) (h5 : ¬ Satisfiable (cnfT6 5).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ g : Fin 99 → Fin 99,
      IsZ3FpfAutomorphism A g ∧
      sumFin (fun x : Fin 99 => if A x (g x) = 1 then (1 : Nat) else 0) = 18 := by
  have hall := le5_cases (fun n => ¬ Satisfiable (cnfT6 n).2) h0 h1 h2 h3 h4 h5
  apply conway_no_z3_fpf_t6
  intro n hn ⟨G, hG⟩
  exact hall n hn (cnfT6_sound n G hG)

#print axioms le5_cases
#print axioms cnfT6_sound
#print axioms conway_no_z3_fpf_t6_of_cnf

end CnfT6
end Z3FpfGroupRing
end Matrix99
