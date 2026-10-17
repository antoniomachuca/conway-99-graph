/-
  Conway/Z3FpfCNFT6S.lean

  The strengthened t = 6 CNFs `cnfT6L n` plus unit clauses fixing the shift-0
  matching σ inside the 12 neighbour orbits `P n` to the canonical pattern
  `cp n b` of `Conway/Z3FpfT6Sigma.lean` (`sigma_normal`).

  There is one formula `cnfT6S n b` per level `n ≤ 5` and per number `b` of
  T-N pairs with `b ≤ n` and `n - b` even: 12 formulas in total.

  `no_sysT6_of_cnfS`: if every `cnfT6S n b` of level `n` is unsatisfiable, no
  frame satisfies `SysT6 n`.  `no_sysT6_of_cnfS'` drops the case (2, 0), which
  `T6P.no_case_2_0` (Conway/Z3FpfT6Pair.lean) excludes in Lean: 11 CNFs remain.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound]; the
  unsatisfiability of the 12 CNFs is NOT established here.
-/
import Conway.Z3FpfT6Pair
import Conway.Z3FpfCNFT6L

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z3FpfGroupRing
namespace CnfT6S
open CnfT27 CnfT6 CnfT6L T6 T6L T6S

/-- unit clauses fixing `S i j 0` for `i ≠ j` in `P n` to the matching `cp n b` -/
def sigmaUnits (n b : Nat) : CNF :=
  (Pl n).flatMap fun i => ((Pl n).filter fun j => decide (i ≠ j)).map fun j =>
    [if i.val = cp n b j.val then litOf i j 0 else -litOf i j 0]

def cnfT6S (n b : Nat) : Nat × CNF := ((cnfT6L n).1, (cnfT6L n).2 ++ sigmaUnits n b)

/-- The `(n, b)` cases: `b ≤ n` and `n - b` even. -/
def casesT6S : List (Nat × Nat) :=
  [(0, 0), (1, 1), (2, 0), (2, 2), (3, 1), (3, 3), (4, 0), (4, 2), (4, 4),
   (5, 1), (5, 3), (5, 5)]

theorem sigmaUnits_true (G : Z3FpfGroupRing) (l : List (Nat × List Lit)) (n b : Nat)
    (hs : ∀ i j : Fin 33, P n i → P n j → (G.S i j 0 = true ↔ i.val = cp n b j.val)) :
    evalCNF (extAll (baseAssign G) (allocSpecs l baseVars)) (sigmaUnits n b) = true := by
  rw [evalCNF, List.all_eq_true]
  intro c hm
  unfold sigmaUnits at hm
  rcases List.mem_flatMap.mp hm with ⟨i, hi, hm2⟩
  rcases List.mem_map.mp hm2 with ⟨j, hj, hc⟩
  subst hc
  have hiP : P n i := of_decide_eq_true (List.mem_filter.mp hi).2
  have hjf := List.mem_filter.mp hj
  have hjP : P n j := of_decide_eq_true (List.mem_filter.mp hjf.1).2
  have hij : i ≠ j := of_decide_eq_true hjf.2
  have hev := evalLit_litOf_ext G l i j 0
  have hS := hs i j hiP hjP
  rw [evalClause, List.any_eq_true]
  if hm' : i.val = cp n b j.val then
    refine ⟨litOf i j 0, by rw [if_pos hm']; exact List.mem_singleton_self _, ?_⟩
    rw [hev]
    exact hS.mpr hm'
  else
    refine ⟨-litOf i j 0, by rw [if_neg hm']; exact List.mem_singleton_self _, ?_⟩
    rw [evalLit_neg _ _ (litOf_ne_zero hij), hev]
    have hf : G.S i j 0 = false := by
      cases hsv : G.S i j 0
      · rfl
      · exact absurd (hS.mp hsv) hm'
    rw [hf]
    rfl

theorem cnfT6S_sound (n b : Nat) (G : Z3FpfGroupRing) (h : SysT6 n G)
    (hs : ∀ i j : Fin 33, P n i → P n j → (G.S i j 0 = true ↔ i.val = cp n b j.val)) :
    Satisfiable (cnfT6S n b).2 := by
  refine ⟨extAll (baseAssign G) (allocSpecs (eqSpecsL n ++ geSpecs6 n) baseVars), ?_⟩
  show evalCNF _ ((cnfT6L n).2 ++ sigmaUnits n b) = true
  rw [evalCNF_append, cnfT6L_eval n G h, sigmaUnits_true G _ n b hs]
  rfl

/-- One level of the t = 6 branch is excluded once its σ cases are refuted. -/
theorem no_sysT6_of_cnfS (n : Nat) (hn : n ≤ 5)
    (hu : ∀ b, b ≤ n → (n - b) % 2 = 0 → ¬ Satisfiable (cnfT6S n b).2) :
    ¬ ∃ G, SysT6 n G := by
  intro ⟨G, hG⟩
  obtain ⟨b, hb, hpar, G', hG', hs⟩ := sigma_normal hn hG
  exact hu b hb hpar (cnfT6S_sound n b G' hG' hs)

/-- Same as `no_sysT6_of_cnfS` without the case (2, 0), excluded by `T6P.no_case_2_0`. -/
theorem no_sysT6_of_cnfS' (n : Nat) (hn : n ≤ 5)
    (hu : ∀ b, b ≤ n → (n - b) % 2 = 0 → ¬ (n = 2 ∧ b = 0) →
      ¬ Satisfiable (cnfT6S n b).2) :
    ¬ ∃ G, SysT6 n G := by
  intro ⟨G, hG⟩
  obtain ⟨b, hb, hpar, G', hG', hs⟩ := sigma_normal hn hG
  if hc : n = 2 ∧ b = 0 then
    obtain ⟨rfl, rfl⟩ := hc
    have h12 : G'.S 1 2 0 = true := (hs 1 2 (by decide) (by decide)).mpr (by decide)
    exact T6P.no_case_2_0 hG' h12
  else
    exact hu b hb hpar hc (cnfT6S_sound n b G' hG' hs)

/-- The list `casesT6S` covers every `(n, b)` with `n ≤ 5`, `b ≤ n`, `n - b` even. -/
theorem mem_casesT6S : ∀ n, n ≤ 5 → ∀ b, b ≤ n → (n - b) % 2 = 0 → (n, b) ∈ casesT6S := by
  intro n hn b hb hpar
  have key : ∀ n ∈ List.range 6, ∀ b ∈ List.range 6,
      (b ≤ n ∧ (n - b) % 2 = 0) → (n, b) ∈ casesT6S := by decide
  exact key n (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega)) ⟨hb, hpar⟩

end CnfT6S
end Z3FpfGroupRing

/-- The t = 6 branch is excluded once the σ-normalized CNFs other than (2, 0) are
    refuted (11 CNFs; the case (2, 0) is `T6P.no_case_2_0`). -/
theorem conway_no_z3_fpf_t6_of_cnfS
    (h : ∀ nb ∈ Z3FpfGroupRing.CnfT6S.casesT6S, nb ≠ (2, 0) →
      ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6S.cnfT6S nb.1 nb.2).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ g : Fin 99 → Fin 99,
      IsZ3FpfAutomorphism A g ∧
      sumFin (fun x : Fin 99 => if A x (g x) = 1 then (1 : Nat) else 0) = 18 := by
  apply Z3FpfGroupRing.T6.conway_no_z3_fpf_t6
  intro n hn
  exact Z3FpfGroupRing.CnfT6S.no_sysT6_of_cnfS' n hn fun b hb hpar hc =>
    h (n, b) (Z3FpfGroupRing.CnfT6S.mem_casesT6S n hn b hb hpar)
      (fun e => hc ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)

#print axioms Z3FpfGroupRing.CnfT6S.cnfT6S_sound
#print axioms Z3FpfGroupRing.CnfT6S.no_sysT6_of_cnfS
#print axioms Z3FpfGroupRing.CnfT6S.no_sysT6_of_cnfS'
#print axioms Z3FpfGroupRing.CnfT6S.mem_casesT6S
#print axioms conway_no_z3_fpf_t6_of_cnfS

end Matrix99
