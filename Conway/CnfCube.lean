/-
  Conway/CnfCube.lean

  Cube-and-conquer certificates.  A `CubeTree` is a binary decision tree whose internal nodes
  split on a variable v (left: v true, right: v false).  Its leaves are the cubes: the lists
  of unit literals along the paths.

  `unsat_of_cubes`: if every cube CNF `F ++ units(path)` is unsatisfiable, then `F` is
  unsatisfiable.  The tree makes the case split exhaustive by construction, so a lookahead
  cuber (e.g. march_cu) can split one hard Lean-exported CNF into many small ones, each
  refuted by CaDiCaL + drat-trim, and the refutation of `F` follows in Lean.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.Z3FpfCNF

namespace ConwayCNF

/-- A decision tree on variables. -/
inductive CubeTree where
  | leaf : CubeTree
  | node : Nat → CubeTree → CubeTree → CubeTree

namespace CubeTree

/-- The cubes (paths) of the tree, as lists of literals. -/
def cubes : CubeTree → List (List Lit)
  | leaf => [[]]
  | node v l r => (cubes l).map (fun p => (v : Int) :: p) ++ (cubes r).map (fun p => -(v : Int) :: p)

/-- Every split variable is positive. -/
def wf : CubeTree → Bool
  | leaf => true
  | node v l r => decide (0 < v) && wf l && wf r

/-- Number of cubes. -/
def size : CubeTree → Nat
  | leaf => 1
  | node _ l r => size l + size r

end CubeTree

/-- The unit clauses of a cube. -/
def units (p : List Lit) : CNF := p.map fun x => [x]

theorem evalCNF_units (τ : Nat → Bool) (p : List Lit) :
    evalCNF τ (units p) = p.all (evalLit τ) := by
  unfold units
  rw [evalCNF_map]
  apply congrArg
  funext x
  exact evalClause_single τ x

theorem unsat_of_cubes_aux (F : CNF) :
    ∀ (T : CubeTree), T.wf = true → ∀ pre : List Lit,
      (∀ p ∈ T.cubes, ¬ Satisfiable (F ++ units (pre ++ p))) →
      ¬ Satisfiable (F ++ units pre)
  | .leaf, _, pre, h => by
    have := h [] (by unfold CubeTree.cubes; exact List.mem_singleton_self _)
    rw [List.append_nil] at this
    exact this
  | .node v l r, hwf, pre, h => by
    unfold CubeTree.wf at hwf
    rw [Bool.and_eq_true, Bool.and_eq_true] at hwf
    obtain ⟨⟨hv, hl⟩, hr⟩ := hwf
    have hv' : 0 < v := of_decide_eq_true hv
    have ihl := unsat_of_cubes_aux F l hl (pre ++ [(v : Int)]) (fun p hp => by
      have := h ((v : Int) :: p) (by
        unfold CubeTree.cubes
        exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      rw [List.append_assoc, List.singleton_append]
      exact this)
    have ihr := unsat_of_cubes_aux F r hr (pre ++ [-(v : Int)]) (fun p hp => by
      have := h (-(v : Int) :: p) (by
        unfold CubeTree.cubes
        exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      rw [List.append_assoc, List.singleton_append]
      exact this)
    intro ⟨τ, hτ⟩
    rw [evalCNF_append, Bool.and_eq_true, evalCNF_units] at hτ
    obtain ⟨hF, hpre⟩ := hτ
    cases e : τ v with
    | true =>
      apply ihl
      refine ⟨τ, ?_⟩
      rw [evalCNF_append, Bool.and_eq_true, evalCNF_units, List.all_append, Bool.and_eq_true]
      refine ⟨hF, hpre, ?_⟩
      rw [List.all_cons, List.all_nil, Bool.and_true, evalLit_pos τ v hv', e]
    | false =>
      apply ihr
      refine ⟨τ, ?_⟩
      rw [evalCNF_append, Bool.and_eq_true, evalCNF_units, List.all_append, Bool.and_eq_true]
      refine ⟨hF, hpre, ?_⟩
      rw [List.all_cons, List.all_nil, Bool.and_true, evalLit_negv τ v hv', e]
      rfl

/-- Cube-and-conquer: refuting every cube refutes the formula. -/
theorem unsat_of_cubes (F : CNF) (T : CubeTree) (hwf : T.wf = true)
    (h : ∀ p ∈ T.cubes, ¬ Satisfiable (F ++ units p)) : ¬ Satisfiable F := by
  have := unsat_of_cubes_aux F T hwf [] (fun p hp => by rw [List.nil_append]; exact h p hp)
  unfold units at this
  rw [List.map_nil, List.append_nil] at this
  exact this

/-- The cubes of a tree, one per line, as DIMACS unit literals (for rebuilding the cube CNFs
    as base CNF + units, with the base checked against the Lean export by sha256). -/
def CubeTree.cubesText (T : CubeTree) : String :=
  String.join (T.cubes.map fun p => String.intercalate " " (p.map toString) ++ "\n")

#print axioms unsat_of_cubes

end ConwayCNF
