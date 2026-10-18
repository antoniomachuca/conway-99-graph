/-
  Conway/Z2Cube.lean

  Domain-chosen cube trees for the hZ2 subcase CNFs `cnfZ2b n y1 s` of `Conway/Z2Cases2.lean`.

  In a flip-invariant Conway residual every flip orbit {y, flip84 y} has exactly one partner
  orbit {k, flip84 k}: the common neighbours of y and flip84 y (`Conway/Z2Partner.lean`).  In
  the CNF this is the counter on the AND variables a(y, k, flip84 y) ↔ x(y, k) ∧ x(k, flip84 y)
  (pair (y, flip84 y), K value 2).  The trees below branch on these AND variables:

  * `chain var sub ks`: leaf i sets var ks[i] true (then continues with `sub ks[i]`) and
    var ks[0..i) false; one last leaf sets all of them false;
  * `tree1 U y2`: the partner of y2 among the orbits not listed in U;
  * `tree2 U y2 y3`: the partner of y2, then the partner of y3 (skipped when y3 is the
    partner of y2).

  Soundness does not depend on the choice of variables: `ConwayCNF.unsat_of_cubes` covers any
  well-formed tree.  The choice only affects how hard the cube CNFs are.

  Status: the bridge theorems are PROVED if `#print axioms` below lists only
  [propext, Quot.sound]; the cube CNFs are NOT refuted here.
-/
import Conway.CnfCube
import Conway.Z2Cases2

namespace Matrix99
namespace Z2Block
namespace Cube
open ConwayCNF

/-- Splits on `var k` for k in the list; the true branch of k continues with `sub k`. -/
def chain (var : Fin 84 → Nat) (sub : Fin 84 → CubeTree) : List (Fin 84) → CubeTree
  | [] => .leaf
  | k :: ks => .node (var k) (sub k) (chain var sub ks)

/-- The AND variable a(y, k, flip84 y): k and flip84 k are common neighbours of y, flip84 y. -/
def pv (y k : Fin 84) : Nat := Cnf.andvar y k (flip84 y)

/-- Orbit representatives k < flip84 k whose orbit is not the orbit of an element of `used`. -/
def freeReps (used : List (Fin 84)) : List (Fin 84) :=
  (List.finRange 84).filter fun k =>
    decide (k.val < (flip84 k).val) &&
      !(used.any fun u => u.val == k.val || u.val == (flip84 k).val)

def sameOrbit (a b : Fin 84) : Bool := a.val == b.val || a.val == (flip84 b).val

def tree1 (U : List (Fin 84)) (y2 : Fin 84) : CubeTree :=
  chain (pv y2) (fun _ => .leaf) (freeReps (y2 :: U))

def tree2 (U : List (Fin 84)) (y2 y3 : Fin 84) : CubeTree :=
  chain (pv y2)
    (fun r => if sameOrbit r y3 then .leaf
      else chain (pv y3) (fun _ => .leaf) (freeReps (y3 :: r :: y2 :: U)))
    (freeReps (y2 :: U))

/-! ## Subcase Z2_c2_s2: cy0 = 0 has partner orbit {1, 12}, y1c2 = 44 has partner {2, 15} -/

def s2 : Fin 84 := ⟨2, by decide⟩
def U22 : List (Fin 84) := [cy0, cn2, y1c2, s2]
def y2a : Fin 84 := (freeReps U22).headD cy0
def y3a : Fin 84 := ((freeReps U22).drop 1).headD cy0

def treeA1 : CubeTree := tree1 U22 y2a
def treeA2 : CubeTree := tree2 U22 y2a y3a

theorem treeA1_wf : treeA1.wf = true := by decide +kernel
theorem treeA2_wf : treeA2.wf = true := by decide +kernel

theorem z2_c2_s2_of_cubes1
    (h : ∀ p ∈ treeA1.cubes, ¬ Satisfiable ((cnfZ2b cn2 y1c2 s2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b cn2 y1c2 s2).2 :=
  unsat_of_cubes _ treeA1 treeA1_wf h

theorem z2_c2_s2_of_cubes2
    (h : ∀ p ∈ treeA2.cubes, ¬ Satisfiable ((cnfZ2b cn2 y1c2 s2).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2b cn2 y1c2 s2).2 :=
  unsat_of_cubes _ treeA2 treeA2_wf h

#print axioms z2_c2_s2_of_cubes1
#print axioms z2_c2_s2_of_cubes2

end Cube
end Z2Block
end Matrix99
