/-
  Conway/Z2KTypeNFData.lean

  The K-stabilizer normal form of the sparse K-types r = 1..7 (P2, P3, 2P2, C3, P4, P3+P2,
  3P2) and the bridge to hZ2 (docs/hz2_paths/35_ktype_normal_form.md).

  `nfT r` collects the kernel-checked data of Conway/Z2KTypeNFR1.lean … R7.lean.
  `noType_nfT`: if every level-1 case of type r (or all level-2 children of that case) is
  refuted, no flip84-invariant Conway residual has K-vector `repTab[r]`.

  `noInvolution_of_ktype_nf_mixed`: hZ2 from, for each r = 1..28, one of the four
  alternatives of `KTypeCubes.noInvolution_of_ktype_cubes_mixed` (v1, v2, all level-1 cubes,
  all level-2 cubes) or, for r ≤ 7, the normal-form cases; plus the 456 K = ∅ cubes.  The
  normal-form alternative excludes residuals of type r, not models of `cnfZ2K2 r`, so the
  older bridge cannot be called with it.  The proof goes through `KEmpty.noInvolution_of_split`
  with a constant family (the empty clause below r = 29), and turns each of the old four
  alternatives into a refutation of `cnfZ2K2 r` with the same lemmas the older bridge uses.

  Implications only.  No CNF is refuted here, and hZ2 stays PENDING.

  Status: PROVED (choice-free) where the `#print axioms` line at the end is a subset of
  [propext, Quot.sound].
-/
import Conway.Z2KTypeNFR1
import Conway.Z2KTypeNFR2
import Conway.Z2KTypeNFR3
import Conway.Z2KTypeNFR4
import Conway.Z2KTypeNFR5
import Conway.Z2KTypeNFR6
import Conway.Z2KTypeNFR7
import Conway.Z2KTypeCubes

namespace Matrix99
open ConwayCNF

namespace Z2Block
namespace KTypeNF
open KType KTypeV2 KEmpty KEmptyCubes KTypeMix KTypeCubes Cube

/-- The normal-form data of type r (r = 1..7). -/
def nfT : Nat → TypeNF
  | 1 => R1.nf
  | 2 => R2.nf
  | 3 => R3.nf
  | 4 => R4.nf
  | 5 => R5.nf
  | 6 => R6.nf
  | 7 => R7.nf
  | _ => ⟨cy0, [], []⟩

/-- Level-1 and level-2 case counts of r = 1..7.  PROVED (choice-free), no axioms. -/
theorem nf_counts :
    [1, 2, 3, 4, 5, 6, 7].map (fun r => ((nfT r).cases.length,
      ((nfT r).cases.map fun c => c.reps2.length).foldl (· + ·) 0)) =
      [(4, 32), (3, 21), (4, 34), (4, 28), (4, 38), (6, 61), (5, 46)] := by
  decide +kernel

/-- No residual of type r = 1..7 if its normal-form cases are refuted.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noType_nfT : ∀ r : Nat, 1 ≤ r → r ≤ 7 → NFRefuted r (nfT r) →
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ kvec X = KType.repTab.getD r []
  | 0, h, _, _ => absurd h (by decide)
  | 1, _, _, h => noType_of_nf 1 R1.nf R1.check1_ok R1.check2_ok h
  | 2, _, _, h => noType_of_nf 2 R2.nf R2.check1_ok R2.check2_ok h
  | 3, _, _, h => noType_of_nf 3 R3.nf R3.check1_ok R3.check2_ok h
  | 4, _, _, h => noType_of_nf 4 R4.nf R4.check1_ok R4.check2_ok h
  | 5, _, _, h => noType_of_nf 5 R5.nf R5.check1_ok R5.check2_ok h
  | 6, _, _, h => noType_of_nf 6 R6.nf R6.check1_ok R6.check2_ok h
  | 7, _, _, h => noType_of_nf 7 R7.nf R7.check1_ok R7.check2_ok h
  | n + 8, _, h, _ =>
    absurd h (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 7 < 8) (Nat.le_add_left 8 n)))

/-- The exported case CNF is base + v2 tail + (type tail ++ partner units).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cnfZ2KN_parts (r : Nat) (ss : List (Fin 84 × Fin 84)) :
    (cnfZ2KN r ss).2 = baseNP ++ cutV2 ++ (typeTail (KType.repTab.getD r []) ++ pairUnits ss) :=
  rfl

/-- The five alternatives for a non-empty type r. -/
def TypeAlt (r : Fin 29) : Prop :=
  ¬ Satisfiable (cnfZ2K r.val).2 ∨
  ¬ Satisfiable (cnfZ2K2 r.val).2 ∨
  (∀ p ∈ ktTree1.cubes, ¬ Satisfiable ((cnfZ2K2 r.val).2 ++ units p)) ∨
  (∀ p ∈ ktTree2.cubes, ¬ Satisfiable ((cnfZ2K2 r.val).2 ++ units p)) ∨
  (r.val ≤ 7 ∧ NFRefuted r.val (nfT r.val))

/-- Any of the five alternatives excludes residuals of type r.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noType_of_alt (r : Fin 29) (hr : r.val ≠ 0) (h : TypeAlt r) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ kvec X = KType.repTab.getD r.val [] := by
  rcases h with h | h | h | h | ⟨h7, h⟩
  · exact fun ⟨_, hC, e⟩ => unsat_v2_of_v1 r.val h (cnfZ2K2_sound hC e)
  · exact fun ⟨_, hC, e⟩ => h (cnfZ2K2_sound hC e)
  · exact fun ⟨_, hC, e⟩ => cnfZ2K2_of_cubes1 r.val h (cnfZ2K2_sound hC e)
  · exact fun ⟨_, hC, e⟩ => cnfZ2K2_of_cubes2 r.val h (cnfZ2K2_sound hC e)
  · exact noType_nfT r.val (Nat.pos_of_ne_zero hr) h7 h

/-- The constant family used with `noInvolution_of_split`: the empty clause below 29. -/
def nfF (r : Nat) : CNF := if r < 29 then [[]] else []

/-- PROVED (choice-free), no axioms. -/
theorem nfF_unsat (r : Fin 29) : ¬ Satisfiable (nfF r.val) := by
  rintro ⟨τ, hτ⟩
  unfold nfF at hτ
  rw [if_pos r.isLt] at hτ
  have e : evalCNF τ [[]] = false := rfl
  rw [e] at hτ
  exact Bool.false_ne_true hτ

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem nfF_sound (hK : ∀ r : Fin 29, r.val ≠ 0 → TypeAlt r)
    (hE0 : ¬ ∃ X : Matrix 84 84, FlipConway X ∧ KE X) (Y : Matrix 84 84) (r : Nat)
    (hC : FlipConway Y) (e : kvec Y = KType.repTab.getD r []) : Satisfiable (nfF r) := by
  unfold nfF
  if h : r < 29 then
    rw [if_pos h]
    exfalso
    cases r with
    | zero => exact hE0 ⟨Y, hC, ke_of_kvec e⟩
    | succ n =>
      exact noType_of_alt ⟨n + 1, h⟩ (Nat.succ_ne_zero n) (hK ⟨n + 1, h⟩ (Nat.succ_ne_zero n))
        ⟨Y, hC, e⟩
  else
    rw [if_neg h]
    exact ⟨fun _ => true, rfl⟩

/-- hZ2 from, for each r = 1..28, a refutation of v1, of v2, of every level-1 cube, of every
    level-2 cube of v2, or (r ≤ 7) of the normal-form cases of r; and from the 456 K = ∅
    cubes.  An implication: none of these CNFs is refuted here.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_ktype_nf_mixed
    (hK : ∀ r : Fin 29, r.val ≠ 0 → TypeAlt r)
    (hE : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable ((cnfKE tailKE c).2 ++ units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  have hE12 := kempty_of_cubes hE
  have hE0 := noKE_of_cnf tailKE (fun _ hC hE => tailKE_eval hC hE) hE12
  noInvolution_of_split nfF (fun Y r hY e => nfF_sound hK hE0 Y r hY e) tailKE
    (fun _ hC hE => tailKE_eval hC hE) (fun r _ => nfF_unsat r) hE12

end KTypeNF
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.KTypeNF.nf_counts
#print axioms Matrix99.Z2Block.KTypeNF.noType_nfT
#print axioms Matrix99.Z2Block.KTypeNF.cnfZ2KN_parts
#print axioms Matrix99.Z2Block.KTypeNF.noType_of_alt
#print axioms Matrix99.Z2Block.KTypeNF.nfF_unsat
#print axioms Matrix99.Z2Block.KTypeNF.nfF_sound
#print axioms Matrix99.Z2Block.KTypeNF.noInvolution_of_ktype_nf_mixed
