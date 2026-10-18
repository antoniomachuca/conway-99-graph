/-
  Conway/Z2Cases3Reuse.lean

  Kernel exclusion of the third-level children of `Conway/Z2Cases3.lean` whose partner r of
  y2 lies on one of the four distinguished orbits (y0, cn2, y1c2, s).  Since y2 is outside
  those orbits, `pairAt_no_reuse` (Conway/Z2PartnerStructure.lean, lead commit cfc2ed5)
  forbids it.  This removes 7 of the 32 children (3 for s = 2, 3 for s = 6, 1 for s = 45),
  leaving 25 child CNFs.  Combined with the six elementary second-level exclusions,
  `noInvolution_of_cnf14_25` needs 14 second-level and 25 third-level refutations.

  Dependency: Conway/Z2PartnerStructure.lean is lead-owned and is not on the Track B
  baseline 3c9c665.  This module builds once that file (cfc2ed5) is present; it was checked
  against an untracked byte-identical copy of it (see docs/hZ2_cases3.md).

  Status: every theorem is PROVED (choice-free); axiom sets in the docstrings.  The 14 + 25
  CNFs are NOT refuted here; hZ2 remains PENDING.
-/
import Conway.Z2Cases3
import Conway.Z2PartnerStructure

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block

/-- The partner r of y2 reuses an end of some pair of L, while y2 is outside that pair. -/
def reuse3 (L : List (Fin 84 × Fin 84)) (y2 r : Fin 84) : Bool :=
  L.any fun p => !inOrb y2 p.1 && !inOrb y2 p.2 && (inOrb r p.1 || inOrb r p.2)

/-- A reused partner is impossible.  Status: PROVED (choice-free), axioms
    [propext, Quot.sound]. -/
theorem not_reuse3 {X : Matrix 84 84} (hC : FlipConway X) {L : List (Fin 84 × Fin 84)}
    (hL : AllPairs X L) {y2 r : Fin 84} (hr : PairAt X y2 r) : reuse3 L y2 r = false := by
  cases e : reuse3 L y2 r with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp e
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
      Bool.or_eq_true] at hq
    obtain ⟨⟨hwu, hwv⟩, hs⟩ := hq
    have hn := pairAt_no_reuse hC (hL p hp) hr hwu hwv
    rcases hs with hs | hs
    · rw [hn.1] at hs
      exact Bool.false_ne_true hs
    · rw [hn.2] at hs
      exact Bool.false_ne_true hs

/-- `no_sub_of_cnf3` with refutations required only for the representatives that do not
    reuse a distinguished orbit.  Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem no_sub_of_cnf3r (n y1 s y2 : Fin 84) (reps : List (Fin 84)) (tab : List (List Nat))
    (hchk : (List.finRange 84).all (l3Check [(cy0, n), (y1, s)] y2 reps tab) = true)
    (h : ∀ r ∈ reps, reuse3 [(cy0, n), (y1, s)] y2 r = false →
      ¬ Satisfiable (cnfZ2c n y1 s y2 r).2) :
    ¬ ∃ X, FlipConway X ∧ PartnerAt X n ∧ PairAt X y1 s := by
  intro ⟨X, hC, hP, hq⟩
  obtain ⟨X', hC', hL, r, hr, hr'⟩ := level3 _ y2 reps tab hchk hC (allPairs_two hP hq)
  exact h r hr (not_reuse3 hC' hL hr') (cnfZ2c_sound n y1 s y2 r X' hC'
    (hL _ (List.Mem.head _)) (hL _ (List.Mem.tail _ (List.Mem.head _))) hr')

/-- Representatives of subcase s that still need a CNF refutation. -/
def reps3r (s y2 : Fin 84) (reps : List (Fin 84)) : List (Fin 84) :=
  reps.filter fun r => !reuse3 (pairs3 s) y2 r

def reps3s2r : List (Fin 84) := reps3r sv2 y2s2 reps3s2
def reps3s6r : List (Fin 84) := reps3r sv6 y2s6 reps3s6
def reps3s45r : List (Fin 84) := reps3r sv45 y2s45 reps3s45

/-- The remaining representatives, as indices.  Status: PROVED (choice-free), axioms
    [propext]. -/
theorem reps3r_vals :
    reps3s2r.map Fin.val = [4, 5, 6, 24, 26, 28, 45, 46, 60, 72] ∧
    reps3s6r.map Fin.val = [2, 8, 24, 28, 30, 45, 46, 48, 72, 80] ∧
    reps3s45r.map Fin.val = [2, 6, 10, 73, 74] := by
  decide +kernel

/-- Status: PROVED (choice-free), axioms [propext]. -/
theorem mem_reps3r {s y2 : Fin 84} {reps : List (Fin 84)} {r : Fin 84} (hr : r ∈ reps)
    (h : reuse3 (pairs3 s) y2 r = false) : r ∈ reps3r s y2 reps := by
  apply List.mem_filter.mpr
  exact ⟨hr, by rw [h]; rfl⟩

/-- Z2_c2_s2 from its 10 remaining children.  Status: PROVED (choice-free), axioms
    [propext, Quot.sound]; the CNFs are NOT refuted here. -/
theorem no_c2_s2_of_cnf3r (h : ∀ r ∈ reps3s2r, ¬ Satisfiable (cnfZ2c cn2 y1c2 sv2 y2s2 r).2) :
    ¬ ∃ X, FlipConway X ∧ PartnerAt X cn2 ∧ PairAt X y1c2 sv2 :=
  no_sub_of_cnf3r cn2 y1c2 sv2 y2s2 reps3s2 tab3s2 l3_check_s2
    fun r hr hu => h r (mem_reps3r hr hu)

/-- Z2_c2_s6 from its 10 remaining children.  Status: PROVED (choice-free), axioms
    [propext, Quot.sound]; the CNFs are NOT refuted here. -/
theorem no_c2_s6_of_cnf3r (h : ∀ r ∈ reps3s6r, ¬ Satisfiable (cnfZ2c cn2 y1c2 sv6 y2s6 r).2) :
    ¬ ∃ X, FlipConway X ∧ PartnerAt X cn2 ∧ PairAt X y1c2 sv6 :=
  no_sub_of_cnf3r cn2 y1c2 sv6 y2s6 reps3s6 tab3s6 l3_check_s6
    fun r hr hu => h r (mem_reps3r hr hu)

/-- Z2_c2_s45 from its 5 remaining children.  Status: PROVED (choice-free), axioms
    [propext, Quot.sound]; the CNFs are NOT refuted here. -/
theorem no_c2_s45_of_cnf3r
    (h : ∀ r ∈ reps3s45r, ¬ Satisfiable (cnfZ2c cn2 y1c2 sv45 y2s45 r).2) :
    ¬ ∃ X, FlipConway X ∧ PartnerAt X cn2 ∧ PairAt X y1c2 sv45 :=
  no_sub_of_cnf3r cn2 y1c2 sv45 y2s45 reps3s45 tab3s45 l3_check_s45
    fun r hr hu => h r (mem_reps3r hr hu)

/-- The 25 third-level subcases that need a CNF refutation. -/
def subcases3r : List (Fin 84 × Fin 84 × Fin 84 × Fin 84 × Fin 84) :=
  (reps3s2r.map fun r => (cn2, y1c2, sv2, y2s2, r)) ++
    (reps3s6r.map fun r => (cn2, y1c2, sv6, y2s6, r)) ++
    (reps3s45r.map fun r => (cn2, y1c2, sv45, y2s45, r))

/-- Status: PROVED (choice-free), axioms [propext]. -/
theorem subcases3r_length : subcases3r.length = 25 := by decide +kernel

/-- The three split subcases are among the 17 remaining second-level subcases.
    Status: PROVED (choice-free), axioms [propext]. -/
theorem hard3_remaining : hard3.all (fun c => remainingSubcases.contains c) = true := by
  decide +kernel

/-- Second-level subcases needing a CNF refutation: 17 remaining minus the three split. -/
def remaining14 : List (Fin 84 × Fin 84 × Fin 84) :=
  remainingSubcases.filter fun c => !hard3.contains c

/-- Status: PROVED (choice-free), axioms [propext]. -/
theorem remaining14_length : remaining14.length = 14 := by decide +kernel

/-- hZ2 from the refutation of the 14 second-level CNFs in `remaining14` and the 25
    third-level CNFs in `subcases3r`.  The six elementary second-level configurations and
    the seven reused-partner children are excluded in the kernel.  Status: PROVED
    (choice-free) as an implication, axioms [propext, Quot.sound]; hZ2 remains PENDING. -/
theorem noInvolution_of_cnf14_25
    (h2 : ∀ c ∈ remaining14, ¬ Satisfiable (cnfZ2b c.1 c.2.1 c.2.2).2)
    (h3 : ∀ d ∈ subcases3r,
      ¬ Satisfiable (cnfZ2c d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.Bijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  have k2 := no_c2_s2_of_cnf3r fun r hr => h3 (cn2, y1c2, sv2, y2s2, r) (by
    unfold subcases3r
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
  have k6 := no_c2_s6_of_cnf3r fun r hr => h3 (cn2, y1c2, sv6, y2s6, r) (by
    unfold subcases3r
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
  have k45 := no_c2_s45_of_cnf3r fun r hr => h3 (cn2, y1c2, sv45, y2s45, r) (by
    unfold subcases3r
    exact List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  apply noInvolution_of_subcase_exclusions
  intro c hc ⟨X, hC, hp, hq⟩
  cases he : elementaryCheck c with
  | true => exact subcase_excluded_of_reuse c he ⟨X, hC, hp, hq⟩
  | false =>
    if hh : c ∈ hard3 then
      obtain ⟨e1, e2, e3⟩ := hard3_cases hh
      rw [e1] at hp
      rw [e2] at hq
      rcases e3 with e | e | e <;> rw [e] at hq
      · exact k2 ⟨X, hC, hp, hq⟩
      · exact k6 ⟨X, hC, hp, hq⟩
      · exact k45 ⟨X, hC, hp, hq⟩
    else
      have hr : c ∈ remaining14 := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_filter.mpr ⟨hc, by rw [he]; rfl⟩, ?_⟩
        cases e : hard3.contains c with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp e) hh
      exact h2 c hr (cnfZ2b_sound c.1 c.2.1 c.2.2 X hC hp hq)

#print axioms not_reuse3
#print axioms no_sub_of_cnf3r
#print axioms reps3r_vals
#print axioms mem_reps3r
#print axioms no_c2_s2_of_cnf3r
#print axioms no_c2_s6_of_cnf3r
#print axioms no_c2_s45_of_cnf3r
#print axioms subcases3r_length
#print axioms hard3_remaining
#print axioms remaining14_length
#print axioms noInvolution_of_cnf14_25

end Z2Block
end Matrix99

/-! ## Track F audit appendix (not part of the commit) -/
namespace Matrix99.Z2Block
#check @not_reuse3
#check @no_sub_of_cnf3r
#check @noInvolution_of_cnf14_25
#print reuse3
#eval remaining14.map fun c => (c.1.val, c.2.1.val, c.2.2.val)
#eval subcases3r.map fun d => (d.2.2.1.val, d.2.2.2.1.val, d.2.2.2.2.val)
#eval (subcases3.filter fun d => !subcases3r.contains d).map fun d => (d.2.2.1.val, d.2.2.2.2.val)
end Matrix99.Z2Block
