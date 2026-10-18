import Conway.Z2Cases2
import Conway.GrandClassification

/-!
The partner relation is a matching on the flip orbits. Its symmetry and uniqueness
exclude six second-level configurations directly in the kernel. This excludes graph
configurations; it does not prove that their CNF encodings have no spurious models.

The remaining second-level cases and hZ2 are PENDING.
-/

namespace Matrix99
namespace Z2Block

/-- PROVED (choice-free), axioms [propext, Quot.sound].
Reversing a partner pair preserves the partner relation. -/
theorem pairAt_symm {X : Matrix 84 84} (hC : FlipConway X) {u v : Fin 84}
    (h : PairAt X u v) : PairAt X v u := by
  refine ⟨?_, ?_⟩
  · rw [X_symm hC.1]
    exact h.1
  · rw [X_symm hC.1]
    exact pair_four hC h _ _ (Or.inr rfl) (Or.inl rfl)

#print axioms pairAt_symm

/-- PROVED (choice-free), axioms [propext, Quot.sound].
A partner is unique up to the flip involution. -/
theorem pairAt_unique {X : Matrix 84 84} (hC : FlipConway X) {u v w : Fin 84}
    (hv : PairAt X u v) (hw : PairAt X u w) : w = v ∨ w = flip84 v := by
  if e1 : w = v then exact Or.inl e1
  else if e2 : w = flip84 v then exact Or.inr e2
  else
    exfalso
    have huv : PairAt X v u := pairAt_symm hC hv
    have huw : PairAt X w u := pairAt_symm hC hw
    apply Order3Fixed.no_three_common hC.1
      (a := farV u) (b := farV (flip84 u))
      (w1 := farV v) (w2 := farV (flip84 v)) (w3 := farV w)
      (fun e => flip84_ne u (farV_inj e).symm)
      (fun e => flip84_ne v (farV_inj e).symm)
      (fun e => e1 (farV_inj e).symm)
      (fun e => e2 (farV_inj e).symm)
    · rw [eval_ff]; exact hv.1
    · rw [eval_ff]; exact huv.2
    · rw [eval_ff]; exact hv.2
    · rw [eval_ff, X_symm hC.1]
      exact pair_four hC hv _ _ (Or.inr rfl) (Or.inr rfl)
    · rw [eval_ff]; exact hw.1
    · rw [eval_ff]; exact huw.2

#print axioms pairAt_unique

/-- PROVED (choice-free), axioms [propext, Quot.sound].
No flip orbit is its own partner. -/
theorem pairAt_not_self {X : Matrix 84 84} (hC : FlipConway X) {u v : Fin 84}
    (h : PairAt X u v) : inOrb v u = false := by
  cases e : inOrb v u with
  | false => rfl
  | true =>
    exfalso
    rcases inOrb_spec e with e' | e'
    · have hd : X u u = 0 := by
        have hh := hC.1.1 (farV u)
        rw [eval_ff] at hh
        exact hh
      have hh := h.1
      rw [e', hd] at hh
      exact absurd hh (by decide)
    · have hh := h.1
      rw [e', X_self_flip hC.1 hC.2] at hh
      exact absurd hh (by decide)

#print axioms pairAt_not_self

/-- PROVED (choice-free), axioms [propext, Quot.sound].
Changing the representative of the partner orbit does not change PairAt. -/
theorem pairAt_right_orbit {X : Matrix 84 84} {u v w : Fin 84}
    (h : PairAt X u v) (hw : inOrb v w = true) : PairAt X u w := by
  rcases inOrb_spec hw with e | e
  · rw [e] at h
    exact h
  · rw [e] at h
    refine ⟨?_, h.1⟩
    have hh := h.2
    rw [flip84_invol] at hh
    exact hh

#print axioms pairAt_right_orbit

/-- PROVED (choice-free), axioms [propext, Quot.sound].
A third orbit cannot have either end of an existing pair as its partner. -/
theorem pairAt_no_reuse {X : Matrix 84 84} (hC : FlipConway X) {u v w s : Fin 84}
    (hp : PairAt X u v) (hq : PairAt X w s)
    (hwu : inOrb w u = false) (hwv : inOrb w v = false) :
    inOrb s u = false ∧ inOrb s v = false := by
  have forbid (a b : Fin 84) (hab : PairAt X a b)
      (hwb : inOrb w b = false) : inOrb s a = false := by
    cases e : inOrb s a with
    | false => rfl
    | true =>
      exfalso
      have hwa := pairAt_right_orbit hq e
      have hu := pairAt_unique hC hab (pairAt_symm hC hwa)
      have hf : inOrb w b = true := by
        unfold inOrb
        rw [Bool.or_eq_true]
        exact hu.elim
          (fun e' => Or.inl (beq_iff_eq.mpr e'))
          (fun e' => Or.inr (beq_iff_eq.mpr e'))
      rw [hwb] at hf
      exact Bool.false_ne_true hf
  exact ⟨forbid u v hp hwv, forbid v u (pairAt_symm hC hp) hwu⟩

#print axioms pairAt_no_reuse

/-- The six second-level configurations already refuted externally, listed by their
actual Lean indices. The kernel proof below does not use those external refutations. -/
def elementarySubcases : List (Fin 84 × Fin 84 × Fin 84) :=
  [(cn2, y1c2, cy0), (cn2, y1c2, cn2),
   (cn1, y1c1, cy0), (cn1, y1c1, cn1),
   (cn0, y1c0, cy0), (cn0, y1c0, cn0)]

/-- A finite certificate checks that the second distinguished orbit is unused,
while its proposed partner is an end of the first pair. -/
def elementaryCheck (c : Fin 84 × Fin 84 × Fin 84) : Bool :=
  !inOrb c.2.1 cy0 && !inOrb c.2.1 c.1 &&
    (inOrb c.2.2 cy0 || inOrb c.2.2 c.1)

/-- PROVED (choice-free), axioms [propext].
The finite list describes six forbidden attempts to reuse a partner orbit. -/
theorem elementary_check : elementarySubcases.all elementaryCheck = true := by
  decide +kernel

#print axioms elementary_check

/-- PROVED (choice-free), axioms [propext, Quot.sound].
The reuse check excludes a graph configuration without a SAT premise. -/
theorem subcase_excluded_of_reuse (c : Fin 84 × Fin 84 × Fin 84)
    (h : elementaryCheck c = true) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ PartnerAt X c.1 ∧ PairAt X c.2.1 c.2.2 := by
  intro ⟨X, hC, hp, hq⟩
  unfold elementaryCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    Bool.or_eq_true] at h
  obtain ⟨⟨hwu, hwv⟩, hs⟩ := h
  have hn := pairAt_no_reuse hC hp hq hwu hwv
  rcases hs with hs | hs
  · rw [hn.1] at hs
    exact Bool.false_ne_true hs
  · rw [hn.2] at hs
    exact Bool.false_ne_true hs

#print axioms subcase_excluded_of_reuse

/-- PROVED (choice-free), axioms [propext, Quot.sound].
None of the six elementary second-level configurations admits a Conway residual. -/
theorem elementary_subcase_excluded (c : Fin 84 × Fin 84 × Fin 84)
    (hc : c ∈ elementarySubcases) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ PartnerAt X c.1 ∧ PairAt X c.2.1 c.2.2 :=
  subcase_excluded_of_reuse c (List.all_eq_true.mp elementary_check c hc)

#print axioms elementary_subcase_excluded

/-- Second-level cases after deleting the configurations excluded by partner uniqueness. -/
def remainingSubcases : List (Fin 84 × Fin 84 × Fin 84) :=
  subcases.filter fun c => !elementaryCheck c

/-- PROVED (choice-free), axioms [propext].
Exactly 17 of the 23 normalized cases remain after the kernel exclusions. -/
theorem remainingSubcases_length : remainingSubcases.length = 17 := by
  decide +kernel

#print axioms remainingSubcases_length

/-- PROVED (choice-free), axioms [propext, Quot.sound].
Refutations of the remaining formulas exclude every second-level graph configuration.
The six removed configurations are excluded directly in Lean. -/
theorem subcase_excluded_of_remaining_cnf
    (h : ∀ c ∈ remainingSubcases, ¬ ConwayCNF.Satisfiable (cnfZ2b c.1 c.2.1 c.2.2).2)
    (c : Fin 84 × Fin 84 × Fin 84) (hc : c ∈ subcases) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ PartnerAt X c.1 ∧ PairAt X c.2.1 c.2.2 := by
  intro ⟨X, hC, hp, hq⟩
  cases he : elementaryCheck c with
  | true => exact subcase_excluded_of_reuse c he ⟨X, hC, hp, hq⟩
  | false =>
    have hr : c ∈ remainingSubcases := by
      apply List.mem_filter.mpr
      exact ⟨hc, by rw [he]; rfl⟩
    exact h c hr (cnfZ2b_sound c.1 c.2.1 c.2.2 X hC hp hq)

#print axioms subcase_excluded_of_remaining_cnf

/-- PROVED (choice-free), axioms [propext, Quot.sound], as an implication.
Excluding all normalized second-level graph configurations discharges hZ2.
This interface permits a mixture of kernel exclusions and further normal forms,
without asserting that their parent CNFs are unsatisfiable. -/
theorem noInvolution_of_subcase_exclusions
    (h : ∀ c ∈ subcases,
      ¬ ∃ X : Matrix 84 84, FlipConway X ∧ PartnerAt X c.1 ∧ PairAt X c.2.1 c.2.2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.Bijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  apply noInvolution_iff_three_cases.mpr
  refine ⟨fun ⟨X, hC, hp⟩ => ?_, fun ⟨X, hC, hp⟩ => ?_, fun ⟨X, hC, hp⟩ => ?_⟩
  · obtain ⟨X', hC', hp', s, hs, hq⟩ := level2 cn2 y1c2 reps2 tab2 l2_check2 hC hp
    apply h (cn2, y1c2, s) ?_ ⟨X', hC', hp', hq⟩
    unfold subcases
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
  · obtain ⟨X', hC', hp', s, hs, hq⟩ := level2 cn1 y1c1 reps1 tab1 l2_check1 hC hp
    apply h (cn1, y1c1, s) ?_ ⟨X', hC', hp', hq⟩
    unfold subcases
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
  · obtain ⟨X', hC', hp', s, hs, hq⟩ := level2 cn0 y1c0 reps0 tab0 l2_check0 hC hp
    apply h (cn0, y1c0, s) ?_ ⟨X', hC', hp', hq⟩
    unfold subcases
    exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)

#print axioms noInvolution_of_subcase_exclusions

/-- PROVED (choice-free), axioms [propext, Quot.sound], as an implication.
Only the 17 remaining CNF refutations are needed to discharge hZ2. Their
unsatisfiability is still PENDING and is an explicit hypothesis here. -/
theorem noInvolution_of_cnf17
    (h : ∀ c ∈ remainingSubcases, ¬ ConwayCNF.Satisfiable (cnfZ2b c.1 c.2.1 c.2.2).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.Bijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_subcase_exclusions (subcase_excluded_of_remaining_cnf h)

#print axioms noInvolution_of_cnf17

end Z2Block
end Matrix99

-- ===== Track F appendix (not part of the lead file) =====
namespace Matrix99
-- GrandClassification additions of 9d164cc, replayed against this copy
def Z2RemainingCnfUnsat' : Prop :=
  ∀ c ∈ Z2Block.remainingSubcases,
    ¬ ConwayCNF.Satisfiable (Z2Block.cnfZ2b c.1 c.2.1 c.2.2).2
theorem noInvolutionOneFixed_of_cnf17' (h : Z2RemainingCnfUnsat') : NoInvolutionOneFixed :=
  Z2Block.noInvolution_of_cnf17 h
#print axioms noInvolutionOneFixed_of_cnf17'
-- the graph-level bridge has exactly the body of NoInvolutionOneFixed as conclusion
example (h : ∀ c ∈ Z2Block.subcases,
    ¬ ∃ X : Matrix 84 84, Z2Block.FlipConway X ∧ Z2Block.PartnerAt X c.1 ∧
      Z2Block.PairAt X c.2.1 c.2.2) : NoInvolutionOneFixed :=
  Z2Block.noInvolution_of_subcase_exclusions h
end Matrix99
#check @Matrix99.Z2Block.pairAt_symm
#check @Matrix99.Z2Block.pairAt_unique
#check @Matrix99.Z2Block.pairAt_no_reuse
#check @Matrix99.Z2Block.elementary_subcase_excluded
#check @Matrix99.Z2Block.subcase_excluded_of_remaining_cnf
#check @Matrix99.Z2Block.noInvolution_of_subcase_exclusions
#check @Matrix99.Z2Block.noInvolution_of_cnf17
#eval Matrix99.Z2Block.remainingSubcases.map fun c => (c.1.val, c.2.1.val, c.2.2.val)
#eval Matrix99.Z2Block.elementarySubcases.map fun c => (c.1.val, c.2.1.val, c.2.2.val)
