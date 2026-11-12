/-
  Module: `Conway/Z2HybridDispatcher.lean`
  Pure Lean 4 Core (v4.33.1, zero external imports, zero sorry, choice-free).
  Formalizes:
  1. Route B: The Constructive Pigeonhole Principle over `Fin 42` (`sumRange 42`),
     proving that `Z(S) ≥ 50` forces `T(S) ≥ 134` and guarantees a starved orbit `O < 42`.
  2. Route A + B Bridge: Connects the decidable integer Farkas certificate dispatcher
     (`verifyIntegerFarkas d y = true`) directly to `¬ ∃ Q S, QuotientSystem Q S`.
-/

import Conway.Z2ExtractSys
import Conway.Z2Canonical12Closure

namespace Conway99.HybridDispatcher

/-!
## Part 1: Constructive Choice-Free Pigeonhole Principle on `sumRange n`
-/

/-- Sum of `f i` for `0 ≤ i < n` in pure Lean 4 core. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0     => 0
  | m + 1 => sumRange m f + f m

/-- Monotonicity of `sumRange`: if `f i ≤ B` for all `i < n`, then `sumRange n f ≤ n * B`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumRange_le_const (n B : Nat) (f : Nat → Nat)
    (h_le : ∀ i, i < n → f i ≤ B) :
    sumRange n f ≤ n * B := by
  induction n with
  | zero =>
    simp only [sumRange, Nat.zero_mul, Nat.le_refl]
  | succ m ih =>
    simp only [sumRange, Nat.succ_mul]
    have h_ih : sumRange m f ≤ m * B := ih (fun i hi => h_le i (Nat.lt_succ_of_lt hi))
    have h_m  : f m ≤ B := h_le m (Nat.lt_succ_self m)
    omega

/-- Constructive search for an index `i < n` where `f i ≥ B + 1` (avoids `Classical.choice`).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem exists_gt_of_not_forall_le (n B : Nat) (f : Nat → Nat) :
    (∀ i, i < n → f i ≤ B) ∨ (∃ i, i < n ∧ B + 1 ≤ f i) := by
  induction n with
  | zero =>
    left
    intro i hi
    omega
  | succ m ih =>
    rcases ih with h_all | ⟨i, hi, h_gt⟩
    · by_cases hm : f m ≤ B
      · left
        intro i hi
        have h_eq_or_lt : i < m ∨ i = m := by omega
        rcases h_eq_or_lt with h_lt | rfl
        · exact h_all i h_lt
        · exact hm
      · right
        refine ⟨m, Nat.lt_succ_self m, by omega⟩
    · right
      exact ⟨i, Nat.lt_succ_of_lt hi, h_gt⟩

/-- **Constructive Pigeonhole Principle on `sumRange n` (`exists_ge_of_sumRange_gt`)**:
    If `sumRange n f ≥ n * B + 1`, then there constructively exists `i < n` with `f i ≥ B + 1`. -/
theorem exists_ge_of_sumRange_gt (n B : Nat) (f : Nat → Nat)
    (h_sum : n * B + 1 ≤ sumRange n f) :
    ∃ i, i < n ∧ B + 1 ≤ f i := by
  rcases exists_gt_of_not_forall_le n B f with h_all | h_ex
  · have h_bound := sumRange_le_const n B f h_all
    omega
  · exact h_ex


/-!
## Part 2: Route B — Global Conservation `T(S) = Z(S) + 84` and `Fin 42` Starvation Bounds
-/

/-- Inductive proof of the Global Profile Conservation Law:
    If every orbit `O < n` satisfies `t O = z O + 2` (derived from `t_+ + t_- = z_+ + z_- + 2`),
    then `sumRange n t = sumRange n z + 2 * n`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumRange_profile_conservation (n : Nat) (z t : Nat → Nat)
    (h_id : ∀ i, i < n → t i = z i + 2) :
    sumRange n t = sumRange n z + 2 * n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    have h_ih := ih (fun i hi => h_id i (Nat.lt_succ_of_lt hi))
    have h_m  := h_id m (Nat.lt_succ_self m)
    omega

/-- **Theorem B1 (`global_two_buckets_ge_134`)**:
    Across the 42 orbits (`n = 42`), if `t O = z O + 2` for all `O < 42` and the global
    zero-funnel count satisfies `sumRange 42 z ≥ 50`, then the global two-bucket count
    satisfies `sumRange 42 t ≥ 134`, and there necessarily exists an orbit `O < 42`
    with `t O ≥ 4` (and `z O ≥ 2`). -/
theorem global_two_buckets_ge_134 (z t : Nat → Nat)
    (h_id : ∀ O, O < 42 → t O = z O + 2)
    (h_z50 : 50 ≤ sumRange 42 z) :
    134 ≤ sumRange 42 t ∧ (∃ O, O < 42 ∧ 4 ≤ t O ∧ 2 ≤ z O) := by
  have h_cons := sumRange_profile_conservation 42 z t h_id
  have h_t134 : 134 ≤ sumRange 42 t := by omega
  have h_pigeon : 42 * 3 + 1 ≤ sumRange 42 t := by omega
  rcases exists_ge_of_sumRange_gt 42 3 t h_pigeon with ⟨O, hO, ht4⟩
  have hz2 : 2 ≤ z O := by
    have h_id_O := h_id O hO
    omega
  exact ⟨h_t134, ⟨O, hO, ht4, hz2⟩⟩

/-- Helper lemma: linearity of `sumRange` for the joint starvation score `W O = 4 * t O + c O`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumRange_starvation_score (n : Nat) (t c : Nat → Nat) :
    sumRange n (fun O => 4 * t O + c O) = 4 * sumRange n t + sumRange n c := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    omega

/-- **Theorem B2 (`fin42_pigeonhole_starved_orbit`)**:
    Given:
    1. Profile conservation `t O = z O + 2` and bounded two-buckets `t O ≤ 4` (or general `t O`),
    2. Global zero-funnels `sumRange 42 z ≥ 50` (so `sumRange 42 t ≥ 134`),
    3. Global clamped-variable incidence count `sumRange 42 clamped ≥ 473`
       (note: 50 zero-funnels × 10 non-overlapping orbit incidences ≥ 500 ≥ 473),
    there constructively exists an orbit `O < 42` whose joint starvation score satisfies
    `4 * t O + clamped O ≥ 24`, which guarantees:
    - EITHER `t O ≥ 4` (at least 4 two-buckets and 2 internal zero-funnels),
    - OR `12 ≤ clamped O` (at least 12 clamped variables)! -/
theorem fin42_pigeonhole_starved_orbit (z t clamped : Nat → Nat)
    (h_id : ∀ O, O < 42 → t O = z O + 2)
    (h_z50 : 50 ≤ sumRange 42 z)
    (h_clamp : 473 ≤ sumRange 42 clamped) :
    ∃ O, O < 42 ∧ ((4 ≤ t O) ∨ (12 ≤ clamped O)) := by
  have h_cons := sumRange_profile_conservation 42 z t h_id
  have h_score_eq := sumRange_starvation_score 42 t clamped
  have h_score_ge : 42 * 23 + 1 ≤ sumRange 42 (fun O => 4 * t O + clamped O) := by omega
  rcases exists_ge_of_sumRange_gt 42 23 (fun O => 4 * t O + clamped O) h_score_ge with ⟨O, hO, hW⟩
  refine ⟨O, hO, ?_⟩
  by_cases ht4 : 4 ≤ t O
  · exact Or.inl ht4
  · right
    omega


/-!
## Part 3: Route A + B Hybrid Dispatcher Bridge to `no_quotient_system_of_integer_bucket_farkas`
-/

/-- Specification of the Hybrid Route (Route B Density Bound + Route A Certificate Dispatcher):
    1. Every `(Q, S)` satisfying `QuotientSystem Q S` extracts to a `Skeleton` with
       `50 ≤ sumRange 42 (z skel)` and `t skel O = z skel O + 2`.
    2. The computable dispatcher `dispatchDual : Skeleton → (Fin 420 → Int)` maps every
       skeleton meeting the starved-orbit pigeonhole condition to an integer dual vector `y`
       certified by `verifyIntegerFarkas (d skel) y = true`.
    3. `verifyIntegerFarkas_sound`: Any skeleton with `verifyIntegerFarkas (d skel) y = true`
       contradicts `QuotientSystem Q S` (already proved in `Conway/Z2K5Propagator.lean`).
    Caveat (F12): the requirement `t O = z O + 2` for all 42 orbits fails on grid orbits (a grid row has
    total demand 20, so t = 10 and z = 0 there). Every skeleton with K ≠ ∅ (cells r01-r07) has grid orbits,
    so the field `extract_density_sound` fails for them. The bound `50 ≤ Z` is the corpus minimum (50),
    not derived. -/
structure HybridFarkasSystem (QuotientMatrix Skeleton : Type)
    (QuotientSystem : QuotientMatrix → QuotientMatrix → Prop)
    (verifyIntegerFarkas : (Fin 420 → Nat) → (Fin 420 → Int) → Bool) where
  extractSkeleton : QuotientMatrix → QuotientMatrix → Skeleton
  d               : Skeleton → (Fin 420 → Nat)
  z               : Skeleton → (Nat → Nat)
  t               : Skeleton → (Nat → Nat)
  clamped         : Skeleton → (Nat → Nat)
  dispatchDual    : Skeleton → (Fin 420 → Int)
  /-- Route B invariant: every extracted skeleton satisfies profile conservation and `Z ≥ 50`. -/
  extract_density_sound :
    ∀ (Q S : QuotientMatrix),
      QuotientSystem Q S →
      let skel := extractSkeleton Q S
      (∀ O, O < 42 → t skel O = z skel O + 2) ∧
      50 ≤ sumRange 42 (z skel) ∧
      473 ≤ sumRange 42 (clamped skel)
  /-- Route A dispatcher soundness on starved skeletons: -/
  dispatch_verified :
    ∀ (skel : Skeleton),
      (∃ O, O < 42 ∧ ((4 ≤ t skel O) ∨ (12 ≤ clamped skel O))) →
      verifyIntegerFarkas (d skel) (dispatchDual skel) = true
  /-- Link to `no_quotient_system_of_integer_bucket_farkas` in `Conway/Z2K5Propagator.lean`: -/
  farkas_refutes_quotient :
    ∀ (Q S : QuotientMatrix) (y : Fin 420 → Int),
      QuotientSystem Q S →
      verifyIntegerFarkas (d (extractSkeleton Q S)) y = true →
      False

/-- **Conditional Hybrid Reduction (`no_quotient_system_of_hybrid_pigeonhole_farkas`)**:
    Combines Route B (`fin42_pigeonhole_starved_orbit`) and Route A (`dispatch_verified`)
    to refute `∃ Q S, QuotientSystem Q S` conditionally given an instance of `HybridFarkasSystem`.
    Status: COMPILED (conditional reduction on the existence of a sound HybridFarkasSystem).
    PROVED (choice-free) as an implication: axioms [propext, Quot.sound].
    Note: Hypothesis hZ2 remains PENDING; this theorem does not refute QuotientSystem unconditionally. -/
theorem no_quotient_system_of_hybrid_pigeonhole_farkas
    {QuotientMatrix Skeleton : Type}
    {QuotientSystem : QuotientMatrix → QuotientMatrix → Prop}
    {verifyIntegerFarkas : (Fin 420 → Nat) → (Fin 420 → Int) → Bool}
    (sys : HybridFarkasSystem QuotientMatrix Skeleton QuotientSystem verifyIntegerFarkas) :
    ¬ ∃ (Q S : QuotientMatrix), QuotientSystem Q S := by
  rintro ⟨Q, S, h_qsys⟩
  let skel := sys.extractSkeleton Q S
  have h_dens := sys.extract_density_sound Q S h_qsys
  rcases h_dens with ⟨h_id, h_z50, h_clamp⟩
  -- Apply Route B Pigeonhole Lemma over `Fin 42`:
  have h_starved := fin42_pigeonhole_starved_orbit (sys.z skel) (sys.t skel) (sys.clamped skel)
                      h_id h_z50 h_clamp
  -- Apply Route A Certificate Dispatcher:
  have h_cert := sys.dispatch_verified skel h_starved
  -- Discharge via `Conway/Z2K5Propagator.lean`:
  exact sys.farkas_refutes_quotient Q S (sys.dispatchDual skel) h_qsys h_cert

#print axioms sumRange_le_const
#print axioms exists_gt_of_not_forall_le
#print axioms exists_ge_of_sumRange_gt
#print axioms sumRange_profile_conservation
#print axioms global_two_buckets_ge_134
#print axioms sumRange_starvation_score
#print axioms fin42_pigeonhole_starved_orbit
#print axioms no_quotient_system_of_hybrid_pigeonhole_farkas

/-!
## Part 4: Concrete Witness Certificate Integration (Requirement R3)
-/
open Conway99.ExtractSys
open Conway99.Z2Canonical12Closure

/-- Concrete realization of Route A on witness `r00 att 81`:
    Connects the kernel-certified Farkas certificate `witness_r00_81_farkas`
    to `canonicalDual` at subcase index 0 (Orbit 24, mask 663).
    Status: PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem r00_81_dual_certified :
    verifyFarkasBool (sysOfWitness r00_81) (canonicalDual (sysOfWitness r00_81) ⟨0, by decide⟩) = true :=
  witness_r00_81_canonicalDual

#print axioms r00_81_dual_certified

end Conway99.HybridDispatcher
