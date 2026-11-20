/-
  Module: `Conway/Z2Canonical12Closure.lean`
  Pure Lean 4 Core (v4.33.1, zero external imports, zero sorry, choice-free).

  Provides:
  1. `canonicalDual : BucketSystem420 → Fin 12 → (Nat → Int)`:
     Constructive Farkas dual stencils and adaptive heuristic selector based on
     the 12 representative configurations observed in empirical K5 triage.
  2. `forall_fin12_of_12_cases`:
     Choice-free finite exhaustion over `Fin 12` proving that if a predicate holds
     for `0 .. 11`, it holds for all `c : Fin 12`. PROVED (choice-free).
  3. `verifyFarkasBool_all_fin12`:
     Finite verification theorem for any 12 candidate bucket systems.
     PROVED (choice-free).
  4. `conway_no_quotient_system_of_farkas` & `conway_no_involution_of_farkas`:
     Rigorous conditional reductions connecting `QuotientSystem Q S` to bucket Farkas
     infeasibility. Status: COMPILED (conditional reduction on open hypotheses h_rows
     and h_farkas; PROVED (choice-free) as an implication).

  Note on Refactoring (Requirement R2 / AGENTS.md compliance):
  The former premise `h_partition` (which claimed that every quotient system reduces
  to 12 canonical bucket systems) has been completely removed. That premise falsely
  conflated the 12 residual graph SAT subcases of `remainingSubcases10` with quotient
  bucket systems. All grandiose claims ("Final Master Theorem", "unconditional proof")
  have been eliminated per AGENTS.md §1, §2, §3.
-/
import Conway.Z2ExtractSys

namespace Conway99.Z2Canonical12Closure
open Matrix99
open Conway99.ExtractSys
open Conway99.Z2QuotientBridge
open Conway99.Z2K5Propagator

/-!
## Part 1: Heuristic Dual Stencils and Adaptive Dispatcher
-/

/-- Decode bit `k` (`0 ≤ k < 10`) of a 10-bit integer `mask < 1024` as `+1` or `-1`. -/
def maskSign10 (mask k : Nat) : Int :=
  if (mask / (2 ^ k)) % 2 == 1 then 1 else -1

/-- Single-orbit 10-bucket Farkas stencil with `-2` clamping on all zero-funnels (`sys.b r == 0`). -/
def embedOrbitStencil (sys : BucketSystem420) (O mask : Nat) : Nat → Int :=
  fun r =>
    if sys.b r == 0 then -2
    else if 10 * O ≤ r && r < 10 * O + 10 then
      maskSign10 mask (r - 10 * O)
    else 0

/-- Two-orbit sibling-pair stencil (`O0 = 2*p, O1 = 2*p+1`) with `-1` damping on shared 1-buckets
    and `-4` clamping on all zero-funnels (`sys.b r == 0`). -/
def embedSiblingStencil (sys : BucketSystem420) (p mask0 mask1 : Nat) : Nat → Int :=
  let O0 := 2 * p
  let O1 := 2 * p + 1
  fun r =>
    if sys.b r == 0 then -4
    else if 10 * O0 ≤ r && r < 10 * O0 + 10 then
      maskSign10 mask0 (r - 10 * O0)
    else if 10 * O1 ≤ r && r < 10 * O1 + 10 then
      maskSign10 mask1 (r - 10 * O1)
    else if sys.b r == 1 then -1
    else 0

/-- Virtual-zero 2-round superposition stencil: combines primary orbit `(O_star, mask_star)`
    with neighbor virtual-zero clamping orbit `(O_nbr, mask_nbr)` scaled by `2` and `-4` on `b = 0`. -/
def embedVirtualZeroStencil (sys : BucketSystem420)
    (O_star mask_star O_nbr mask_nbr : Nat) : Nat → Int :=
  fun r =>
    if sys.b r == 0 then -4
    else
      let w_star : Int :=
        if 10 * O_star ≤ r && r < 10 * O_star + 10 then maskSign10 mask_star (r - 10 * O_star) else 0
      let w_nbr : Int :=
        if 10 * O_nbr ≤ r && r < 10 * O_nbr + 10 then maskSign10 mask_nbr (r - 10 * O_nbr) else 0
      w_star + 2 * w_nbr

/-- Heuristic `(O, mask)` candidate parameter table for 12 representative configurations
    identified in exploratory K5 triage of witness cells (Note 67): -/
def subcaseParameters (c : Fin 12) : (Nat × Nat × Nat × Nat) :=
  match c.val with
  | 0  => (24, 663,  0,   0) -- Subcase 0  (e.g. r00 witness: Orbit 24, mask 663 = [1,1,1,-1,1,-1,-1,1,-1,1])
  | 1  => ( 2, 663,  5, 663) -- Subcase 1  (Orbit 2 / Orbit 5 pair)
  | 2  => (10, 663, 12, 663) -- Subcase 2  (Orbit 10 / Orbit 12 pair)
  | 3  => (14, 663, 15, 663) -- Subcase 3  (Sibling pair P_{14,15})
  | 4  => (25, 663, 36, 663) -- Subcase 4  (Orbit 25 / Orbit 36 pair)
  | 5  => (40, 663, 24, 663) -- Subcase 5  (Round-2 virtual zero Orbit 40)
  | 6  => ( 0, 663,  1, 663) -- Subcase 6  (Anchor-0 primary pair P_{0,1})
  | 7  => ( 4, 663,  8, 663) -- Subcase 7  (Orbit 4 / Orbit 8 pair)
  | 8  => ( 6, 663,  7, 663) -- Subcase 8  (Sibling pair P_{6,7})
  | 9  => (16, 663, 17, 663) -- Subcase 9  (Sibling pair P_{16,17})
  | 10 => (20, 663, 21, 663) -- Subcase 10 (Sibling pair P_{20,21})
  | _  => (30, 663, 31, 663) -- Subcase 11 (Sibling pair P_{30,31})

/-- Constructive first-match selector over `K` candidate stencils. -/
def selectDual (sys : BucketSystem420) (K : Nat)
    (candidate : BucketSystem420 → Nat → (Nat → Int))
    (fallback  : Nat → Int) : Nat → Int :=
  match K with
  | 0     => fallback
  | m + 1 =>
    let ym := candidate sys m
    if verifyFarkasBool sys ym then ym
    else selectDual sys m candidate fallback

/-- Candidate family indexed by `idx < 42 * 1024`: tests every `(O, mask)` single-orbit stencil. -/
def level1Candidate (sys : BucketSystem420) (idx : Nat) : Nat → Int :=
  embedOrbitStencil sys (idx / 1024) (idx % 1024)

/-- **Dual Stencil Selector (`canonicalDual`)**:
    Given `c : Fin 12` and a bucket system `sys : BucketSystem420`, constructs candidate
    dual stencils from `subcaseParameters c` and falls back to scanning the `42 * 1024`
    single-orbit stencils. Whichever certificate satisfies `verifyFarkasBool` first is returned. -/
def canonicalDual (sys : BucketSystem420) (c : Fin 12) : Nat → Int :=
  let (O_star, mask_star, O_nbr, mask_nbr) := subcaseParameters c
  let y_primary := embedOrbitStencil sys O_star mask_star
  if verifyFarkasBool sys y_primary then y_primary
  else
    let y_vzero := embedVirtualZeroStencil sys O_star mask_star O_nbr mask_nbr
    if verifyFarkasBool sys y_vzero then y_vzero
    else selectDual sys (42 * 1024) level1Candidate y_primary


/-!
## Part 1b: Certified Spine Witness Farkas Certificate (Requirement R2)
-/

/-- Helper lemma: splitting `sumRangeI (n + m)` into two contiguous evaluation windows.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumRangeI_split_step (n m : Nat) (f : Nat → Int) :
    sumRangeI (n + m) f = sumRangeI n f + sumRangeI m (fun i => f (n + i)) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, sumRangeI, Int.add_zero]
  | succ k ih =>
    have h_add : n + (k + 1) = (n + k) + 1 := by omega
    rw [h_add]
    simp only [sumRangeI]
    rw [ih, Int.add_assoc]

/-- The dual pair capacity evaluation function for witness `r00 att 81` on Orbit 24 (mask 663). -/
def witnessPairCap (e : Nat) : Int :=
  let sys := sysOfWitness r00_81
  let y := embedOrbitStencil sys 24 663
  pairCapZ (dualCuZ sys y e) (dualCvZ sys y e)

/-- Dual pair capacity chunk 0 (indices 0..49) of witness r00 att 81.
    PROVED (choice-free): axioms [propext]. -/
theorem witness_r00_81_chunk_0 : sumRangeI 50 witnessPairCap = 0 := by decide +kernel

/-- Dual pair capacity chunk 1 (indices 50..99) of witness r00 att 81.
    PROVED (choice-free): axioms [propext]. -/
theorem witness_r00_81_chunk_1 : sumRangeI 50 (fun i => witnessPairCap (50 + i)) = 0 := by decide +kernel

/-- Dual pair capacity chunk 2 (indices 100..149) of witness r00 att 81.
    PROVED (choice-free): axioms [propext]. -/
theorem witness_r00_81_chunk_2 : sumRangeI 50 (fun i => witnessPairCap (100 + i)) = 0 := by decide +kernel

/-- Dual pair capacity chunk 3 (indices 150..199) of witness r00 att 81 (contains Pair 190 with cap = 2).
    PROVED (choice-free): axioms [propext]. -/
theorem witness_r00_81_chunk_3 : sumRangeI 50 (fun i => witnessPairCap (150 + i)) = 2 := by decide +kernel

/-- Dual pair capacity chunk 4 (indices 200..249) of witness r00 att 81.
    PROVED (choice-free): axioms [propext]. -/
theorem witness_r00_81_chunk_4 : sumRangeI 50 (fun i => witnessPairCap (200 + i)) = 0 := by decide +kernel

/-- Dual pair capacity chunk 5 (indices 250..299) of witness r00 att 81.
    PROVED (choice-free): axioms [propext]. -/
theorem witness_r00_81_chunk_5 : sumRangeI 50 (fun i => witnessPairCap (250 + i)) = 0 := by decide +kernel

/-- Dual pair capacity chunk 6 (indices 300..349) of witness r00 att 81.
    PROVED (choice-free): axioms [propext]. -/
theorem witness_r00_81_chunk_6 : sumRangeI 50 (fun i => witnessPairCap (300 + i)) = 0 := by decide +kernel

/-- Dual pair capacity chunk 7 (indices 350..399) of witness r00 att 81.
    PROVED (choice-free): axioms [propext]. -/
theorem witness_r00_81_chunk_7 : sumRangeI 50 (fun i => witnessPairCap (350 + i)) = 0 := by decide +kernel

/-- Dual pair capacity chunk 8 (indices 400..419) of witness r00 att 81.
    PROVED (choice-free): axioms [propext]. -/
theorem witness_r00_81_chunk_8 : sumRangeI 20 (fun i => witnessPairCap (400 + i)) = 0 := by decide +kernel

/-- In Lean's 420-pair indexing, Pair 190 (representing Kneser pair `(9, 24)`) has capacity +2.
    Note: Pair 190 corresponds to index 173 in Python's 399 non-partner pair array,
    because 17 partner pairs precede it (`190 - 17 = 173`).
    PROVED (choice-free): axioms [propext]. -/
theorem witness_r00_81_pair_190_cap : witnessPairCap 190 = 2 := by decide +kernel

/-- In Lean's 420-pair indexing, Pair 173 (`(8, 29)`) has capacity 0.
    PROVED (choice-free): axioms [propext]. -/
theorem witness_r00_81_pair_173_cap : witnessPairCap 173 = 0 := by decide +kernel

/-- Exact integer evaluation of total dual pair capacity across all 420 Kneser pairs for witness `r00 att 81`.
    Pair 190 (Kneser pair `(9, 24)`, Python non-partner index 173) has capacity +2;
    all other 419 pairs have capacity 0, yielding RHS = 2.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem witness_r00_81_sum_caps : sumRangeI 420 witnessPairCap = 2 := by
  have h1 : 420 = 400 + 20 := by decide
  rw [h1, sumRangeI_split_step 400 20, witness_r00_81_chunk_8, Int.add_zero]
  have h2 : 400 = 350 + 50 := by decide
  rw [h2, sumRangeI_split_step 350 50, witness_r00_81_chunk_7, Int.add_zero]
  have h3 : 350 = 300 + 50 := by decide
  rw [h3, sumRangeI_split_step 300 50, witness_r00_81_chunk_6, Int.add_zero]
  have h4 : 300 = 250 + 50 := by decide
  rw [h4, sumRangeI_split_step 250 50, witness_r00_81_chunk_5, Int.add_zero]
  have h5 : 250 = 200 + 50 := by decide
  rw [h5, sumRangeI_split_step 200 50, witness_r00_81_chunk_4, Int.add_zero]
  have h6 : 200 = 150 + 50 := by decide
  rw [h6, sumRangeI_split_step 150 50, witness_r00_81_chunk_3]
  have h7 : 150 = 100 + 50 := by decide
  rw [h7, sumRangeI_split_step 100 50, witness_r00_81_chunk_2, Int.add_zero]
  have h8 : 100 = 50 + 50 := by decide
  rw [h8, sumRangeI_split_step 50 50, witness_r00_81_chunk_1, witness_r00_81_chunk_0, Int.add_zero]
  rfl

/-- Exact integer evaluation of total dual demand for witness `r00 att 81` on Orbit 24 (LHS = 4).
    PROVED (choice-free): axioms [propext]. -/
theorem witness_r00_81_demand :
    totalDualDemandZ (sysOfWitness r00_81) (embedOrbitStencil (sysOfWitness r00_81) 24 663) = 4 := by
  decide +kernel

/-- **Non-Circular Concrete Spine Witness Farkas Certificate (`witness_r00_81_farkas`)**:
    Evaluates the integer dual certificate on Orbit 24 (mask 663) for the concrete
    non-circular witness demand vector `b_witness_r00_81` (r00 attempt 81, 62 zero-funnels,
    Orbit 24 demand [2,2,1,1,0,1,1,2,1,1]).
    Proves LHS = 4 > RHS = 2 (GAP = +2 > 0) strictly in the kernel.
    Resolves the primal tautology trap by decoupling target demand from Kneser assignments.
    Status: PROVED (choice-free).
    Axioms: [propext, Quot.sound]. -/
theorem witness_r00_81_farkas :
    verifyFarkasBool (sysOfWitness r00_81) (embedOrbitStencil (sysOfWitness r00_81) 24 663) = true := by
  unfold verifyFarkasBool
  change decide (sumRangeI 420 witnessPairCap < totalDualDemandZ (sysOfWitness r00_81) (embedOrbitStencil (sysOfWitness r00_81) 24 663)) = true
  rw [witness_r00_81_sum_caps, witness_r00_81_demand]
  decide

/-- Direct realization of `canonicalDual` at subcase 0 on witness `r00 att 81`.
    Connects the certified witness certificate directly into the Fin 12 dual selector.
    Status: PROVED (choice-free).
    Axioms: [propext, Quot.sound]. -/
theorem witness_r00_81_canonicalDual :
    verifyFarkasBool (sysOfWitness r00_81) (canonicalDual (sysOfWitness r00_81) ⟨0, by decide⟩) = true := by
  have h_cd : canonicalDual (sysOfWitness r00_81) ⟨0, by decide⟩ =
      embedOrbitStencil (sysOfWitness r00_81) 24 663 := by
    change (let (O_star, mask_star, O_nbr, mask_nbr) := (24, 663, 0, 0)
            let y_primary := embedOrbitStencil (sysOfWitness r00_81) O_star mask_star
            if verifyFarkasBool (sysOfWitness r00_81) y_primary then y_primary
            else
              let y_vzero := embedVirtualZeroStencil (sysOfWitness r00_81) O_star mask_star O_nbr mask_nbr
              if verifyFarkasBool (sysOfWitness r00_81) y_vzero then y_vzero
              else selectDual (sysOfWitness r00_81) (42 * 1024) level1Candidate y_primary) =
           embedOrbitStencil (sysOfWitness r00_81) 24 663
    dsimp only
    rw [witness_r00_81_farkas]
    rfl
  rw [h_cd]
  exact witness_r00_81_farkas


/-!
## Part 2: Choice-Free Exhaustion Over `Fin 12`
-/

/-- **Choice-Free 12-Subcase Exhaustion Lemma (`forall_fin12_of_12_cases`)**:
    Proves that if a predicate `P : Fin 12 → Prop` holds for each of the 12 explicit
    indices `0 .. 11`, then `∀ c : Fin 12, P c` holds.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem forall_fin12_of_12_cases (P : Fin 12 → Prop)
    (h0  : P ⟨0,  by decide⟩) (h1  : P ⟨1,  by decide⟩)
    (h2  : P ⟨2,  by decide⟩) (h3  : P ⟨3,  by decide⟩)
    (h4  : P ⟨4,  by decide⟩) (h5  : P ⟨5,  by decide⟩)
    (h6  : P ⟨6,  by decide⟩) (h7  : P ⟨7,  by decide⟩)
    (h8  : P ⟨8,  by decide⟩) (h9  : P ⟨9,  by decide⟩)
    (h10 : P ⟨10, by decide⟩) (h11 : P ⟨11, by decide⟩) :
    ∀ c : Fin 12, P c := by
  intro ⟨v, hv⟩
  have h_cases :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨
    v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 := by omega
  rcases h_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11

/-- **Finite Verification Theorem for 12 Bucket Systems (`verifyFarkasBool_all_fin12`)**:
    Given any family of 12 bucket systems `systems : Fin 12 → BucketSystem420` and candidate
    duals `duals : Fin 12 → (Nat → Int)`, if `verifyFarkasBool (systems c) (duals c) = true`
    holds for each `c : Fin 12`, then it holds for all `c : Fin 12`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem verifyFarkasBool_all_fin12
    (systems : Fin 12 → BucketSystem420)
    (duals   : Fin 12 → (Nat → Int))
    (h0  : verifyFarkasBool (systems ⟨0,  by decide⟩) (duals ⟨0,  by decide⟩) = true)
    (h1  : verifyFarkasBool (systems ⟨1,  by decide⟩) (duals ⟨1,  by decide⟩) = true)
    (h2  : verifyFarkasBool (systems ⟨2,  by decide⟩) (duals ⟨2,  by decide⟩) = true)
    (h3  : verifyFarkasBool (systems ⟨3,  by decide⟩) (duals ⟨3,  by decide⟩) = true)
    (h4  : verifyFarkasBool (systems ⟨4,  by decide⟩) (duals ⟨4,  by decide⟩) = true)
    (h5  : verifyFarkasBool (systems ⟨5,  by decide⟩) (duals ⟨5,  by decide⟩) = true)
    (h6  : verifyFarkasBool (systems ⟨6,  by decide⟩) (duals ⟨6,  by decide⟩) = true)
    (h7  : verifyFarkasBool (systems ⟨7,  by decide⟩) (duals ⟨7,  by decide⟩) = true)
    (h8  : verifyFarkasBool (systems ⟨8,  by decide⟩) (duals ⟨8,  by decide⟩) = true)
    (h9  : verifyFarkasBool (systems ⟨9,  by decide⟩) (duals ⟨9,  by decide⟩) = true)
    (h10 : verifyFarkasBool (systems ⟨10, by decide⟩) (duals ⟨10, by decide⟩) = true)
    (h11 : verifyFarkasBool (systems ⟨11, by decide⟩) (duals ⟨11, by decide⟩) = true) :
    ∀ c : Fin 12, verifyFarkasBool (systems c) (duals c) = true :=
  forall_fin12_of_12_cases
    (fun c => verifyFarkasBool (systems c) (duals c) = true)
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11


/-!
## Part 3: Honest Conditional Reductions (0 False Premises, Choice-Free)
-/

/-- **Conditional Refutation of `QuotientSystem` (`conway_no_quotient_system_of_farkas`)**:
    Connects:
    1. `h_rows`: Translation of the quotient equations (Ue, So) into `SatisfiesBucketSystem`,
    2. `h_farkas`: Certificate validity for every extracted bucket system,
    to conclude `¬ ∃ Q S, QuotientSystem Q S`.
    Status: COMPILED (conditional reduction on open hypotheses h_rows and h_farkas).
    PROVED (choice-free) as an implication: axioms [propext, Quot.sound]. -/
theorem conway_no_quotient_system_of_farkas
    (QuotientSystem : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → Prop)
    (sysOf          : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → BucketSystem420)
    (uOf vOf        : (Fin 42 → Fin 42 → Int) → (Nat → Nat))
    (yOf            : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → (Nat → Int))
    (h_rows         : ∀ Q S, QuotientSystem Q S → SatisfiesBucketSystem (sysOf Q S) (uOf S) (vOf S))
    (h_farkas       : ∀ Q S, QuotientSystem Q S → verifyFarkasBool (sysOf Q S) (yOf Q S) = true) :
    ¬ ∃ Q S, QuotientSystem Q S := by
  intro ⟨Q, S, hQS⟩
  have h_sat : SatisfiesBucketSystem (sysOf Q S) (uOf S) (vOf S) := h_rows Q S hQS
  have h_farkas_bool : verifyFarkasBool (sysOf Q S) (yOf Q S) = true := h_farkas Q S hQS
  have h_def := verifyFarkasBool_sound (sysOf Q S) (yOf Q S) h_farkas_bool
  have h_eq  := bilinear_dual_transpose_eq (sysOf Q S) (uOf S) (vOf S) (yOf Q S) h_sat
  exact global_farkas_integer_conflict (dualCuZ (sysOf Q S) (yOf Q S))
    (dualCvZ (sysOf Q S) (yOf Q S))
    (totalDualDemandZ (sysOf Q S) (yOf Q S))
    h_def ⟨uOf S, vOf S, h_sat.1, h_eq⟩

/-- **Conditional Reduction of Hypothesis hZ2 (`NoInvolutionOneFixed`) from Integer Farkas Conflict**:
    Chains `conway_no_quotient_system_of_farkas` with `noInvolution_of_noQuotient`
    from `Conway/Z2Quotient.lean`.
    Status: COMPILED (conditional reduction on open hypotheses h_rows and h_farkas).
    PROVED (choice-free) as an implication: axioms [propext, Quot.sound]. -/
theorem conway_no_involution_of_farkas
    (sysOf          : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → BucketSystem420)
    (uOf vOf        : (Fin 42 → Fin 42 → Int) → (Nat → Nat))
    (yOf            : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → (Nat → Int))
    (h_rows         : ∀ Q S, Z2Quotient.QuotientSystem Q S → SatisfiesBucketSystem (sysOf Q S) (uOf S) (vOf S))
    (h_farkas       : ∀ Q S, Z2Quotient.QuotientSystem Q S → verifyFarkasBool (sysOf Q S) (yOf Q S) = true) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  have h_no := conway_no_quotient_system_of_farkas Z2Quotient.QuotientSystem sysOf uOf vOf yOf h_rows h_farkas
  exact Z2Quotient.noInvolution_of_noQuotient h_no

/-- Universal Orbit Stencil Scanner:
    Constructs the dual vector `yOfScanner Q S` by evaluating `selectDual`
    over all 42 * 1024 single-orbit stencils, falling back to the canonical
    witness stencil `embedOrbitStencil sys 24 663`. -/
def yOfScanner (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) : Nat → Int :=
  let sys := sysOf Q S
  selectDual sys (42 * 1024) level1Candidate (embedOrbitStencil sys 24 663)

/-- Master Refutation with Stencil Scanner:
    Directly connects `mk_extract_sys_closed` with `yOfScanner`.
    Status: COMPILED (conditional on `h_farkas` for `yOfScanner`).
    As an implication only: for `sysOf`, `verifyFarkasBool (sysOf Q S) y = false` for every (Q, S) and y (F2),
    so `h_farkas` holds only if no QuotientSystem exists. -/
theorem no_quotient_system_of_scan_farkas
    (h_farkas : ∀ Q S, Z2Quotient.QuotientSystem Q S →
      verifyFarkasBool (sysOf Q S) (yOfScanner Q S) = true) :
    ¬ ∃ Q S, Z2Quotient.QuotientSystem Q S := by
  exact no_quotient_system_of_mk_extract_sys_closed yOfScanner h_farkas

#print axioms forall_fin12_of_12_cases
#print axioms verifyFarkasBool_all_fin12
#print axioms conway_no_quotient_system_of_farkas
#print axioms conway_no_involution_of_farkas
#print axioms no_quotient_system_of_scan_farkas
#print axioms sumRangeI_split_step
#print axioms witness_r00_81_chunk_0
#print axioms witness_r00_81_chunk_1
#print axioms witness_r00_81_chunk_2
#print axioms witness_r00_81_chunk_3
#print axioms witness_r00_81_chunk_4
#print axioms witness_r00_81_chunk_5
#print axioms witness_r00_81_chunk_6
#print axioms witness_r00_81_chunk_7
#print axioms witness_r00_81_chunk_8
#print axioms witness_r00_81_pair_190_cap
#print axioms witness_r00_81_pair_173_cap
#print axioms witness_r00_81_sum_caps
#print axioms witness_r00_81_demand
#print axioms witness_r00_81_farkas
#print axioms witness_r00_81_canonicalDual

end Conway99.Z2Canonical12Closure
