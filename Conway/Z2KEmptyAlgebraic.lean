/-
  Conway/Z2KEmptyAlgebraic.lean

  Algebraic and spectral identities of `QuotientSystem (Q, S)` at mate pairs `(o, mate o)`
  under the assumption of no mate partners (`K = ∅`, i.e., `∀ o, Q o (mate o) ≤ 1`).

  Mathematical background & findings:
  1. Entrywise `(S²)_{o, mate o} = -S o (mate o)` holds for all orbits `o`, because
     `o ≠ mate o` and `G o (mate o) = 0` (`S_sq_mate`).
  2. For every orbit `o`, `S o (mate o) ∈ {-1, 0, 1}` (`S_mate_range`).
  3. When `Q o (mate o) ≠ 1` (kinds 1 and 0a), `S o (mate o) = 0` (`S_mate_zero_of_ne_one`),
     and therefore `(S²)_{o, mate o} = 0` (`S_sq_mate_zero_of_ne_one`).
  4. Under `K = ∅` (`∀ o, Q o (mate o) ≤ 1`), every mate entry `Q o (mate o)` is in `{0, 1}`.
     When `Q o (mate o) = 0`, both `S o (mate o) = 0` and `(S²)_{o, mate o} = 0`
     (`kempty_sq_mate_eq_zero_of_zero`).

  Crucial Epistemological Finding:
  The pure quotient equations `(U)` and `(S)` of `QuotientSystem Q S` alone DO NOT
  algebraically force `False` under `K = ∅`. Setting `S o (mate o) = 0` whenever
  `Q o (mate o) = 0` gives `(S²)_{o, mate o} = 0 = -S o (mate o)`, which identically
  satisfies equation `(S)` at all mate pairs. This exact consistency is observed
  empirically across all 363 non-isomorphic quotient controls (`scripts/z2_kempty_algebra/`).
  Consequently, `QuotientSystem Q S ∧ (∀ o, Q o (mate o) ≤ 1) → False` is mathematically
  unprovable from the quotient equations alone. Deriving an unconditional contradiction
  for `K = ∅` requires richer constraints beyond `QuotientSystem` (such as cocycle/star-map
  lift constraints, block integrality, or cube SAT refutation).
  The nonexistence of such a Conway residual remains PENDING.

  Status: PROVED (choice-free).
  Zero sorry, zero sorryAx, zero Classical.choice.
  Every theorem's axiom set is a subset of `[propext, Quot.sound]`.
-/

import Conway.Z2TwinQuotient
import Conway.Z2Quotient
import Conway.Z2QuotientSpectrum
import Conway.Z2QuotientMate
import Conway.Z2QuotientMod7

namespace Matrix99
namespace Z2KEmptyAlgebraic

open ConwayOrbit
open Z2Quotient
open Z2TwinQuotient
open Z2QuotientMate

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

/-- At any mate pair `(o, mate o)`, the `(o, mate o)` entry of `S²` is `-S o (mate o)`.
    Follows from `S_at h o (mate o)` since `o ≠ mate o` and `G o (mate o) = 0`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem S_sq_mate (h : QuotientSystem Q S) (o : Fin 42) :
    sumI (fun w => S o w * S w (mate o)) = -S o (mate o) := by
  have hS := S_at h o (mate o)
  have hne : o ≠ mate o := fun e => mate_ne o e.symm
  rw [if_neg hne, G_mate o, Int.sub_zero] at hS
  omega

/-- The entry `S o (mate o)` belongs to `{-1, 0, 1}` by the odd quotient definition.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem S_mate_range (h : QuotientSystem Q S) (o : Fin 42) :
    S o (mate o) = -1 ∨ S o (mate o) = 0 ∨ S o (mate o) = 1 :=
  h.2.2.2.2.2.2.1 o (mate o)

/-- When `Q o (mate o) ≠ 1`, the entry `S o (mate o)` must be 0.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem S_mate_zero_of_ne_one (h : QuotientSystem Q S) (o : Fin 42) (h1 : Q o (mate o) ≠ 1) :
    S o (mate o) = 0 :=
  S_zero_of_not_one h h1

/-- When `Q o (mate o) ≠ 1`, the `(o, mate o)` entry of `S²` must be 0.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem S_sq_mate_zero_of_ne_one (h : QuotientSystem Q S) (o : Fin 42) (h1 : Q o (mate o) ≠ 1) :
    sumI (fun w => S o w * S w (mate o)) = 0 := by
  rw [S_sq_mate h o, S_mate_zero_of_ne_one h o h1, Int.neg_zero]

/-- Under `K = empty` (`∀ o, Q o (mate o) ≤ 1`), `S o (mate o)` belongs to `{-1, 0, 1}`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem kempty_mate_range (h : QuotientSystem Q S) (hk : ∀ o, Q o (mate o) ≤ 1) (o : Fin 42) :
    S o (mate o) = -1 ∨ S o (mate o) = 0 ∨ S o (mate o) = 1 := by
  have _ := hk
  exact S_mate_range h o

/-- Under `K = empty`, whenever `Q o (mate o) = 0`, the `(o, mate o)` entry of `S²` is 0.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem kempty_sq_mate_eq_zero_of_zero (h : QuotientSystem Q S) (o : Fin 42) (hz : Q o (mate o) = 0) :
    sumI (fun w => S o w * S w (mate o)) = 0 := by
  have h1 : Q o (mate o) ≠ 1 := by
    intro hq
    rw [hz] at hq
    exact absurd hq (by decide)
  exact S_sq_mate_zero_of_ne_one h o h1

/-! ## Axiom audit -/

#print axioms S_sq_mate
#print axioms S_mate_range
#print axioms S_mate_zero_of_ne_one
#print axioms S_sq_mate_zero_of_ne_one
#print axioms kempty_mate_range
#print axioms kempty_sq_mate_eq_zero_of_zero

end Z2KEmptyAlgebraic
end Matrix99
