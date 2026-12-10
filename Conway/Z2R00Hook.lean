/-
  Conway/Z2R00Hook.lean

  Formal hook reducing `hZ2` (`NoInvolutionOneFixed`) to `NoKEdge` (the `K ≠ ∅` exclusion)
  and `NoR00` / `NoR00Line0Min` (the `K = ∅` quotient-system exclusion).

  * `NoKEdge` (`Z2KNonEmptyHook.NoKEdge`): no flip84-invariant Conway residual has a kind-2
    edge-pair (`K2 X c`). External status: **COMPUTATIONALLY VERIFIED** (Note 77), NOT
    formally PROVED in Lean.
  * `NoR00`: no 42-orbit `QuotientSystem Q S` satisfies `KEmptyQ Q` (no mate-pair has
    `Q o1 o2 = 2`). External status: **PENDING** (Phase 7 D1 search in progress).
  * `NoR00Line0Min`: no `QuotientSystem Q S` satisfies `KEmptyQ Q` with line 0 attaining the
    minimum `lineTier` across all seven lines (the exact normalized target of the Phase 7 D1
    2,848-block search). External status: **PENDING**.
  * `ke_imp_kEmptyQ`: a flip84-invariant Conway residual with `KE X` induces a quotient
    matrix satisfying `KEmptyQ (Q X)`.
  * `noR00_of_noR00Line0Min`: via `Z2R00CombCuts.exists_line0_min`, ruling out line-0-minimal
    `K = ∅` quotient systems suffices for `NoR00`.
  * `noInvolution_of_noKEdge_noR00`, `noInvolution_of_noKEdge_noR00Line0Min`,
    `noInvolution_of_cases9_noR00Line0Min`: implications discharging the body of
    `Matrix99.NoInvolutionOneFixed` (`hZ2`).

  These theorems are **implications only**. Neither `NoKEdge` nor `NoR00` is proved here;
  `r00`, `hZ2`, and the existence of Conway's 99-graph remain **PENDING** (and `NoKEdge` is
  COMPUTATIONALLY VERIFIED, not formally PROVED).

  Status: PROVED (choice-free) as implications where every `#print axioms` line below is a
  subset of `[propext, Quot.sound]`.
-/
import Conway.Z2KNonEmptyHook
import Conway.Z2R00CombCuts

namespace Matrix99
namespace Z2R00Hook

open ConwayOrbit Z2Block Z2Quotient Z2TwinQuotient Z2NoTwin Z2TwoTwin
open Z2KNonEmptyHook Z2D1Reduction Z2R00CombCuts
open Z2Block.KEmpty

/-- `r00` (`K = ∅`) exclusion at the 42-orbit quotient level: no `QuotientSystem Q S` has
    `KEmptyQ Q`. External hypothesis; status: **PENDING**. -/
def NoR00 : Prop :=
  ¬ ∃ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int),
    QuotientSystem Q S ∧ KEmptyQ Q

/-- D1-normalized `r00` (`K = ∅`) exclusion: no `QuotientSystem Q S` with `KEmptyQ Q` has line 0
    of minimal `lineTier`. Exact mathematical target of the Phase 7 D1 search. External
    hypothesis; status: **PENDING**. -/
def NoR00Line0Min : Prop :=
  ¬ ∃ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int),
    QuotientSystem Q S ∧ KEmptyQ Q ∧ ∀ v : Fin 7, lineTier Q 0 ≤ lineTier Q v

/-- `Z2TwinQuotient.mate` and `Z2NoTwin.mt` agree on all 42 orbits.
    PROVED (choice-free). -/
theorem mate_eq_mt : ∀ o : Fin 42, Z2TwinQuotient.mate o = Z2NoTwin.mt o := by
  decide

/-- If a flip84-invariant Conway residual has `K = ∅` (`KE X`), its even quotient `Q X`
    satisfies `KEmptyQ (Q X)`. PROVED (choice-free). -/
theorem ke_imp_kEmptyQ {X : Matrix 84 84} (hC : FlipConway X) (hE : KE X) :
    KEmptyQ (Q X) := by
  intro o1 o2 hm hne hq
  have hmt : o2 = mt o1 := (mate_char o1 o2 hm hne).trans (mate_eq_mt o1)
  rw [hmt] at hq
  exact hE (bs o1) (K2_of_mate hC hq)

/-- Line-0 tier minimization reduces `NoR00` to `NoR00Line0Min`.
    PROVED (choice-free) as an implication. -/
theorem noR00_of_noR00Line0Min (h : NoR00Line0Min) : NoR00 := fun ⟨Q, S, hQS, hK⟩ =>
  let ⟨σ, hQS', hK', hmin⟩ := exists_line0_min hQS hK
  h ⟨σ.actQ Q, σ.actS S, hQS', hK', hmin⟩

/-- `NoR00` excludes every flip84-invariant Conway residual with `KE X`.
    PROVED (choice-free) as an implication. -/
theorem noKE_of_noR00 (hR00 : NoR00) : ¬ ∃ X : Matrix 84 84, FlipConway X ∧ KE X :=
  fun ⟨X, hC, hE⟩ => hR00 ⟨Q X, Sg X, quotient_forward hC.1 hC.2, ke_imp_kEmptyQ hC hE⟩

/-- `hZ2` (`NoInvolutionOneFixed` body) from `NoKEdge` (COMPUTATIONALLY VERIFIED) and `NoR00`
    (PENDING). Implication only; does not prove `hZ2`. PROVED (choice-free). -/
theorem noInvolution_of_noKEdge_noR00 (hK : NoKEdge) (hR00 : NoR00) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_noKEdge_noKE hK (noKE_of_noR00 hR00)

/-- `hZ2` (`NoInvolutionOneFixed` body) from `NoKEdge` (COMPUTATIONALLY VERIFIED) and
    `NoR00Line0Min` (PENDING). Implication only; does not prove `hZ2`. PROVED (choice-free). -/
theorem noInvolution_of_noKEdge_noR00Line0Min (hK : NoKEdge) (hR00 : NoR00Line0Min) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_noKEdge_noR00 hK (noR00_of_noR00Line0Min hR00)

/-- `hZ2` (`NoInvolutionOneFixed` body) from the 9-case `K ≠ ∅` exclusion and `NoR00Line0Min`.
    Implication only; does not prove `hZ2`. PROVED (choice-free). -/
theorem noInvolution_of_cases9_noR00Line0Min
    (h9 : ∀ c9 : Fin 9, ¬ ∃ X : Matrix 84 84, Case9Residual c9 X)
    (hR00 : NoR00Line0Min) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_noKEdge_noR00Line0Min (noKEdge_of_cases9 h9) hR00

end Z2R00Hook
end Matrix99

#print axioms Matrix99.Z2R00Hook.mate_eq_mt
#print axioms Matrix99.Z2R00Hook.ke_imp_kEmptyQ
#print axioms Matrix99.Z2R00Hook.noR00_of_noR00Line0Min
#print axioms Matrix99.Z2R00Hook.noKE_of_noR00
#print axioms Matrix99.Z2R00Hook.noInvolution_of_noKEdge_noR00
#print axioms Matrix99.Z2R00Hook.noInvolution_of_noKEdge_noR00Line0Min
#print axioms Matrix99.Z2R00Hook.noInvolution_of_cases9_noR00Line0Min
