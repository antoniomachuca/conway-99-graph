/-
  Conway/R00CVQuotient.lean

  Wave 7, Track C (Criterion 3 for the Run 2 rules of engine2_d1_v5b).  Two `laws_ok`
  cuts stated and proved on `QuotientSystem`:

  * `a3_quot` (rule 8, "Track I: A3", v5b lines 2333-2345): if `o` and `p` are partners
    (Q o p = 2), `w` has Q = 1 toward both, and `wp` is the partner of `w`, then
    Q wp o = Q wp p = 0.  Proof: (U) at (w, o) contains the two terms
    Q w wp · Q wp o = 2 Q wp o and Q w p · Q p o = 2, plus Q w o = 1, against 4.
  * `line_cycle_even` (rule 11, odd Q = 1 cycle on a completed line, v5b 2384-2423):
    a closed walk c 0, c 1, ..., c n = c 0 of orbits on one line v, with Q = 1 between
    consecutive orbits and the two neighbours of every orbit distinct, has even length.
    Proof: the line mass 2 (`line_mass`) leaves no other line entry (`off_line`), so
    `b1_alt` applies at every orbit; the gauge-relative sign
    τ i = g v (c i) · g v (c (i+1)) · S (c i) (c (i+1)) flips at each step, and
    `b1_chain_even` gives n even.

  These are statements about `QuotientSystem`, not about the C++ code.  The code
  correspondence is a written argument (scratch/r00_wave7_20261205/trackC_crit3/PROOFS.md
  §1, §2).  No theorem here excludes a `QuotientSystem`; r00 and hZ2 stay PENDING.

  Status: each theorem is PROVED with the axiom set printed by the `#print axioms` lines
  at the end of the file (recorded in the Track C REPORT.md).
-/
import Conway.Z2BaseAB

namespace Matrix99
namespace R00CVQuotient
open ConwayOrbit
open Z2Quotient Z2TwinQuotient Z2QuotientMate Z2SingleArc HZ2PointFactor
open Z2QuotientSpectrum Z2BaseAB

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

/-! ## Rule 8: A3 on the quotient -/

/-- One half of A3: Q w o = Q w p = 1, Q p o = 2 and Q w wp = 2 give Q wp o = 0. -/
theorem a3_half (h : QuotientSystem Q S) {w o p wp : Fin 42}
    (hwo : Q w o = 1) (hwp : Q w p = 1) (hpo : Q p o = 2) (hww : Q w wp = 2) :
    Q wp o = 0 := by
  have hne_wo : w ≠ o := fun e => by
    rw [e, Q_diag h o] at hwo
    exact absurd hwo (by decide)
  have hne_pp : wp ≠ p := fun e => by
    rw [e] at hww
    rw [hww] at hwp
    exact absurd hwp (by decide)
  have hU := U_at h w o
  rw [if_neg hne_wo] at hU
  have htwo := two_le_sum (fun u => Q w u * Q u o) wp p hne_pp
  have f1 : Q w wp * Q wp o = 2 * Q wp o := by rw [hww]
  have f2 : Q w p * Q p o = 2 := by rw [hwp, hpo]
  rw [f1, f2] at htwo
  rw [hwo] at hU
  omega

/-- A3 (rule 8): partners o, p; Q w o = Q w p = 1; wp the partner of w.  Then
    Q wp o = 0 and Q wp p = 0. -/
theorem a3_quot (h : QuotientSystem Q S) {w o p wp : Fin 42}
    (hop : Q o p = 2) (hwo : Q w o = 1) (hwp : Q w p = 1) (hww : Q w wp = 2) :
    Q wp o = 0 ∧ Q wp p = 0 := by
  have hpo : Q p o = 2 := by rw [Q_symm h p o]; exact hop
  exact ⟨a3_half h hwo hwp hpo hww, a3_half h hwp hwo hop hww⟩

/-! ## Rule 11: no odd Q = 1 cycle on a line -/

theorem g_pm_E (v : Fin 7) (w : Fin 42) (hw : E v w = 1) : g v w = 1 ∨ g v w = -1 := by
  rcases eg_cases v w with ⟨he, _⟩ | ⟨_, hg⟩
  · rw [hw] at he; exact absurd he (by decide)
  · exact hg

theorem pm_mul3 (a b c : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) : a * b * c = 1 ∨ a * b * c = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

/-- The two Q = 1 line neighbours of an orbit exhaust its line mass, so `b1_alt`
    applies: g v a · S o a + g v b · S o b = 0. -/
theorem line_step (h : QuotientSystem Q S) (v : Fin 7) {o a b : Fin 42}
    (hv : E v o = 1) (ha : E v a = 1) (hb : E v b = 1)
    (qa : Q o a = 1) (qb : Q o b = 1) (hab : a ≠ b) :
    g v a * S o a + g v b * S o b = 0 := by
  have ha1 : E v a * Q o a = 1 := by rw [ha, qa]
  have hb1 : E v b * Q o b = 1 := by rw [hb, qb]
  exact b1_alt h v o a b hv ha hb qa qb hab
    (fun w hwa hwb => off_line h o v hv a b hab ha1 hb1 w hwa hwb)

/-- Rule 11.  A closed walk `c 0, ..., c n = c 0` (periodic of period n) of orbits on the
    line v, with Q = 1 between consecutive orbits and `c i ≠ c (i+2)` (the two walk
    neighbours of every orbit are distinct), has even length. -/
theorem line_cycle_even (h : QuotientSystem Q S) (v : Fin 7) (n : Nat) (c : Nat → Fin 42)
    (hper : ∀ i, c (i + n) = c i)
    (hE : ∀ i, E v (c i) = 1)
    (hQ : ∀ i, Q (c i) (c (i + 1)) = 1)
    (hne : ∀ i, c i ≠ c (i + 1 + 1)) : n % 2 = 0 := by
  let τ : Nat → Int := fun i => g v (c i) * g v (c (i + 1)) * S (c i) (c (i + 1))
  have hstep : ∀ i, i < n → τ (i + 1) = - τ i := by
    intro i _
    have qa : Q (c (i + 1)) (c i) = 1 := by rw [Q_symm h]; exact hQ i
    have hs := line_step h v (hE (i + 1)) (hE i) (hE (i + 1 + 1)) qa (hQ (i + 1)) (hne i)
    have e1 : τ i = g v (c (i + 1)) * (g v (c i) * S (c (i + 1)) (c i)) := by
      show g v (c i) * g v (c (i + 1)) * S (c i) (c (i + 1)) = _
      rw [S_symm h (c i) (c (i + 1)), Int.mul_comm (g v (c i)) (g v (c (i + 1))),
        Int.mul_assoc]
    have e2 : τ (i + 1) =
        g v (c (i + 1)) * (g v (c (i + 1 + 1)) * S (c (i + 1)) (c (i + 1 + 1))) := by
      show g v (c (i + 1)) * g v (c (i + 1 + 1)) * S (c (i + 1)) (c (i + 1 + 1)) = _
      rw [Int.mul_assoc]
    have hsum : τ i + τ (i + 1) = 0 := by
      rw [e1, e2, ← Int.mul_add, hs, Int.mul_zero]
    omega
  have h0 : τ 0 = 1 ∨ τ 0 = -1 := by
    have g0 := g_pm_E v (c 0) (hE 0)
    have g1 := g_pm_E v (c (0 + 1)) (hE (0 + 1))
    have s01 : S (c 0) (c (0 + 1)) = 1 ∨ S (c 0) (c (0 + 1)) = -1 := by
      rcases qs_cases h (c 0) (c (0 + 1)) with ⟨hq, _⟩ | ⟨_, hs⟩ | ⟨hq, _⟩
      · rw [hQ 0] at hq; exact absurd hq (by decide)
      · exact hs
      · rw [hQ 0] at hq; exact absurd hq (by decide)
    exact pm_mul3 _ _ _ g0 g1 s01
  have hclose : τ n = τ 0 := by
    have c0 : c n = c 0 := by
      have := hper 0
      rw [Nat.zero_add] at this
      exact this
    have c1 : c (n + 1) = c (0 + 1) := by
      have := hper 1
      rw [Nat.add_comm 1 n] at this
      exact this
    show g v (c n) * g v (c (n + 1)) * S (c n) (c (n + 1)) =
      g v (c 0) * g v (c (0 + 1)) * S (c 0) (c (0 + 1))
    rw [c0, c1]
  exact b1_chain_even τ h0 hstep hclose

/-- Contrapositive form used by the code: no closed walk of odd length as in
    `line_cycle_even` exists in a `QuotientSystem`. -/
theorem no_odd_line_cycle (h : QuotientSystem Q S) (v : Fin 7) (n : Nat) (c : Nat → Fin 42)
    (hper : ∀ i, c (i + n) = c i)
    (hE : ∀ i, E v (c i) = 1)
    (hQ : ∀ i, Q (c i) (c (i + 1)) = 1)
    (hne : ∀ i, c i ≠ c (i + 1 + 1)) (hodd : n % 2 = 1) : False := by
  have := line_cycle_even h v n c hper hE hQ hne
  rw [this] at hodd
  exact absurd hodd (by decide)

end R00CVQuotient
end Matrix99

#print axioms Matrix99.R00CVQuotient.a3_half
#print axioms Matrix99.R00CVQuotient.a3_quot
#print axioms Matrix99.R00CVQuotient.g_pm_E
#print axioms Matrix99.R00CVQuotient.pm_mul3
#print axioms Matrix99.R00CVQuotient.line_step
#print axioms Matrix99.R00CVQuotient.line_cycle_even
#print axioms Matrix99.R00CVQuotient.no_odd_line_cycle
