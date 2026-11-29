/-
  Conway/Z2BaseAB.lean

  Three quotient lemmas checked by hand on 2026-11-25 (colleague round 3b).
  None of them excludes a `QuotientSystem`.  hZ2 stays PENDING.

  A1.  A star partner of `o` (entry 2, sharing a line) has `Q = 0` toward `mate o`.
       If both `o` and `mate o` have star partners, the twin entry is 0 and the
       two rows have exactly two common neighbours of entry 1.
       The type-1 half (a star partner cannot occur when the twin entry is 1)
       is `Z2SingleArc.arc_partner`.
  A2.  The single-arc neighbour lies off the base.  This is `Z2SingleArc.arc_disjoint`;
       the alias below adds no argument.
  B1.  On a line, a partner edge uses the whole line sum 2.  Two orbits whose
       partners lie off the line cannot be the only such orbits: five partner
       edges would leave exactly that pair.  At an orbit whose line mass is two
       entries 1, `(So)` makes the gauge-relative signs opposite, so a closed
       chain of such steps has even length.

  Audit of `Z2SingleArc` (same session): `arc_w0` is the diagonal count
  `Σ Q Q = 1`, not the definition of a neighbour; `arc_s_at` is the same count
  for `S`; `arc_disjoint` calls `so_clash`, a closed check that the three `(So)`
  equations are inconsistent for every choice of signs, and does not call
  `arc_line`; `arc_partner` is the line sum `2 + 1 ≤ 2`.  No theorem assumes
  its conclusion.

  Status: PROVED (choice-free) when every `#print axioms` line below is a subset of
  [propext, Quot.sound].
-/
import Conway.Z2SingleArc

namespace Matrix99
namespace Z2BaseAB
open ConwayOrbit
open Z2Quotient Z2TwinQuotient Z2QuotientMate Z2SingleArc HZ2PointFactor
open Z2QuotientSpectrum
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single)

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

/-! ## A1 -/

/-- A star partner does not meet the twin.  Line sum at the shared line would be
    `2 + 1` if that entry were positive. -/
theorem a1_star_cross (h : QuotientSystem Q S) (o p : Fin 42)
    (hp : Q o p = 2) (hm : Mq o p = 1) : Q p (mate o) = 0 := by
  obtain ⟨v, hv, hvP⟩ := exists_common_edge hm
  have hvM : E v (mate o) = 1 := by rw [E_mate, hv]
  have hpo : p ≠ mate o := fun e => by
    rw [e, Mq_self_mate o] at hm
    exact absurd hm (by decide : (2 : Nat) ≠ 1)
  have hsym : Q p o = 2 := by rw [Q_symm h p o, hp]
  rcases qs_cases h p (mate o) with ⟨hq0, _⟩ | ⟨hq1, _⟩ | ⟨hq2, _⟩
  · exact hq0
  · exfalso
    have hle := two_le_sum (fun w => E v w * Q p w) o (mate o) (mate_ne o).symm
    have fo : E v o * Q p o = 2 := by rw [hv, hsym]
    have fm : E v (mate o) * Q p (mate o) = 1 := by rw [hvM, hq1]
    rw [fo, fm, line_mass h p v hvP] at hle
    exact absurd hle (Nat.not_succ_le_self 2)
  · exfalso
    have e : o = mate o := by
      have hu := partner_unique_of h hsym hq2
      exact hu
    exact (mate_ne o) e.symm

/-- Both ends have a star partner: the twin entry is 0, each star misses the
    other twin, and the rows have exactly two common neighbours of entry 1. -/
theorem a1_two_star (h : QuotientSystem Q S) (o p p' : Fin 42)
    (hp : Q o p = 2) (hmp : Mq o p = 1)
    (hp' : Q (mate o) p' = 2) (hmp' : Mq (mate o) p' = 1) :
    Q o (mate o) = 0 ∧ Q p (mate o) = 0 ∧ Q o p' = 0 ∧
      sumFin (fun w => Q o w * Q w (mate o)) = 2 ∧
      ∀ w, Q o w * Q w (mate o) = 0 ∨ Q o w * Q w (mate o) = 1 := by
  have hcross : Q p (mate o) = 0 := a1_star_cross h o p hp hmp
  have hcross' : Q p' o = 0 := by
    simpa [mate_mate] using a1_star_cross h (mate o) p' hp' hmp'
  have hQop' : Q o p' = 0 := by rw [Q_symm h o p']; exact hcross'
  have hne2 : Q o (mate o) ≠ 2 := fun hq => by
    have e : p = mate o := partner_unique_of h hp hq
    rw [e, Mq_self_mate o] at hmp
    exact absurd hmp (by decide : (2 : Nat) ≠ 1)
  have hne1 : Q o (mate o) ≠ 1 := fun hq => by
    have hz := arc_partner h o p hq hp
    rw [hmp] at hz
    exact absurd hz (by decide : (1 : Nat) ≠ 0)
  have htwin : Q o (mate o) = 0 := by
    rcases qs_cases h o (mate o) with ⟨hq0, _⟩ | ⟨hq1, _⟩ | ⟨hq2, _⟩
    · exact hq0
    · exact absurd hq1 hne1
    · exact absurd hq2 hne2
  have hU := U_at h o (mate o)
  rw [if_neg (fun e => (mate_ne o).symm e), htwin, Mq_self_mate o] at hU
  have hdot : sumFin (fun w => Q o w * Q w (mate o)) = 2 := by omega
  have hsmall : ∀ w, Q o w * Q w (mate o) = 0 ∨ Q o w * Q w (mate o) = 1 := by
    intro w
    rcases qs_cases h o w with ⟨hq0, _⟩ | ⟨hq1, _⟩ | ⟨hq2, _⟩
    · exact Or.inl (by rw [hq0, Nat.zero_mul])
    · rcases qs_cases h (mate o) w with ⟨hm0, _⟩ | ⟨hm1, _⟩ | ⟨hm2, _⟩
      · exact Or.inl (by rw [hq1, Q_symm h w (mate o), hm0, Nat.mul_zero])
      · exact Or.inr (by rw [hq1, Q_symm h w (mate o), hm1])
      · exfalso
        have e : w = p' := partner_unique_of h hm2 hp'
        have h0 : Q o w = 0 := by rw [e]; exact hQop'
        rw [hq1] at h0
        exact absurd h0 (by decide : (1 : Nat) ≠ 0)
    · have e : w = p := partner_unique_of h hq2 hp
      exact Or.inl (by rw [e, hp, hcross, Nat.mul_zero])
  exact ⟨htwin, hcross, hQop', hdot, hsmall⟩

/-- Type 1 excludes a star partner.  Proved in `Z2SingleArc.arc_partner`. -/
theorem a1_type1 (h : QuotientSystem Q S) (o p : Fin 42)
    (hq : Q o (mate o) = 1) (hp : Q o p = 2) : Mq o p = 0 :=
  arc_partner h o p hq hp

/-! ## A2 -/

/-- The single-arc neighbour is off the base.  Same proof as `arc_disjoint`. -/
theorem a2_disjoint (h : QuotientSystem Q S) (o w0 : Fin 42)
    (hq : Q o (mate o) = 1) (ho : Q o w0 = 1) (hm : Q (mate o) w0 = 1) :
    Mq o w0 = 0 :=
  arc_disjoint h o w0 hq ho hm

/-! ## B1 -/

theorem b1_line_sum (h : QuotientSystem Q S) (v : Fin 7) (o : Fin 42) (hv : E v o = 1) :
    sumFin (fun w => E v w * Q o w) = 2 :=
  line_mass h o v hv

/-- A partner edge on the line uses the whole line sum. -/
theorem b1_absorb (h : QuotientSystem Q S) (v : Fin 7) (o p : Fin 42)
    (ho : E v o = 1) (hp : E v p = 1) (hq : Q o p = 2)
    (w : Fin 42) (hw : w ≠ p) : E v w * Q o w = 0 := by
  let f := fun z => E v z * Q o z
  have hsum := line_mass h o v ho
  have fp : f p = 2 := by unfold f; rw [hp, hq]
  have htwo := two_le_sum f p w hw.symm
  rw [fp, hsum] at htwo
  have hle : f w ≤ 0 := Nat.le_of_add_le_add_left (by
    have : 2 + f w ≤ 2 + 0 := by rw [Nat.add_zero]; exact htwo
    exact this)
  exact Nat.eq_zero_of_le_zero hle

/-- Five partner edges on a line would leave two orbits, and those two cannot
    make line sum 2.  `hcover` says every other orbit on the line has its
    partner on the line; `ha_off` and `hb_off` say `a` and `b` do not. -/
theorem b1_not_five (h : QuotientSystem Q S) (v : Fin 7) (a b : Fin 42)
    (ha : E v a = 1) (hb : E v b = 1) (hab : a ≠ b)
    (ha_off : ∀ p, E v p = 1 → Q a p ≠ 2)
    (hb_off : ∀ p, E v p = 1 → Q b p ≠ 2)
    (hcover : ∀ w, E v w = 1 → w ≠ a → w ≠ b →
      ∃ p, E v p = 1 ∧ Q w p = 2) : False := by
  have hQa : ∀ w, w ≠ b → E v w * Q a w = 0 := by
    intro w hwb
    if hwa : w = a then
      rw [hwa, Q_diag h a, Nat.mul_zero]
    else
      if hvw : E v w = 1 then
        obtain ⟨p, hpE, hpQ⟩ := hcover w hvw hwa hwb
        have hwp : w ≠ p := fun e => by
          rw [e, Q_diag h p] at hpQ
          exact absurd hpQ (by decide)
        have hap : a ≠ p := fun e => by
          have : Q a w = 2 := by rw [e, Q_symm h p w]; exact hpQ
          exact ha_off w hvw this
        have hz := b1_absorb h v w p hvw hpE hpQ a hap
        rw [ha, Nat.one_mul] at hz
        rw [hvw, Q_symm h a w, hz, Nat.mul_zero]
      else
        have he0 : E v w = 0 := by
          rcases E_bit v w with e0 | e1
          · exact e0
          · exact absurd e1 hvw
        rw [he0, Nat.zero_mul]
  have hfun : ∀ w, E v w * Q a w = if w = b then Q a b else 0 := by
    intro w
    if hwb : w = b then
      rw [hwb, if_pos rfl, hb, Nat.one_mul]
    else
      rw [if_neg hwb, hQa w hwb]
  have hsum := line_mass h a v ha
  rw [sumFin_congr hfun, sumFin_eq_single b (fun _ => Q a b)] at hsum
  rcases qs_cases h a b with ⟨hq0, _⟩ | ⟨hq1, _⟩ | ⟨hq2, _⟩
  · rw [hq0] at hsum; exact absurd hsum (by decide : (0 : Nat) ≠ 2)
  · rw [hq1] at hsum; exact absurd hsum (by decide : (1 : Nat) ≠ 2)
  · exact absurd hq2 (ha_off b hb)

/-- `(So)` at an orbit whose line mass is two entries 1: the two contributions
    sum to 0, so the gauge-relative signs are opposite. -/
theorem b1_alt (h : QuotientSystem Q S) (v : Fin 7) (o a b : Fin 42)
    (hv : E v o = 1) (ha : E v a = 1) (hb : E v b = 1)
    (qa : Q o a = 1) (qb : Q o b = 1) (hab : a ≠ b)
    (hrest : ∀ w, w ≠ a → w ≠ b → E v w * Q o w = 0) :
    g v a * S o a + g v b * S o b = 0 := by
  refine so_pair h o v a b hab ?_
  intro w hwa hwb
  rcases eg_cases v w with ⟨_, hg⟩ | ⟨he, _⟩
  · rw [hg, Int.zero_mul]
  · have hz := hrest w hwa hwb
    rw [he, Nat.one_mul] at hz
    rcases qs_cases h o w with ⟨_, hs⟩ | ⟨hq1, _⟩ | ⟨hq2, _⟩
    · rw [hs, Int.mul_zero]
    · rw [hz] at hq1; exact absurd hq1 (by decide : (0 : Nat) ≠ 1)
    · rw [hz] at hq2; exact absurd hq2 (by decide : (0 : Nat) ≠ 2)

/-- One step of the gauge-relative sign along a line edge. -/
theorem b1_tau_step (c a b : Int) (hc : c = 1 ∨ c = -1)
    (h : a + b = 0) : c * b = - (c * a) := by
  rcases hc with rfl | rfl <;> omega

def negStep : Nat → Int
  | 0 => 1
  | k + 1 => - negStep k

theorem negStep_succ (k : Nat) : negStep (k + 1) = - negStep k := rfl

theorem tau_le (τ : Nat → Int) (n : Nat)
    (hstep : ∀ i, i < n → τ (i + 1) = - τ i) :
    ∀ k, k ≤ n → τ k = negStep k * τ 0 := by
  intro k hk
  induction k with
  | zero => simp [negStep]
  | succ k ih =>
    rw [hstep k (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk), negStep_succ, Int.neg_mul]

theorem negStep_mod (n : Nat) : negStep n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => simp [negStep]
  | succ n ih =>
    rw [negStep_succ, ih]
    have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
    cases hm : n % 2 with
    | zero =>
      have hs : (n + 1) % 2 = 1 := by rw [Nat.add_mod, hm]
      simp [hm, hs]
    | succ k =>
      cases k with
      | zero =>
        have hs : (n + 1) % 2 = 0 := by rw [Nat.add_mod, hm]
        simp [hm, hs]
      | succ k =>
        exfalso
        rw [hm] at hlt
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) hlt)

theorem even_of_negStep (n : Nat) (h : negStep n = 1) : n % 2 = 0 := by
  have hp := negStep_mod n
  rw [h] at hp
  if hz : n % 2 = 0 then
    exact hz
  else
    rw [if_neg hz] at hp
    exact absurd hp (by decide : (1 : Int) ≠ -1)

/-- A closed chain of sign flips has even length. -/
theorem b1_chain_even {n : Nat} (τ : Nat → Int)
    (h0 : τ 0 = 1 ∨ τ 0 = -1)
    (hstep : ∀ i, i < n → τ (i + 1) = - τ i)
    (hclose : τ n = τ 0) : n % 2 = 0 := by
  have hτ := tau_le τ n hstep n (Nat.le_refl n)
  rw [hclose] at hτ
  rcases h0 with hs | hs
  · rw [hs, Int.mul_one] at hτ
    exact even_of_negStep n hτ.symm
  · rw [hs] at hτ
    have h1 : negStep n = 1 := by
      have h' := congrArg (fun x : Int => - x) hτ
      simp [Int.neg_neg] at h'
      exact h'.symm
    exact even_of_negStep n h1

end Z2BaseAB
end Matrix99

#print axioms Matrix99.Z2BaseAB.a1_star_cross
#print axioms Matrix99.Z2BaseAB.a1_two_star
#print axioms Matrix99.Z2BaseAB.a1_type1
#print axioms Matrix99.Z2BaseAB.a2_disjoint
#print axioms Matrix99.Z2BaseAB.b1_absorb
#print axioms Matrix99.Z2BaseAB.b1_not_five
#print axioms Matrix99.Z2BaseAB.b1_alt
#print axioms Matrix99.Z2BaseAB.b1_chain_even
