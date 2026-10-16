import Conway.Z3FpfCNF

/-!
# At-least constraints for the sequential counter

`geEncode base lits b` encodes `Σ lits ≥ b` with the auxiliary layout of
`eqEncode` (`eqAuxSize lits b` variables from `base`): the counter
definition clauses F1–F3, B1–B2' and the `≥ b` clauses GE1–GE2, without
the `≤ b` clauses LE.  Soundness only needs `b ≤ countLits`.

`allocSpecs_append` lets one allocation serve an `eqEncode` block followed
by a `geEncode` block.

Status: PROVED if `#print axioms` lists only [propext, Quot.sound].
-/

namespace ConwayCNF

/-- counter clauses for `Σ lits ≥ b` when `0 < b < n` -/
def geClauses (base : Nat) (lits : List Lit) (b : Nat) : CNF :=
  eqF1 base lits b ++ eqF2 base lits b ++ eqF3 base lits b ++
  eqB1 base lits b ++ eqB1' base lits b ++ eqB2 base lits b ++ eqB2' base lits b ++
  [eqGE1 base lits b] ++ eqGE2 base lits b

/-- encoding of `Σ lits ≥ b` (degenerate cases handled) -/
def geEncode (base : Nat) (lits : List Lit) (b : Nat) : CNF :=
  if b = 0 then []
  else if b = lits.length then lits.map (fun l => [l])
  else if b < lits.length then geClauses base lits b
  else [[]]

section GeSound

variable {τ : Nat → Bool} {lits : List Lit} {b base : Nat}

theorem geGE1_true (_h0 : ∀ l ∈ lits, l ≠ 0) (hbase : 0 < base)
    (haux : auxAgree τ lits base b) (hb : 0 < b) (hbn : b < lits.length)
    (hge : b ≤ countLits τ lits) :
    evalClause τ (eqGE1 base lits b) = true := by
  have hnl : lits.length - 1 < lits.length := by omega
  have hn1 : 1 ≤ lits.length - 1 := by omega
  rw [eqGE1, evalClause_pair, eval_sv hbase, evalLit_getD _ hnl,
      haux (lits.length - 1) b hn1 (by omega) (by omega) (by omega)]
  cases hs : decide (b ≤ pcnt τ lits (lits.length - 1)) with
  | true => rfl
  | false =>
      have hp : ¬ (b ≤ pcnt τ lits (lits.length - 1)) := of_decide_eq_false hs
      have hsucc : pcnt τ lits lits.length =
          pcnt τ lits (lits.length - 1) + litVal τ lits[lits.length - 1] := by
        have h2 := pcnt_succ τ lits (lits.length - 1) hnl
        rwa [show lits.length - 1 + 1 = lits.length by omega] at h2
      have htot := pcnt_total τ lits
      have hv : evalLit τ lits[lits.length - 1] = true := by
        have hl : litVal τ lits[lits.length - 1] = 1 := by
          have hb1 := litVal_le τ lits[lits.length - 1]; omega
        cases hev : evalLit τ lits[lits.length - 1]
        · rw [litVal_false _ _ hev] at hl; exact absurd hl (by decide)
        · rfl
      rw [hv]
      rfl

theorem geGE2_true (_h0 : ∀ l ∈ lits, l ≠ 0) (hbase : 0 < base)
    (haux : auxAgree τ lits base b) (_hb : 0 < b) (hbn : b < lits.length)
    (hge : b ≤ countLits τ lits) :
    evalCNF τ (eqGE2 base lits b) = true := by
  rw [eqGE2]
  if hb2 : 2 ≤ b then
    rw [if_pos hb2, evalCNF_single, evalClause_pair, eval_sv hbase, eval_sv hbase,
        haux (lits.length - 1) b (by omega) (by omega) (by omega) (by omega),
        haux (lits.length - 1) (b - 1) (by omega) (by omega) (by omega) (by omega)]
    have hnl : lits.length - 1 < lits.length := by omega
    cases hs : decide (b ≤ pcnt τ lits (lits.length - 1)) with
    | true => rfl
    | false =>
        have hp : ¬ (b ≤ pcnt τ lits (lits.length - 1)) := of_decide_eq_false hs
        have hsucc : pcnt τ lits lits.length =
            pcnt τ lits (lits.length - 1) + litVal τ lits[lits.length - 1] := by
          have h2 := pcnt_succ τ lits (lits.length - 1) hnl
          rwa [show lits.length - 1 + 1 = lits.length by omega] at h2
        have htot := pcnt_total τ lits
        have hbv := litVal_le τ lits[lits.length - 1]
        have hle : b - 1 ≤ pcnt τ lits (lits.length - 1) := by omega
        rw [decide_eq_true hle]
        rfl
  else
    rw [if_neg hb2]
    rfl

theorem geClauses_true (h0 : ∀ l ∈ lits, l ≠ 0) (hbase : 0 < base)
    (haux : auxAgree τ lits base b) (hb : 0 < b) (hbn : b < lits.length)
    (hge : b ≤ countLits τ lits) :
    evalCNF τ (geClauses base lits b) = true := by
  have hn : 1 < lits.length := by omega
  unfold geClauses
  repeat rw [evalCNF_append]
  simp only [Bool.and_eq_true]
  refine ⟨?_, geGE2_true h0 hbase haux hb hbn hge⟩
  refine ⟨?_, by rw [evalCNF_single]; exact geGE1_true h0 hbase haux hb hbn hge⟩
  refine ⟨?_, eqB2'_true h0 hbase haux hb hn⟩
  refine ⟨?_, eqB2_true h0 hbase haux hb⟩
  refine ⟨?_, eqB1'_true h0 hbase haux hb hn⟩
  refine ⟨?_, eqB1_true h0 hbase haux hb⟩
  refine ⟨?_, eqF3_true h0 hbase haux hb⟩
  refine ⟨?_, eqF2_true h0 hbase haux hb⟩
  exact eqF1_true h0 hbase haux hb

theorem geEncode_true (τ : Nat → Bool) (lits : List Lit) (b base : Nat)
    (h0 : ∀ l ∈ lits, l ≠ 0) (hbase : 0 < base)
    (hge : b ≤ countLits τ lits)
    (haux : auxAgree τ lits base b) :
    evalCNF τ (geEncode base lits b) = true := by
  have hle : countLits τ lits ≤ lits.length := countLits_le_length τ lits
  unfold geEncode
  if hb0 : b = 0 then
    rw [if_pos hb0]
    rfl
  else
    rw [if_neg hb0]
    if hbn : b = lits.length then
      rw [if_pos hbn, evalCNF_map, List.all_eq_true]
      intro l hl
      rw [evalClause_single]
      have hsum' : countLits τ lits = lits.length := by omega
      exact countLits_eq_length τ lits hsum' hl
    else
      rw [if_neg hbn]
      have hlt : b < lits.length := by omega
      rw [if_pos hlt]
      exact geClauses_true h0 hbase haux (Nat.pos_of_ne_zero hb0) hlt hge

end GeSound

/-- total aux-variable demand of a spec list -/
def specAux (l : List (Nat × List Lit)) : Nat :=
  (l.map fun pr => eqAuxSize pr.2 pr.1).sum

theorem allocSpecs_append :
    ∀ (l₁ l₂ : List (Nat × List Lit)) (p : Nat),
      allocSpecs (l₁ ++ l₂) p = allocSpecs l₁ p ++ allocSpecs l₂ (p + specAux l₁)
  | [], l₂, p => by
    show allocSpecs l₂ p = allocSpecs l₂ (p + 0)
    rw [Nat.add_zero]
  | (b, lits) :: t, l₂, p => by
    show ⟨p, b, lits⟩ :: allocSpecs (t ++ l₂) (p + eqAuxSize lits b) =
      ⟨p, b, lits⟩ :: (allocSpecs t (p + eqAuxSize lits b) ++
        allocSpecs l₂ (p + (eqAuxSize lits b + specAux t)))
    rw [allocSpecs_append t l₂ (p + eqAuxSize lits b), Nat.add_assoc]

/-- one spec's at-least clauses are satisfied by the extended assignment -/
theorem specGe_true (τ0 : Nat → Bool) (l : List (Nat × List Lit)) (p : Nat)
    (hpre : ∀ pr ∈ l, ∀ x ∈ pr.2, x.natAbs < p) (hp : 0 < p)
    (sp : Spec) (hm : sp ∈ allocSpecs l p)
    (h0 : ∀ x ∈ sp.lits, x ≠ 0)
    (hge : sp.b ≤ countLits τ0 sp.lits) :
    evalCNF (extAll τ0 (allocSpecs l p)) (geEncode sp.base sp.lits sp.b) = true := by
  apply geEncode_true _ _ _ _ h0 (Nat.lt_of_lt_of_le hp (allocSpecs_base_ge l p sp hm)) _
    (extAll_auxAgree τ0 l p hpre sp hm)
  have hcl : countLits (extAll τ0 (allocSpecs l p)) sp.lits =
      countLits τ0 sp.lits := by
    apply countLits_congr
    intro x hx
    apply evalLit_agree
    obtain ⟨pr, hpr, _, hl2⟩ := allocSpecs_lits l p sp hm
    have hxp : x.natAbs < p := hpre pr hpr x (by rw [← hl2]; exact hx)
    exact extAll_low τ0 l p _ hxp
  rw [hcl]
  exact hge

/-- An `eqEncode` block over `l₁` followed by a `geEncode` block over `l₂`,
    sharing one allocation, is satisfied by the extended assignment. -/
theorem allocBlocks_eq_ge_true (τ0 : Nat → Bool) (l₁ l₂ : List (Nat × List Lit)) (p : Nat)
    (hpre : ∀ pr ∈ l₁ ++ l₂, ∀ x ∈ pr.2, x.natAbs < p) (hp : 0 < p)
    (h0 : ∀ pr ∈ l₁ ++ l₂, ∀ x ∈ pr.2, x ≠ 0)
    (hsum : ∀ pr ∈ l₁, countLits τ0 pr.2 = pr.1)
    (hge : ∀ pr ∈ l₂, pr.1 ≤ countLits τ0 pr.2) :
    evalCNF (extAll τ0 (allocSpecs (l₁ ++ l₂) p))
      (((allocSpecs l₁ p).flatMap fun sp => eqEncode sp.base sp.lits sp.b) ++
        ((allocSpecs l₂ (p + specAux l₁)).flatMap fun sp =>
          geEncode sp.base sp.lits sp.b)) = true := by
  rw [evalCNF_append, Bool.and_eq_true]
  have hsplit := allocSpecs_append l₁ l₂ p
  constructor
  · rw [evalCNF_flatMap, List.all_eq_true]
    intro sp hm
    have hm' : sp ∈ allocSpecs (l₁ ++ l₂) p := by
      rw [hsplit]
      exact List.mem_append_left _ hm
    obtain ⟨pr, hpr, hb2, hl2⟩ := allocSpecs_lits l₁ p sp hm
    have hpr' : pr ∈ l₁ ++ l₂ := List.mem_append_left _ hpr
    have h0' : ∀ x ∈ sp.lits, x ≠ 0 := fun x hx => h0 pr hpr' x (by rw [← hl2]; exact hx)
    have hsum' : countLits τ0 sp.lits = sp.b := by
      have := hsum pr hpr
      rwa [← hl2, ← hb2] at this
    exact spec_true τ0 (l₁ ++ l₂) p hpre hp sp hm' h0' hsum'
  · rw [evalCNF_flatMap, List.all_eq_true]
    intro sp hm
    have hm' : sp ∈ allocSpecs (l₁ ++ l₂) p := by
      rw [hsplit]
      exact List.mem_append_right _ hm
    obtain ⟨pr, hpr, hb2, hl2⟩ := allocSpecs_lits l₂ (p + specAux l₁) sp hm
    have hpr' : pr ∈ l₁ ++ l₂ := List.mem_append_right _ hpr
    have h0' : ∀ x ∈ sp.lits, x ≠ 0 := fun x hx => h0 pr hpr' x (by rw [← hl2]; exact hx)
    have hge' : sp.b ≤ countLits τ0 sp.lits := by
      have := hge pr hpr
      rwa [← hl2, ← hb2] at this
    exact specGe_true τ0 (l₁ ++ l₂) p hpre hp sp hm' h0' hge'

#print axioms geEncode_true
#print axioms allocSpecs_append
#print axioms allocBlocks_eq_ge_true

end ConwayCNF
