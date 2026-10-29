/-
  Conway/Z2CnfCuts3.lean

  Orientation cuts for the residual CNF (docs/hz2_paths/32_ktype_v2.md §2, from note 30 §7),
  on the primary literals `Cnf.xl` only (no new variables).  At the anchor e,
  `oL e s` is the literal of `Z2Orient.tA X e s` (s ∈ O_e) and `oL s e` that of `tA X s e`
  (s ∈ I_e).

  Shared by every type:
  * `g3Clauses` (2688 clauses: 42 pairs (e, s), 32 sets T ∋ s of edges ≠ e, two directions):
    `crossLits e T ∨ o_s ∨ ⋁_{t ∈ T, t ≠ s} ¬o_t` and the same with i
    (`Z2OrientParity.g3_out`, `g3_in`; T = all six is P1, and then `crossLits` is empty).
  * `g1Clauses` (one 4-literal clause per anchor e and ordered pair (y, z) of far vertices on e
    with different other edges): `¬x(y, z) ∨ ¬o_{ot y} ∨ o_{ot z} ∨ ¬i_{ot z}`
    (`Z2OrientParity.no_cross'`).

  Per K-vector g (the type):
  * `kTA g`: for every kind-2 pair c = {a, b} of g, the units o and i of the base
    (`Z2Orient.K2_tA`).
  * `p0Clauses g`: at each anchor e and each out-set O with bit e clear, |O| ≠ 5, K_e ⊆ O and
    (κ_e, |O|) forbidden by P0 (`p0Bad`), the clause "not (O_e = O and z_e = 0)":
    `⋁_{s ∈ O} ¬o_s ∨ ⋁_{s ∉ O} (o_s ∨ ¬i_s)` (`Z2OrientParity.vtx_law`).

  `g3_eval`, `g1_eval`, `kTA_eval`, `p0_eval`: every flip84-invariant Conway residual satisfies
  these clauses under `Cuts.tau X` (the per-type ones at g = kvec X).  No clause here is refuted
  and no solver was run.  hZ2 stays PENDING.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line is a
  subset of [propext, Quot.sound].
-/
import Conway.Z2CnfCuts2
import Conway.Z2OrientParity
import Conway.Z2KTypeDefs

namespace Matrix99
open ConwayOrbit

namespace Z2Block
namespace Cuts3
open Z2Quotient Z2NoTwin Z2TwoTwin Z2Q0Deg3 Z2BlockLaw Z2BlockUnion Z2TwoBlock Z2Orient
  Z2OrientParity ConwayCNF Cuts Cuts2

variable {X : Matrix 84 84}

/-! ## Literals and clause evaluation -/

/-- The literal of `tA X e s`. -/
def oL (e s : Fin 7) : Lit := Cnf.xl (fv (p0 e) (p0 s)) (fv (p0 e) (p1 s))

/-- The six edges other than e. -/
def six (e : Fin 7) : List (Fin 7) := (List.finRange 7).filter fun t => decide (t ≠ e)

theorem six_mem {e t : Fin 7} (h : t ≠ e) : t ∈ six e :=
  List.mem_filter.mpr ⟨List.mem_finRange t, decide_eq_true h⟩

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem xl_true (hC : FlipConway X) {y z : Fin 84}
    (h : evalLit (Cuts.tau X) (Cnf.xl y z) = true) : X y z = 1 := by
  unfold Cuts.tau at h
  rw [Cnf.ext_x hC.1] at h
  exact beq_iff_eq.mp h

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem xl_false (hC : FlipConway X) {y z : Fin 84}
    (h : evalLit (Cuts.tau X) (Cnf.xl y z) = false) : X y z ≠ 1 := fun hx => by
  rw [lit_pos hC y z hx] at h
  exact Bool.noConfusion h

/-- PROVED (choice-free), axioms [propext]. -/
theorem neg_false {τ : Nat → Bool} {l : Lit} (hl : l ≠ 0) (h : evalLit τ (-l) = false) :
    evalLit τ l = true := by
  rw [evalLit_neg τ l hl] at h
  cases e : evalLit τ l with
  | true => rfl
  | false => rw [e] at h; exact absurd h (by decide)

/-- PROVED (choice-free), axioms [propext]. -/
theorem lits_false {τ : Nat → Bool} {cl : Clause} (h : evalClause τ cl = false) {l : Lit}
    (hl : l ∈ cl) : evalLit τ l = false := by
  cases e : evalLit τ l with
  | false => rfl
  | true =>
    have ht : evalClause τ cl = true := List.any_eq_true.mpr ⟨l, hl, e⟩
    rw [h] at ht
    exact Bool.noConfusion ht

/-- PROVED (choice-free), axioms [propext]. -/
theorem clause_false_of {τ : Nat → Bool} {c1 c : Clause} (hsub : ∀ l ∈ c1, l ∈ c)
    (h : evalClause τ c = false) : evalClause τ c1 = false := by
  cases e : evalClause τ c1 with
  | false => rfl
  | true =>
    obtain ⟨l, hl, hv⟩ := List.any_eq_true.mp e
    rw [lits_false h (hsub l hl)] at hv
    exact Bool.noConfusion hv

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem oL_true (hC : FlipConway X) {e s : Fin 7}
    (h : evalLit (Cuts.tau X) (oL e s) = true) : tA X e s :=
  xl_true hC h

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem oL_false (hC : FlipConway X) {e s : Fin 7}
    (h : evalLit (Cuts.tau X) (oL e s) = false) : ¬ tA X e s :=
  xl_false hC h

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem oL_negF (hC : FlipConway X) {e s : Fin 7}
    (h : evalLit (Cuts.tau X) (-oL e s) = false) : tA X e s :=
  oL_true hC (neg_false (Cnf.xl_ne _ _) h)

/-! ## G3 and P1 -/

/-- The out-literal (dir = true) or the in-literal (dir = false) of s at e. -/
def dL (dir : Bool) (e s : Fin 7) : Lit := bif dir then oL e s else oL s e

/-- PROVED (choice-free), axioms [propext]. -/
theorem dL_ne (dir : Bool) (e s : Fin 7) : dL dir e s ≠ 0 := by
  cases dir
  · exact Cnf.xl_ne _ _
  · exact Cnf.xl_ne _ _

/-- The subset of Fin 7 with bitmask m. -/
def mset (m : Nat) (t : Fin 7) : Bool := m / 2 ^ t.val % 2 == 1

/-- "T is not block-closed at e, or s is covered in direction dir, or some other edge of T is
    not". -/
def g3Lits (dir : Bool) (e s : Fin 7) (T : Fin 7 → Bool) : Clause :=
  crossLits e T ++
    (dL dir e s :: ((six e).filter fun t => T t && !decide (t = s)).map fun t => -dL dir e t)

/-- For each ordered pair (e, s), s ≠ e, and each set T ∋ s of edges ≠ e, both directions. -/
def g3Clauses : CNF :=
  isPairs.flatMap fun p =>
    ((List.range 128).filter fun m => mset m p.2 && !mset m p.1).flatMap fun m =>
      [g3Lits true p.1 p.2 (mset m), g3Lits false p.1 p.2 (mset m)]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem g3Clauses_length : g3Clauses.length = 2688 := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem g3_one (hC : FlipConway X) (dir : Bool) {e s : Fin 7} (hse : s ≠ e)
    {T : Fin 7 → Bool} (hTs : T s = true) :
    evalClause (Cuts.tau X) (g3Lits dir e s T) = true := by
  cases h : evalClause (Cuts.tau X) (g3Lits dir e s T) with
  | true => rfl
  | false =>
    exfalso
    have hB := closed_of_false hC (clause_false_of (fun l hl => List.mem_append_left _ hl) h)
    have hs : evalLit (Cuts.tau X) (dL dir e s) = false :=
      lits_false h (List.mem_append_right _ (List.Mem.head _))
    have hall : ∀ t, t ≠ e → t ≠ s → T t = true →
        evalLit (Cuts.tau X) (dL dir e t) = true := by
      intro t hte hts hT
      apply neg_false (dL_ne dir e t)
      apply lits_false h
      apply List.mem_append_right
      apply List.Mem.tail
      refine List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨six_mem hte, ?_⟩, rfl⟩
      rw [hT, decide_eq_false hts]
      rfl
    cases dir with
    | true =>
      exact g3_out hC hB hse hTs (oL_false hC hs)
        (fun t hte hts hT => oL_true hC (hall t hte hts hT))
    | false =>
      exact g3_in hC hB hse hTs (oL_false hC hs)
        (fun t hte hts hT => oL_true hC (hall t hte hts hT))

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem g3_eval (hC : FlipConway X) : evalCNF (Cuts.tau X) g3Clauses = true := by
  unfold g3Clauses
  rw [evalCNF_flatMap, List.all_eq_true]
  intro p hp
  rw [evalCNF_flatMap, List.all_eq_true]
  intro m hm
  have hf := (List.mem_filter.mp hm).2
  rw [Bool.and_eq_true] at hf
  unfold evalCNF
  rw [List.all_cons, List.all_cons, List.all_nil, g3_one hC true (isPairs_ne hp) hf.1,
    g3_one hC false (isPairs_ne hp) hf.1]
  rfl

/-! ## G1 -/

/-- y and z meet e and their other edges differ. -/
def g1B (e : Fin 7) (y z : Fin 84) : Bool :=
  (onI e y == 1) && (onI e z == 1) && !decide (ot e y = ot e z)

def g1Pairs (e : Fin 7) : List (Fin 84 × Fin 84) :=
  (List.finRange 84).flatMap fun y =>
    ((List.finRange 84).filter fun z => g1B e y z).map fun z => (y, z)

/-- "x(y, z) false, or ot y not out, or ot z out, or ot z not in". -/
def g1Lits (e : Fin 7) (y z : Fin 84) : Clause :=
  [-Cnf.xl y z, -oL e (ot e y), oL e (ot e z), -oL (ot e z) e]

def g1Clauses : CNF :=
  (List.finRange 7).flatMap fun e => (g1Pairs e).map fun p => g1Lits e p.1 p.2

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem g1Clauses_length : g1Clauses.length = 3360 := by
  decide +kernel

theorem g1Pairs_spec {e : Fin 7} {p : Fin 84 × Fin 84} (h : p ∈ g1Pairs e) :
    onI e p.1 = 1 ∧ onI e p.2 = 1 := by
  unfold g1Pairs at h
  obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  have hb := (List.mem_filter.mp hz).2
  unfold g1B at hb
  rw [Bool.and_eq_true, Bool.and_eq_true] at hb
  exact ⟨beq_iff_eq.mp hb.1.1, beq_iff_eq.mp hb.1.2⟩

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem g1_one (hC : FlipConway X) {e : Fin 7} {y z : Fin 84} (hy : onI e y = 1)
    (hz : onI e z = 1) : evalClause (Cuts.tau X) (g1Lits e y z) = true := by
  cases h : evalClause (Cuts.tau X) (g1Lits e y z) with
  | true => rfl
  | false =>
    exfalso
    have h1 := lits_false h (List.Mem.head _)
    have h2 := lits_false h (List.Mem.tail _ (List.Mem.head _))
    have h3 := lits_false h (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have h4 := lits_false h (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    exact no_cross' hC hy hz (xl_true hC (neg_false (Cnf.xl_ne _ _) h1)) (oL_negF hC h2)
      (oL_false hC h3) (oL_negF hC h4)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem g1_eval (hC : FlipConway X) : evalCNF (Cuts.tau X) g1Clauses = true := by
  unfold g1Clauses
  rw [evalCNF_flatMap, List.all_eq_true]
  intro e _
  rw [evalCNF_map, List.all_eq_true]
  intro p hp
  exact g1_one hC (g1Pairs_spec hp).1 (g1Pairs_spec hp).2

/-! ## Kind 2 forces both orientations (per type) -/

/-- PROVED (choice-free), axioms [propext]. -/
theorem e12_data : ∀ c : Fin 21, e1 c ≠ e2 c ∧ bidx (e1 c) (e2 c) = c := by
  decide +kernel

/-- For each set bit c of g, the units o and i of the base {e1 c, e2 c}. -/
def kTA (g : List Bool) : CNF :=
  ((List.finRange 21).filter fun c => KType.nth g c.val).flatMap fun c =>
    [[oL (e1 c) (e2 c)], [oL (e2 c) (e1 c)]]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kTA_eval (hC : FlipConway X) : evalCNF (Cuts.tau X) (kTA (KType.kvec X)) = true := by
  unfold kTA
  rw [evalCNF_flatMap, List.all_eq_true]
  intro c hc
  have hb := (List.mem_filter.mp hc).2
  rw [KType.nth_kvec c] at hb
  have hk : K2 X (bidx (e1 c) (e2 c)) := by rw [(e12_data c).2]; exact of_decide_eq_true hb
  have hA := K2_tA hC (e12_data c).1 hk
  unfold evalCNF
  rw [List.all_cons, List.all_cons, List.all_nil, evalClause_single, evalClause_single]
  unfold oL
  rw [lit_pos hC _ _ hA.1, lit_pos hC _ _ hA.2]
  rfl

/-! ## P0 (per type) -/

/-- The kind-2 set K_e read off the K-vector g. -/
def kSet (g : List Bool) (e : Fin 7) (s : Fin 7) : Bool :=
  decide (s ≠ e) && KType.nth g (bidx e s).val

/-- T ⊆ O. -/
def subT (T O : Fin 7 → Bool) : Bool := (List.finRange 7).all fun t => !T t || O t

/-- (κ_e, |O_e|) violates P0 at z_e = 0. -/
def p0Bad (k o : Nat) : Bool :=
  (k == 0 && o % 2 == 1) || (k == 1 && !(o == 1) && !(o == 6)) ||
    (k == 2 && !(o == 2) && !(o == 6))

/-- PROVED (choice-free), axioms [propext]. -/
theorem p0Bad_spec : ∀ k : Fin 3, ∀ o : Fin 7, p0Bad k.val o.val = true →
    ((k.val = 0 → o.val % 2 = 0) ∧ (k.val = 1 → o.val = 1 ∨ o.val = 6) ∧
      (k.val = 2 → o.val = 2 ∨ o.val = 6)) → False := by
  decide +kernel

/-- "Not (O_e = O and every s ∉ O is covered by i_s)". -/
def p0Lits (e : Fin 7) (O : Fin 7 → Bool) : Clause :=
  ((six e).filter O).map (fun s => -oL e s) ++
    ((six e).filter fun s => !O s).flatMap fun s => [oL e s, -oL s e]

def p0Masks (g : List Bool) (e : Fin 7) : List Nat :=
  (List.range 128).filter fun m =>
    !mset m e && subT (kSet g e) (mset m) && !(cardT (mset m) == 5) &&
      p0Bad (cardT (kSet g e)) (cardT (mset m))

def p0Clauses (g : List Bool) : CNF :=
  (List.finRange 7).flatMap fun e => (p0Masks g e).map fun m => p0Lits e (mset m)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kS_kSet (e s : Fin 7) : kS X e s = kSet (KType.kvec X) e s := by
  unfold kS kSet
  rw [KType.nth_kvec]
  rfl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem p0_one (hC : FlipConway X) {e : Fin 7} {O : Fin 7 → Bool} (hOe : O e = false)
    (hbad : p0Bad (cardT (kSet (KType.kvec X) e)) (cardT O) = true) :
    evalClause (Cuts.tau X) (p0Lits e O) = true := by
  cases h : evalClause (Cuts.tau X) (p0Lits e O) with
  | true => rfl
  | false =>
    exfalso
    have hin : ∀ s, s ≠ e → O s = true → tA X e s := fun s hs hO =>
      oL_negF hC (lits_false h (List.mem_append_left _
        (List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨six_mem hs, hO⟩, rfl⟩)))
    have hout : ∀ s, s ≠ e → O s = false → ¬ tA X e s ∧ tA X s e := fun s hs hO => by
      have hm : s ∈ (six e).filter fun s => !O s :=
        List.mem_filter.mpr ⟨six_mem hs, by rw [hO]; rfl⟩
      have hc : ∀ l ∈ [oL e s, -oL s e], l ∈ p0Lits e O := fun l hl =>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hm, hl⟩)
      exact ⟨oL_false hC (lits_false h (hc _ (List.Mem.head _))),
        oL_negF hC (lits_false h (hc _ (List.Mem.tail _ (List.Mem.head _))))⟩
    have hcov : ∀ s, s ≠ e → tA X e s ∨ tA X s e := fun s hs => by
      cases hO : O s with
      | true => exact Or.inl (hin s hs hO)
      | false => exact Or.inr (hout s hs hO).2
    have hoT : ∀ t, oT X e t = O t := fun t => by
      if hte : t = e then
        rw [hte, oT_self, hOe]
      else
        cases hO : O t with
        | true => exact oT_of hte (hin t hte hO)
        | false =>
          unfold oT
          rw [decide_eq_false (hout t hte hO).1, Bool.and_false]
    have hk : cardT (kS X e) = cardT (kSet (KType.kvec X) e) := cardT_congr (kS_kSet e)
    have ho : cardT (oT X e) = cardT O := cardT_congr hoT
    have hv := vtx_law hC e
    unfold VtxLaw at hv
    obtain ⟨hk2, _, _, hz⟩ := hv
    have hP := hz (zS_empty hcov)
    rw [hk, ho] at hP
    rw [hk] at hk2
    have ho6 : cardT O ≤ 6 := cle6 hOe
    exact p0Bad_spec ⟨_, Nat.lt_succ_of_le hk2⟩ ⟨_, Nat.lt_succ_of_le ho6⟩ hbad hP

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem p0_eval (hC : FlipConway X) :
    evalCNF (Cuts.tau X) (p0Clauses (KType.kvec X)) = true := by
  unfold p0Clauses
  rw [evalCNF_flatMap, List.all_eq_true]
  intro e _
  rw [evalCNF_map, List.all_eq_true]
  intro m hm
  have hf := (List.mem_filter.mp hm).2
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨he, _⟩, _⟩, hb⟩ := hf
  have he' : mset m e = false := by
    cases h : mset m e with
    | false => rfl
    | true => rw [h] at he; exact absurd he (by decide)
  exact p0_one hC he' hb

end Cuts3
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.Cuts3.six_mem
#print axioms Matrix99.Z2Block.Cuts3.xl_true
#print axioms Matrix99.Z2Block.Cuts3.xl_false
#print axioms Matrix99.Z2Block.Cuts3.neg_false
#print axioms Matrix99.Z2Block.Cuts3.lits_false
#print axioms Matrix99.Z2Block.Cuts3.clause_false_of
#print axioms Matrix99.Z2Block.Cuts3.oL_true
#print axioms Matrix99.Z2Block.Cuts3.oL_false
#print axioms Matrix99.Z2Block.Cuts3.oL_negF
#print axioms Matrix99.Z2Block.Cuts3.dL_ne
#print axioms Matrix99.Z2Block.Cuts3.g3Clauses_length
#print axioms Matrix99.Z2Block.Cuts3.g3_one
#print axioms Matrix99.Z2Block.Cuts3.g3_eval
#print axioms Matrix99.Z2Block.Cuts3.g1Clauses_length
#print axioms Matrix99.Z2Block.Cuts3.g1Pairs_spec
#print axioms Matrix99.Z2Block.Cuts3.g1_one
#print axioms Matrix99.Z2Block.Cuts3.g1_eval
#print axioms Matrix99.Z2Block.Cuts3.e12_data
#print axioms Matrix99.Z2Block.Cuts3.kTA_eval
#print axioms Matrix99.Z2Block.Cuts3.p0Bad_spec
#print axioms Matrix99.Z2Block.Cuts3.kS_kSet
#print axioms Matrix99.Z2Block.Cuts3.p0_one
#print axioms Matrix99.Z2Block.Cuts3.p0_eval
