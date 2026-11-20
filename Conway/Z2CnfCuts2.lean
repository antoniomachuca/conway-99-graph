/-
  Conway/Z2CnfCuts2.lean

  More cuts for the residual CNF, on the primary literals `Cnf.xl` only (no new variables).
  For an edge i and a set T of edges, `crossLits i T` lists the primary edges x(y, z) between
  far vertices y, z meeting edge i with the other point of y in P_T and the other point of z
  outside P_T.  The clause `crossLits i T` says that T is not a union of blocks at i
  (`closed_of_false`: if it is false, `BlockClosed X i T` holds).

  * `bu3Clauses` (70 clauses of 144 literals): for each edge i and each 3-set T of the other
    edges containing the smallest edge `m0 i ≠ i`, T is not block-closed
    (`Z2BlockUnion.noBlockUnion3`).
  * `bl2fClauses` (one 3-literal clause per edge i, edge s ≠ i and crossing pair of {s}):
    if {i, s} is kind 2 then {s} is block-closed at i (`Z2BlockUnion.block_of_K2`, BL2).
  * `bl2rClauses` (84 clauses): if {s} is block-closed at i then both kind-2 literals of
    {i, s} hold (`Z2BlockLaw.bl2`, BL2 converse).
  * `cutTail2` is the concatenation, `cutAll = Cuts.cutClauses ++ cutTail2`.

  `cut2_eval`, `cutAll_eval`: every flip84-invariant Conway residual satisfies these clauses
  under `Cuts.tau X`.  No clause here is refuted and no solver was run.  hZ2 stays PENDING.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line is
  a subset of [propext, Quot.sound]; the docstrings record the printed set.
-/
import Conway.Z2CnfCuts
import Conway.Z2BlockUnion

namespace Matrix99
open ConwayOrbit

namespace Z2Block
namespace Cuts2
open Z2Quotient Z2NoTwin Z2TwoTwin Z2Q0Deg3 Z2BlockLaw Z2BlockUnion ConwayCNF Cuts

/-! ## Crossing pairs -/

/-- y and z meet edge i, the other point of y lies in P_T and that of z does not. -/
def crossB (i : Fin 7) (T : Fin 7 → Bool) (y z : Fin 84) : Bool :=
  (onI i y == 1) && (onI i z == 1) && T (ot i y) && !T (ot i z)

def crossPairs (i : Fin 7) (T : Fin 7 → Bool) : List (Fin 84 × Fin 84) :=
  (List.finRange 84).flatMap fun y =>
    ((List.finRange 84).filter fun z => crossB i T y z).map fun z => (y, z)

/-- The clause "T is not a union of blocks at i". -/
def crossLits (i : Fin 7) (T : Fin 7 → Bool) : List Lit :=
  (crossPairs i T).map fun p => Cnf.xl p.1 p.2

theorem crossPairs_mem {i : Fin 7} {T : Fin 7 → Bool} {y z : Fin 84}
    (h : crossB i T y z = true) : (y, z) ∈ crossPairs i T := by
  unfold crossPairs
  exact List.mem_flatMap.mpr ⟨y, List.mem_finRange y,
    List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨List.mem_finRange z, h⟩, rfl⟩⟩

theorem crossPairs_spec {i : Fin 7} {T : Fin 7 → Bool} {p : Fin 84 × Fin 84}
    (h : p ∈ crossPairs i T) : crossB i T p.1 p.2 = true := by
  unfold crossPairs at h
  obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact (List.mem_filter.mp hz).2

theorem crossB_of {i : Fin 7} {T : Fin 7 → Bool} {y z : Fin 84} (hy : onI i y = 1)
    (hz : onI i z = 1) (h1 : T (ot i y) = true) (h2 : T (ot i z) = false) :
    crossB i T y z = true := by
  unfold crossB
  rw [hy, hz, h1, h2]
  rfl

theorem crossB_props {i : Fin 7} {T : Fin 7 → Bool} {y z : Fin 84}
    (h : crossB i T y z = true) :
    onI i y = 1 ∧ onI i z = 1 ∧ T (ot i y) = true ∧ T (ot i z) = false := by
  unfold crossB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, h3, ?_⟩
  cases e : T (ot i z) with
  | false => rfl
  | true =>
    rw [e] at h4
    exact Bool.noConfusion h4

section eval
variable {X : Matrix 84 84}

/-- If the crossing clause is false, T is a union of blocks at i.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem closed_of_false (hC : FlipConway X) {i : Fin 7} {T : Fin 7 → Bool}
    (h : evalClause (Cuts.tau X) (crossLits i T) = false) : BlockClosed X i T := by
  have hno : ∀ y z, crossB i T y z = true → X y z = 1 → False := by
    intro y z hc hx
    have hm : Cnf.xl y z ∈ crossLits i T :=
      List.mem_map.mpr ⟨(y, z), crossPairs_mem hc, rfl⟩
    have ht : evalClause (Cuts.tau X) (crossLits i T) = true := by
      unfold evalClause
      exact List.any_eq_true.mpr ⟨_, hm, lit_pos hC y z hx⟩
    rw [h] at ht
    exact Bool.noConfusion ht
  intro y z hy hz hyz
  cases e1 : T (ot i y) <;> cases e2 : T (ot i z)
  · rfl
  · exact False.elim (hno z y (crossB_of hz hy e2 e1) (by rw [X_symm hC.1]; exact hyz))
  · exact False.elim (hno y z (crossB_of hy hz e1 e2) hyz)
  · rfl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cross_true (hC : FlipConway X) {i : Fin 7} {T : Fin 7 → Bool}
    (hn : ¬ BlockClosed X i T) : evalClause (Cuts.tau X) (crossLits i T) = true := by
  cases h : evalClause (Cuts.tau X) (crossLits i T) with
  | true => rfl
  | false => exact False.elim (hn (closed_of_false hC h))

end eval

/-! ## Block unions of size 3 -/

/-- The smallest edge other than i. -/
def m0 (i : Fin 7) : Fin 7 := if i.val = 0 then 1 else 0

/-- PROVED (choice-free), axioms [propext]. -/
theorem m0_ne : ∀ i : Fin 7, m0 i ≠ i := by decide

def quadB (i s2 s3 : Fin 7) : Bool :=
  decide (s2 ≠ i) && decide (s3 ≠ i) && decide ((m0 i).val < s2.val) && decide (s2.val < s3.val)

/-- The 70 triples (i, s2, s3): T = {m0 i, s2, s3} with m0 i < s2 < s3, all ≠ i. -/
def bu3Triples : List (Fin 7 × Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun i => (List.finRange 7).flatMap fun s2 =>
    ((List.finRange 7).filter fun s3 => quadB i s2 s3).map fun s3 => (i, s2, s3)

def bu3Clauses : CNF :=
  bu3Triples.map fun t => crossLits t.1 (Tset (m0 t.1) t.2.1 t.2.2)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bu3Clauses_length : bu3Clauses.length = 70 := by
  unfold bu3Clauses
  rw [List.length_map]
  decide +kernel

theorem bu3_props {t : Fin 7 × Fin 7 × Fin 7} (h : t ∈ bu3Triples) :
    quadB t.1 t.2.1 t.2.2 = true := by
  unfold bu3Triples at h
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨s2, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨s3, hs3, rfl⟩ := List.mem_map.mp h
  exact (List.mem_filter.mp hs3).2

theorem ne7 {a b : Fin 7} (h : a.val < b.val) : a ≠ b :=
  fun e => Nat.ne_of_lt h (congrArg Fin.val e)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bu3_one {X : Matrix 84 84} (hC : FlipConway X) {i s2 s3 : Fin 7}
    (h : quadB i s2 s3 = true) :
    evalClause (Cuts.tau X) (crossLits i (Tset (m0 i) s2 s3)) = true := by
  unfold quadB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h2, h3⟩, h12⟩, h23⟩ := h
  have l12 : (m0 i).val < s2.val := of_decide_eq_true h12
  have l23 : s2.val < s3.val := of_decide_eq_true h23
  apply cross_true hC
  intro hB
  exact noBlockUnion3 ⟨X, i, m0 i, s2, s3, hC, m0_ne i, of_decide_eq_true h2,
    of_decide_eq_true h3, ne7 l12, ne7 (Nat.lt_trans l12 l23), ne7 l23, hB⟩

/-! ## BL2 in both directions -/

/-- The 42 ordered pairs (i, s) with s ≠ i. -/
def isPairs : List (Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun i =>
    ((List.finRange 7).filter fun s => decide (s ≠ i)).map fun s => (i, s)

theorem isPairs_ne {p : Fin 7 × Fin 7} (h : p ∈ isPairs) : p.2 ≠ p.1 := by
  unfold isPairs at h
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
  exact of_decide_eq_true (List.mem_filter.mp hs).2

/-- K2 {i, s} → no crossing edge of {s} at i. -/
def bl2fClauses : CNF :=
  isPairs.flatMap fun p => (crossPairs p.1 (single p.2)).map fun q =>
    [-ka (bidx p.1 p.2), -kb (bidx p.1 p.2), -Cnf.xl q.1 q.2]

/-- {s} block-closed at i → both kind-2 literals of {i, s}. -/
def bl2rClauses : CNF :=
  isPairs.flatMap fun p =>
    [ka (bidx p.1 p.2) :: crossLits p.1 (single p.2),
     kb (bidx p.1 p.2) :: crossLits p.1 (single p.2)]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bl2rClauses_length : bl2rClauses.length = 84 := by
  decide +kernel

section eval2
variable {X : Matrix 84 84}

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bl2f_one (hC : FlipConway X) {i s : Fin 7} (hs : s ≠ i) {y z : Fin 84}
    (hq : crossB i (single s) y z = true) :
    evalClause (Cuts.tau X) [-ka (bidx i s), -kb (bidx i s), -Cnf.xl y z] = true := by
  if hQ : Q X (lo (bidx i s)) (hi (bidx i s)) = 2 then
    have hB := block_of_K2 hC hs hQ
    obtain ⟨hy, hz, h1, h2⟩ := crossB_props hq
    rcases X_bin hC y z with h0 | h0
    · exact eval_skip _ _ _ (eval_skip _ _ _ (eval_or_cons _ _ _ (lit_neg0 hC _ _ h0)))
    · have he := hB y z hy hz h0
      rw [h1, h2] at he
      exact Bool.noConfusion he
  else
    exact clause_of_notK2 hC _ [-Cnf.xl y z] hQ

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bl2r_one (hC : FlipConway X) {i s : Fin 7} (hs : s ≠ i) (l : Lit)
    (hl : (X (rep (lo (bidx i s))) (rep (hi (bidx i s))) = 1 ∧
        X (rep (lo (bidx i s))) (flip84 (rep (hi (bidx i s)))) = 1) →
      evalLit (Cuts.tau X) l = true) :
    evalClause (Cuts.tau X) (l :: crossLits i (single s)) = true := by
  cases h : evalClause (Cuts.tau X) (crossLits i (single s)) with
  | true => exact eval_skip _ _ _ h
  | false =>
    have hk := (bl2 hC hs).mp (closed_of_false hC h)
    exact eval_or_cons _ _ _ (hl ((k2_iff hC _).mp hk))

end eval2

/-! ## The new tail -/

def cutTail2 : CNF := bu3Clauses ++ bl2fClauses ++ bl2rClauses

/-- The cuts of Conway/Z2CnfCuts.lean followed by the cuts above. -/
def cutAll : CNF := cutClauses ++ cutTail2

/-- Every flip84-invariant Conway residual satisfies `cutTail2`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cut2_eval {X : Matrix 84 84} (hC : FlipConway X) :
    evalCNF (Cuts.tau X) cutTail2 = true := by
  unfold cutTail2
  rw [evalCNF_append, evalCNF_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold bu3Clauses
    rw [evalCNF_map, List.all_eq_true]
    intro t ht
    exact bu3_one hC (bu3_props ht)
  · unfold bl2fClauses
    rw [evalCNF_flatMap, List.all_eq_true]
    intro p hp
    rw [evalCNF_map, List.all_eq_true]
    intro q hq
    exact bl2f_one hC (isPairs_ne hp) (crossPairs_spec hq)
  · unfold bl2rClauses
    rw [evalCNF_flatMap, List.all_eq_true]
    intro p hp
    unfold evalCNF
    rw [List.all_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨bl2r_one hC (isPairs_ne hp) _ (fun h => lit_pos hC _ _ h.1),
      bl2r_one hC (isPairs_ne hp) _ (fun h => lit_pos hC _ _ h.2)⟩

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cutAll_eval {X : Matrix 84 84} (hC : FlipConway X) :
    evalCNF (Cuts.tau X) cutAll = true := by
  unfold cutAll
  rw [evalCNF_append, cut_eval hC, cut2_eval hC]
  rfl

theorem crossLits_lt {i : Fin 7} {T : Fin 7 → Bool} (l : Lit) (hl : l ∈ crossLits i T) :
    l.natAbs < Cnf.baseVars := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
  exact Cnf.xl_natAbs _ _

/-- Every literal of `cutTail2` is a primary variable, so the variable count is unchanged.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cut2_lit_lt (cl : Clause) (hcl : cl ∈ cutTail2) (l : Lit) (hl : l ∈ cl) :
    l.natAbs < Cnf.baseVars := by
  unfold cutTail2 at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · rcases List.mem_append.mp hcl with hcl | hcl
    · unfold bu3Clauses at hcl
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hcl
      exact crossLits_lt l hl
    · unfold bl2fClauses at hcl
      obtain ⟨p, _, hcl⟩ := List.mem_flatMap.mp hcl
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hcl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ka_neg_lt _
      rcases List.mem_cons.mp hl with rfl | hl
      · exact kb_neg_lt _
      · rw [List.mem_singleton] at hl
        subst hl
        exact xl_neg_lt _ _
  · unfold bl2rClauses at hcl
    obtain ⟨p, _, hcl⟩ := List.mem_flatMap.mp hcl
    rcases List.mem_cons.mp hcl with rfl | hcl
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact Cnf.xl_natAbs _ _
      · exact crossLits_lt l hl
    · rw [List.mem_singleton] at hcl
      subst hcl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Cnf.xl_natAbs _ _
      · exact crossLits_lt l hl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cutAll_lit_lt (cl : Clause) (hcl : cl ∈ cutAll) (l : Lit) (hl : l ∈ cl) :
    l.natAbs < Cnf.baseVars := by
  unfold cutAll at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · exact cut_lit_lt cl hcl l hl
  · exact cut2_lit_lt cl hcl l hl

#print axioms closed_of_false
#print axioms cross_true
#print axioms m0_ne
#print axioms bu3Clauses_length
#print axioms bu3_one
#print axioms bl2rClauses_length
#print axioms bl2f_one
#print axioms bl2r_one
#print axioms cut2_eval
#print axioms cutAll_eval
#print axioms cut2_lit_lt
#print axioms cutAll_lit_lt

end Cuts2
end Z2Block
end Matrix99
