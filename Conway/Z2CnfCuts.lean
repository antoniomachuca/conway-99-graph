/-
  Conway/Z2CnfCuts.lean

  Cuts for the residual CNF `cnfZ2b`, using only the primary literals `Cnf.xl`.
  `deg3Clauses` forbids three kind-2 edge-pairs through one matching edge
  (`Z2Q0Deg3.noKDeg3`, Theorem P′). `s1Clauses` forces the S1 count
  (`Z2Q0Deg3.sB_oneK`): if edge-pair c is kind 2 and orbit o lies over an
  edge-pair disjoint from c, then exactly one of the four primary edges from
  `rep o` to the two orbits over c is present. `cnfZ2bc` appends both families
  to `cnfZ2b`. The variable count is the variable count of `cnfZ2b`.

  The bridges are implications. Refutations of the cut CNFs are not proved here.
  hZ2 stays PENDING.

  Status: every theorem below is PROVED (choice-free) only where its
  `#print axioms` line is a subset of [propext, Quot.sound]. The docstring
  records that printed set.
-/
import Conway.Z2Q0Deg3
import Conway.Z2CubesLevel3

namespace Matrix99
open ConwayOrbit

namespace Z2Block
namespace Cuts
open Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge Z2Q0Deg3 ConwayCNF

/-! ## Kind-2 literals -/

def ka (c : Fin 21) : Lit := Cnf.xl (rep (lo c)) (rep (hi c))

def kb (c : Fin 21) : Lit := Cnf.xl (rep (lo c)) (flip84 (rep (hi c)))

/-- `K2 X c` is the two primary edges from `rep (lo c)` to the orbit `hi c`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem k2_iff (hC : FlipConway X) (c : Fin 21) :
    K2 X c ↔
      X (rep (lo c)) (rep (hi c)) = 1 ∧
        X (rep (lo c)) (flip84 (rep (hi c))) = 1 := by
  constructor
  · intro hk
    unfold K2 Q at hk
    refine ⟨?_, ?_⟩
    · apply Nat.le_antisymm (X_le_one hC.1 (rep (lo c)) (rep (hi c)))
      have hle := Nat.add_le_add_left
        (X_le_one hC.1 (rep (lo c)) (flip84 (rep (hi c))))
        (X (rep (lo c)) (rep (hi c)))
      have hk11 :
          X (rep (lo c)) (rep (hi c)) + X (rep (lo c)) (flip84 (rep (hi c))) = 1 + 1 := by
        rw [hk]
      exact Nat.le_of_add_le_add_right (hk11 ▸ hle)
    · apply Nat.le_antisymm (X_le_one hC.1 (rep (lo c)) (flip84 (rep (hi c))))
      have hle := Nat.add_le_add_right
        (X_le_one hC.1 (rep (lo c)) (rep (hi c)))
        (X (rep (lo c)) (flip84 (rep (hi c))))
      have hk11 :
          X (rep (lo c)) (rep (hi c)) + X (rep (lo c)) (flip84 (rep (hi c))) = 1 + 1 := by
        rw [hk]
      exact Nat.le_of_add_le_add_left (hk11 ▸ hle)
  · intro ⟨ha, hb⟩
    unfold K2 Q
    rw [ha, hb]

/-! ## Data -/

/-- The 140 triples `(i, c1, c2, c3)` with `c1 < c2 < c3` and all three edge-pairs
through edge `i`. -/
def deg3Triples : List (Fin 7 × Fin 21 × Fin 21 × Fin 21) :=
  (List.finRange 7).flatMap fun i =>
    (List.finRange 21).flatMap fun c1 =>
      (List.finRange 21).flatMap fun c2 =>
        ((List.finRange 21).filter fun c3 =>
          inB i c1 && inB i c2 && inB i c3 &&
            decide (c1.val < c2.val) && decide (c2.val < c3.val)).map fun c3 =>
          (i, c1, c2, c3)

def deg3Pred (t : Fin 7 × Fin 21 × Fin 21 × Fin 21) : Bool :=
  inB t.1 t.2.1 && inB t.1 t.2.2.1 && inB t.1 t.2.2.2 &&
    decide (t.2.1.val < t.2.2.1.val) && decide (t.2.2.1.val < t.2.2.2.val)

theorem deg3_pack : deg3Triples.all deg3Pred = true ∧ deg3Triples.length = 140 := by
  decide +kernel

/-- Every stored triple lies on one edge and is strictly ordered.
    PROVED (choice-free), axioms [propext]. -/
theorem deg3_data : deg3Triples.all deg3Pred = true :=
  deg3_pack.1

/-- The 420 pairs `(c, o)` with `o` over an edge-pair disjoint from `c`. -/
def s1Pairs : List (Fin 21 × Fin 42) :=
  (List.finRange 21).flatMap fun c =>
    ((List.finRange 42).filter fun o => !(meetB c (bs o))).map fun o => (c, o)

theorem s1_pack :
    s1Pairs.all (fun p => !(meetB p.1 (bs p.2))) = true ∧ s1Pairs.length = 420 := by
  decide +kernel

/-- Every stored pair is disjoint.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem s1_data : s1Pairs.all (fun p => !(meetB p.1 (bs p.2))) = true :=
  s1_pack.1

theorem s1Pairs_length : s1Pairs.length = 420 :=
  s1_pack.2

def deg3Clause (c1 c2 c3 : Fin 21) : Clause :=
  [-ka c1, -kb c1, -ka c2, -kb c2, -ka c3, -kb c3]

def deg3Clauses : CNF :=
  deg3Triples.map fun t => deg3Clause t.2.1 t.2.2.1 t.2.2.2

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem deg3Clauses_length : deg3Clauses.length = 140 := by
  unfold deg3Clauses
  rw [List.length_map]
  exact deg3_pack.2

/-- The four primary edges from `rep o` to the two orbits over `c`. -/
def s1Lits (c : Fin 21) (o : Fin 42) : List Lit :=
  [Cnf.xl (rep o) (rep (lo c)), Cnf.xl (rep o) (flip84 (rep (lo c))),
   Cnf.xl (rep o) (rep (hi c)), Cnf.xl (rep o) (flip84 (rep (hi c)))]

/-- One at-least-one clause and the six at-most-one pair clauses. -/
def s1Block (c : Fin 21) (o : Fin 42) : CNF :=
  [[-ka c, -kb c] ++ s1Lits c o,
   [-ka c, -kb c, -Cnf.xl (rep o) (rep (lo c)), -Cnf.xl (rep o) (flip84 (rep (lo c)))],
   [-ka c, -kb c, -Cnf.xl (rep o) (rep (lo c)), -Cnf.xl (rep o) (rep (hi c))],
   [-ka c, -kb c, -Cnf.xl (rep o) (rep (lo c)), -Cnf.xl (rep o) (flip84 (rep (hi c)))],
   [-ka c, -kb c, -Cnf.xl (rep o) (flip84 (rep (lo c))), -Cnf.xl (rep o) (rep (hi c))],
   [-ka c, -kb c, -Cnf.xl (rep o) (flip84 (rep (lo c))), -Cnf.xl (rep o) (flip84 (rep (hi c)))],
   [-ka c, -kb c, -Cnf.xl (rep o) (rep (hi c)), -Cnf.xl (rep o) (flip84 (rep (hi c)))]]

def s1Clauses : CNF :=
  s1Pairs.flatMap fun p => s1Block p.1 p.2

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem s1Clauses_length : s1Clauses.length = 2940 := by
  decide +kernel

def cutClauses : CNF := deg3Clauses ++ s1Clauses

/-- `cnfZ2b` plus the 3080 cut clauses. The variable count is unchanged. -/
def cnfZ2bc (n y1 s : Fin 84) : Nat × CNF :=
  ((cnfZ2b n y1 s).1, (cnfZ2b n y1 s).2 ++ cutClauses)

theorem xl_neg_lt (y z : Fin 84) : (-Cnf.xl y z).natAbs < Cnf.baseVars := by
  rw [Int.natAbs_neg]
  exact Cnf.xl_natAbs y z

theorem ka_neg_lt (c : Fin 21) : (-ka c).natAbs < Cnf.baseVars := by
  unfold ka
  exact xl_neg_lt _ _

theorem kb_neg_lt (c : Fin 21) : (-kb c).natAbs < Cnf.baseVars := by
  unfold kb
  exact xl_neg_lt _ _

theorem deg3Clause_lits (c1 c2 c3 : Fin 21) (l : Lit) (hl : l ∈ deg3Clause c1 c2 c3) :
    l.natAbs < Cnf.baseVars := by
  unfold deg3Clause at hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ka_neg_lt c1
  rcases List.mem_cons.mp hl with rfl | hl
  · exact kb_neg_lt c1
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ka_neg_lt c2
  rcases List.mem_cons.mp hl with rfl | hl
  · exact kb_neg_lt c2
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ka_neg_lt c3
  · rw [List.mem_singleton] at hl
    subst hl
    exact kb_neg_lt c3

theorem s1Lits_lits (c : Fin 21) (o : Fin 42) (l : Lit) (hl : l ∈ s1Lits c o) :
    l.natAbs < Cnf.baseVars := by
  unfold s1Lits at hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact Cnf.xl_natAbs _ _
  rcases List.mem_cons.mp hl with rfl | hl
  · exact Cnf.xl_natAbs _ _
  rcases List.mem_cons.mp hl with rfl | hl
  · exact Cnf.xl_natAbs _ _
  · rw [List.mem_singleton] at hl
    subst hl
    exact Cnf.xl_natAbs _ _

theorem atmost_lits (c : Fin 21) (y1 z1 y2 z2 : Fin 84) (l : Lit)
    (hl : l ∈ [-ka c, -kb c, -Cnf.xl y1 z1, -Cnf.xl y2 z2]) :
    l.natAbs < Cnf.baseVars := by
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ka_neg_lt c
  rcases List.mem_cons.mp hl with rfl | hl
  · exact kb_neg_lt c
  rcases List.mem_cons.mp hl with rfl | hl
  · exact xl_neg_lt y1 z1
  · rw [List.mem_singleton] at hl
    subst hl
    exact xl_neg_lt y2 z2

theorem s1Block_lits (c : Fin 21) (o : Fin 42) (cl : Clause) (hcl : cl ∈ s1Block c o)
    (l : Lit) (hl : l ∈ cl) : l.natAbs < Cnf.baseVars := by
  unfold s1Block at hcl
  rcases List.mem_cons.mp hcl with rfl | hcl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact ka_neg_lt c
      · rw [List.mem_singleton] at hl
        subst hl
        exact kb_neg_lt c
    · exact s1Lits_lits c o l hl
  rcases List.mem_cons.mp hcl with rfl | hcl
  · exact atmost_lits c _ _ _ _ l hl
  rcases List.mem_cons.mp hcl with rfl | hcl
  · exact atmost_lits c _ _ _ _ l hl
  rcases List.mem_cons.mp hcl with rfl | hcl
  · exact atmost_lits c _ _ _ _ l hl
  rcases List.mem_cons.mp hcl with rfl | hcl
  · exact atmost_lits c _ _ _ _ l hl
  rcases List.mem_cons.mp hcl with rfl | hcl
  · exact atmost_lits c _ _ _ _ l hl
  · rw [List.mem_singleton] at hcl
    subst hcl
    exact atmost_lits c _ _ _ _ l hl

/-- Every cut literal is a primary variable, so `cnfZ2b`'s variable count is unchanged.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cut_lit_lt (cl : Clause) (hcl : cl ∈ cutClauses) (l : Lit) (hl : l ∈ cl) :
    l.natAbs < Cnf.baseVars := by
  unfold cutClauses at hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · unfold deg3Clauses at hcl
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hcl
    exact deg3Clause_lits _ _ _ l hl
  · unfold s1Clauses at hcl
    obtain ⟨p, _, hcl⟩ := List.mem_flatMap.mp hcl
    exact s1Block_lits p.1 p.2 cl hcl l hl

/-! ## Evaluation -/

def tau (X : Matrix 84 84) : Nat → Bool :=
  extAll (Cnf.baseAssign X) (allocSpecs Cnf.specs Cnf.baseVars)

theorem X_bin (hC : FlipConway X) (y z : Fin 84) : X y z = 0 ∨ X y z = 1 :=
  ((second_subconstituent_reduction X).mp hC.1).2.2.1 y z

theorem lit_pos (hC : FlipConway X) (y z : Fin 84) (h : X y z = 1) :
    evalLit (tau X) (Cnf.xl y z) = true := by
  unfold tau
  rw [Cnf.ext_x hC.1, h]
  rfl

theorem lit_neg0 (hC : FlipConway X) (y z : Fin 84) (h : X y z = 0) :
    evalLit (tau X) (-Cnf.xl y z) = true := by
  unfold tau
  rw [evalLit_neg _ (Cnf.xl y z) (Cnf.xl_ne y z), Cnf.ext_x hC.1, h]
  rfl

theorem eval_skip (τ : Nat → Bool) (l : Lit) (ls : List Lit)
    (h : evalClause τ ls = true) : evalClause τ (l :: ls) = true := by
  unfold evalClause at h ⊢
  rw [List.any_cons, h, Bool.or_true]

theorem eval_or_cons (τ : Nat → Bool) (l : Lit) (ls : List Lit)
    (h : evalLit τ l = true) : evalClause τ (l :: ls) = true := by
  unfold evalClause
  rw [List.any_cons, h, Bool.true_or]

theorem append_true (τ : Nat → Bool) (pre rest : List Lit)
    (h : evalClause τ rest = true) : evalClause τ (pre ++ rest) = true := by
  induction pre with
  | nil => exact h
  | cons l ls ih =>
    rw [List.cons_append]
    exact eval_skip τ l (ls ++ rest) ih

theorem clause_of_notK2 (hC : FlipConway X) (c : Fin 21) (rest : List Lit)
    (hQ : ¬ Q X (lo c) (hi c) = 2) :
    evalClause (tau X) (-ka c :: -kb c :: rest) = true := by
  rcases X_bin hC (rep (lo c)) (rep (hi c)) with ha | ha
  · exact eval_or_cons _ _ _ (lit_neg0 hC _ _ ha)
  · rcases X_bin hC (rep (lo c)) (flip84 (rep (hi c))) with hb | hb
    · exact eval_skip _ _ _ (eval_or_cons _ _ _ (lit_neg0 hC _ _ hb))
    · exact absurd ((k2_iff hC c).mpr ⟨ha, hb⟩) hQ

theorem band5 {a b c d e : Bool}
    (h : (a && b && c && d && e) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true := by
  obtain ⟨h, he⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨ha, hb, hc, hd, he⟩

theorem deg3_props (t : Fin 7 × Fin 21 × Fin 21 × Fin 21) (ht : t ∈ deg3Triples) :
    inB t.1 t.2.1 = true ∧ inB t.1 t.2.2.1 = true ∧ inB t.1 t.2.2.2 = true ∧
      t.2.1.val < t.2.2.1.val ∧ t.2.2.1.val < t.2.2.2.val := by
  have h := band5 (List.all_eq_true.mp deg3_data t ht)
  exact ⟨h.1, h.2.1, h.2.2.1, of_decide_eq_true h.2.2.2.1, of_decide_eq_true h.2.2.2.2⟩

theorem s1_meet (p : Fin 21 × Fin 42) (hp : p ∈ s1Pairs) : meetB p.1 (bs p.2) = false := by
  have h := List.all_eq_true.mp s1_data p hp
  cases hm : meetB p.1 (bs p.2) with
  | false => rfl
  | true =>
    rw [hm, Bool.not_true] at h
    exact Bool.noConfusion h

theorem ne_of_valt {a b : Fin 21} (h : a.val < b.val) : a ≠ b :=
  fun e => Nat.ne_of_lt h (congrArg Fin.val e)

theorem deg3_one (hC : FlipConway X) (t : Fin 7 × Fin 21 × Fin 21 × Fin 21)
    (ht : t ∈ deg3Triples) :
    evalClause (tau X) (deg3Clause t.2.1 t.2.2.1 t.2.2.2) = true := by
  obtain ⟨hin1, hin2, hin3, lt12, lt23⟩ := deg3_props t ht
  let i := t.1
  let c1 := t.2.1
  let c2 := t.2.2.1
  let c3 := t.2.2.2
  have n12 : c1 ≠ c2 := ne_of_valt lt12
  have n23 : c2 ≠ c3 := ne_of_valt lt23
  have n13 : c1 ≠ c3 := ne_of_valt (Nat.lt_trans lt12 lt23)
  unfold deg3Clause
  if h1 : Q X (lo c1) (hi c1) = 2 then
    if h2 : Q X (lo c2) (hi c2) = 2 then
      if h3 : Q X (lo c3) (hi c3) = 2 then
        exact False.elim (noKDeg3 ⟨X, i, c1, c2, c3, hC, hin1, hin2, hin3, n12, n13, n23,
          h1, h2, h3⟩)
      else
        exact append_true _ [-ka c1, -kb c1, -ka c2, -kb c2] [-ka c3, -kb c3]
          (clause_of_notK2 hC c3 [] h3)
    else
      exact append_true _ [-ka c1, -kb c1] [-ka c2, -kb c2, -ka c3, -kb c3]
        (clause_of_notK2 hC c2 [-ka c3, -kb c3] h2)
  else
    exact clause_of_notK2 hC c1 [-ka c2, -kb c2, -ka c3, -kb c3] h1

theorem four_zero_false {a b u e : Nat}
    (hs : (a + b) + (u + e) = 1) (ha : a = 0) (hb : b = 0) (hu : u = 0) (he : e = 0) :
    False := by
  have eq0 : (0 + 0) + (0 + 0) = (a + b) + (u + e) := by rw [ha, hb, hu, he]
  exact absurd (eq0.trans hs) Nat.zero_ne_one

theorem ge2_ab {a b u e : Nat} (ha : a = 1) (hb : b = 1) :
    2 ≤ (a + b) + (u + e) := by
  have base : a + b ≤ (a + b) + (u + e) := Nat.le_add_right (a + b) (u + e)
  exact (show a + b = 1 + 1 by rw [ha, hb]) ▸ base

theorem ge2_au {a b u e : Nat} (ha : a = 1) (hu : u = 1) :
    2 ≤ (a + b) + (u + e) := by
  have base : a + u ≤ (a + b) + (u + e) :=
    Nat.add_le_add (Nat.le_add_right a b) (Nat.le_add_right u e)
  have step : 1 + 1 ≤ (a + b) + (u + e) :=
    (show a + u = 1 + 1 by rw [ha, hu]) ▸ base
  exact step

theorem ge2_ae {a b u e : Nat} (ha : a = 1) (he : e = 1) :
    2 ≤ (a + b) + (u + e) := by
  have base : a + e ≤ (a + b) + (u + e) :=
    Nat.add_le_add (Nat.le_add_right a b) (Nat.le_add_left e u)
  have step : 1 + 1 ≤ (a + b) + (u + e) :=
    (show a + e = 1 + 1 by rw [ha, he]) ▸ base
  exact step

theorem ge2_bu {a b u e : Nat} (hb : b = 1) (hu : u = 1) :
    2 ≤ (a + b) + (u + e) := by
  have base : b + u ≤ (a + b) + (u + e) :=
    Nat.add_le_add (Nat.le_add_left b a) (Nat.le_add_right u e)
  have step : 1 + 1 ≤ (a + b) + (u + e) :=
    (show b + u = 1 + 1 by rw [hb, hu]) ▸ base
  exact step

theorem ge2_be {a b u e : Nat} (hb : b = 1) (he : e = 1) :
    2 ≤ (a + b) + (u + e) := by
  have base : b + e ≤ (a + b) + (u + e) :=
    Nat.add_le_add (Nat.le_add_left b a) (Nat.le_add_left e u)
  have step : 1 + 1 ≤ (a + b) + (u + e) :=
    (show b + e = 1 + 1 by rw [hb, he]) ▸ base
  exact step

theorem ge2_ue {a b u e : Nat} (hu : u = 1) (he : e = 1) :
    2 ≤ (a + b) + (u + e) := by
  have base : u + e ≤ (a + b) + (u + e) := Nat.le_add_left (u + e) (a + b)
  exact (show u + e = 1 + 1 by rw [hu, he]) ▸ base

theorem sum_ne_one_of_ge2 {s : Nat} (hs : s = 1) (hg : 2 ≤ s) : False := by
  have h1 : 2 ≤ 1 := hs ▸ hg
  exact Nat.not_succ_le_self 1 h1

theorem s1_mass (hC : FlipConway X) (c : Fin 21) (o : Fin 42) (hk : K2 X c)
    (hd : meetB c (bs o) = false) :
    (X (rep o) (rep (lo c)) + X (rep o) (flip84 (rep (lo c)))) +
      (X (rep o) (rep (hi c)) + X (rep o) (flip84 (rep (hi c)))) = 1 := by
  have hs : sB X o c = 1 := sB_oneK hC hk hd
  have hex : sB X o c =
      (X (rep o) (rep (lo c)) + X (rep o) (flip84 (rep (lo c)))) +
        (X (rep o) (rep (hi c)) + X (rep o) (flip84 (rep (hi c)))) := by
    unfold sB Q
    rfl
  exact hex.symm.trans hs

theorem alo_pos (hC : FlipConway X) (c : Fin 21) (o : Fin 42) (k : Nat)
    (h : match k with
      | 0 => X (rep o) (rep (lo c)) = 1
      | 1 => X (rep o) (flip84 (rep (lo c))) = 1
      | 2 => X (rep o) (rep (hi c)) = 1
      | 3 => X (rep o) (flip84 (rep (hi c))) = 1
      | _ => False) :
    evalClause (tau X) ([-ka c, -kb c] ++ s1Lits c o) = true := by
  show evalClause (tau X) (-ka c :: -kb c :: s1Lits c o) = true
  match k with
  | 0 =>
    apply eval_skip; apply eval_skip
    unfold s1Lits
    exact eval_or_cons _ _ _ (lit_pos hC _ _ h)
  | 1 =>
    apply eval_skip; apply eval_skip
    unfold s1Lits
    apply eval_skip
    exact eval_or_cons _ _ _ (lit_pos hC _ _ h)
  | 2 =>
    apply eval_skip; apply eval_skip
    unfold s1Lits
    apply eval_skip; apply eval_skip
    exact eval_or_cons _ _ _ (lit_pos hC _ _ h)
  | 3 =>
    apply eval_skip; apply eval_skip
    unfold s1Lits
    apply eval_skip; apply eval_skip; apply eval_skip
    exact eval_or_cons _ _ _ (lit_pos hC _ _ h)
  | n + 4 => exact False.elim h

theorem atmost_pair (hC : FlipConway X) (c : Fin 21) (y1 z1 y2 z2 : Fin 84)
    (hno : X y1 z1 = 1 → X y2 z2 = 1 → False) :
    evalClause (tau X) [-ka c, -kb c, -Cnf.xl y1 z1, -Cnf.xl y2 z2] = true := by
  rcases X_bin hC y1 z1 with h1 | h1
  · exact eval_skip _ _ _ (eval_skip _ _ _ (eval_or_cons _ _ _ (lit_neg0 hC _ _ h1)))
  · rcases X_bin hC y2 z2 with h2 | h2
    · exact eval_skip _ _ _
        (eval_skip _ _ _ (eval_skip _ _ _ (eval_or_cons _ _ _ (lit_neg0 hC _ _ h2))))
    · exact False.elim (hno h1 h2)

theorem seven_and {a b c d e f g : Bool}
    (h1 : a = true) (h2 : b = true) (h3 : c = true) (h4 : d = true)
    (h5 : e = true) (h6 : f = true) (h7 : g = true) :
    (a && (b && (c && (d && (e && (f && g)))))) = true := by
  rw [h1, h2, h3, h4, h5, h6, h7]
  rfl

theorem s1Block_eval (hC : FlipConway X) (c : Fin 21) (o : Fin 42)
    (hd : meetB c (bs o) = false) : evalCNF (tau X) (s1Block c o) = true := by
  unfold s1Block
  rw [evalCNF, List.all_cons, List.all_cons, List.all_cons, List.all_cons,
    List.all_cons, List.all_cons, List.all_cons, List.all_nil, Bool.and_true]
  if hQ : Q X (lo c) (hi c) = 2 then
    have hk : K2 X c := hQ
    have hsum := s1_mass hC c o hk hd
    have halo : evalClause (tau X) ([-ka c, -kb c] ++ s1Lits c o) = true := by
      rcases X_bin hC (rep o) (rep (lo c)) with ha | ha
      · rcases X_bin hC (rep o) (flip84 (rep (lo c))) with hb | hb
        · rcases X_bin hC (rep o) (rep (hi c)) with hu | hu
          · rcases X_bin hC (rep o) (flip84 (rep (hi c))) with he | he
            · exact False.elim (four_zero_false hsum ha hb hu he)
            · exact alo_pos hC c o 3 he
          · exact alo_pos hC c o 2 hu
        · exact alo_pos hC c o 1 hb
      · exact alo_pos hC c o 0 ha
    exact seven_and halo
      (atmost_pair hC c _ _ _ _ (fun h1 h2 => sum_ne_one_of_ge2 hsum (ge2_ab h1 h2)))
      (atmost_pair hC c _ _ _ _ (fun h1 h2 => sum_ne_one_of_ge2 hsum (ge2_au h1 h2)))
      (atmost_pair hC c _ _ _ _ (fun h1 h2 => sum_ne_one_of_ge2 hsum (ge2_ae h1 h2)))
      (atmost_pair hC c _ _ _ _ (fun h1 h2 => sum_ne_one_of_ge2 hsum (ge2_bu h1 h2)))
      (atmost_pair hC c _ _ _ _ (fun h1 h2 => sum_ne_one_of_ge2 hsum (ge2_be h1 h2)))
      (atmost_pair hC c _ _ _ _ (fun h1 h2 => sum_ne_one_of_ge2 hsum (ge2_ue h1 h2)))
  else
    exact seven_and
      (clause_of_notK2 hC c _ hQ) (clause_of_notK2 hC c _ hQ)
      (clause_of_notK2 hC c _ hQ) (clause_of_notK2 hC c _ hQ)
      (clause_of_notK2 hC c _ hQ) (clause_of_notK2 hC c _ hQ)
      (clause_of_notK2 hC c _ hQ)

/-- Every flip84-invariant Conway residual satisfies the cuts.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cut_eval (hC : FlipConway X) : evalCNF (tau X) cutClauses = true := by
  unfold cutClauses
  rw [evalCNF_append, Bool.and_eq_true_iff]
  refine ⟨?_, ?_⟩
  · unfold deg3Clauses
    rw [evalCNF_map, List.all_eq_true]
    intro t ht
    exact deg3_one hC t ht
  · unfold s1Clauses
    rw [evalCNF_flatMap, List.all_eq_true]
    intro p hp
    exact s1Block_eval hC p.1 p.2 (s1_meet p hp)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cnfZ2bc_sound (n y1 s : Fin 84) (X : Matrix 84 84) (hC : FlipConway X)
    (hP : PartnerAt X n) (hq : PairAt X y1 s) : Satisfiable (cnfZ2bc n y1 s).2 := by
  refine ⟨tau X, ?_⟩
  unfold cnfZ2bc cnfZ2b
  dsimp only
  unfold tau
  rw [evalCNF_append, evalCNF_append, Cnf.cnfZ2_eval n X hC hP, Bool.true_and,
    Bool.and_eq_true_iff]
  refine ⟨?_, cut_eval hC⟩
  unfold evalCNF
  rw [List.all_cons, List.all_cons, List.all_nil, evalClause_single, evalClause_single,
    Cnf.ext_x hC.1, Cnf.ext_x hC.1, hq.1, hq.2]
  rfl

/-- The all-false assignment satisfies the cuts: every cut clause contains a negative literal.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cutClauses_sat : Satisfiable cutClauses := by
  refine ⟨fun _ => false, ?_⟩
  have head : ∀ (c : Fin 21) (rest : List Lit),
      evalClause (fun _ => false) (-ka c :: rest) = true := by
    intro c rest
    unfold evalClause ka Cnf.xl
    rw [List.any_cons, evalLit_negv (fun _ => false) _ (Cnf.xvar_pos _ _),
      Bool.not_false, Bool.true_or]
  unfold cutClauses
  rw [evalCNF_append, Bool.and_eq_true_iff]
  refine ⟨?_, ?_⟩
  · unfold deg3Clauses
    rw [evalCNF_map, List.all_eq_true]
    intro t _
    unfold deg3Clause
    exact head _ _
  · unfold s1Clauses
    rw [evalCNF_flatMap, List.all_eq_true]
    intro p _
    unfold s1Block
    rw [evalCNF, List.all_cons, List.all_cons, List.all_cons, List.all_cons,
      List.all_cons, List.all_cons, List.all_cons, List.all_nil, Bool.and_true]
    exact seven_and (head _ _) (head _ _) (head _ _) (head _ _) (head _ _) (head _ _) (head _ _)

/-! ## Bridges -/

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem subcase10_excluded_of_remaining_cnf_cut
    (h : ∀ c ∈ remainingSubcases10,
      ¬ Satisfiable (cnfZ2bc c.1 c.2.1 c.2.2).2)
    (c : Fin 84 × Fin 84 × Fin 84) (hc : c ∈ subcases) (hn : c.1 ≠ cn2) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ PartnerAt X c.1 ∧ PairAt X c.2.1 c.2.2 := by
  intro ⟨X, hC, hp, hq⟩
  cases he : elementaryCheck c with
  | true => exact subcase_excluded_of_reuse c he ⟨X, hC, hp, hq⟩
  | false =>
    have hr : c ∈ remainingSubcases := by
      apply List.mem_filter.mpr
      exact ⟨hc, by rw [he]; rfl⟩
    have hb : (c.1 == cn2) = false := by
      cases ht : (c.1 == cn2) with
      | false => rfl
      | true => exact False.elim (hn (beq_iff_eq.mp ht))
    have hr10 : c ∈ remainingSubcases10 := by
      apply List.mem_filter.mpr
      exact ⟨hr, by rw [hb]; rfl⟩
    exact h c hr10 (cnfZ2bc_sound c.1 c.2.1 c.2.2 X hC hp hq)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cases10_empty_of_remaining_cnf_cut
    (h2 : ∀ c ∈ remainingSubcases10,
      ¬ Satisfiable (cnfZ2bc c.1 c.2.1 c.2.2).2) :
    (¬ ∃ X, FlipConway X ∧ PartnerAt X cn1) ∧ (¬ ∃ X, FlipConway X ∧ PartnerAt X cn0) := by
  refine ⟨fun ⟨X, hC, hp⟩ => ?_, fun ⟨X, hC, hp⟩ => ?_⟩
  · obtain ⟨X', hC', hp', s, hs, hq⟩ :=
      level2 cn1 y1c1 reps1 tab1 l2_check1 hC hp
    apply subcase10_excluded_of_remaining_cnf_cut h2 (cn1, y1c1, s) ?_
      (by change cn1 ≠ cn2; decide) ⟨X', hC', hp', hq⟩
    unfold subcases
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
  · obtain ⟨X', hC', hp', s, hs, hq⟩ :=
      level2 cn0 y1c0 reps0 tab0 l2_check0 hC hp
    apply subcase10_excluded_of_remaining_cnf_cut h2 (cn0, y1c0, s) ?_
      (by change cn0 ≠ cn2; decide) ⟨X', hC', hp', hq⟩
    unfold subcases
    exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)

/-- PROVED (choice-free), axioms [propext, Quot.sound].
Refuting the twelve cut formulas `cnfZ2bc` on `remainingSubcases10` gives hZ2. -/
theorem noInvolution_of_cnf12_cut
    (h2 : ∀ c ∈ remainingSubcases10,
      ¬ Satisfiable (cnfZ2bc c.1 c.2.1 c.2.2).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  Z2NoTwin.noInvolution_iff_case10.mpr (cases10_empty_of_remaining_cnf_cut h2)

/-- PROVED (choice-free), axioms [propext, Quot.sound].
Refuting the 456 level-2 cubes of `cnfZ2bc` gives hZ2. -/
theorem noInvolution_of_cubes12_cut
    (h : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable ((cnfZ2bc c.1 c.2.1 c.2.2).2 ++ units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  apply noInvolution_of_cnf12_cut
  intro c hc
  exact unsat_of_cubes (cnfZ2bc c.1 c.2.1 c.2.2).2 (Cube.treeFor c)
    (Cube.treeFor_wf c hc) (h c hc)

/-- PROVED (choice-free), axioms [propext, Quot.sound].
Refuting the 15,576 level-3 cubes of `cnfZ2bc` gives hZ2. -/
theorem noInvolution_of_cubes_level3_cut
    (h : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeLevel3 c).cubes,
      ¬ Satisfiable ((cnfZ2bc c.1 c.2.1 c.2.2).2 ++ units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  apply noInvolution_of_cnf12_cut
  intro c hc
  exact unsat_of_cubes (cnfZ2bc c.1 c.2.1 c.2.2).2 (Cube.treeLevel3 c)
    (Cube.treeLevel3_wf c hc) (h c hc)

#print axioms k2_iff
#print axioms deg3_data
#print axioms s1_data
#print axioms deg3Clauses_length
#print axioms s1Clauses_length
#print axioms cut_lit_lt
#print axioms cut_eval
#print axioms cnfZ2bc_sound
#print axioms cutClauses_sat
#print axioms subcase10_excluded_of_remaining_cnf_cut
#print axioms cases10_empty_of_remaining_cnf_cut
#print axioms noInvolution_of_cnf12_cut
#print axioms noInvolution_of_cubes12_cut
#print axioms noInvolution_of_cubes_level3_cut

end Cuts
end Z2Block
end Matrix99
