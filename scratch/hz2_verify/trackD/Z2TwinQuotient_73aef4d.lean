/-
  Conway/Z2TwinQuotient.lean

  No all-twin quotient (scratch/twin_obstruction_candidate.md of the lead, steps 1-4).

  The 42 orbits of `Conway/Z2Quotient.lean` come in mates: orbits 2c and 2c+1 lie over the
  same edge-pair c of the seven matching edges (`E_base`, kernel-checked), and `mate_twin`
  checks that rep (mate o) = {p, twin q} for rep o = {p, q}.  `TwinQ X` says: X is a
  `flip84`-invariant Conway residual and Q X o (mate o) = 2 for every orbit o, i.e. the
  partner orbit of every orbit is its mate.

  Main result `no_twinQ : TwinQ X → False`.  Proof, using only (U), (Ue), symmetry, the
  diagonal, `Q_two_unique` and the row sum of `Conway/Z2Quotient.lean`:
  1. `zero_meet`: (Ue) kills Q o w when e(w) meets e(o) and w ≠ mate o.
  2. `no_both`: (U) at (z, mate z) gives Q x z * Q x (mate z) = 0.
  3. `sat`: the row sum 12 = 2 + 10 forces exactly one neighbour of x over each of the ten
     edge-pairs disjoint from e(x) (the count 10 = C(5,2) is specific to seven edges).
  4. `tri`: (U) at (x, u) for disjoint bases forces the three lifted neighbours over the
     common disjoint bases to be adjacent to u.
  5. `pair_eq` and `no_twinQ`: for x over {0,1}, y over {0,2}, (U) requires 3 common
     neighbours over the six pairs inside {3,4,5,6}; complementary pairs contribute equally,
     so the count is even.

  Scope: this refutes the all-mate pattern of Q, hence any flip-invariant Conway residual
  whose partner orbits are all mates (`no_twin_residual`).  It does not prove that every
  residual is all-twin, and it does not prove hZ2.  The bridge from Track C's `Twin X` to
  `TwinQ X` is not in this file.

  Status: every theorem below is PROVED (choice-free); its docstring records the exact
  axiom set printed by the `#print axioms` lines at the end of the file.
-/
import Conway.Z2Quotient

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_lt_of_lt sumFin_eq_zero_of)

namespace Z2TwinQuotient
open Z2Block Z2Quotient

/-! ## Mates and base edge-pairs of the 42 orbits -/

/-- The other orbit over the same edge-pair: 2c ↔ 2c+1. -/
def mate (o : Fin 42) : Fin 42 := ⟨o.val + 1 - 2 * (o.val % 2), by have := o.isLt; omega⟩

/-- The edge-pair (index in `basePairs`) of an orbit. -/
def base (o : Fin 42) : Fin 21 := ⟨o.val / 2, by have := o.isLt; omega⟩

/-- The even orbit over an edge-pair. -/
def lift (c : Fin 21) : Fin 42 := ⟨2 * c.val, by have := c.isLt; omega⟩

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem mate_mate (o : Fin 42) : mate (mate o) = o :=
  Fin.ext (show o.val + 1 - 2 * (o.val % 2) + 1 - 2 * ((o.val + 1 - 2 * (o.val % 2)) % 2) =
    o.val by omega)

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem mate_ne (o : Fin 42) : mate o ≠ o := fun e => by
  have h : o.val + 1 - 2 * (o.val % 2) = o.val := congrArg Fin.val e
  omega

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem base_mate (o : Fin 42) : base (mate o) = base o :=
  Fin.ext (show (o.val + 1 - 2 * (o.val % 2)) / 2 = o.val / 2 by omega)

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem base_lift (c : Fin 21) : base (lift c) = c := Fin.ext (show 2 * c.val / 2 = c.val by omega)

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem lift_base (o : Fin 42) : lift (base o) = o ∨ lift (base o) = mate o :=
  if h : o.val % 2 = 0 then Or.inl (Fin.ext (show 2 * (o.val / 2) = o.val by omega))
  else Or.inr (Fin.ext (show 2 * (o.val / 2) = o.val + 1 - 2 * (o.val % 2) by omega))

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem lift_inj (c d : Fin 21) (h : lift c = lift d) : c = d := by
  have e : 2 * c.val = 2 * d.val := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Two orbits over the same edge-pair are equal or mates.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem same_base (w w' : Fin 42) (h : base w = base w') : w' = w ∨ w' = mate w := by
  rcases lift_base w with e1 | e1 <;> rcases lift_base w' with e2 | e2 <;> rw [h] at e1
  · exact Or.inl (e2.symm.trans e1)
  · have e : mate w' = w := e2.symm.trans e1
    exact Or.inr (by rw [← e, mate_mate])
  · exact Or.inr (e2.symm.trans e1)
  · have e : mate w' = mate w := e2.symm.trans e1
    exact Or.inl (by rw [← mate_mate w', e, mate_mate])

/-- Sums over the 42 orbits, grouped by edge-pair.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sum42 (f : Fin 42 → Nat) :
    sumFin f = sumFin (fun c : Fin 21 => f (lift c) + f (mate (lift c))) := by
  have h1 : sumFin (fun c : Fin 21 => f (lift c)) =
      sumFin (fun u : Fin 42 => if lift (base u) = u then f u else 0) := by
    have hr := sumFin_reindex_support lift lift_inj
      (fun u : Fin 42 => if lift (base u) = u then f u else 0)
      (fun v hv => if_neg (fun e => hv (base v) e))
    rw [← hr]
    apply sumFin_congr
    intro c
    show f (lift c) = if lift (base (lift c)) = lift c then f (lift c) else 0
    rw [base_lift, if_pos rfl]
  have h2 : sumFin (fun c : Fin 21 => f (mate (lift c))) =
      sumFin (fun u : Fin 42 => if ¬ lift (base u) = u then f u else 0) := by
    have hinj : ∀ c d : Fin 21, mate (lift c) = mate (lift d) → c = d := by
      intro c d e
      apply lift_inj
      rw [← mate_mate (lift c), e, mate_mate]
    have hr := sumFin_reindex_support (fun c => mate (lift c)) hinj
      (fun u : Fin 42 => if ¬ lift (base u) = u then f u else 0) (by
        intro v hv
        show (if ¬ lift (base v) = v then f v else 0) = 0
        rcases lift_base v with e | e
        · rw [if_neg (fun hn => hn e)]
        · exact (hv (base v) (by show mate (lift (base v)) = v; rw [e, mate_mate])).elim)
    rw [← hr]
    apply sumFin_congr
    intro c
    show f (mate (lift c)) =
      if ¬ lift (base (mate (lift c))) = mate (lift c) then f (mate (lift c)) else 0
    rw [base_mate, base_lift, if_pos (fun e => mate_ne (lift c) e.symm)]
  rw [Z3FpfOrbitMatrix.sumFin_add, h1, h2]
  exact Z3FpfOrbitMatrix.sumFin_split f (fun u => lift (base u) = u)

/-- The 21 edge-pairs {i, j} of the seven matching edges, lexicographic. -/
def basePairs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
   (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

def bp (c : Fin 21) : Nat × Nat := basePairs.getD c.val (0, 0)

/-- 1 iff the matching edge v belongs to the edge-pair c. -/
def bE (v : Fin 7) (c : Fin 21) : Nat := if (bp c).1 = v.val ∨ (bp c).2 = v.val then 1 else 0

/-- |c ∩ d| for edge-pairs c, d. -/
def bm (c d : Fin 21) : Nat := sumFin (fun v : Fin 7 => bE v c * bE v d)

/-- The orbit o lies over the edge-pair base o.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem E_base : ∀ (v : Fin 7) (o : Fin 42), E v o = bE v (base o) := by decide +kernel

/-- rep (mate o) = {p, twin q} when rep o = {p, q}: `mate` is the twin orbit.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem mate_twin : ∀ o : Fin 42,
    nePair (rep (mate o)) = ((nePair (rep o)).1, twin14 (nePair (rep o)).2) := by
  decide +kernel

/-- PROVED (choice-free): axioms [propext]. -/
theorem bm_diag : ∀ a : Fin 21, bm a a = 2 := by decide +kernel

/-- A common edge of two meeting edge-pairs. -/
def wit (a b : Fin 21) : Fin 7 :=
  ((List.finRange 7).find? (fun v => bE v a == 1 && bE v b == 1)).getD 0

/-- PROVED (choice-free): axioms [propext]. -/
theorem wit_ok : ∀ a b : Fin 21, bm a b = 0 ∨ (bE (wit a b) a = 1 ∧ bE (wit a b) b = 1) := by
  decide +kernel

/-- Row bound: 2 on the own edge-pair, 1 on each disjoint one, 0 otherwise. -/
def rowB (a c : Fin 21) : Nat := if c = a then 2 else if bm a c = 0 then 1 else 0

/-- 2 + C(5, 2) = 12.  PROVED (choice-free): axioms [propext]. -/
theorem rowB_sum : ∀ a : Fin 21, sumFin (rowB a) = 12 := by decide +kernel

/-- Indicator of the edge-pairs disjoint from both a and b. -/
def triB (a b c : Fin 21) : Nat := if bm a c = 0 ∧ bm b c = 0 then 1 else 0

/-- Two disjoint edge-pairs have C(3, 2) = 3 common disjoint edge-pairs.
    PROVED (choice-free): axioms [propext]. -/
theorem triB_sum : ∀ a b : Fin 21, bm a b = 0 → sumFin (triB a b) = 3 := by decide +kernel

/-- PROVED (choice-free): axioms [propext]. -/
theorem low_meet : ∀ c : Fin 21, c.val < 15 → bm 0 c ≠ 0 ∨ bm 1 c ≠ 0 := by decide +kernel

/-- PROVED (choice-free): axioms [propext]. -/
theorem high_free : ∀ c : Fin 21, 15 ≤ c.val → bm 0 c = 0 ∧ bm 1 c = 0 := by decide +kernel

/-- PROVED (choice-free): axioms [propext]. -/
theorem bm_facts : bm 0 1 = 1 ∧ bm 15 20 = 0 ∧ bm 16 19 = 0 ∧ bm 17 18 = 0 := by
  decide +kernel

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem bm_comm (c d : Fin 21) : bm c d = bm d c := sumFin_congr (fun _ => Nat.mul_comm _ _)

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Mq_base (o w : Fin 42) : Mq o w = bm (base o) (base w) :=
  sumFin_congr (fun v => by rw [E_base v o, E_base v w])

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem E_mate (v : Fin 7) (o : Fin 42) : E v (mate o) = E v o := by
  rw [E_base, E_base, base_mate]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Mq_mate_l (o w : Fin 42) : Mq (mate o) w = Mq o w := by rw [Mq_base, Mq_base, base_mate]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Mq_mate_r (o w : Fin 42) : Mq o (mate w) = Mq o w := by rw [Mq_base, Mq_base, base_mate]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Mq_comm (o w : Fin 42) : Mq o w = Mq w o := by rw [Mq_base, Mq_base, bm_comm]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem ne_mate_of_bm {u z : Fin 42} (h : bm (base u) (base z) = 0) : z ≠ mate u := fun e => by
  rw [e, base_mate, bm_diag] at h
  exact absurd h (by decide)

/-- If no term falls below its bound and the sums agree, every term meets its bound.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem eq_of_sum_le {n : Nat} {f g : Fin n → Nat} (hle : ∀ j, f j ≤ g j)
    (hs : sumFin g ≤ sumFin f) (j : Fin n) : f j = g j := by
  have h := hle j
  if hlt : f j < g j then exact absurd (sumFin_lt_of_lt hle j hlt) (Nat.not_lt.mpr hs)
  else omega

/-- Expansion of a sum over the 21 edge-pairs whose first 15 terms vanish.
    PROVED (choice-free): axioms [propext]. -/
theorem sum21_tail (f : Fin 21 → Nat) (h : ∀ c : Fin 21, c.val < 15 → f c = 0) :
    sumFin f = f 15 + f 16 + f 17 + f 18 + f 19 + f 20 := by
  have e : sumFin f = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
      (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 +
      (f 20 + 0)))))))))))))))))))) := rfl
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h11 := h 11 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] at e
  rw [e]
  simp only [Nat.zero_add, Nat.add_zero, Nat.add_assoc]

/-! ## The all-mate quotient -/

/-- A flip-invariant Conway residual whose partner orbits are all mates. -/
def TwinQ (X : Matrix 84 84) : Prop :=
  ConwayAdj (block_A X) ∧ (∀ y z, X (flip84 y) (flip84 z) = X y z) ∧
    ∀ o, Q X o (mate o) = 2

section twin
variable {X : Matrix 84 84}

/-- Step 1: (Ue) kills every entry over a meeting edge-pair except the mate.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem zero_meet (h : TwinQ X) {o w : Fin 42} (hw : w ≠ mate o) (hm : Mq o w ≠ 0) :
    Q X o w = 0 := by
  rw [Mq_base] at hm
  rcases wit_ok (base o) (base w) with h0 | ⟨e1, e2⟩
  · exact absurd h0 hm
  · have hue := quotient_Ue h.1 o (wit (base o) (base w))
    have hle := two_le_sum (fun w' => E (wit (base o) (base w)) w' * Q X o w') (mate o) w
      (fun e => hw e.symm)
    have a0 : E (wit (base o) (base w)) o = 1 := by rw [E_base]; exact e1
    have a1 : E (wit (base o) (base w)) (mate o) = 1 := by rw [E_mate]; exact a0
    have a2 : E (wit (base o) (base w)) w = 1 := by rw [E_base]; exact e2
    rw [a1, a2, h.2.2 o] at hle
    rw [a0] at hue
    omega

/-- Entries other than the mate are at most 1.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem le_one (h : TwinQ X) {o w : Fin 42} (hw : w ≠ mate o) : Q X o w ≤ 1 := by
  obtain ⟨w0, _, hu⟩ := Q_two_unique h.1 h.2.1 o
  have hm := hu (mate o) (h.2.2 o)
  have h2 := Q_le_two h.1 o w
  if e : Q X o w = 2 then exact absurd ((hu w e).trans hm.symm) hw else omega

/-- Step 2: (U) at (z, mate z) forbids neighbours in both z and mate z.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem no_both (h : TwinQ X) (x z : Fin 42) : Q X x z * Q X x (mate z) = 0 := by
  have hu := quotient_U h.1 h.2.1 z (mate z)
  rw [if_neg (fun e => mate_ne z e.symm), h.2.2 z, Mq_base, base_mate, bm_diag] at hu
  have h0 : sumFin (fun w => Q X z w * Q X w (mate z)) = 0 := by omega
  have hx := sumFin_eq_zero_of h0 x
  rw [Q_symm h.1 h.2.1 z x] at hx
  exact hx

/-- Step 3 (saturation): over each edge-pair disjoint from e(x), x has exactly one neighbour.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sat (h : TwinQ X) (x z : Fin 42) (hm : Mq x z = 0) : Q X x z + Q X x (mate z) = 1 := by
  have hrow : sumFin (fun c : Fin 21 => Q X x (lift c) + Q X x (mate (lift c))) = 12 := by
    have r := Q_row h.1 x
    rw [sum42] at r
    exact r
  have hb : ∀ c, Q X x (lift c) + Q X x (mate (lift c)) ≤ rowB (base x) c := by
    intro c
    unfold rowB
    if hc : c = base x then
      rw [if_pos hc, hc]
      have d := Q_diag h.1 h.2.1 x
      have t := h.2.2 x
      rcases lift_base x with e | e
      · rw [e]; omega
      · rw [e, mate_mate]; omega
    else
      rw [if_neg hc]
      have hz1 : lift c ≠ mate x := fun e => hc (by rw [← base_lift c, e, base_mate])
      have hz2 : mate (lift c) ≠ mate x := fun e =>
        hc (by rw [← base_lift c, ← base_mate (lift c), e, base_mate])
      if hbm : bm (base x) c = 0 then
        rw [if_pos hbm]
        have a1 := le_one h hz1
        have a2 := le_one h hz2
        rcases Nat.mul_eq_zero.mp (no_both h x (lift c)) with e | e <;> omega
      else
        rw [if_neg hbm]
        have m1 : Mq x (lift c) ≠ 0 := by rw [Mq_base, base_lift]; exact hbm
        have m2 : Mq x (mate (lift c)) ≠ 0 := by rw [Mq_mate_r]; exact m1
        have z1 := zero_meet h hz1 m1
        have z2 := zero_meet h hz2 m2
        omega
  have heq := eq_of_sum_le hb (by rw [hrow, rowB_sum]; exact Nat.le_refl 12) (base z)
  have hne : ¬ base z = base x := fun e => by
    rw [Mq_base, e, bm_diag] at hm
    exact absurd hm (by decide)
  have hbz : bm (base x) (base z) = 0 := by rw [← Mq_base]; exact hm
  unfold rowB at heq
  rw [if_neg hne, if_pos hbz] at heq
  rcases lift_base z with e | e
  · rw [e] at heq; exact heq
  · rw [e, mate_mate] at heq; omega

/-- The neighbour of x over an edge-pair c disjoint from e(x).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem pick (h : TwinQ X) (x : Fin 42) (c : Fin 21) (hm : bm (base x) c = 0) :
    ∃ w, base w = c ∧ Q X x w = 1 ∧ Q X x (mate w) = 0 := by
  have hs := sat h x (lift c) (by rw [Mq_base, base_lift]; exact hm)
  if e : Q X x (lift c) = 1 then exact ⟨lift c, base_lift c, e, by omega⟩
  else
    refine ⟨mate (lift c), by rw [base_mate, base_lift], by omega, ?_⟩
    rw [mate_mate]
    omega

/-- The contribution of the edge-pair c to (Q²)(x, u). -/
def Tc (X : Matrix 84 84) (x u : Fin 42) (c : Fin 21) : Nat :=
  Q X x (lift c) * Q X (lift c) u + Q X x (mate (lift c)) * Q X (mate (lift c)) u

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sq_sum (x u : Fin 42) :
    sumFin (fun z => Q X x z * Q X z u) = sumFin (Tc X x u) :=
  sum42 (fun z => Q X x z * Q X z u)

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Tc_eq (x u : Fin 42) (c : Fin 21) (w : Fin 42) (hw : base w = c) (h1 : Q X x w = 1)
    (h0 : Q X x (mate w) = 0) : Tc X x u c = Q X w u := by
  unfold Tc
  rcases lift_base w with e | e
  · rw [hw] at e
    rw [e, h1, h0, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  · rw [hw] at e
    rw [e, mate_mate, h1, h0, Nat.one_mul, Nat.zero_mul, Nat.zero_add]

/-- A term of (Q²)(x, u) through z vanishes when e(z) meets e(x) or e(u).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem term_zero (h : TwinQ X) {x u z : Fin 42} (h1 : Q X (mate x) u = 0)
    (h2 : Q X x (mate u) = 0) (hz : Mq x z ≠ 0 ∨ Mq u z ≠ 0) : Q X x z * Q X z u = 0 := by
  have qd := Q_diag h.1 h.2.1
  if e1 : z = x then rw [e1, qd x, Nat.zero_mul]
  else if e2 : z = mate x then rw [e2, h1, Nat.mul_zero]
  else if e3 : z = u then rw [e3, qd u, Nat.mul_zero]
  else if e4 : z = mate u then rw [e4, h2, Nat.zero_mul]
  else
    rcases hz with m | m
    · rw [zero_meet h e2 m, Nat.zero_mul]
    · rw [Q_symm h.1 h.2.1 z u, zero_meet h e4 m, Nat.mul_zero]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Tc_zero (h : TwinQ X) {x u : Fin 42} (h1 : Q X (mate x) u = 0)
    (h2 : Q X x (mate u) = 0) (c : Fin 21) (hc : bm (base x) c ≠ 0 ∨ bm (base u) c ≠ 0) :
    Tc X x u c = 0 := by
  have m : ∀ z, base z = c → (Mq x z ≠ 0 ∨ Mq u z ≠ 0) := fun z hz => by
    rw [Mq_base, Mq_base, hz]
    exact hc
  have t1 := term_zero h h1 h2 (m _ (base_lift c))
  have t2 := term_zero h h1 h2 (m _ (by rw [base_mate, base_lift]))
  unfold Tc
  rw [t1, t2]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Tc_le (h : TwinQ X) {x u : Fin 42} (c : Fin 21) (hx : bm (base x) c = 0)
    (hu : bm (base u) c = 0) : Tc X x u c ≤ 1 := by
  have s := sat h x (lift c) (by rw [Mq_base, base_lift]; exact hx)
  have b1 : Q X (lift c) u ≤ 1 := by
    rw [Q_symm h.1 h.2.1]
    exact le_one h (ne_mate_of_bm (by rw [base_lift]; exact hu))
  have b2 : Q X (mate (lift c)) u ≤ 1 := by
    rw [Q_symm h.1 h.2.1]
    exact le_one h (ne_mate_of_bm (by rw [base_mate, base_lift]; exact hu))
  have p1 := Nat.mul_le_mul_left (Q X x (lift c)) b1
  have p2 := Nat.mul_le_mul_left (Q X x (mate (lift c))) b2
  unfold Tc
  omega

/-- Step 4 (balanced triangles): if x ~ w, x ~ u and e(x), e(w), e(u) are pairwise disjoint,
    then w ~ u.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem tri (h : TwinQ X) {x w u : Fin 42} (hxw : Q X x w = 1) (hxu : Q X x u = 1)
    (m1 : Mq x w = 0) (m2 : Mq x u = 0) (m3 : Mq w u = 0) : Q X w u = 1 := by
  have hne : x ≠ u := fun e => by
    rw [e, Mq_base, bm_diag] at m2
    exact absurd m2 (by decide)
  have hU := quotient_U h.1 h.2.1 x u
  rw [if_neg hne, hxu, m2, sq_sum] at hU
  have h1 : Q X (mate x) u = 0 := by
    have s := sat h u x (by rw [Mq_comm]; exact m2)
    rw [Q_symm h.1 h.2.1 u x, hxu] at s
    rw [Q_symm h.1 h.2.1]
    omega
  have h2 : Q X x (mate u) = 0 := by
    have s := sat h x u m2
    omega
  have hb : ∀ c, Tc X x u c ≤ triB (base x) (base u) c := by
    intro c
    unfold triB
    if hc : bm (base x) c = 0 ∧ bm (base u) c = 0 then
      rw [if_pos hc]
      exact Tc_le h c hc.1 hc.2
    else
      rw [if_neg hc]
      have hor : bm (base x) c ≠ 0 ∨ bm (base u) c ≠ 0 :=
        if ha : bm (base x) c = 0 then Or.inr (fun hb => hc ⟨ha, hb⟩) else Or.inl ha
      exact Nat.le_of_eq (Tc_zero h h1 h2 c hor)
  have h3 : sumFin (triB (base x) (base u)) = 3 := triB_sum _ _ (by rw [← Mq_base]; exact m2)
  have he := eq_of_sum_le hb (by omega) (base w)
  have c1 : bm (base x) (base w) = 0 := by rw [← Mq_base]; exact m1
  have c2 : bm (base u) (base w) = 0 := by rw [← Mq_base, Mq_comm]; exact m3
  unfold triB at he
  rw [if_pos ⟨c1, c2⟩] at he
  have s := sat h x w m1
  rw [Tc_eq x u (base w) w rfl hxw (by omega)] at he
  exact he

/-- Complementary edge-pairs c, d inside the common complement of e(x), e(y) give equal
    contributions to (Q²)(x, y) (one direction).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem pair_imp (h : TwinQ X) {x y : Fin 42} {c d : Fin 21} (hxc : bm (base x) c = 0)
    (hyc : bm (base y) c = 0) (hxd : bm (base x) d = 0) (hyd : bm (base y) d = 0)
    (hcd : bm c d = 0) : Tc X x y c = 1 → Tc X x y d = 1 := by
  intro hT1
  obtain ⟨wc, bwc, qwc, qwc'⟩ := pick h x c hxc
  obtain ⟨wd, bwd, qwd, qwd'⟩ := pick h x d hxd
  obtain ⟨uc, buc, quc, quc'⟩ := pick h y c hyc
  obtain ⟨ud, bud, qud, _⟩ := pick h y d hyd
  rw [Tc_eq x y c wc bwc qwc qwc'] at hT1
  rw [Tc_eq x y d wd bwd qwd qwd']
  have symm := Q_symm h.1 h.2.1
  have tw : Q X wc wd = 1 := tri h qwc qwd (by rw [Mq_base, bwc]; exact hxc)
    (by rw [Mq_base, bwd]; exact hxd) (by rw [Mq_base, bwc, bwd]; exact hcd)
  have tu : Q X uc ud = 1 := tri h quc qud (by rw [Mq_base, buc]; exact hyc)
    (by rw [Mq_base, bud]; exact hyd) (by rw [Mq_base, buc, bud]; exact hcd)
  have ewc : wc = uc := by
    rcases same_base uc wc (by rw [buc, bwc]) with e | e
    · exact e
    · exfalso
      rw [e, symm] at hT1
      omega
  rw [ewc] at tw
  rcases same_base ud wd (by rw [bud, bwd]) with e | e
  · rw [e, symm]
    exact qud
  · exfalso
    have s := sat h uc ud (by rw [Mq_base, buc, bud]; exact hcd)
    rw [e] at tw
    omega

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem pair_eq (h : TwinQ X) {x y : Fin 42} {c d : Fin 21} (hxc : bm (base x) c = 0)
    (hyc : bm (base y) c = 0) (hxd : bm (base x) d = 0) (hyd : bm (base y) d = 0)
    (hcd : bm c d = 0) : Tc X x y c = Tc X x y d := by
  have a := Tc_le h c hxc hyc
  have b := Tc_le h d hxd hyd
  have i1 := pair_imp h hxc hyc hxd hyd hcd
  have i2 := pair_imp h hxd hyd hxc hyc (by rw [bm_comm]; exact hcd)
  if e : Tc X x y c = 1 then rw [e, i1 e]
  else if e' : Tc X x y d = 1 then exact absurd (i2 e') e
  else omega

/-- No flip-invariant Conway residual has all partner orbits equal to mates.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem no_twinQ (h : TwinQ X) : False := by
  obtain ⟨f01, f1520, f1619, f1718⟩ := bm_facts
  have b0 : base (lift 0) = 0 := base_lift 0
  have b1 : base (lift 1) = 1 := base_lift 1
  have m01 : Mq (lift 0) (lift 1) = 1 := by rw [Mq_base, b0, b1]; exact f01
  have hne : lift 0 ≠ lift 1 := fun e => absurd (lift_inj 0 1 e) (by decide)
  have hy : lift 1 ≠ mate (lift 0) := fun e => by
    have := congrArg base e
    rw [base_mate, b0, b1] at this
    exact absurd this (by decide)
  have q0 : Q X (lift 0) (lift 1) = 0 := zero_meet h hy (by rw [m01]; decide)
  have h1 : Q X (mate (lift 0)) (lift 1) = 0 :=
    zero_meet h (by rw [mate_mate]; exact fun e => hne e.symm) (by rw [Mq_mate_l, m01]; decide)
  have h2 : Q X (lift 0) (mate (lift 1)) = 0 :=
    zero_meet h (fun e => by
        have := congrArg base e
        rw [base_mate, base_mate, b0, b1] at this
        exact absurd this (by decide)) (by rw [Mq_mate_r, m01]; decide)
  have hU := quotient_U h.1 h.2.1 (lift 0) (lift 1)
  rw [if_neg hne, q0, m01, sq_sum] at hU
  have hz : ∀ c : Fin 21, c.val < 15 → Tc X (lift 0) (lift 1) c = 0 := fun c hc =>
    Tc_zero h h1 h2 c (by rw [b0, b1]; exact low_meet c hc)
  rw [sum21_tail _ hz] at hU
  have hp : ∀ c d : Fin 21, 15 ≤ c.val → 15 ≤ d.val → bm c d = 0 →
      Tc X (lift 0) (lift 1) c = Tc X (lift 0) (lift 1) d := by
    intro c d hc hd hcd
    have fc := high_free c hc
    have fd := high_free d hd
    rw [← b0, ← b1] at fc fd
    exact pair_eq h fc.1 fc.2 fd.1 fd.2 hcd
  have e1 := hp 15 20 (by decide) (by decide) f1520
  have e2 := hp 16 19 (by decide) (by decide) f1619
  have e3 := hp 17 18 (by decide) (by decide) f1718
  omega

/-- Graph form: no `flip84`-invariant Conway residual in which every rep o is adjacent to both
    far vertices of the twin orbit mate o (rep (mate o) = {p, twin q} for rep o = {p, q}).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem no_twin_residual (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z)
    (hP : ∀ o, X (rep o) (rep (mate o)) = 1 ∧ X (rep o) (flip84 (rep (mate o))) = 1) :
    False :=
  no_twinQ ⟨hX, hinv, fun o => by
    unfold Q
    rw [(hP o).1, (hP o).2]⟩

end twin

#print axioms mate_mate
#print axioms mate_ne
#print axioms base_mate
#print axioms base_lift
#print axioms lift_base
#print axioms lift_inj
#print axioms same_base
#print axioms sum42
#print axioms E_base
#print axioms mate_twin
#print axioms bm_diag
#print axioms wit_ok
#print axioms rowB_sum
#print axioms triB_sum
#print axioms low_meet
#print axioms high_free
#print axioms bm_facts
#print axioms bm_comm
#print axioms Mq_base
#print axioms E_mate
#print axioms Mq_mate_l
#print axioms Mq_mate_r
#print axioms Mq_comm
#print axioms ne_mate_of_bm
#print axioms eq_of_sum_le
#print axioms sum21_tail
#print axioms zero_meet
#print axioms le_one
#print axioms no_both
#print axioms sat
#print axioms pick
#print axioms sq_sum
#print axioms Tc_eq
#print axioms term_zero
#print axioms Tc_zero
#print axioms Tc_le
#print axioms tri
#print axioms pair_imp
#print axioms pair_eq
#print axioms no_twinQ
#print axioms no_twin_residual

end Z2TwinQuotient
end Matrix99

/-! ## Track F audit appendix (not part of the commit) -/
namespace Matrix99.Z2TwinQuotient
open Z2Block Z2Quotient
#check @no_twinQ
#check @no_twin_residual
#check @mate_twin
#check @sat
#check @tri
#print TwinQ
end Matrix99.Z2TwinQuotient
