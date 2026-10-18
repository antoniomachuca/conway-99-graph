/-
  Conway/Z2NoTwin.lean

  No flip84-invariant Conway residual has the twin property (docs/hZ2_twin.md §5).

  The argument runs in the even quotient `Q` of `Conway/Z2Quotient.lean` (42 orbits; the
  orbits 2c and 2c+1 lie over the same edge-pair c, and are mates).  For a twin residual:
  * `Q_mate`: Q o (mate o) = 2.
  * `sB_meet` (from (Ue) at an edge of e(o)): Q vanishes on the other orbits meeting e(o).
  * `Q_prod0` (from (U) at (o', mate o')): o has a neighbour in at most one of o', mate o'.
  * `sB_one` (from (Ue) at an edge v ∉ e(o)): over every edge-pair c disjoint from e(o),
    o has exactly one neighbour orbit `ch X o c`.  This is the step that needs k = 14: the
    4 edge-pairs through v disjoint from e(o) must carry the total 4.
  * `closure` (from (U) at (o, ch o c)): ch X o d = ch X (ch X o c) d for every d disjoint
    from e(o) and c (the 3 edge-pairs disjoint from both must all contribute).
  * `no_twin`: (U) at x0 = {0, 2}, y0 = {0, 4} (edge-pairs {E0,E1}, {E0,E2}) gives 3 common
    neighbours, all over the six edge-pairs inside E3..E6.  By `closure` the agreements
    over complementary edge-pairs ({3,4},{5,6}), ({3,5},{4,6}), ({3,6},{4,5}) are equal, so
    the count is even.  Contradiction.

  Consequences: `noTwin`, `noInvolution_iff_case10` (hZ2 iff cases 1 and 0 of
  `noInvolution_iff_three_cases` admit no residual), `twin_iff_noResidual`, and
  `noInvolution_of_cnf10` (hZ2 from the 16 level-2 CNFs of cases 1 and 0 alone).

  Status: every theorem is PROVED (choice-free); the exact axiom set (a subset of
  [propext, Quot.sound]) is in its docstring and in the `#print axioms` lines at the end.
  Imports `Conway/Z2Quotient.lean` (Track D, commit cb86f80) for Q, (U), (Ue) and the entry
  facts.  This does not refute case 1 or case 0, and it does not prove hZ2.
-/
import Conway.Z2Twin
import Conway.Z2Quotient

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_split sumFin_le
  sumFin_eq_zero_of)

namespace Z2NoTwin
open Z2Block Z2Quotient ConwayCNF

/-! ## The two orbits over an edge-pair -/

def lo (c : Fin 21) : Fin 42 := ⟨2 * c.val, by have := c.isLt; omega⟩
def hi (c : Fin 21) : Fin 42 := ⟨2 * c.val + 1, by have := c.isLt; omega⟩
def bs (o : Fin 42) : Fin 21 := ⟨o.val / 2, by have := o.isLt; omega⟩
def mt (o : Fin 42) : Fin 42 :=
  ⟨if o.val % 2 = 0 then o.val + 1 else o.val - 1, by have := o.isLt; split <;> omega⟩

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem lo_or_hi (o : Fin 42) :
    (o = lo (bs o) ∧ mt o = hi (bs o)) ∨ (o = hi (bs o) ∧ mt o = lo (bs o)) := by
  if h : o.val % 2 = 0 then
    left
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · show o.val = 2 * (o.val / 2)
      omega
    · show (if o.val % 2 = 0 then o.val + 1 else o.val - 1) = 2 * (o.val / 2) + 1
      rw [if_pos h]
      omega
  else
    right
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · show o.val = 2 * (o.val / 2) + 1
      omega
    · show (if o.val % 2 = 0 then o.val + 1 else o.val - 1) = 2 * (o.val / 2)
      rw [if_neg h]
      omega

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bs_lo (c : Fin 21) : bs (lo c) = c := Fin.ext (by show 2 * c.val / 2 = c.val; omega)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bs_hi (c : Fin 21) : bs (hi c) = c :=
  Fin.ext (by show (2 * c.val + 1) / 2 = c.val; omega)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem mt_lo (c : Fin 21) : mt (lo c) = hi c := by
  apply Fin.ext
  show (if 2 * c.val % 2 = 0 then 2 * c.val + 1 else 2 * c.val - 1) = 2 * c.val + 1
  rw [if_pos (by omega)]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem lo_ne_hi (c : Fin 21) : lo c ≠ hi c := fun e => by
  have h : 2 * c.val = 2 * c.val + 1 := congrArg Fin.val e
  omega

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bs_mt (o : Fin 42) : bs (mt o) = bs o := by
  rcases lo_or_hi o with ⟨_, h2⟩ | ⟨_, h2⟩
  · rw [h2, bs_hi]
  · rw [h2, bs_lo]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem mt_ne (o : Fin 42) : o ≠ mt o := fun e => by
  rcases lo_or_hi o with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact lo_ne_hi _ (h1.symm.trans (e.trans h2))
  · exact lo_ne_hi _ (h2.symm.trans (e.symm.trans h1))

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem lo_inj (c d : Fin 21) (h : lo c = lo d) : c = d := by
  rw [← bs_lo c, h, bs_lo]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem hi_inj (c d : Fin 21) (h : hi c = hi d) : c = d := by
  rw [← bs_hi c, h, bs_hi]

/-- A sum over the 42 orbits, grouped by edge-pair.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum42 (f : Fin 42 → Nat) :
    sumFin f = sumFin (fun c : Fin 21 => f (lo c) + f (hi c)) := by
  have hl := sumFin_reindex_support lo lo_inj (fun o => if o.val % 2 = 0 then f o else 0) (by
    intro v hv
    show (if v.val % 2 = 0 then f v else 0) = 0
    if h : v.val % 2 = 0 then
      exact absurd (Fin.ext (by show 2 * (v.val / 2) = v.val; omega) : lo (bs v) = v) (hv (bs v))
    else
      rw [if_neg h])
  have hh := sumFin_reindex_support hi hi_inj (fun o => if ¬ o.val % 2 = 0 then f o else 0) (by
    intro v hv
    show (if ¬ v.val % 2 = 0 then f v else 0) = 0
    if h : v.val % 2 = 0 then
      rw [if_neg (fun hn => hn h)]
    else
      exact absurd (Fin.ext (by show 2 * (v.val / 2) + 1 = v.val; omega) : hi (bs v) = v)
        (hv (bs v)))
  have e1 : (sumFin fun c => if (lo c).val % 2 = 0 then f (lo c) else 0) =
      sumFin fun c => f (lo c) :=
    sumFin_congr (fun c => if_pos (show (lo c).val % 2 = 0 by show 2 * c.val % 2 = 0; omega))
  have e2 : (sumFin fun c => if ¬ (hi c).val % 2 = 0 then f (hi c) else 0) =
      sumFin fun c => f (hi c) :=
    sumFin_congr (fun c => if_pos (show ¬ (hi c).val % 2 = 0 by
      show ¬ (2 * c.val + 1) % 2 = 0; omega))
  rw [sumFin_add, sumFin_split f (fun o => o.val % 2 = 0), ← hl, ← hh, e1, e2]

/-- Splitting off one term.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_at {n : Nat} (f : Fin n → Nat) (d : Fin n) :
    sumFin f = f d + sumFin (fun b => if b = d then 0 else f b) := by
  have hs := sumFin_split f (fun b => b = d)
  have h1 : sumFin (fun b => if b = d then f b else 0) = f d := sumFin_eq_single d f
  rw [h1] at hs
  rw [hs]
  congr 1
  apply sumFin_congr
  intro b
  if h : b = d then
    rw [if_neg (fun hn => hn h), if_pos h]
  else
    rw [if_pos h, if_neg h]

/-! ## The 21 edge-pairs: literal tables, checked against `E` and `Mq` -/

def e1t : List Nat := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5]
def e2t : List Nat := [1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 3, 4, 5, 6, 4, 5, 6, 5, 6, 6]

def e1 (c : Fin 21) : Fin 7 := ⟨e1t.getD c.val 0 % 7, Nat.mod_lt _ (by decide)⟩
def e2 (c : Fin 21) : Fin 7 := ⟨e2t.getD c.val 0 % 7, Nat.mod_lt _ (by decide)⟩

/-- The matching edge v is one of the two edges of the edge-pair c. -/
def inB (v : Fin 7) (c : Fin 21) : Bool := v.val == (e1 c).val || v.val == (e2 c).val

def ib (v : Fin 7) (c : Fin 21) : Nat := if inB v c = true then 1 else 0

/-- The edge-pairs c and d share an edge. -/
def meetB (c d : Fin 21) : Bool := inB (e1 c) d || inB (e2 c) d

/-- A common edge of c and d (when they meet). -/
def me (c d : Fin 21) : Fin 7 := if inB (e1 c) d = true then e1 c else e2 c

def indA (v : Fin 7) (d c : Fin 21) : Nat := if (inB v c && !meetB c d) = true then 1 else 0

def indC (c0 c b : Fin 21) : Nat := if (!meetB b c0 && !meetB b c) = true then 1 else 0

def baseCheck (c : Fin 21) : Bool :=
  meetB c c && inB (e1 c) c &&
    (List.finRange 7).all (fun v => E v (lo c) == ib v c && E v (hi c) == ib v c)

/-- The edge table agrees with `E` on both orbits over each edge-pair.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem base_check : (List.finRange 21).all baseCheck = true := by decide +kernel

def pairCheck (c d : Fin 21) : Bool :=
  (!meetB c d || (inB (me c d) c && inB (me c d) d)) &&
    (meetB c d || (sumFin (indA (e1 c) d) == 4 && sumFin (indC d c) == 3))

/-- For meeting c, d: `me c d` is a common edge.  For disjoint c, d: 4 edge-pairs through
    e1 c avoid d, and 3 edge-pairs avoid both c and d.
    PROVED (choice-free), axioms [propext]. -/
theorem pair_check :
    (List.finRange 21).all (fun c => (List.finRange 21).all (pairCheck c)) = true := by
  decide +kernel

def mateCheck (o : Fin 42) : Bool :=
  inOrb (rep (mt o)) (twinPair (rep o)) && Mq o (mt o) == 2 &&
    (List.finRange 42).all (fun o' => meetB (bs o') (bs o) || Mq o o' == 0)

/-- The orbit 2c+1 (resp. 2c) is the twin orbit of 2c (resp. 2c+1); `Mq` is 2 on mates
    and 0 on disjoint edge-pairs.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem mate_check : (List.finRange 42).all mateCheck = true := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem baseCheck_of (c : Fin 21) :
    (meetB c c = true ∧ inB (e1 c) c = true) ∧
      (List.finRange 7).all (fun v => E v (lo c) == ib v c && E v (hi c) == ib v c) = true := by
  have h : baseCheck c = true := all_of_mem base_check (List.mem_finRange c)
  unfold baseCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact h

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem meet_self (c : Fin 21) : meetB c c = true := (baseCheck_of c).1.1

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem e1_in (c : Fin 21) : inB (e1 c) c = true := (baseCheck_of c).1.2

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem E_lohi (v : Fin 7) (c : Fin 21) : E v (lo c) = ib v c ∧ E v (hi c) = ib v c := by
  have h := all_of_mem (baseCheck_of c).2 (List.mem_finRange v)
  rw [Bool.and_eq_true] at h
  exact ⟨beq_iff_eq.mp h.1, beq_iff_eq.mp h.2⟩

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem E_bs (v : Fin 7) (o : Fin 42) : E v o = ib v (bs o) := by
  rcases lo_or_hi o with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [show E v o = E v (lo (bs o)) from congrArg (E v) h1]
    exact (E_lohi v (bs o)).1
  · rw [show E v o = E v (hi (bs o)) from congrArg (E v) h1]
    exact (E_lohi v (bs o)).2

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pairCheck_of (c d : Fin 21) :
    (!meetB c d || (inB (me c d) c && inB (me c d) d)) = true ∧
      (meetB c d || (sumFin (indA (e1 c) d) == 4 && sumFin (indC d c) == 3)) = true := by
  have h0 := all_of_mem (p := fun c => (List.finRange 21).all (pairCheck c)) pair_check
    (List.mem_finRange c)
  have h : pairCheck c d = true := all_of_mem (p := pairCheck c) h0 (List.mem_finRange d)
  unfold pairCheck at h
  rw [Bool.and_eq_true] at h
  exact h

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem me_spec {c d : Fin 21} (h : meetB c d = true) :
    inB (me c d) c = true ∧ inB (me c d) d = true := by
  have h1 := (pairCheck_of c d).1
  rw [h] at h1
  rw [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  exact h1

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cnt_spec {c d : Fin 21} (h : meetB c d = false) :
    sumFin (indA (e1 c) d) = 4 ∧ sumFin (indC d c) = 3 := by
  have h1 := (pairCheck_of c d).2
  rw [h, Bool.false_or, Bool.and_eq_true] at h1
  exact ⟨beq_iff_eq.mp h1.1, beq_iff_eq.mp h1.2⟩

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem mateCheck_of (o : Fin 42) :
    (inOrb (rep (mt o)) (twinPair (rep o)) = true ∧ Mq o (mt o) = 2) ∧
      ∀ o', meetB (bs o') (bs o) = false → Mq o o' = 0 := by
  have h : mateCheck o = true := all_of_mem mate_check (List.mem_finRange o)
  unfold mateCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨⟨h.1.1, beq_iff_eq.mp h.1.2⟩, fun o' ho' => ?_⟩
  have h2 := all_of_mem h.2 (List.mem_finRange o')
  rw [ho', Bool.false_or] at h2
  exact beq_iff_eq.mp h2

/-- PROVED (choice-free), axioms [propext]. -/
theorem meet_false_e1 {c d : Fin 21} (h : meetB c d = false) : inB (e1 c) d = false := by
  unfold meetB at h
  cases h1 : inB (e1 c) d
  · rfl
  · rw [h1, Bool.true_or] at h
    exact h

/-- PROVED (choice-free), no axioms. -/
theorem ff : ¬ (false = true) := by decide

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ne_of_meet_false {c d : Fin 21} (h : meetB c d = false) : c ≠ d := fun e => by
  rw [e, meet_self] at h
  exact Bool.noConfusion h

/-! ## Rows of the quotient of a twin residual -/

section rows
variable {X : Matrix 84 84}

/-- A twin residual has Q o (mate o) = 2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Q_mate (hT : Twin X) (o : Fin 42) : Q X o (mt o) = 2 := by
  have hm := inOrb_spec (mateCheck_of o).1.1
  have ht := hT (rep o)
  unfold Q
  rcases hm with e | e
  · rw [e, ht.1, ht.2]
  · rw [e, flip84_invol, ht.1, ht.2]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Q_le1 (hC : FlipConway X) (hT : Twin X) {o o' : Fin 42} (h : o' ≠ mt o) :
    Q X o o' ≤ 1 := by
  obtain ⟨w, _, hu⟩ := Q_two_unique hC.1 hC.2 o
  have hw := hu (mt o) (Q_mate hT o)
  have h2 := Q_le_two hC.1 o o'
  have : Q X o o' ≠ 2 := fun e => h ((hu o' e).trans hw.symm)
  omega

/-- (U) at (o', mate o'): no orbit has neighbours in both o' and mate o'.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Q_prod0 (hC : FlipConway X) (hT : Twin X) (o o' : Fin 42) :
    Q X o o' * Q X o (mt o') = 0 := by
  have hU := quotient_U hC.1 hC.2 o' (mt o')
  rw [if_neg (mt_ne o'), Q_mate hT o', (mateCheck_of o').1.2] at hU
  have h0 : sumFin (fun w => Q X o' w * Q X w (mt o')) = 0 := by omega
  have h := sumFin_eq_zero_of h0 o
  rwa [Q_symm hC.1 hC.2 o' o] at h

/-- Number of neighbours of rep o over the edge-pair c. -/
def sB (X : Matrix 84 84) (o : Fin 42) (c : Fin 21) : Nat := Q X o (lo c) + Q X o (hi c)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_own (hC : FlipConway X) (hT : Twin X) (o : Fin 42) : sB X o (bs o) = 2 := by
  unfold sB
  rcases lo_or_hi o with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, Q_diag hC.1 hC.2, Q_mate hT]
  · rw [← h1, ← h2, Q_diag hC.1 hC.2, Q_mate hT]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_le1 (hC : FlipConway X) (hT : Twin X) {o : Fin 42} {c : Fin 21} (hc : c ≠ bs o) :
    sB X o c ≤ 1 := by
  have hl : lo c ≠ mt o := fun e => hc (by rw [← bs_lo c, e, bs_mt])
  have hh : hi c ≠ mt o := fun e => hc (by rw [← bs_hi c, e, bs_mt])
  have h1 := Q_le1 hC hT hl
  have h2 := Q_le1 hC hT hh
  have hp := Q_prod0 hC hT o (lo c)
  rw [mt_lo] at hp
  unfold sB
  rcases Nat.mul_eq_zero.mp hp with e | e <;> omega

/-- (Ue) grouped by edge-pair.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Ue_base (hC : FlipConway X) (o : Fin 42) (v : Fin 7) :
    sumFin (fun c => ib v c * sB X o c) + 2 * ib v (bs o) = 4 := by
  have h := quotient_Ue hC.1 o v
  rw [sum42, E_bs] at h
  have e : sumFin (fun c => ib v c * sB X o c) =
      sumFin (fun c => E v (lo c) * Q X o (lo c) + E v (hi c) * Q X o (hi c)) := by
    apply sumFin_congr
    intro c
    show ib v c * (Q X o (lo c) + Q X o (hi c)) =
      E v (lo c) * Q X o (lo c) + E v (hi c) * Q X o (hi c)
    rw [(E_lohi v c).1, (E_lohi v c).2, Nat.mul_add]
  omega

/-- Step 1: Q vanishes on the edge-pairs ≠ e(o) that meet e(o).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_meet (hC : FlipConway X) (hT : Twin X) {o : Fin 42} {c : Fin 21} (hc : c ≠ bs o)
    (hm : meetB c (bs o) = true) : sB X o c = 0 := by
  have hv := me_spec hm
  have hU := Ue_base hC o (me c (bs o))
  have hib1 : ib (me c (bs o)) (bs o) = 1 := if_pos hv.2
  have hib2 : ib (me c (bs o)) c = 1 := if_pos hv.1
  rw [hib1] at hU
  have h2 := two_le_sum (fun c' => ib (me c (bs o)) c' * sB X o c') c (bs o) hc
  rw [hib1, hib2, sB_own hC hT] at h2
  omega

/-- Step 2 (needs k = 14): exactly one neighbour orbit over each edge-pair disjoint from
    e(o).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_one (hC : FlipConway X) (hT : Twin X) {o : Fin 42} {c : Fin 21}
    (hd : meetB c (bs o) = false) : sB X o c = 1 := by
  have hne := ne_of_meet_false hd
  have hvo := meet_false_e1 hd
  have hU := Ue_base hC o (e1 c)
  rw [show ib (e1 c) (bs o) = 0 from if_neg (by rw [hvo]; exact ff)] at hU
  have hle : sumFin (fun c' => ib (e1 c) c' * sB X o c') ≤
      sumFin (fun c' => (if c' = c then sB X o c else 0) +
        (if c' = c then 0 else indA (e1 c) (bs o) c')) := by
    apply sumFin_le
    intro c'
    if h : c' = c then
      rw [if_pos h, if_pos h, h, Nat.add_zero]
      unfold ib
      split <;> omega
    else
      rw [if_neg h, if_neg h, Nat.zero_add]
      unfold ib indA
      cases hi : inB (e1 c) c'
      · rw [if_neg ff, Nat.zero_mul]
        exact Nat.zero_le _
      · rw [if_pos rfl, Nat.one_mul]
        have hne' : c' ≠ bs o := fun e => by
          rw [e, hvo] at hi
          exact Bool.noConfusion hi
        cases hm : meetB c' (bs o)
        · rw [Bool.not_false, Bool.true_and, if_pos rfl]
          exact sB_le1 hC hT hne'
        · rw [sB_meet hC hT hne' hm]
          exact Nat.zero_le _
  have hs1 : sumFin (fun c' => if c' = c then sB X o c else 0) = sB X o c :=
    sumFin_eq_single c (fun _ => sB X o c)
  have hA := (cnt_spec hd).1
  rw [sum_at (indA (e1 c) (bs o)) c] at hA
  have hAc : indA (e1 c) (bs o) c = 1 := by
    unfold indA
    rw [e1_in, hd]
    rfl
  rw [sumFin_add, hs1] at hle
  have := sB_le1 hC hT hne
  omega

/-- The neighbour orbit of o over c. -/
def ch (X : Matrix 84 84) (o : Fin 42) (c : Fin 21) : Fin 42 :=
  if Q X o (lo c) = 1 then lo c else hi c

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ch_spec {o : Fin 42} {c : Fin 21} (h : sB X o c = 1) :
    (Q X o (lo c) = 1 ∧ Q X o (hi c) = 0 ∧ ch X o c = lo c) ∨
      (Q X o (lo c) = 0 ∧ Q X o (hi c) = 1 ∧ ch X o c = hi c) := by
  unfold sB at h
  unfold ch
  if e : Q X o (lo c) = 1 then
    exact Or.inl ⟨e, by omega, if_pos e⟩
  else
    exact Or.inr ⟨by omega, by omega, if_neg e⟩

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Q_ch {o : Fin 42} {c : Fin 21} (h : sB X o c = 1) : Q X o (ch X o c) = 1 := by
  rcases ch_spec h with ⟨h1, _, h3⟩ | ⟨_, h2, h3⟩
  · rw [h3, h1]
  · rw [h3, h2]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bs_ch (o : Fin 42) (c : Fin 21) : bs (ch X o c) = c := by
  unfold ch
  split
  · exact bs_lo c
  · exact bs_hi c

/-! ## Common neighbours, grouped by edge-pair -/

def tT (X : Matrix 84 84) (o o' : Fin 42) (b : Fin 21) : Nat :=
  Q X o (lo b) * Q X o' (lo b) + Q X o (hi b) * Q X o' (hi b)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_tT (hC : FlipConway X) (o o' : Fin 42) :
    sumFin (fun w => Q X o w * Q X w o') = sumFin (tT X o o') := by
  rw [sum42]
  apply sumFin_congr
  intro b
  show Q X o (lo b) * Q X (lo b) o' + Q X o (hi b) * Q X (hi b) o' = tT X o o' b
  rw [Q_symm hC.1 hC.2 (lo b) o', Q_symm hC.1 hC.2 (hi b) o']
  rfl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tT_comm (o o' : Fin 42) (b : Fin 21) : tT X o o' b = tT X o' o b := by
  unfold tT
  rw [Nat.mul_comm (Q X o (lo b)), Nat.mul_comm (Q X o (hi b))]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tT_zero {o o' : Fin 42} {b : Fin 21} (h : sB X o b = 0) : tT X o o' b = 0 := by
  unfold sB at h
  unfold tT
  rw [show Q X o (lo b) = 0 by omega, show Q X o (hi b) = 0 by omega, Nat.zero_mul,
    Nat.zero_mul]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tT_own (hC : FlipConway X) (hT : Twin X) {o o' : Fin 42} (h : Q X o o' = 1) :
    tT X o o' (bs o') = 0 := by
  have hp := Q_prod0 hC hT o o'
  rw [h, Nat.one_mul] at hp
  have hd := Q_diag hC.1 hC.2 o'
  unfold tT
  rcases lo_or_hi o' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, hd, hp, Nat.mul_zero, Nat.zero_mul]
  · rw [← h1, ← h2, hd, hp, Nat.mul_zero, Nat.zero_mul]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tT_le (hC : FlipConway X) (hT : Twin X) {o o' : Fin 42} {b : Fin 21}
    (h1 : sB X o b = 1) (hb : b ≠ bs o') : tT X o o' b ≤ 1 := by
  have hl := Q_le1 hC hT (o := o') (o' := lo b) (fun e => hb (by rw [← bs_lo b, e, bs_mt]))
  have hh := Q_le1 hC hT (o := o') (o' := hi b) (fun e => hb (by rw [← bs_hi b, e, bs_mt]))
  unfold sB at h1
  unfold tT
  if e1 : Q X o (lo b) = 0 then
    rw [e1, show Q X o (hi b) = 1 by omega]
    omega
  else
    rw [show Q X o (lo b) = 1 by omega, show Q X o (hi b) = 0 by omega]
    omega

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tT_agree {o o' : Fin 42} {b : Fin 21} (h1 : sB X o b = 1) (h2 : sB X o' b = 1) :
    tT X o o' b = if ch X o b = ch X o' b then 1 else 0 := by
  unfold tT
  rcases ch_spec h1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases ch_spec h2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> rw [a1, a2, a3, b1, b2, b3]
  · rw [if_pos rfl] <;> omega
  · rw [if_neg (lo_ne_hi b)] <;> omega
  · rw [if_neg (fun e => lo_ne_hi b e.symm)] <;> omega
  · rw [if_pos rfl] <;> omega

/-- Step 3: if o ~ o' := ch o c, then o and o' choose the same orbit over every edge-pair
    disjoint from e(o) and c.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem closure (hC : FlipConway X) (hT : Twin X) (o : Fin 42) (c d : Fin 21)
    (hc : meetB c (bs o) = false) (hd : meetB d (bs o) = false) (hdc : meetB d c = false) :
    ch X o d = ch X (ch X o c) d := by
  have hq : Q X o (ch X o c) = 1 := Q_ch (sB_one hC hT hc)
  have hbs : bs (ch X o c) = c := bs_ch o c
  generalize ch X o c = o' at hq hbs ⊢
  have hne : o ≠ o' := fun e => by
    rw [← e] at hbs
    rw [← hbs, meet_self] at hc
    exact Bool.noConfusion hc
  have hU := quotient_U hC.1 hC.2 o o'
  rw [if_neg hne, hq, (mateCheck_of o).2 o' (by rw [hbs]; exact hc), sum_tT hC] at hU
  have hq' : Q X o' o = 1 := by rw [Q_symm hC.1 hC.2]; exact hq
  have hle : sumFin (tT X o o') ≤
      sumFin (fun b => (if b = d then tT X o o' d else 0) +
        (if b = d then 0 else indC (bs o) c b)) := by
    apply sumFin_le
    intro b
    if hb : b = d then
      rw [if_pos hb, if_pos hb, hb]
      omega
    else
      rw [if_neg hb, if_neg hb, Nat.zero_add]
      unfold indC
      cases h0 : meetB b (bs o)
      · cases h1 : meetB b c
        · rw [Bool.not_false, Bool.true_and, if_pos rfl]
          exact tT_le hC hT (sB_one hC hT h0) (by rw [hbs]; exact ne_of_meet_false h1)
        · if hbc : b = c then
            rw [hbc, ← hbs, tT_own hC hT hq]
            exact Nat.zero_le _
          else
            rw [tT_comm, tT_zero (sB_meet hC hT (by rw [hbs]; exact hbc)
              (by rw [hbs]; exact h1))]
            exact Nat.zero_le _
      · if hb0 : b = bs o then
          rw [hb0, tT_comm, tT_own hC hT hq']
          exact Nat.zero_le _
        else
          rw [tT_zero (sB_meet hC hT hb0 h0)]
          exact Nat.zero_le _
  have hs1 : sumFin (fun b => if b = d then tT X o o' d else 0) = tT X o o' d :=
    sumFin_eq_single d (fun _ => tT X o o' d)
  have hC3 := (cnt_spec hc).2
  rw [sum_at (indC (bs o) c) d] at hC3
  have hCd : indC (bs o) c d = 1 := by
    unfold indC
    rw [hd, hdc]
    rfl
  rw [sumFin_add, hs1] at hle
  have ht : 1 ≤ tT X o o' d := by omega
  have hd' : meetB d (bs o') = false := by rw [hbs]; exact hdc
  rw [tT_agree (sB_one hC hT hd) (sB_one hC hT hd')] at ht
  if e : ch X o d = ch X o' d then
    exact e
  else
    rw [if_neg e] at ht
    exact absurd ht (by decide)

end rows

/-! ## The contradiction at x0 = {0, 2}, y0 = {0, 4} -/

def x0 : Fin 42 := ⟨0, by decide⟩
def y0 : Fin 42 := ⟨2, by decide⟩

/-- The six edge-pairs inside E3..E6, disjoint from both e(x0) and e(y0). -/
def D6 (b : Fin 21) : Bool := !meetB b (bs x0) && !meetB b (bs y0)

def G (X : Matrix 84 84) (b : Fin 21) : Nat :=
  if D6 b = true then (if ch X x0 b = ch X y0 b then 1 else 0) else 0

/-- PROVED (choice-free), axioms [propext]. -/
theorem sum21 (f : Fin 21 → Nat) :
    sumFin f = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
      (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 +
      (f 20 + 0)))))))))))))))))))) := rfl

section final
variable {X : Matrix 84 84}

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tT_G (hC : FlipConway X) (hT : Twin X) (b : Fin 21) : tT X x0 y0 b = G X b := by
  unfold G D6
  cases h0 : meetB b (bs x0)
  · cases h1 : meetB b (bs y0)
    · rw [Bool.not_false, Bool.true_and, if_pos rfl]
      exact tT_agree (sB_one hC hT h0) (sB_one hC hT h1)
    · rw [Bool.not_true, Bool.and_false, if_neg ff]
      if hb : b = bs y0 then
        rw [hb]
        exact tT_zero (sB_meet hC hT (by decide) (by decide))
      else
        rw [tT_comm]
        exact tT_zero (sB_meet hC hT hb h1)
  · rw [Bool.not_true, Bool.false_and, if_neg ff]
    if hb : b = bs x0 then
      rw [hb, tT_comm]
      exact tT_zero (sB_meet hC hT (by decide) (by decide))
    else
      exact tT_zero (sB_meet hC hT hb h0)

/-- Agreement over complementary edge-pairs.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem G_pair (hC : FlipConway X) (hT : Twin X) (z w : Fin 21) (hz : D6 z = true)
    (hw : D6 w = true) (hz0 : meetB z (bs x0) = false) (hz1 : meetB z (bs y0) = false)
    (hw0 : meetB w (bs x0) = false) (hw1 : meetB w (bs y0) = false)
    (hwz : meetB w z = false) (hzw : meetB z w = false) : G X z = G X w := by
  have c1 := closure hC hT x0 z w hz0 hw0 hwz
  have c2 := closure hC hT y0 z w hz1 hw1 hwz
  have c3 := closure hC hT x0 w z hw0 hz0 hzw
  have c4 := closure hC hT y0 w z hw1 hz1 hzw
  have hiff : ch X x0 z = ch X y0 z ↔ ch X x0 w = ch X y0 w :=
    ⟨fun e => by rw [c1, c2, e], fun e => by rw [c3, c4, e]⟩
  unfold G
  rw [if_pos hz, if_pos hw]
  if e : ch X x0 z = ch X y0 z then
    rw [if_pos e, if_pos (hiff.mp e)]
  else
    rw [if_neg e, if_neg (fun e' => e (hiff.mpr e'))]

/-- No flip84-invariant Conway residual is twin.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem no_twin (hC : FlipConway X) (hT : Twin X) : False := by
  have hxy : Q X x0 y0 = 0 := by
    have h := sB_meet hC hT (o := x0) (c := bs y0) (by decide) (by decide)
    unfold sB at h
    rw [show lo (bs y0) = y0 by decide] at h
    omega
  have hU := quotient_U hC.1 hC.2 x0 y0
  rw [if_neg (show x0 ≠ y0 by decide), hxy, show Mq x0 y0 = 1 by decide +kernel, sum_tT hC,
    sumFin_congr (tT_G hC hT), sum21] at hU
  have hz : ∀ b : Fin 21, D6 b = false → G X b = 0 := fun b h => by
    unfold G
    rw [h]
    rfl
  rw [hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide),
    hz 4 (by decide), hz 5 (by decide), hz 6 (by decide), hz 7 (by decide), hz 8 (by decide),
    hz 9 (by decide), hz 10 (by decide), hz 11 (by decide), hz 12 (by decide),
    hz 13 (by decide), hz 14 (by decide)] at hU
  have p1 := G_pair hC hT 15 20 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have p2 := G_pair hC hT 16 19 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have p3 := G_pair hC hT 17 18 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  omega

end final

/-! ## Consequences -/

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noTwin : ¬ ∃ X : Matrix 84 84, FlipConway X ∧ Twin X :=
  fun ⟨_, hC, hT⟩ => no_twin hC hT

/-- "Every star map is the twin in every residual" holds only vacuously: it is equivalent to
    the nonexistence of a flip-invariant Conway residual, i.e. to hZ2 in block form.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twin_iff_noResidual :
    (∀ X : Matrix 84 84, FlipConway X → Twin X) ↔ ¬ ∃ X : Matrix 84 84, FlipConway X :=
  ⟨fun h ⟨X, hC⟩ => no_twin hC (h X hC), fun h X hC => absurd ⟨X, hC⟩ h⟩

/-- hZ2 holds iff cases 1 and 0 of `noInvolution_iff_three_cases` admit no residual.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_iff_case10 :
    (¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.Bijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)) ↔
    ((¬ ∃ X, FlipConway X ∧ PartnerAt X cn1) ∧ (¬ ∃ X, FlipConway X ∧ PartnerAt X cn0)) := by
  rw [noInvolution_iff_twin_split]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, noTwin⟩⟩

/-- hZ2 from refutations of the 16 level-2 subcase CNFs of cases 1 and 0 alone; `cnfZ2T` and
    the 7 case-2 subcases are not needed.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_cnf10
    (h : ∀ c ∈ subcases10, ¬ Satisfiable (cnfZ2b c.1 c.2.1 c.2.2).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.Bijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  apply noInvolution_iff_case10.mpr
  refine ⟨fun ⟨X, hC, hP⟩ => ?_, fun ⟨X, hC, hP⟩ => ?_⟩
  · obtain ⟨X', hC', hP', s, hs, hq⟩ := level2 cn1 y1c1 reps1 tab1 l2_check1 hC hP
    exact h (cn1, y1c1, s) (by
      unfold subcases10
      exact List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
      (cnfZ2b_sound _ _ _ X' hC' hP' hq)
  · obtain ⟨X', hC', hP', s, hs, hq⟩ := level2 cn0 y1c0 reps0 tab0 l2_check0 hC hP
    exact h (cn0, y1c0, s) (by
      unfold subcases10
      exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
      (cnfZ2b_sound _ _ _ X' hC' hP' hq)

#print axioms lo_or_hi
#print axioms bs_lo
#print axioms bs_hi
#print axioms mt_lo
#print axioms lo_ne_hi
#print axioms bs_mt
#print axioms mt_ne
#print axioms lo_inj
#print axioms hi_inj
#print axioms sum42
#print axioms sum_at
#print axioms base_check
#print axioms pair_check
#print axioms mate_check
#print axioms baseCheck_of
#print axioms meet_self
#print axioms e1_in
#print axioms E_lohi
#print axioms E_bs
#print axioms pairCheck_of
#print axioms me_spec
#print axioms cnt_spec
#print axioms mateCheck_of
#print axioms meet_false_e1
#print axioms ff
#print axioms ne_of_meet_false
#print axioms Q_mate
#print axioms Q_le1
#print axioms Q_prod0
#print axioms sB_own
#print axioms sB_le1
#print axioms Ue_base
#print axioms sB_meet
#print axioms sB_one
#print axioms ch_spec
#print axioms Q_ch
#print axioms bs_ch
#print axioms sum_tT
#print axioms tT_comm
#print axioms tT_zero
#print axioms tT_own
#print axioms tT_le
#print axioms tT_agree
#print axioms closure
#print axioms sum21
#print axioms tT_G
#print axioms G_pair
#print axioms no_twin
#print axioms noTwin
#print axioms twin_iff_noResidual
#print axioms noInvolution_iff_case10
#print axioms noInvolution_of_cnf10

end Z2NoTwin
end Matrix99

/-! ## Track F audit appendix (not part of the commit) -/
namespace Matrix99.Z2NoTwin
open Z2Block Z2Quotient
#check @no_twin
#check @noTwin
#check @twin_iff_noResidual
#check @noInvolution_iff_case10
#check @noInvolution_of_cnf10
#check @closure
#check @sB_one
#check @Q_mate
#print Twin
-- edge pairs, orbits over them, and the D6 / complementary pairs used in no_twin
#eval (List.finRange 21).map fun c => (c.val, (e1 c).val, (e2 c).val, nePair (rep (lo c)), nePair (rep (hi c)))
#eval (x0.val, y0.val, nePair (rep x0), nePair (rep y0), (bs x0).val, (bs y0).val)
#eval (List.finRange 21).filter (fun b => D6 b) |>.map fun b => (b.val, (e1 b).val, (e2 b).val)
#eval (List.finRange 42).all fun o => inOrb (rep (mt o)) (twinPair (rep o))
end Matrix99.Z2NoTwin
