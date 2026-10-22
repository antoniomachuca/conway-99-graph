/-
  Conway/Z2TwoTwin.lean

  No flip84-invariant Conway residual has two quotient-twin matching edges
  (docs/hz2_paths/10_twin_count.md, "Hand proof of the q2 case").

  Edge i is quotient-twin when Q o (mate o) = 2 for the 12 orbits o over edge-pairs through i
  (`K2 X c` for every edge-pair c through i).  By 09_twin_edges.md Step 1 this is the twin
  property of the edge.  The argument uses only the even quotient: `Q_two_unique`,
  `quotient_U` and `quotient_Ue` of Conway/Z2Quotient.lean.

  * F1 `sB_meetg`, F2 `sB_le1g`: the twin-free versions of `Z2NoTwin.sB_meet`, `sB_le1`, with
    the hypothesis Q o (mate o) = 2 (resp. `K2 X c`) only where it is used.
  * F3 `sB_oneG` (uses k = 14): if every edge-pair through e1 c is kind 2 and c is disjoint
    from e(o), then o has exactly one neighbour orbit over c.
  * F4 `agree`: for x over {0, a}, y = ch x {1, b} and w over an edge-pair inside
    {2..6} \ {a, b}: w ~ x iff w ~ y.  From (U) at (x, y) and at (x̄, ȳ).
  * F6 `no_two_twin`: (U) at (x, x̄') and at (x̄, x') for x over {0,2}, x' over {0,3} give
    Σ_{s ∈ S} (1 + n_s) = 3 and Σ_{s ∈ S} (3 - n_s) = 3 over the same set S ⊆ {4, 5, 6}.

  Status: PROVED (choice-free) only where the `#print axioms` line at the end is a subset of
  [propext, Quot.sound].  This does not refute one or zero twin edges, and it does not prove
  hZ2.
-/
import Conway.Z2NoTwin

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_split sumFin_le
  sumFin_eq_zero_of)

namespace Z2TwoTwin
open Z2Block Z2Quotient ConwayCNF Z2NoTwin

/-- PROVED (choice-free), axioms [propext]. -/
theorem meet_symm_check :
    (List.finRange 21).all (fun c => (List.finRange 21).all (fun d => meetB c d == meetB d c))
      = true := by decide

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem meet_symm (c d : Fin 21) : meetB c d = meetB d c := by
  have h0 := all_of_mem (p := fun c => (List.finRange 21).all (fun d => meetB c d == meetB d c))
    meet_symm_check (List.mem_finRange c)
  exact beq_iff_eq.mp (all_of_mem (p := fun d => meetB c d == meetB d c) h0 (List.mem_finRange d))

section rows
variable {X : Matrix 84 84}

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem mt_hi (c : Fin 21) : mt (hi c) = lo c := by
  apply Fin.ext
  show (if (2 * c.val + 1) % 2 = 0 then 2 * c.val + 1 + 1 else 2 * c.val + 1 - 1) = 2 * c.val
  rw [if_neg (by omega)]
  omega

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem mt_mt (o : Fin 42) : mt (mt o) = o := by
  rcases lo_or_hi o with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, mt_hi]; exact h1.symm
  · rw [h2, mt_lo]; exact h1.symm

/-- The edge-pair c is kind 2: its two orbits are each other's partner. -/
def K2 (X : Matrix 84 84) (c : Fin 21) : Prop := Q X (lo c) (hi c) = 2

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kind2_of (hC : FlipConway X) {o : Fin 42} (hk : K2 X (bs o)) : Q X o (mt o) = 2 := by
  rcases lo_or_hi o with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, congrArg (fun z => Q X z (hi (bs o))) h1]; exact hk
  · rw [h2, congrArg (fun z => Q X z (lo (bs o))) h1, Q_symm hC.1 hC.2]; exact hk

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Q_le1g (hC : FlipConway X) {o o' : Fin 42} (hm : Q X o (mt o) = 2) (h : o' ≠ mt o) :
    Q X o o' ≤ 1 := by
  obtain ⟨w, _, hu⟩ := Q_two_unique hC.1 hC.2 o
  have hw := hu (mt o) hm
  have h2 := Q_le_two hC.1 o o'
  have : Q X o o' ≠ 2 := fun e => h ((hu o' e).trans hw.symm)
  omega

/-- (U) at (o', mate o') for a kind-2 orbit o'.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Q_prod0g (hC : FlipConway X) {o' : Fin 42} (hm : Q X o' (mt o') = 2) (o : Fin 42) :
    Q X o o' * Q X o (mt o') = 0 := by
  have hU := quotient_U hC.1 hC.2 o' (mt o')
  rw [if_neg (mt_ne o'), hm, (mateCheck_of o').1.2] at hU
  have h0 : sumFin (fun w => Q X o' w * Q X w (mt o')) = 0 := by omega
  have h := sumFin_eq_zero_of h0 o
  rwa [Q_symm hC.1 hC.2 o' o] at h

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_owng (hC : FlipConway X) {o : Fin 42} (hm : Q X o (mt o) = 2) :
    sB X o (bs o) = 2 := by
  unfold sB
  rcases lo_or_hi o with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, Q_diag hC.1 hC.2, hm]
  · rw [← h1, ← h2, Q_diag hC.1 hC.2, hm]

/-- A non-partner entry towards a kind-2 orbit is at most 1.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Q_le1_to (hC : FlipConway X) {o x : Fin 42} (hx : Q X x (mt x) = 2) (h : o ≠ mt x) :
    Q X o x ≤ 1 := by
  rw [Q_symm hC.1 hC.2]
  exact Q_le1g hC hx h

/-- F2: at most one neighbour of o over a kind-2 edge-pair c ≠ e(o).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_le1g (hC : FlipConway X) {o : Fin 42} {c : Fin 21} (hk : K2 X c) (hc : c ≠ bs o) :
    sB X o c ≤ 1 := by
  have hlo : Q X (lo c) (mt (lo c)) = 2 := by rw [mt_lo]; exact hk
  have hhi : Q X (hi c) (mt (hi c)) = 2 := by
    rw [mt_hi, Q_symm hC.1 hC.2]
    exact hk
  have h1 := Q_le1_to hC hlo (o := o) (fun e => hc (by rw [e, bs_mt, bs_lo]))
  have h2 := Q_le1_to hC hhi (o := o) (fun e => hc (by rw [e, bs_mt, bs_hi]))
  have hp := Q_prod0g hC hlo o
  rw [mt_lo] at hp
  unfold sB
  rcases Nat.mul_eq_zero.mp hp with e | e <;> omega

/-- F1: a kind-2 orbit has no neighbour over the other edge-pairs meeting e(o).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_meetg (hC : FlipConway X) {o : Fin 42} (hm : Q X o (mt o) = 2) {c : Fin 21}
    (hc : c ≠ bs o) (hmt : meetB c (bs o) = true) : sB X o c = 0 := by
  have hv := me_spec hmt
  have hU := Ue_base hC o (me c (bs o))
  have hib1 : ib (me c (bs o)) (bs o) = 1 := if_pos hv.2
  have hib2 : ib (me c (bs o)) c = 1 := if_pos hv.1
  rw [hib1] at hU
  have h2 := two_le_sum (fun c' => ib (me c (bs o)) c' * sB X o c') c (bs o) hc
  rw [hib1, hib2, sB_owng hC hm] at h2
  omega

/-- F1, seen from the other side: no orbit has a neighbour over a kind-2 edge-pair c ≠ e(o)
    that meets e(o).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_zero_K2 (hC : FlipConway X) {o : Fin 42} {c : Fin 21} (hk : K2 X c)
    (hc : c ≠ bs o) (hmt : meetB (bs o) c = true) : sB X o c = 0 := by
  have hlo : Q X (lo c) (mt (lo c)) = 2 := by rw [mt_lo]; exact hk
  have hhi : Q X (hi c) (mt (hi c)) = 2 := by
    rw [mt_hi, Q_symm hC.1 hC.2]
    exact hk
  have z1 := sB_meetg hC hlo (c := bs o) (by rw [bs_lo]; exact fun e => hc e.symm)
    (by rw [bs_lo]; exact hmt)
  have z2 := sB_meetg hC hhi (c := bs o) (by rw [bs_hi]; exact fun e => hc e.symm)
    (by rw [bs_hi]; exact hmt)
  unfold sB at z1 z2 ⊢
  have a1 : Q X (lo c) o = 0 := by
    rcases lo_or_hi o with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
  have a2 : Q X (hi c) o = 0 := by
    rcases lo_or_hi o with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
  rw [Q_symm hC.1 hC.2 o (lo c), Q_symm hC.1 hC.2 o (hi c), a1, a2]

/-- F3 (needs k = 14): if every edge-pair through e1 c is kind 2 and c is disjoint from e(o),
    then o has exactly one neighbour orbit over c.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_oneG (hC : FlipConway X) {o : Fin 42} {c : Fin 21}
    (hall : ∀ c', inB (e1 c) c' = true → K2 X c') (hd : meetB c (bs o) = false) :
    sB X o c = 1 := by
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
          exact sB_le1g hC (hall c' hi) hne'
        · rw [sB_zero_K2 hC (hall c' hi) hne' (by rw [meet_symm]; exact hm)]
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
  have := sB_le1g hC (hall c (e1_in c)) hne
  omega

/-! ## F4: agreement across a disjoint pair x over {0, a}, y over {1, b} -/

/-- Edges 0 and 1 are quotient-twin. -/
def TwoTwin (X : Matrix 84 84) : Prop := ∀ c : Fin 21, (inB 0 c || inB 1 c) = true → K2 X c

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pair_sum (o x : Fin 42) : Q X o x + Q X o (mt x) = sB X o (bs x) := by
  unfold sB
  rcases lo_or_hi x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e := congrArg (Q X o) h1
    rw [h2]
    omega
  · have e := congrArg (Q X o) h1
    rw [h2]
    omega

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tT_pair (o o' z : Fin 42) :
    tT X o o' (bs z) = Q X o z * Q X o' z + Q X o (mt z) * Q X o' (mt z) := by
  unfold tT
  rcases lo_or_hi z with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, ← h1]
  · rw [h2, ← h1]
    omega

/-- A sum squeezed between pointwise bounds is attained pointwise.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem squeeze {n : Nat} {f g : Fin n → Nat} (h : ∀ j, f j ≤ g j)
    (hs : sumFin g ≤ sumFin f) (j : Fin n) : f j = g j := by
  have hd : sumFin (fun j => g j - f j) + sumFin f = sumFin g := by
    rw [← sumFin_add]
    exact sumFin_congr (fun j => by have := h j; omega)
  have h0 : sumFin (fun j => g j - f j) = 0 := by omega
  have hz : g j - f j = 0 := sumFin_eq_zero_of h0 j
  have := h j
  omega

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tbound (a b c d : Nat) (h1 : a + b = 1) (h2 : c + d = 1) : a * c + b * d ≤ 1 := by
  cases a with
  | zero =>
    have hb : b = 1 := by omega
    subst hb
    omega
  | succ a' =>
    have ha : a' = 0 := by omega
    subst ha
    have hb : b = 0 := by omega
    subst hb
    omega

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tone (a b c d : Nat) (h1 : a + b = 1) (h2 : c + d = 1) (h : a * c + b * d = 1) :
    a = c := by
  cases a with
  | zero =>
    have hb : b = 1 := by omega
    subst hb
    omega
  | succ a' =>
    have ha : a' = 0 := by omega
    subst ha
    have hb : b = 0 := by omega
    subst hb
    omega

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem hall_of (hT : TwoTwin X) {c : Fin 21} (h : e1 c = 0 ∨ e1 c = 1) :
    ∀ c', inB (e1 c) c' = true → K2 X c' := by
  intro c' hc'
  apply hT c'
  rcases h with e | e <;> rw [e] at hc' <;> rw [hc'] <;> simp only [Bool.true_or, Bool.or_true]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem K2_self (hT : TwoTwin X) {c : Fin 21} (h : e1 c = 0 ∨ e1 c = 1) : K2 X c :=
  hall_of hT h c (e1_in c)

/-- F4: for x over ca = {0, a}, y = ch x db over db = {1, b} (a ≠ b) and w over an edge-pair
    disjoint from ca and db: w ~ x iff w ~ y.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem agree (hC : FlipConway X) (hT : TwoTwin X) {ca db : Fin 21} (h0 : e1 ca = 0)
    (h1 : e1 db = 1) (hd : meetB ca db = false) {x : Fin 42} (hx : bs x = ca) {w : Fin 42}
    (hw0 : meetB ca (bs w) = false) (hw1 : meetB db (bs w) = false) :
    Q X w x = Q X w (ch X x db) := by
  have hall0 := hall_of hT (c := ca) (Or.inl h0)
  have hall1 := hall_of hT (c := db) (Or.inr h1)
  have kx : Q X x (mt x) = 2 := kind2_of hC (by rw [hx]; exact K2_self hT (Or.inl h0))
  have kxb : Q X (mt x) (mt (mt x)) = 2 :=
    kind2_of hC (by rw [bs_mt, hx]; exact K2_self hT (Or.inl h0))
  have hdx : meetB db (bs x) = false := by rw [hx, meet_symm]; exact hd
  have sx : sB X x db = 1 := sB_oneG hC hall1 hdx
  have sxb : sB X (mt x) db = 1 := sB_oneG hC hall1 (by rw [bs_mt]; exact hdx)
  have qy : Q X x (ch X x db) = 1 := Q_ch sx
  have by_ : bs (ch X x db) = db := bs_ch x db
  generalize ch X x db = y at qy by_ ⊢
  have ky : Q X y (mt y) = 2 := kind2_of hC (by rw [by_]; exact K2_self hT (Or.inr h1))
  have kyb : Q X (mt y) (mt (mt y)) = 2 :=
    kind2_of hC (by rw [bs_mt, by_]; exact K2_self hT (Or.inr h1))
  have sy : sB X y ca = 1 := sB_oneG hC hall0 (by rw [by_]; exact hd)
  have sybar : sB X (mt y) ca = 1 := sB_oneG hC hall0 (by rw [bs_mt, by_]; exact hd)
  have py := pair_sum (X := X) y x
  rw [hx, sy, Q_symm hC.1 hC.2 y x, qy] at py
  have pyb := pair_sum (X := X) (mt y) x
  rw [hx, sybar] at pyb
  have px := pair_sum (X := X) x y
  rw [by_, sx, qy] at px
  have pxb := pair_sum (X := X) (mt x) y
  rw [by_, sxb, Q_symm hC.1 hC.2 (mt x) y] at pxb
  -- Q x (mt y) = 0, Q y (mt x) = 0, Q (mt x) (mt y) = 1
  have q1 : Q X x (mt y) = 0 := by omega
  have q2 : Q X y (mt x) = 0 := by omega
  have q3 : Q X (mt x) (mt y) = 1 := by rw [Q_symm hC.1 hC.2 y (mt x)] at q2; omega
  have hne : x ≠ y := fun e => by
    have := ne_of_meet_false hd
    rw [← hx, ← by_, e] at this
    exact this rfl
  have hneb : mt x ≠ mt y := fun e => by
    have := ne_of_meet_false hd
    rw [← hx, ← by_, ← bs_mt x, ← bs_mt y, e] at this
    exact this rfl
  have hM : Mq x y = 0 := (mateCheck_of x).2 y (by rw [by_, hx, meet_symm]; exact hd)
  have hMb : Mq (mt x) (mt y) = 0 :=
    (mateCheck_of (mt x)).2 (mt y) (by rw [bs_mt, bs_mt, by_, hx, meet_symm]; exact hd)
  have UA := quotient_U hC.1 hC.2 x y
  rw [if_neg hne, qy, hM, sum_tT hC] at UA
  have UB := quotient_U hC.1 hC.2 (mt x) (mt y)
  rw [if_neg hneb, q3, hMb, sum_tT hC] at UB
  -- the per-orbit term over the edge-pairs disjoint from ca and db
  have hpair : ∀ z : Fin 42, meetB ca (bs z) = false → meetB db (bs z) = false →
      Q X x z + Q X (mt x) z = 1 ∧ Q X y z + Q X (mt y) z = 1 := by
    intro z hz0 hz1
    have a1 := pair_sum (X := X) z x
    rw [hx, sB_oneG hC hall0 hz0, Q_symm hC.1 hC.2 z x, Q_symm hC.1 hC.2 z (mt x)] at a1
    have a2 := pair_sum (X := X) z y
    rw [by_, sB_oneG hC hall1 hz1, Q_symm hC.1 hC.2 z y, Q_symm hC.1 hC.2 z (mt y)] at a2
    exact ⟨a1, a2⟩
  have kxb' : Q X (mt x) x = 2 := by rw [mt_mt] at kxb; exact kxb
  have kyb' : Q X (mt y) y = 2 := by rw [mt_mt] at kyb; exact kyb
  have q4 : Q X (mt y) x = 0 := by rw [Q_symm hC.1 hC.2]; exact q1
  have q5 : Q X (mt x) y = 0 := by rw [Q_symm hC.1 hC.2]; exact q2
  have hfg : ∀ b, tT X x y b + tT X (mt x) (mt y) b ≤ 2 * indC db ca b := by
    intro b
    cases hb0 : meetB b ca
    · cases hb1 : meetB b db
      · have hI : indC db ca b = 1 := by unfold indC; rw [hb0, hb1]; rfl
        rw [hI]
        have hz0 : meetB ca (bs (lo b)) = false := by rw [bs_lo, meet_symm]; exact hb0
        have hz1 : meetB db (bs (lo b)) = false := by rw [bs_lo, meet_symm]; exact hb1
        have hz0' : meetB ca (bs (hi b)) = false := by rw [bs_hi, meet_symm]; exact hb0
        have hz1' : meetB db (bs (hi b)) = false := by rw [bs_hi, meet_symm]; exact hb1
        have t1 := hpair (lo b) hz0 hz1
        have t2 := hpair (hi b) hz0' hz1'
        have b1 := tbound _ _ _ _ t1.1 t1.2
        have b2 := tbound _ _ _ _ t2.1 t2.2
        unfold tT
        omega
      · have hI : indC db ca b = 0 := by unfold indC; rw [hb0, hb1]; rfl
        rw [hI]
        have e1 : tT X x y b = 0 := by
          if hb : b = db then
            rw [hb, ← by_, tT_pair, Q_diag hC.1 hC.2, q1]
            omega
          else
            rw [tT_comm]
            exact tT_zero (sB_meetg hC ky (by rw [by_]; exact hb) (by rw [by_]; exact hb1))
        have e2 : tT X (mt x) (mt y) b = 0 := by
          if hb : b = db then
            rw [hb, ← by_, tT_pair, Q_diag hC.1 hC.2 (mt y), q5]
            omega
          else
            rw [tT_comm]
            exact tT_zero (sB_meetg hC kyb (by rw [bs_mt, by_]; exact hb)
              (by rw [bs_mt, by_]; exact hb1))
        omega
    · have hI : indC db ca b = 0 := by
        unfold indC
        rw [hb0]
        cases meetB b db <;> rfl
      rw [hI]
      have e1 : tT X x y b = 0 := by
        if hb : b = ca then
          rw [hb, ← hx, tT_pair, Q_diag hC.1 hC.2, q2]
          omega
        else
          exact tT_zero (sB_meetg hC kx (by rw [hx]; exact hb) (by rw [hx]; exact hb0))
      have e2 : tT X (mt x) (mt y) b = 0 := by
        if hb : b = ca then
          rw [hb, ← hx, tT_pair, Q_diag hC.1 hC.2 (mt x), q4]
          omega
        else
          exact tT_zero (sB_meetg hC kxb (by rw [bs_mt, hx]; exact hb)
            (by rw [bs_mt, hx]; exact hb0))
      omega
  have hsum : sumFin (fun b => 2 * indC db ca b) ≤
      sumFin (fun b => tT X x y b + tT X (mt x) (mt y) b) := by
    rw [sumFin_add]
    have h3 := (cnt_spec hd).2
    have h6 : sumFin (fun b => 2 * indC db ca b) = 6 := by
      rw [show (fun b => 2 * indC db ca b) = (fun b => indC db ca b + indC db ca b) from
        funext (fun b => by omega), sumFin_add, h3]
    omega
  have hsq := squeeze hfg hsum (bs w)
  have hI : indC db ca (bs w) = 1 := by
    unfold indC
    rw [meet_symm, hw1, meet_symm, hw0]
    rfl
  rw [hI] at hsq
  -- both orbits over bs w contribute exactly 1
  have tw := hpair w hw0 hw1
  have tm := hpair (mt w) (by rw [bs_mt]; exact hw0) (by rw [bs_mt]; exact hw1)
  have bw := tbound _ _ _ _ tw.1 tw.2
  have bm := tbound _ _ _ _ tm.1 tm.2
  rw [tT_pair, tT_pair] at hsq
  have one : Q X x w * Q X y w + Q X (mt x) w * Q X (mt y) w = 1 := by omega
  have := tone _ _ _ _ tw.1 tw.2 one
  rw [Q_symm hC.1 hC.2 w x, Q_symm hC.1 hC.2 w y]
  exact this


/-! ## F5, F6: the count at x over {0, 2}, x' over {0, 3} -/

/-- PROVED (choice-free), no axioms. -/
theorem bool4 : ∀ a b c d : Bool, a ≠ b → c ≠ d → ((b = c) ↔ (a = d)) := by decide

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ch_eq_iff (o o' : Fin 42) (d : Fin 21) :
    ch X o d = ch X o' d ↔ decide (Q X o (lo d) = 1) = decide (Q X o' (lo d) = 1) := by
  unfold ch
  if h : Q X o (lo d) = 1 then
    if h' : Q X o' (lo d) = 1 then
      rw [if_pos h, if_pos h', decide_eq_true h, decide_eq_true h']
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    else
      rw [if_pos h, if_neg h', decide_eq_true h, decide_eq_false h']
      exact ⟨fun e => absurd e (lo_ne_hi d), fun e => Bool.noConfusion e⟩
  else
    if h' : Q X o' (lo d) = 1 then
      rw [if_neg h, if_pos h', decide_eq_false h, decide_eq_true h']
      exact ⟨fun e => absurd e.symm (lo_ne_hi d), fun e => Bool.noConfusion e⟩
    else
      rw [if_neg h, if_neg h', decide_eq_false h, decide_eq_false h']
      exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The mate of x picks the other orbit over db.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ch_mt (hC : FlipConway X) (hT : TwoTwin X) {ca db : Fin 21} (h0 : e1 ca = 0)
    (h1 : e1 db = 1) (hd : meetB ca db = false) {x : Fin 42} (hx : bs x = ca) :
    ch X (mt x) db ≠ ch X x db := by
  have hall0 := hall_of hT (c := ca) (Or.inl h0)
  have hall1 := hall_of hT (c := db) (Or.inr h1)
  have hdx : meetB db (bs x) = false := by rw [hx, meet_symm]; exact hd
  have qy : Q X x (ch X x db) = 1 := Q_ch (sB_oneG hC hall1 hdx)
  have qyb : Q X (mt x) (ch X (mt x) db) = 1 :=
    Q_ch (sB_oneG hC hall1 (by rw [bs_mt]; exact hdx))
  have sy : sB X (ch X x db) ca = 1 := sB_oneG hC hall0 (by rw [bs_ch]; exact hd)
  have py := pair_sum (X := X) (ch X x db) x
  rw [hx, sy, Q_symm hC.1 hC.2 (ch X x db) x, qy] at py
  intro e
  rw [e, Q_symm hC.1 hC.2] at qyb
  omega

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem or01 (a b : Nat) (h : a + b = 1) : a = 0 ∨ a = 1 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr (by omega)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem split01 (a b : Nat) (h : a + b = 1) : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  cases a with
  | zero => exact Or.inl ⟨rfl, by omega⟩
  | succ n => exact Or.inr ⟨by omega, by omega⟩

/-- F5: over an edge-pair e inside {2..6} \ ({a, a'} ∪ edges of db), the common neighbours of
    x and x2 are the neighbours of x, or none, as x and x2 pick the same orbit over db or not.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tri (hC : FlipConway X) (hT : TwoTwin X) {ca ca2 db e : Fin 21} (h0 : e1 ca = 0)
    (h02 : e1 ca2 = 0) (h1 : e1 db = 1) (hd : meetB ca db = false) (hd2 : meetB ca2 db = false)
    (he0 : meetB ca e = false) (he2 : meetB ca2 e = false) (he1 : meetB db e = false)
    {x x2 : Fin 42} (hx : bs x = ca) (hx2 : bs x2 = ca2) :
    tT X x x2 e = if ch X x db = ch X x2 db then sB X x e else 0 := by
  have hall1 := hall_of hT (c := db) (Or.inr h1)
  have one : ∀ w : Fin 42, bs w = e →
      Q X x w * Q X x2 w = if ch X x db = ch X x2 db then Q X x w else 0 := by
    intro w hw
    have a1 := agree hC hT h0 h1 hd hx (w := w) (by rw [hw]; exact he0) (by rw [hw]; exact he1)
    have a2 := agree hC hT h02 h1 hd2 hx2 (w := w) (by rw [hw]; exact he2)
      (by rw [hw]; exact he1)
    have sw : sB X w db = 1 := sB_oneG hC hall1 (by rw [hw]; exact he1)
    rw [Q_symm hC.1 hC.2 x w, Q_symm hC.1 hC.2 x2 w, a1, a2]
    unfold sB at sw
    unfold ch
    if h : Q X x (lo db) = 1 then
      if h' : Q X x2 (lo db) = 1 then
        rw [if_pos h, if_pos h', if_pos rfl]
        rcases or01 _ _ sw with q | q <;> rw [q]
      else
        rw [if_pos h, if_neg h', if_neg (lo_ne_hi db)]
        rcases split01 _ _ sw with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rw [q1, q2]
    else
      if h' : Q X x2 (lo db) = 1 then
        rw [if_neg h, if_pos h', if_neg (fun e => lo_ne_hi db e.symm)]
        rcases split01 _ _ sw with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rw [q1, q2]
      else
        rw [if_neg h, if_neg h', if_pos rfl]
        rcases or01 _ _ (show Q X w (hi db) + Q X w (lo db) = 1 by omega) with q | q <;> rw [q]
  unfold tT sB
  rw [one (lo e) (bs_lo e), one (hi e) (bs_hi e)]
  if h : ch X x db = ch X x2 db then
    rw [if_pos h, if_pos h, if_pos h]
  else
    rw [if_neg h, if_neg h, if_neg h]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tT_zero2 {o o' : Fin 42} {b : Fin 21} (h : sB X o' b = 0) : tT X o o' b = 0 := by
  rw [tT_comm]
  exact tT_zero h

/-- PROVED (choice-free), no axioms. -/
theorem ite_split (P : Prop) [Decidable P] (n : Nat) :
    (if P then 1 + n else 0) = (if P then 1 else 0) + (if P then n else 0) := by
  if h : P then rw [if_pos h, if_pos h, if_pos h] else rw [if_neg h, if_neg h, if_neg h]

/-- PROVED (choice-free), no axioms. -/
theorem ite_pair (P : Prop) [Decidable P] (a b : Nat) (h : a + b = 2) :
    (if P then a else 0) + (if P then b else 0) = 2 * (if P then 1 else 0) := by
  if hp : P then rw [if_pos hp, if_pos hp, if_pos hp]; omega
  else rw [if_neg hp, if_neg hp, if_neg hp]

/-- PROVED (choice-free), no axioms. -/
theorem ite_iff {P R : Prop} [Decidable P] [Decidable R] (h : P ↔ R) (a b : Nat) :
    (if P then a else b) = (if R then a else b) := by
  if hp : P then rw [if_pos hp, if_pos (h.mp hp)]
  else rw [if_neg hp, if_neg (fun hr => hp (h.mpr hr))]

/-- `omega` alone times out (whnf) on the nested `0 + (…)` form; the zeros are removed first.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem count_arith (a8 a9 a10 b8 b9 b10 : Nat)
    (h : 0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (a8 + (a9 + (a10 + (0 + (0 + (0 + (0 + (0 +
      (0 + (0 + (b10 + (b9 + (b8 + 0)))))))))))))))))))) + 0 + 1 = 0 + 4) :
    a8 + b8 + (a9 + b9) + (a10 + b10) = 3 := by
  simp only [Nat.zero_add, Nat.add_zero] at h
  omega

def xA : Fin 42 := lo 1
def xB : Fin 42 := hi 1
def xA' : Fin 42 := lo 2
def xB' : Fin 42 := hi 2

/-- (U) at a pair of kind-2 orbits x over {0, 2}, x2 over {0, 3}, reduced to the six
    edge-pairs {1, s} and {2..6} \ {2, 3, s}, s = 4, 5, 6.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem count (hC : FlipConway X) (hT : TwoTwin X) {x x2 : Fin 42} (hx : bs x = 1)
    (hx2 : bs x2 = 2) :
    (if ch X x 8 = ch X x2 8 then 1 + sB X x 20 else 0) +
      (if ch X x 9 = ch X x2 9 then 1 + sB X x 19 else 0) +
      (if ch X x 10 = ch X x2 10 then 1 + sB X x 18 else 0) = 3 := by
  have kx : Q X x (mt x) = 2 := kind2_of hC (by rw [hx]; exact K2_self hT (Or.inl (by decide)))
  have kx2 : Q X x2 (mt x2) = 2 :=
    kind2_of hC (by rw [hx2]; exact K2_self hT (Or.inl (by decide)))
  have hall1 := hall_of hT (c := 8) (Or.inr (by decide))
  have z1 : ∀ b : Fin 21, b ≠ 1 → meetB b 1 = true → tT X x x2 b = 0 := fun b hb hm =>
    tT_zero (sB_meetg hC kx (by rw [hx]; exact hb) (by rw [hx]; exact hm))
  have z2 : ∀ b : Fin 21, b ≠ 2 → meetB b 2 = true → tT X x x2 b = 0 := fun b hb hm =>
    tT_zero2 (sB_meetg hC kx2 (by rw [hx2]; exact hb) (by rw [hx2]; exact hm))
  have t1 : tT X x x2 1 = 0 := by
    rw [← hx, tT_pair, Q_diag hC.1 hC.2]
    have : Q X x2 (mt x) = 0 := by
      have h := sB_meetg hC kx2 (c := 1) (by rw [hx2]; decide) (by rw [hx2]; decide)
      unfold sB at h
      have hs := pair_sum (X := X) x2 x
      rw [hx] at hs
      unfold sB at hs
      omega
    rw [this]
    omega
  have ag : ∀ d : Fin 21, e1 d = 1 → meetB 1 d = false → meetB 2 d = false →
      tT X x x2 d = if ch X x d = ch X x2 d then 1 else 0 := by
    intro d hd1 hm1 hm2
    have hall := hall_of hT (c := d) (Or.inr hd1)
    exact tT_agree (sB_oneG hC hall (by rw [hx, meet_symm]; exact hm1))
      (sB_oneG hC hall (by rw [hx2, meet_symm]; exact hm2))
  have hne : x ≠ x2 := fun e => by rw [e, hx2] at hx; exact absurd hx (by decide)
  have hq : Q X x x2 = 0 := by
    have h := sB_meetg hC kx (c := 2) (by rw [hx]; decide) (by rw [hx]; decide)
    have hs := pair_sum (X := X) x x2
    rw [hx2] at hs
    omega
  have hM : Mq x x2 = 1 := by
    rcases lo_or_hi x with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases lo_or_hi x2 with ⟨b1, _⟩ | ⟨b1, _⟩ <;>
      rw [a1, b1, hx, hx2] <;> decide +kernel
  have hU := quotient_U hC.1 hC.2 x x2
  rw [if_neg hne, hq, hM, sum_tT hC, sum21] at hU
  rw [z1 0 (by decide) (by decide), t1, z1 2 (by decide) (by decide),
    z1 3 (by decide) (by decide), z1 4 (by decide) (by decide), z1 5 (by decide) (by decide),
    z1 6 (by decide) (by decide), z2 7 (by decide) (by decide),
    ag 8 (by decide) (by decide) (by decide), ag 9 (by decide) (by decide) (by decide),
    ag 10 (by decide) (by decide) (by decide), z1 11 (by decide) (by decide),
    z1 12 (by decide) (by decide), z1 13 (by decide) (by decide),
    z1 14 (by decide) (by decide), z2 15 (by decide) (by decide),
    z2 16 (by decide) (by decide), z2 17 (by decide) (by decide),
    tri hC hT (db := 10) (e := 18) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hx hx2,
    tri hC hT (db := 9) (e := 19) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hx hx2,
    tri hC hT (db := 8) (e := 20) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hx hx2] at hU
  rw [ite_split, ite_split, ite_split]
  generalize (if ch X x 8 = ch X x2 8 then 1 else 0) = a8 at hU ⊢
  generalize (if ch X x 9 = ch X x2 9 then 1 else 0) = a9 at hU ⊢
  generalize (if ch X x 10 = ch X x2 10 then 1 else 0) = a10 at hU ⊢
  generalize (if ch X x 8 = ch X x2 8 then sB X x 20 else 0) = b8 at hU ⊢
  generalize (if ch X x 9 = ch X x2 9 then sB X x 19 else 0) = b9 at hU ⊢
  generalize (if ch X x 10 = ch X x2 10 then sB X x 18 else 0) = b10 at hU ⊢
  exact count_arith a8 a9 a10 b8 b9 b10 hU

/-- Two quotient-twin edges are impossible.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem no_two_twin (hC : FlipConway X) (hT : TwoTwin X) : False := by
  have cA := count hC hT (x := xA) (x2 := xB') (bs_lo 1) (bs_hi 2)
  have cB := count hC hT (x := xB) (x2 := xA') (bs_hi 1) (bs_lo 2)
  -- the same set of agreements, and complementary inside counts
  have flip : ∀ d : Fin 21, e1 d = 1 → meetB 1 d = false → meetB 2 d = false →
      (ch X xB d = ch X xA' d ↔ ch X xA d = ch X xB' d) := by
    intro d hd1 hm1 hm2
    have n1 := ch_mt hC hT (ca := 1) (db := d) (by decide) hd1 hm1 (x := xA) (bs_lo 1)
    have n2 := ch_mt hC hT (ca := 2) (db := d) (by decide) hd1 hm2 (x := xA') (bs_lo 2)
    rw [show mt xA = xB from mt_lo 1] at n1
    rw [show mt xA' = xB' from mt_lo 2] at n2
    have n1' : ¬ (decide (Q X xB (lo d) = 1) = decide (Q X xA (lo d) = 1)) :=
      fun e => n1 ((ch_eq_iff _ _ _).mpr e)
    have n2' : ¬ (decide (Q X xB' (lo d) = 1) = decide (Q X xA' (lo d) = 1)) :=
      fun e => n2 ((ch_eq_iff _ _ _).mpr e)
    rw [ch_eq_iff, ch_eq_iff]
    exact bool4 _ _ _ _ (fun e => n1' e.symm) (fun e => n2' e.symm)
  have comp : ∀ e : Fin 21, meetB 1 e = false → sB X xA e + sB X xB e = 2 := by
    intro e he
    have hall0 := hall_of hT (c := 1) (Or.inl (by decide))
    have w1 := sB_oneG hC hall0 (o := lo e) (by rw [bs_lo]; exact he)
    have w2 := sB_oneG hC hall0 (o := hi e) (by rw [bs_hi]; exact he)
    unfold sB at w1 w2 ⊢
    rw [Q_symm hC.1 hC.2 xA (lo e), Q_symm hC.1 hC.2 xA (hi e), Q_symm hC.1 hC.2 xB (lo e),
      Q_symm hC.1 hC.2 xB (hi e)]
    show Q X (lo e) (lo 1) + Q X (hi e) (lo 1) + (Q X (lo e) (hi 1) + Q X (hi e) (hi 1)) = 2
    omega
  rw [ite_iff (flip 8 (by decide) (by decide) (by decide)),
    ite_iff (flip 9 (by decide) (by decide) (by decide)),
    ite_iff (flip 10 (by decide) (by decide) (by decide))] at cB
  rw [ite_split, ite_split, ite_split] at cA cB
  have p20 := ite_pair (ch X xA 8 = ch X xB' 8) _ _ (comp 20 (by decide))
  have p19 := ite_pair (ch X xA 9 = ch X xB' 9) _ _ (comp 19 (by decide))
  have p18 := ite_pair (ch X xA 10 = ch X xB' 10) _ _ (comp 18 (by decide))
  generalize (if ch X xA 8 = ch X xB' 8 then 1 else 0) = a8 at cA cB p20
  generalize (if ch X xA 9 = ch X xB' 9 then 1 else 0) = a9 at cA cB p19
  generalize (if ch X xA 10 = ch X xB' 10 then 1 else 0) = a10 at cA cB p18
  generalize (if ch X xA 8 = ch X xB' 8 then sB X xA 20 else 0) = b8 at cA p20
  generalize (if ch X xA 9 = ch X xB' 9 then sB X xA 19 else 0) = b9 at cA p19
  generalize (if ch X xA 10 = ch X xB' 10 then sB X xA 18 else 0) = b10 at cA p18
  generalize (if ch X xA 8 = ch X xB' 8 then sB X xB 20 else 0) = c8 at cB p20
  generalize (if ch X xA 9 = ch X xB' 9 then sB X xB 19 else 0) = c9 at cB p19
  generalize (if ch X xA 10 = ch X xB' 10 then sB X xB 18 else 0) = c10 at cB p18
  omega

end rows

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noTwoTwin : ¬ ∃ X : Matrix 84 84, FlipConway X ∧ TwoTwin X :=
  fun ⟨_, hC, hT⟩ => no_two_twin hC hT

end Z2TwoTwin
end Matrix99

#print axioms Matrix99.Z2TwoTwin.sB_oneG
#print axioms Matrix99.Z2TwoTwin.agree
#print axioms Matrix99.Z2TwoTwin.no_two_twin
#print axioms Matrix99.Z2TwoTwin.noTwoTwin
