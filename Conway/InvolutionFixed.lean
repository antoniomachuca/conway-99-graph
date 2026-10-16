/-
  Conway/InvolutionFixed.lean

  hLit's clause `involution_fixed` (Makhnev–Minakova 2004, Thm 1): a nontrivial
  involution t of a Conway 99-graph fixes exactly one vertex.

  Notation: Ω = fixed set, α₀ = |Ω|, D a = #fixed neighbours of a (a ∈ Ω),
  φ x = #fixed neighbours of a non-fixed x, nᵢ = #{x ∉ Ω : φ x = i}.
  Steps (all elementary counting plus `CharInt.char_integrality`):
  1. α₀ odd; D a even, D a ≤ 12 (14 forces t = id).
  2. Common neighbours of two fixed vertices form a t-invariant set.
  3. φ x ≤ 2; x ~ t x ⇔ φ x = 1, so α₁ = n₁.
  4. Local regularity: adjacent fixed vertices have the same D.
  5. Per-vertex identity: 2α₀ = 2 + D a² + R a with R a + D a ≤ 14.
  6. Global identities: S₁ + n₁ + 2n₂ = 14α₀, Σ_{a∈Ω} R a = 2n₂.
  7. Arithmetic case analysis: only α₀ = 1 survives (α₀ = 5 with all D = 2 is
     excluded by a direct triangle argument).

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.Order3Fixed
import Conway.NoOrder5

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_eq_single sumFin_le sumFin_lt_of_lt
  zero_fun_sumFin sumFin_mul_sum sumFin_elem_le)

namespace InvolutionFixed
open PrimeOrbits

/-! ## Generic helpers -/

theorem sum_ge_two {n : Nat} (f : Fin n → Nat) {x y : Fin n} (hxy : x ≠ y)
    (hx : 1 ≤ f x) (hy : 1 ≤ f y) : 2 ≤ sumFin f := by
  have hpt : ∀ i, (if i = x then f i else 0) + (if i = y then f i else 0) ≤ f i := by
    intro i
    if hix : i = x then
      have n2 : ¬ i = y := fun e => hxy (hix.symm.trans e)
      have e1 : (if i = x then f i else 0) = f i := if_pos hix
      have e2 : (if i = y then f i else 0) = 0 := if_neg n2
      omega
    else
      have e1 : (if i = x then f i else 0) = 0 := if_neg hix
      if hiy : i = y then
        have e2 : (if i = y then f i else 0) = f i := if_pos hiy
        omega
      else
        have e2 : (if i = y then f i else 0) = 0 := if_neg hiy
        omega
  have hs := sumFin_le hpt
  rw [sumFin_add, sumFin_eq_single x f, sumFin_eq_single y f] at hs
  omega

theorem ind_le_one (p : Prop) [Decidable p] : (if p then (1 : Nat) else 0) ≤ 1 := by
  if hp : p then
    rw [if_pos hp]
    exact Nat.le_refl 1
  else
    rw [if_neg hp]
    exact Nat.zero_le 1

section basics
variable {A : Matrix99 Nat} {t : Fin 99 → Fin 99}

theorem tt_eq (h2 : t^[2] = id) (x : Fin 99) : t (t x) = x := congrFun h2 x

theorem bin (hA : ConwayAdj A) (u v : Fin 99) : A u v = 0 ∨ A u v = 1 := hA.2.2.1 u v

theorem sq_bin (hA : ConwayAdj A) (u v : Fin 99) : A u v * A u v = A u v := by
  rcases bin hA u v with h | h <;> rw [h]

/-- The common neighbour of two adjacent fixed vertices is fixed. -/
theorem cn_fixed (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) {a c w : Fin 99}
    (ha : t a = a) (hc : t c = c) (hac : A a c = 1) (hw1 : A a w = 1) (hw2 : A w c = 1) :
    t w = w := by
  have h1 : A a (t w) = 1 := by rw [NoOrder5.fixed_inv_left hiso ha]; exact hw1
  have h2 : A (t w) c = 1 := by rw [NoOrder5.fixed_inv_right hiso hc]; exact hw2
  exact common_unique hA hac h1 h2 hw1 hw2

/-- t maps common neighbours of x and t x to common neighbours. -/
theorem swap_common (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    {x w : Fin 99} (hw1 : A x w = 1) (hw2 : A w (t x) = 1) :
    A x (t w) = 1 ∧ A (t w) (t x) = 1 := by
  constructor
  · have h := hiso (t x) w
    rw [tt_eq h2 x] at h
    rw [h, hA.2.1 (t x) w]
    exact hw2
  · rw [hiso w x, hA.2.1 w x]
    exact hw1

/-- For a non-fixed x, the fixed neighbours of x are common neighbours of x and t x. -/
theorem fixed_nbr_le_common (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j)
    (x : Fin 99) : fixedNbrs A t x ≤ sumFin (fun w => A x w * A w (t x)) := by
  unfold fixedNbrs
  apply sumFin_le
  intro w
  if hw : t w = w then
    rw [if_pos hw]
    have e : A w (t x) = A x w := by
      have h := hiso w x
      rw [hw] at h
      rw [h, hA.2.1 w x]
    rw [e, sq_bin hA x w]
    exact Nat.le_refl _
  else
    rw [if_neg hw]
    exact Nat.zero_le _

theorem phi_le_two (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) {x : Fin 99}
    (hx : t x ≠ x) : fixedNbrs A t x ≤ 2 := by
  have h := fixed_nbr_le_common hA hiso x
  have h2 := Order3Fixed.common_le_two hA (a := x) (b := t x) (fun e => hx e.symm)
  omega

end basics

/-! ## Fixed neighbours of non-fixed vertices; α₁ = n₁ -/

/-- Number of fixed points. -/
def alpha0 (t : Fin 99 → Fin 99) : Nat := sumFin (fun x => if t x = x then (1 : Nat) else 0)

/-- Number of non-fixed vertices with exactly `i` fixed neighbours. -/
def nI (A : Matrix99 Nat) (t : Fin 99 → Fin 99) (i : Nat) : Nat :=
  sumFin (fun x => if t x = x then 0 else if fixedNbrs A t x = i then (1 : Nat) else 0)

section phi
variable {A : Matrix99 Nat} {t : Fin 99 → Fin 99}

theorem aut_edge_phi_one (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j)
    (h2 : t^[2] = id) {x : Fin 99} (hx : t x ≠ x) (he : A x (t x) = 1) :
    fixedNbrs A t x = 1 := by
  have hle := fixed_nbr_le_common hA hiso x
  have hc := common_sum_adj hA he
  obtain ⟨hw1, hw2⟩ := cn_spec hA he
  obtain ⟨h1, h2'⟩ := swap_common hA hiso h2 hw1 hw2
  have hfw : t (cn A x (t x)) = cn A x (t x) := common_unique hA he h1 h2' hw1 hw2
  have hge : 1 ≤ fixedNbrs A t x := by
    have h := sumFin_elem_le (fun v => if t v = v then A x v else 0) (cn A x (t x))
    rw [if_pos hfw, hw1] at h
    exact h
  omega

theorem phi_one_aut_edge (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j)
    (h2 : t^[2] = id) {x : Fin 99} (hx : t x ≠ x) (hphi : fixedNbrs A t x = 1) :
    A x (t x) = 1 := by
  rcases bin hA x (t x) with h0 | h1
  · exfalso
    have hphi' : sumFin (fun v => if t v = v then A x v else 0) = 1 := hphi
    obtain ⟨a, ha1⟩ := NoOrder5.exists_pos (f := fun v => if t v = v then A x v else 0)
      (by omega)
    obtain ⟨ha, hxa⟩ := Order3Fixed.ite_pos_fixed hA ha1
    have hat : A a (t x) = 1 := by
      rw [NoOrder5.fixed_inv_left hiso ha]
      exact symm_adj hA hxa
    have hs := common_sum_nonadj hA (a := x) (b := t x) (fun e => hx e.symm) h0
    obtain ⟨w, hwa, hw⟩ := Order3Fixed.o3_exists_other (fun v => A x v * A v (t x)) a (by
      show A x a * A a (t x) + 1 ≤ sumFin (fun v => A x v * A v (t x))
      rw [hxa, hat, hs]
      decide)
    obtain ⟨hw1, hw2⟩ := Order3Fixed.prod_one hA hw
    obtain ⟨h1, h2'⟩ := swap_common hA hiso h2 hw1 hw2
    if hfw : t w = w then
      have hge := sum_ge_two (fun v => if t v = v then A x v else 0) (x := a) (y := w)
        (fun e => hwa e.symm)
        (by show 1 ≤ (if t a = a then A x a else 0); rw [if_pos ha, hxa]; exact Nat.le_refl 1)
        (by show 1 ≤ (if t w = w then A x w else 0); rw [if_pos hfw, hw1]; exact Nat.le_refl 1)
      omega
    else
      have hta : t w ≠ a := by
        intro e
        apply hwa
        have h3 := congrArg t e
        rw [tt_eq h2 w, ha] at h3
        exact h3
      exact Order3Fixed.no_three_common hA (a := x) (b := t x) (fun e => hx e.symm)
        (w1 := a) (w2 := w) (w3 := t w) (fun e => hwa e.symm) (fun e => hta e.symm)
        (fun e => hfw e.symm) hxa hat hw1 hw2 h1 h2'
  · exact h1

/-- α₁ = n₁: the vertices x with x ~ t x are the non-fixed ones with one fixed neighbour. -/
theorem alpha1_eq (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id) :
    sumFin (fun x => A x (t x)) = nI A t 1 := by
  unfold nI
  apply sumFin_congr
  intro x
  if hx : t x = x then
    rw [if_pos hx, hx]
    exact hA.1 x
  else
    rw [if_neg hx]
    rcases bin hA x (t x) with h0 | h1
    · have hn : ¬ fixedNbrs A t x = 1 := by
        intro e
        rw [phi_one_aut_edge hA hiso h2 hx e] at h0
        exact absurd h0 (by decide)
      rw [h0, if_neg hn]
    · rw [h1, if_pos (aut_edge_phi_one hA hiso h2 hx h1)]

/-- Double count of fixed / non-fixed edges: S₁ + n₁ + 2 n₂ = 14 α₀. -/
theorem edge_count (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) :
    sumFin (fun a => if t a = a then fixedNbrs A t a else 0) + nI A t 1 + 2 * nI A t 2 =
      14 * alpha0 t := by
  have hrow : ∀ a, (if t a = a then fixedNbrs A t a else 0) +
      (if t a = a then Order3Fixed.nfNbrs A t a else 0) = 14 * (if t a = a then 1 else 0) := by
    intro a
    if ha : t a = a then
      rw [if_pos ha, if_pos ha, if_pos ha]
      have := Order3Fixed.row_split (g := t) hA a
      omega
    else
      rw [if_neg ha, if_neg ha, if_neg ha]
  have hsum := sumFin_congr hrow
  rw [sumFin_add, sumFin_mul_left] at hsum
  have hnf : sumFin (fun a => if t a = a then Order3Fixed.nfNbrs A t a else 0) =
      sumFin (fun x => if t x = x then 0 else fixedNbrs A t x) := by
    have e1 : sumFin (fun a => if t a = a then Order3Fixed.nfNbrs A t a else 0) =
        sumFin (fun a => sumFin (fun x => if t a = a then (if t x = x then 0 else A a x) else 0)) := by
      apply sumFin_congr
      intro a
      if ha : t a = a then
        rw [if_pos ha]
        unfold Order3Fixed.nfNbrs
        apply sumFin_congr
        intro x
        rw [if_pos ha]
      else
        rw [if_neg ha]
        exact (zero_fun_sumFin (fun x => if_neg ha)).symm
    rw [e1, sumFin_swap]
    apply sumFin_congr
    intro x
    if hx : t x = x then
      rw [if_pos hx]
      apply zero_fun_sumFin
      intro a
      if ha : t a = a then rw [if_pos ha, if_pos hx] else rw [if_neg ha]
    else
      rw [if_neg hx]
      unfold fixedNbrs
      apply sumFin_congr
      intro a
      if ha : t a = a then
        rw [if_pos ha, if_pos ha, if_neg hx, hA.2.1 a x]
      else
        rw [if_neg ha, if_neg ha]
  have hphi : sumFin (fun x => if t x = x then 0 else fixedNbrs A t x) =
      nI A t 1 + 2 * nI A t 2 := by
    unfold nI
    rw [← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr
    intro x
    if hx : t x = x then
      rw [if_pos hx, if_pos hx, if_pos hx]
    else
      rw [if_neg hx, if_neg hx, if_neg hx]
      have hle := phi_le_two hA hiso hx
      have hc : fixedNbrs A t x = 0 ∨ fixedNbrs A t x = 1 ∨ fixedNbrs A t x = 2 := by omega
      rcases hc with h | h | h <;> rw [h] <;> decide
  rw [hnf, hphi] at hsum
  unfold alpha0
  omega

end phi

/-! ## Degrees of fixed vertices; local regularity -/

section degrees
variable {A : Matrix99 Nat} {t : Fin 99 → Fin 99}

/-- A fixed vertex with 14 fixed neighbours forces t = id. -/
theorem id_of_14 (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    {a : Fin 99} (ha : t a = a) (h14 : fixedNbrs A t a = 14) : ∀ x, t x = x := by
  have hall := Order3Fixed.all_nbrs_fixed_of_14 hA h14
  intro x
  if hxa : x = a then
    rw [hxa]
    exact ha
  else if hadj : A a x = 1 then
    exact hall x hadj
  else if hgx : t x = x then
    exact hgx
  else
    exfalso
    have hax0 : A a x = 0 := by
      rcases bin hA a x with h0 | h1
      · exact h0
      · exact absurd h1 hadj
    have hs := common_sum_nonadj hA (fun e => hxa e.symm) hax0
    have hle : ∀ w, A a w * A w x ≤ 1 := by
      intro w
      rcases bin hA a w with h1 | h1 <;> rcases bin hA w x with h3 | h3 <;> rw [h1, h3] <;> decide
    obtain ⟨w1, w2, hne, p1, p2⟩ := NoOrder5.two_pos (f := fun w => A a w * A w x) (by omega) hle
    have q1 := NoOrder5.prod_pos (bin hA a w1) (bin hA w1 x) p1
    have q2 := NoOrder5.prod_pos (bin hA a w2) (bin hA w2 x) p2
    have f1 := hall w1 q1.1
    have f2 := hall w2 q2.1
    have hx1 : A w1 (t x) = 1 := by rw [NoOrder5.fixed_inv_left hiso f1]; exact q1.2
    have hx2 : A (t x) w2 = 1 := by rw [NoOrder5.fixed_inv_right hiso f2]; exact symm_adj hA q2.2
    have htxa : t x ≠ a := by
      intro e
      apply hxa
      have h3 := congrArg t e
      rw [tt_eq h2 x, ha] at h3
      exact h3
    exact Order3Fixed.no_three_common hA (a := w1) (b := w2) hne (w1 := a) (w2 := x) (w3 := t x)
      (fun e => hxa e.symm) (fun e => htxa e.symm) (fun e => hgx e.symm)
      (symm_adj hA q1.1) q2.1 q1.2 (symm_adj hA q2.2) hx1 hx2

/-- For a nontrivial involution, a fixed vertex has an even number ≤ 12 of fixed neighbours. -/
theorem deg_cases (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    (hnt : ∃ i, t i ≠ i) {a : Fin 99} (ha : t a = a) :
    fixedNbrs A t a = 0 ∨ fixedNbrs A t a = 2 ∨ fixedNbrs A t a = 4 ∨ fixedNbrs A t a = 6 ∨
      fixedNbrs A t a = 8 ∨ fixedNbrs A t a = 10 ∨ fixedNbrs A t a = 12 := by
  obtain ⟨K, hK⟩ := fixed_nbr_even hA hiso ha
  have hle := fixedNbrs_le (g := t) a hA
  have h14 : fixedNbrs A t a ≠ 14 := by
    intro e
    obtain ⟨i, hi⟩ := hnt
    exact hi (id_of_14 hA hiso h2 ha e i)
  omega

/-- Fixed neighbours of a other than b and m. -/
abbrev XSet (A : Matrix99 Nat) (t : Fin 99 → Fin 99) (a b m x : Fin 99) : Prop :=
  t x = x ∧ A a x = 1 ∧ x ≠ b ∧ x ≠ m

theorem fixedNbrs_split (hA : ConwayAdj A) {a b m : Fin 99} (hb : t b = b) (hm : t m = m)
    (hab : A a b = 1) (ham : A a m = 1) (hbm : b ≠ m) :
    fixedNbrs A t a = sumFin (fun x => if XSet A t a b m x then (1 : Nat) else 0) + 2 := by
  have hX : ∀ x, (if t x = x then A a x else 0) =
      (if XSet A t a b m x then (1 : Nat) else 0) + (if x = b then 1 else 0) +
        (if x = m then 1 else 0) := by
    intro x
    if hxb : x = b then
      subst hxb
      have hn : ¬ XSet A t a x m x := fun h => h.2.2.1 rfl
      rw [if_pos hb, if_neg hn, if_pos rfl, if_neg hbm, hab]
    else if hxm : x = m then
      subst hxm
      have hn : ¬ XSet A t a b x x := fun h => h.2.2.2 rfl
      rw [if_pos hm, if_neg hn, if_neg hxb, if_pos rfl, ham]
    else
      rw [if_neg hxb, if_neg hxm]
      if hfx : t x = x then
        rw [if_pos hfx]
        rcases bin hA a x with h0 | h1
        · have hn : ¬ XSet A t a b m x := by
            intro h
            have h' := h.2.1
            rw [h0] at h'
            exact absurd h' (by decide)
          rw [if_neg hn, h0]
        · have hp : XSet A t a b m x := ⟨hfx, h1, hxb, hxm⟩
          rw [if_pos hp, h1]
      else
        rw [if_neg hfx, if_neg (fun h => hfx h.1)]
  unfold fixedNbrs
  rw [sumFin_congr hX, sumFin_add, sumFin_add, sumFin_eq_single b (fun _ => 1),
    sumFin_eq_single m (fun _ => 1)]

/-- Local regularity (one direction): adjacent fixed vertices a, b satisfy D a ≤ D b. -/
theorem reg_le (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    {a b : Fin 99} (ha : t a = a) (hb : t b = b) (hab : A a b = 1) :
    fixedNbrs A t a ≤ fixedNbrs A t b := by
  obtain ⟨ham, hmb⟩ := cn_spec hA hab
  have hm : t (cn A a b) = cn A a b := cn_fixed hA hiso ha hb hab ham hmb
  have hmb_ne : cn A a b ≠ b := Order3Fixed.ne_of_adj hA hmb
  have hma_ne : cn A a b ≠ a := fun e => Order3Fixed.ne_of_adj hA ham e.symm
  have hbm : A b (cn A a b) = 1 := symm_adj hA hmb
  have hXs := fixedNbrs_split (t := t) hA hb hm hab ham (fun e => hmb_ne e.symm)
  have hYs := fixedNbrs_split (t := t) hA ha hm (symm_adj hA hab) hbm (fun e => hma_ne e.symm)
  -- step 1: every x in X has a partner y in Y with x ~ y
  have hstep1 : ∀ x, (if XSet A t a b (cn A a b) x then (1 : Nat) else 0) ≤
      sumFin (fun y => if XSet A t a b (cn A a b) x ∧ XSet A t b a (cn A a b) y ∧ A x y = 1
        then (1 : Nat) else 0) := by
    intro x
    if hXx : XSet A t a b (cn A a b) x then
      rw [if_pos hXx]
      obtain ⟨hfx, hax, hxb, hxm⟩ := hXx
      have hxb0 : A x b = 0 := by
        rcases bin hA x b with h0 | h1
        · exact h0
        · exact absurd (common_unique hA hab hax h1 ham hmb) hxm
      have hs := common_sum_nonadj hA hxb hxb0
      have hxa : A x a = 1 := symm_adj hA hax
      obtain ⟨y, hya, hy⟩ := Order3Fixed.o3_exists_other (fun w => A x w * A w b) a (by
        show A x a * A a b + 1 ≤ sumFin (fun w => A x w * A w b)
        rw [hxa, hab, hs]
        decide)
      obtain ⟨hxy, hyb⟩ := Order3Fixed.prod_one hA hy
      have hty : t y = y := by
        if e : t y = y then
          exact e
        else
          exfalso
          have h1 : A x (t y) = 1 := by rw [NoOrder5.fixed_inv_left hiso hfx]; exact hxy
          have h3 : A (t y) b = 1 := by rw [NoOrder5.fixed_inv_right hiso hb]; exact hyb
          have hta : t y ≠ a := by
            intro e2
            apply hya
            have h4 := congrArg t e2
            rw [tt_eq h2 y, ha] at h4
            exact h4
          exact Order3Fixed.no_three_common hA (a := x) (b := b) hxb (w1 := a) (w2 := y)
            (w3 := t y) (fun e3 => hya e3.symm) (fun e3 => hta e3.symm) (fun e3 => e e3.symm)
            hxa hab hxy hyb h1 h3
      have hym : y ≠ cn A a b := by
        intro e
        rw [e] at hxy
        exact hxb (common_unique hA ham hab hbm hax hxy).symm
      have hpos := sumFin_elem_le (fun y => if XSet A t a b (cn A a b) x ∧
        XSet A t b a (cn A a b) y ∧ A x y = 1 then (1 : Nat) else 0) y
      rw [if_pos ⟨⟨hfx, hax, hxb, hxm⟩, ⟨hty, symm_adj hA hyb, hya, hym⟩, hxy⟩] at hpos
      exact hpos
    else
      rw [if_neg hXx]
      exact Nat.zero_le _
  -- step 2: every y in Y has at most one partner x in X
  have hstep2 : ∀ y, sumFin (fun x => if XSet A t a b (cn A a b) x ∧ XSet A t b a (cn A a b) y ∧
      A x y = 1 then (1 : Nat) else 0) ≤
      (if XSet A t b a (cn A a b) y then (1 : Nat) else 0) := by
    intro y
    if hYy : XSet A t b a (cn A a b) y then
      rw [if_pos hYy]
      if hge : 2 ≤ sumFin (fun x => if XSet A t a b (cn A a b) x ∧ XSet A t b a (cn A a b) y ∧
          A x y = 1 then (1 : Nat) else 0) then
        exfalso
        obtain ⟨x1, x2, hne, p1, p2⟩ := NoOrder5.two_pos hge (fun x => ind_le_one _)
        have g1 : XSet A t a b (cn A a b) x1 ∧ XSet A t b a (cn A a b) y ∧ A x1 y = 1 := by
          if c : XSet A t a b (cn A a b) x1 ∧ XSet A t b a (cn A a b) y ∧ A x1 y = 1 then
            exact c
          else
            rw [if_neg c] at p1
            exact absurd p1 (by decide)
        have g2 : XSet A t a b (cn A a b) x2 ∧ XSet A t b a (cn A a b) y ∧ A x2 y = 1 := by
          if c : XSet A t a b (cn A a b) x2 ∧ XSet A t b a (cn A a b) y ∧ A x2 y = 1 then
            exact c
          else
            rw [if_neg c] at p2
            exact absurd p2 (by decide)
        exact Order3Fixed.no_three_common hA (a := a) (b := y) (fun e => hYy.2.2.1 e.symm)
          (w1 := b) (w2 := x1) (w3 := x2) (fun e => g1.1.2.2.1 e.symm)
          (fun e => g2.1.2.2.1 e.symm) hne hab hYy.2.1 g1.1.2.1 g1.2.2 g2.1.2.1 g2.2.2
      else
        omega
    else
      rw [if_neg hYy]
      apply Nat.le_of_eq
      apply zero_fun_sumFin
      intro x
      rw [if_neg (fun h => hYy h.2.1)]
  have hsum1 := sumFin_le hstep1
  have hsum2 := sumFin_le hstep2
  rw [sumFin_swap] at hsum1
  omega

theorem reg_eq (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    {a b : Fin 99} (ha : t a = a) (hb : t b = b) (hab : A a b = 1) :
    fixedNbrs A t b = fixedNbrs A t a := by
  have h1 := reg_le hA hiso h2 ha hb hab
  have h3 := reg_le hA hiso h2 hb ha (symm_adj hA hab)
  omega

end degrees

/-! ## Per-vertex identity: 2α₀ = 2 + D² + R, R + D ≤ 14 -/

/-- Fixed non-neighbours of `a` other than `a`. -/
abbrev PSet (A : Matrix99 Nat) (t : Fin 99 → Fin 99) (a c : Fin 99) : Prop :=
  t c = c ∧ c ≠ a ∧ A a c = 0

/-- Number of fixed common neighbours of a and c. -/
def qv (A : Matrix99 Nat) (t : Fin 99 → Fin 99) (a c : Fin 99) : Nat :=
  sumFin (fun w => if t w = w then A a w * A w c else 0)

/-- Number of non-fixed common neighbours of a and c. -/
def rv (A : Matrix99 Nat) (t : Fin 99 → Fin 99) (a c : Fin 99) : Nat :=
  sumFin (fun w => if t w = w then 0 else A a w * A w c)

def Pcnt (A : Matrix99 Nat) (t : Fin 99 → Fin 99) (a : Fin 99) : Nat :=
  sumFin (fun c => if PSet A t a c then (1 : Nat) else 0)

def Qa (A : Matrix99 Nat) (t : Fin 99 → Fin 99) (a : Fin 99) : Nat :=
  sumFin (fun c => if PSet A t a c then qv A t a c else 0)

def Ra (A : Matrix99 Nat) (t : Fin 99 → Fin 99) (a : Fin 99) : Nat :=
  sumFin (fun c => if PSet A t a c then rv A t a c else 0)

/-- `Σ_c Σ_w [P c] (if fixed w then X else Y)` as `Σ_w (fixed-weight) * Σ_c [P c] A w c`. -/
theorem ite_sum_pull {n : Nat} (P : Fin n → Prop) [DecidablePred P] (g : Fin n → Fin n → Nat)
    (c : Fin n) : (if P c then sumFin (fun w => g c w) else 0) =
      sumFin (fun w => if P c then g c w else 0) := by
  if hp : P c then
    rw [if_pos hp]
    apply sumFin_congr
    intro w
    rw [if_pos hp]
  else
    rw [if_neg hp]
    exact (zero_fun_sumFin (fun w => if_neg hp)).symm

section pervertex
variable {A : Matrix99 Nat} {t : Fin 99 → Fin 99}

/-- α₀ = 1 + D a + #P-set, for a fixed vertex a. -/
theorem alpha0_split (hA : ConwayAdj A) {a : Fin 99} (ha : t a = a) :
    alpha0 t = 1 + fixedNbrs A t a + Pcnt A t a := by
  have hpt : ∀ c, (if t c = c then (1 : Nat) else 0) =
      (if c = a then 1 else 0) + (if t c = c then A a c else 0) +
        (if PSet A t a c then 1 else 0) := by
    intro c
    if hca : c = a then
      rw [hca]
      have hn : ¬ PSet A t a a := fun h => h.2.1 rfl
      rw [if_pos ha, if_pos rfl, if_pos ha, if_neg hn, hA.1 a]
    else
      rw [if_neg hca]
      if hfc : t c = c then
        rw [if_pos hfc, if_pos hfc]
        rcases bin hA a c with h0 | h1
        · have hp : PSet A t a c := ⟨hfc, hca, h0⟩
          rw [if_pos hp, h0]
        · have hn : ¬ PSet A t a c := by
            intro h
            have h' := h.2.2
            rw [h1] at h'
            exact absurd h' (by decide)
          rw [if_neg hn, h1]
      else
        have hn : ¬ PSet A t a c := fun h => hfc h.1
        rw [if_neg hfc, if_neg hfc, if_neg hn]
  unfold alpha0 Pcnt fixedNbrs
  rw [sumFin_congr hpt, sumFin_add, sumFin_add, sumFin_eq_single a (fun _ => 1)]

/-- Q a + R a = 2 · #P-set. -/
theorem QR_sum (hA : ConwayAdj A) (a : Fin 99) : Qa A t a + Ra A t a = 2 * Pcnt A t a := by
  unfold Qa Ra Pcnt
  rw [← sumFin_add, ← sumFin_mul_left]
  apply sumFin_congr
  intro c
  if hp : PSet A t a c then
    rw [if_pos hp, if_pos hp, if_pos hp]
    have hs := common_sum_nonadj hA (a := a) (b := c) (fun e => hp.2.1 e.symm) hp.2.2
    unfold qv rv
    rw [← sumFin_add]
    have hpt : ∀ w, (if t w = w then A a w * A w c else 0) + (if t w = w then 0 else A a w * A w c) =
        A a w * A w c := by
      intro w
      if hw : t w = w then
        rw [if_pos hw, if_pos hw, Nat.add_zero]
      else
        rw [if_neg hw, if_neg hw, Nat.zero_add]
    rw [sumFin_congr hpt, hs]
  else
    rw [if_neg hp, if_neg hp, if_neg hp]

/-- For fixed adjacent a, w: Σ_c [P(a,c)] A w c + 2 = D w. -/
theorem inner_fixed (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j)
    {a w : Fin 99} (ha : t a = a) (hw : t w = w) (haw : A a w = 1) :
    sumFin (fun c => if PSet A t a c then A w c else 0) + 2 = fixedNbrs A t w := by
  obtain ⟨ham, hmw⟩ := cn_spec hA haw
  have hm : t (cn A a w) = cn A a w := cn_fixed hA hiso ha hw haw ham hmw
  have hma : cn A a w ≠ a := fun e => Order3Fixed.ne_of_adj hA ham e.symm
  have hpt : ∀ c, (if t c = c then A w c else 0) =
      (if PSet A t a c then A w c else 0) + (if c = a then 1 else 0) +
        (if c = cn A a w then 1 else 0) := by
    intro c
    if hca : c = a then
      rw [hca]
      have hn : ¬ PSet A t a a := fun h => h.2.1 rfl
      rw [if_pos ha, if_neg hn, if_pos rfl, if_neg (fun e => hma e.symm), symm_adj hA haw]
    else if hcm : c = cn A a w then
      rw [hcm]
      have hn : ¬ PSet A t a (cn A a w) := by
        intro h
        have h' := h.2.2
        rw [ham] at h'
        exact absurd h' (by decide)
      rw [if_pos hm, if_neg hn, if_neg hma, if_pos rfl, symm_adj hA hmw]
    else
      rw [if_neg hca, if_neg hcm]
      if hfc : t c = c then
        rw [if_pos hfc]
        rcases bin hA a c with h0 | h1
        · have hp : PSet A t a c := ⟨hfc, hca, h0⟩
          simp only [if_pos hp, Nat.add_zero]
        · have hn : ¬ PSet A t a c := by
            intro h
            have h' := h.2.2
            rw [h1] at h'
            exact absurd h' (by decide)
          rw [if_neg hn]
          rcases bin hA w c with h3 | h3
          · rw [h3]
          · exact absurd (common_unique hA haw h1 (symm_adj hA h3) ham hmw) hcm
      else
        have hn : ¬ PSet A t a c := fun h => hfc h.1
        rw [if_neg hfc, if_neg hn]
  unfold fixedNbrs
  rw [sumFin_congr hpt, sumFin_add, sumFin_add, sumFin_eq_single a (fun _ => 1),
    sumFin_eq_single (cn A a w) (fun _ => 1)]

/-- Q a + 2 D a = D a · D a (uses local regularity). -/
theorem Q_eq (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    {a : Fin 99} (ha : t a = a) :
    Qa A t a + 2 * fixedNbrs A t a = fixedNbrs A t a * fixedNbrs A t a := by
  have e1 : Qa A t a = sumFin (fun w => (if t w = w then A a w else 0) *
      sumFin (fun c => if PSet A t a c then A w c else 0)) := by
    unfold Qa qv
    rw [sumFin_congr (fun c => ite_sum_pull (fun c => PSet A t a c)
      (fun c w => if t w = w then A a w * A w c else 0) c), sumFin_swap]
    apply sumFin_congr
    intro w
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro c
    if hw : t w = w then
      if hp : PSet A t a c then
        simp only [if_pos hp, if_pos hw]
      else
        simp only [if_neg hp, if_pos hw, Nat.mul_zero]
    else
      if hp : PSet A t a c then
        simp only [if_pos hp, if_neg hw, Nat.zero_mul]
      else
        simp only [if_neg hp, if_neg hw, Nat.zero_mul]
  have hpt : ∀ w, (if t w = w then A a w else 0) *
      sumFin (fun c => if PSet A t a c then A w c else 0) + 2 * (if t w = w then A a w else 0) =
      (if t w = w then A a w else 0) * fixedNbrs A t a := by
    intro w
    if hw : t w = w then
      rw [if_pos hw]
      rcases bin hA a w with h0 | h1
      · rw [h0, Nat.zero_mul, Nat.zero_mul]
      · rw [h1, Nat.one_mul, Nat.one_mul, ← reg_eq hA hiso h2 ha hw h1,
          ← inner_fixed hA hiso ha hw h1]
    else
      rw [if_neg hw, Nat.zero_mul, Nat.zero_mul]
  have hs := sumFin_congr hpt
  rw [sumFin_add, sumFin_mul_left, sumFin_mul_right] at hs
  rw [e1]
  unfold fixedNbrs at hs ⊢
  exact hs

/-- R a + D a ≤ 14. -/
theorem R_le (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j)
    {a : Fin 99} (ha : t a = a) : Ra A t a + fixedNbrs A t a ≤ 14 := by
  have e1 : Ra A t a = sumFin (fun w => (if t w = w then 0 else A a w) *
      sumFin (fun c => if PSet A t a c then A w c else 0)) := by
    unfold Ra rv
    rw [sumFin_congr (fun c => ite_sum_pull (fun c => PSet A t a c)
      (fun c w => if t w = w then 0 else A a w * A w c) c), sumFin_swap]
    apply sumFin_congr
    intro w
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro c
    if hw : t w = w then
      if hp : PSet A t a c then
        simp only [if_pos hp, if_pos hw, Nat.zero_mul]
      else
        simp only [if_neg hp, if_pos hw, Nat.zero_mul]
    else
      if hp : PSet A t a c then
        simp only [if_pos hp, if_neg hw]
      else
        simp only [if_neg hp, if_neg hw, Nat.mul_zero]
  have hpt : ∀ w, (if t w = w then 0 else A a w) *
      sumFin (fun c => if PSet A t a c then A w c else 0) ≤ (if t w = w then 0 else A a w) := by
    intro w
    if hw : t w = w then
      rw [if_pos hw, Nat.zero_mul]
      exact Nat.le_refl 0
    else
      rw [if_neg hw]
      rcases bin hA a w with h0 | h1
      · rw [h0, Nat.zero_mul]
        exact Nat.le_refl 0
      · rw [h1, Nat.one_mul]
        have hin : ∀ c, (if PSet A t a c then A w c else 0) + (if c = a then 1 else 0) ≤
            (if t c = c then A w c else 0) := by
          intro c
          if hca : c = a then
            rw [hca]
            have hn : ¬ PSet A t a a := fun h => h.2.1 rfl
            rw [if_neg hn, if_pos rfl, if_pos ha, symm_adj hA h1]
            decide
          else
            rw [if_neg hca, Nat.add_zero]
            if hp : PSet A t a c then
              rw [if_pos hp, if_pos hp.1]
              exact Nat.le_refl _
            else
              rw [if_neg hp]
              exact Nat.zero_le _
        have hs := sumFin_le hin
        rw [sumFin_add, sumFin_eq_single a (fun _ => 1)] at hs
        have hphi := phi_le_two hA hiso hw
        unfold fixedNbrs at hphi
        omega
  have hs := sumFin_le hpt
  have hr := Order3Fixed.row_split (g := t) hA a
  rw [← e1] at hs
  unfold Order3Fixed.nfNbrs at hr
  omega

/-- Per-vertex identity: 2α₀ = 2 + D a · D a + R a, and R a + D a ≤ 14. -/
theorem per_vertex (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    {a : Fin 99} (ha : t a = a) :
    2 * alpha0 t = 2 + fixedNbrs A t a * fixedNbrs A t a + Ra A t a ∧
      Ra A t a + fixedNbrs A t a ≤ 14 := by
  have h1 := alpha0_split (t := t) hA ha
  have h3 := QR_sum (t := t) hA a
  have h4 := Q_eq hA hiso h2 ha
  have h5 := R_le hA hiso ha
  constructor
  · omega
  · exact h5

end pervertex

#print axioms sum_ge_two
#print axioms cn_fixed
#print axioms swap_common
#print axioms phi_le_two
#print axioms alpha1_eq
#print axioms edge_count
#print axioms id_of_14
#print axioms deg_cases
#print axioms reg_eq
#print axioms per_vertex

end InvolutionFixed
end Matrix99
