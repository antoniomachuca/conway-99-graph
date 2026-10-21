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
    (h2 : t^[2] = id) {x : Fin 99} (_hx : t x ≠ x) (he : A x (t x) = 1) :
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

/-! ## Global identities -/

section global
variable {A : Matrix99 Nat} {t : Fin 99 → Fin 99}

/-- Σ_{a ∈ Ω} R a = 2 n₂. -/
theorem R_total (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) :
    sumFin (fun a => if t a = a then Ra A t a else 0) = 2 * nI A t 2 := by
  have e1 : sumFin (fun a => if t a = a then Ra A t a else 0) =
      sumFin (fun a => sumFin (fun c => sumFin (fun w =>
        if t a = a ∧ PSet A t a c ∧ ¬ t w = w then A a w * A w c else 0))) := by
    apply sumFin_congr
    intro a
    if ha : t a = a then
      rw [if_pos ha]
      unfold Ra
      apply sumFin_congr
      intro c
      if hp : PSet A t a c then
        rw [if_pos hp]
        unfold rv
        apply sumFin_congr
        intro w
        if hw : t w = w then
          have hn : ¬ (t a = a ∧ PSet A t a c ∧ ¬ t w = w) := fun h => h.2.2 hw
          rw [if_pos hw, if_neg hn]
        else
          have hq : t a = a ∧ PSet A t a c ∧ ¬ t w = w := ⟨ha, hp, hw⟩
          rw [if_neg hw, if_pos hq]
      else
        rw [if_neg hp]
        exact (zero_fun_sumFin (fun w => if_neg (fun h => hp h.2.1))).symm
    else
      rw [if_neg ha]
      exact (zero_fun_sumFin (fun c => zero_fun_sumFin (fun w => if_neg (fun h => ha h.1)))).symm
  have e2 : sumFin (fun a => sumFin (fun c => sumFin (fun w =>
        if t a = a ∧ PSet A t a c ∧ ¬ t w = w then A a w * A w c else 0))) =
      sumFin (fun w => sumFin (fun a => sumFin (fun c =>
        if t a = a ∧ PSet A t a c ∧ ¬ t w = w then A a w * A w c else 0))) := by
    rw [sumFin_congr (fun a => sumFin_swap (fun c w =>
      if t a = a ∧ PSet A t a c ∧ ¬ t w = w then A a w * A w c else 0))]
    exact sumFin_swap (fun a w => sumFin (fun c =>
      if t a = a ∧ PSet A t a c ∧ ¬ t w = w then A a w * A w c else 0))
  have e3 : ∀ w, sumFin (fun a => sumFin (fun c =>
        if t a = a ∧ PSet A t a c ∧ ¬ t w = w then A a w * A w c else 0)) =
      2 * (if t w = w then 0 else if fixedNbrs A t w = 2 then (1 : Nat) else 0) := by
    intro w
    if hw : t w = w then
      rw [if_pos hw, Nat.mul_zero]
      exact zero_fun_sumFin (fun a => zero_fun_sumFin (fun c => if_neg (fun h => h.2.2 hw)))
    else
      rw [if_neg hw]
      have hpt : ∀ a c, (if t a = a ∧ PSet A t a c ∧ ¬ t w = w then A a w * A w c else 0) +
          (if t a = a ∧ c = a then A a w else 0) =
          (if t a = a then A a w else 0) * (if t c = c then A w c else 0) := by
        intro a c
        if ha : t a = a then
          if hc : t c = c then
            if hca : c = a then
              have hn : ¬ (t a = a ∧ PSet A t a c ∧ ¬ t w = w) := fun h => h.2.1.2.1 hca
              rw [if_neg hn, if_pos ⟨ha, hca⟩, if_pos ha, if_pos hc, hca, hA.2.1 w a,
                sq_bin hA a w, Nat.zero_add]
            else
              have hn2 : ¬ (t a = a ∧ c = a) := fun h => hca h.2
              rw [if_neg hn2, if_pos ha, if_pos hc, Nat.add_zero]
              rcases bin hA a w with h0 | h1
              · rw [h0, Nat.zero_mul, ite_self]
              · rcases bin hA w c with h3 | h3
                · rw [h3, Nat.mul_zero, ite_self]
                · have hac0 : A a c = 0 := by
                    rcases bin hA a c with h | h
                    · exact h
                    · exact absurd (cn_fixed hA hiso ha hc h h1 h3) hw
                  have hq : t a = a ∧ PSet A t a c ∧ ¬ t w = w := ⟨ha, ⟨hc, hca, hac0⟩, hw⟩
                  rw [if_pos hq]
          else
            have hn : ¬ (t a = a ∧ PSet A t a c ∧ ¬ t w = w) := fun h => hc h.2.1.1
            have hn2 : ¬ (t a = a ∧ c = a) := fun h => hc (h.2 ▸ ha)
            rw [if_neg hn, if_neg hn2, if_pos ha, if_neg hc, Nat.mul_zero]
        else
          have hn : ¬ (t a = a ∧ PSet A t a c ∧ ¬ t w = w) := fun h => ha h.1
          have hn2 : ¬ (t a = a ∧ c = a) := fun h => ha h.1
          rw [if_neg hn, if_neg hn2, if_neg ha, Nat.zero_mul]
      have hrow : ∀ a, sumFin (fun c =>
            if t a = a ∧ PSet A t a c ∧ ¬ t w = w then A a w * A w c else 0) +
          (if t a = a then A a w else 0) = (if t a = a then A a w else 0) * fixedNbrs A t w := by
        intro a
        have hsingle : sumFin (fun c => if t a = a ∧ c = a then A a w else 0) =
            (if t a = a then A a w else 0) := by
          have hp2 : ∀ c, (if t a = a ∧ c = a then A a w else 0) =
              (if c = a then (if t a = a then A a w else 0) else 0) := by
            intro c
            if hca : c = a then
              rw [if_pos hca]
              if ha : t a = a then
                rw [if_pos ⟨ha, hca⟩, if_pos ha]
              else
                rw [if_neg (fun h => ha h.1), if_neg ha]
            else
              rw [if_neg hca, if_neg (fun h => hca h.2)]
          rw [sumFin_congr hp2]
          exact sumFin_eq_single a (fun _ => if t a = a then A a w else 0)
        have h3 : sumFin (fun c =>
              if t a = a ∧ PSet A t a c ∧ ¬ t w = w then A a w * A w c else 0) +
            sumFin (fun c => if t a = a ∧ c = a then A a w else 0) =
            (if t a = a then A a w else 0) * sumFin (fun c => if t c = c then A w c else 0) := by
          rw [← sumFin_add, sumFin_congr (hpt a), sumFin_mul_left]
        rw [hsingle] at h3
        exact h3
      have hsum := sumFin_congr hrow
      rw [sumFin_add, sumFin_mul_right] at hsum
      have hphi_sym : sumFin (fun a => if t a = a then A a w else 0) = fixedNbrs A t w := by
        unfold fixedNbrs
        apply sumFin_congr
        intro a
        if ha : t a = a then rw [if_pos ha, if_pos ha, hA.2.1 a w] else rw [if_neg ha, if_neg ha]
      rw [hphi_sym] at hsum
      have hle := phi_le_two hA hiso hw
      have hc : fixedNbrs A t w = 0 ∨ fixedNbrs A t w = 1 ∨ fixedNbrs A t w = 2 := by omega
      rcases hc with h | h | h
      · rw [h] at hsum
        rw [h, if_neg (by decide : ¬ (0 : Nat) = 2)]
        omega
      · rw [h] at hsum
        rw [h, if_neg (by decide : ¬ (1 : Nat) = 2)]
        omega
      · rw [h] at hsum
        rw [h, if_pos rfl]
        omega
  rw [e1, e2, sumFin_congr e3, sumFin_mul_left]
  rfl

/-- n₁ + n₂ + α₀ ≤ 99. -/
theorem count_le (A : Matrix99 Nat) (t : Fin 99 → Fin 99) :
    nI A t 1 + nI A t 2 + alpha0 t ≤ 99 := by
  have hpt : ∀ x, (if t x = x then 0 else if fixedNbrs A t x = 1 then (1 : Nat) else 0) +
      (if t x = x then 0 else if fixedNbrs A t x = 2 then (1 : Nat) else 0) +
      (if t x = x then (1 : Nat) else 0) ≤ 1 := by
    intro x
    if hx : t x = x then
      rw [if_pos hx, if_pos hx, if_pos hx]
      exact Nat.le_refl _
    else
      rw [if_neg hx, if_neg hx, if_neg hx]
      if h1 : fixedNbrs A t x = 1 then
        rw [if_pos h1, if_neg (by rw [h1]; decide)]
        exact Nat.le_refl _
      else
        rw [if_neg h1]
        if h2 : fixedNbrs A t x = 2 then
          rw [if_pos h2]
          exact Nat.le_refl _
        else
          rw [if_neg h2]
          exact Nat.zero_le _
  have hs := sumFin_le hpt
  have h99 : sumFin (fun _ : Fin 99 => (1 : Nat)) = 99 := by decide
  rw [sumFin_add, sumFin_add, h99] at hs
  unfold nI alpha0
  exact hs

/-- Summed per-vertex identity: 2α₀·α₀ = 2α₀ + S₂ + 2 n₂. -/
theorem pv_sum (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id) :
    2 * alpha0 t * alpha0 t = 2 * alpha0 t +
      sumFin (fun a => if t a = a then fixedNbrs A t a * fixedNbrs A t a else 0) +
      2 * nI A t 2 := by
  have hpt : ∀ a, (if t a = a then 2 * alpha0 t else 0) =
      2 * (if t a = a then (1 : Nat) else 0) +
        (if t a = a then fixedNbrs A t a * fixedNbrs A t a else 0) +
        (if t a = a then Ra A t a else 0) := by
    intro a
    if ha : t a = a then
      rw [if_pos ha, if_pos ha, if_pos ha, if_pos ha]
      have hp := (per_vertex hA hiso h2 ha).1
      omega
    else
      rw [if_neg ha, if_neg ha, if_neg ha, if_neg ha]
  have hs := sumFin_congr hpt
  have hl : sumFin (fun a => if t a = a then 2 * alpha0 t else 0) = 2 * alpha0 t * alpha0 t := by
    have hp2 : ∀ a, (if t a = a then 2 * alpha0 t else 0) =
        2 * alpha0 t * (if t a = a then (1 : Nat) else 0) := by
      intro a
      if ha : t a = a then rw [if_pos ha, if_pos ha, Nat.mul_one] else rw [if_neg ha, if_neg ha, Nat.mul_zero]
    rw [sumFin_congr hp2, sumFin_mul_left]
    rfl
  rw [hl, sumFin_add, sumFin_add, sumFin_mul_left, R_total hA hiso] at hs
  unfold alpha0 at hs ⊢
  omega

end global

/-! ## Multiplicity and the α₀ = 5 triangle case -/

section special
variable {A : Matrix99 Nat} {t : Fin 99 → Fin 99}

/-- A fixed vertex a and its fixed neighbours all have degree D a. -/
theorem mult (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    {a : Fin 99} (ha : t a = a) :
    fixedNbrs A t a + 1 ≤
      sumFin (fun b => if t b = b ∧ fixedNbrs A t b = fixedNbrs A t a then (1 : Nat) else 0) := by
  have hpt : ∀ b, (if t b = b then A a b else 0) + (if b = a then 1 else 0) ≤
      (if t b = b ∧ fixedNbrs A t b = fixedNbrs A t a then (1 : Nat) else 0) := by
    intro b
    if hba : b = a then
      rw [hba, if_pos ha, hA.1 a, if_pos rfl, if_pos ⟨ha, rfl⟩]
      exact Nat.le_refl _
    else
      rw [if_neg hba, Nat.add_zero]
      if hb : t b = b then
        rw [if_pos hb]
        rcases bin hA a b with h0 | h1
        · rw [h0]
          exact Nat.zero_le _
        · rw [h1, if_pos ⟨hb, reg_eq hA hiso h2 ha hb h1⟩]
          exact Nat.le_refl _
      else
        rw [if_neg hb]
        exact Nat.zero_le _
  have hs := sumFin_le hpt
  rw [sumFin_add, sumFin_eq_single a (fun _ => 1)] at hs
  have hD : fixedNbrs A t a = sumFin (fun b => if t b = b then A a b else 0) := rfl
  omega

/-- Fixed neighbours of a fixed vertex v with D v = 2 are exactly its two known ones. -/
theorem two_nbrs {v p q : Fin 99} (hD : fixedNbrs A t v = 2) (hpq : p ≠ q)
    (hp : t p = p) (hq : t q = q) (hvp : A v p = 1) (hvq : A v q = 1) :
    ∀ d, t d = d → A v d = 1 → d = p ∨ d = q := by
  intro d hd hvd
  if hdp : d = p then
    exact Or.inl hdp
  else if hdq : d = q then
    exact Or.inr hdq
  else
    exfalso
    have h3 := Order3Fixed.sum_ge_three (fun x => if t x = x then A v x else 0) (x := p) (y := q)
      (z := d) hpq (fun e => hdp e.symm) (fun e => hdq e.symm)
      (by show 1 ≤ (if t p = p then A v p else 0); rw [if_pos hp, hvp]; exact Nat.le_refl 1)
      (by show 1 ≤ (if t q = q then A v q else 0); rw [if_pos hq, hvq]; exact Nat.le_refl 1)
      (by show 1 ≤ (if t d = d then A v d else 0); rw [if_pos hd, hvd]; exact Nat.le_refl 1)
    have hD' : sumFin (fun x => if t x = x then A v x else 0) = 2 := hD
    omega

/-- α₀ = 5 with every fixed vertex of degree 2 is impossible. -/
theorem five_all_two_false (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j)
    (h5 : alpha0 t = 5) (hall : ∀ b, t b = b → fixedNbrs A t b = 2) : False := by
  have h5' : sumFin (fun x => if t x = x then (1 : Nat) else 0) = 5 := h5
  obtain ⟨a, ha1⟩ := NoOrder5.exists_pos (f := fun x => if t x = x then (1 : Nat) else 0)
    (by omega)
  have ha : t a = a := by
    if e : t a = a then exact e else
      rw [if_neg e] at ha1
      exact absurd ha1 (by decide)
  have hDa : sumFin (fun x => if t x = x then A a x else 0) = 2 := hall a ha
  obtain ⟨b, hb1⟩ := NoOrder5.exists_pos (f := fun x => if t x = x then A a x else 0) (by omega)
  obtain ⟨hb, hab⟩ := Order3Fixed.ite_pos_fixed hA hb1
  obtain ⟨ham, hmb⟩ := cn_spec hA hab
  have hm : t (cn A a b) = cn A a b := cn_fixed hA hiso ha hb hab ham hmb
  have hne_ab : a ≠ b := Order3Fixed.ne_of_adj hA hab
  have hne_am : a ≠ cn A a b := Order3Fixed.ne_of_adj hA ham
  have hne_bm : b ≠ cn A a b := fun e => Order3Fixed.ne_of_adj hA hmb e.symm
  have nA := two_nbrs (t := t) (A := A) (hall a ha) hne_bm hb hm hab ham
  have nB := two_nbrs (t := t) (A := A) (hall b hb) hne_am ha hm (symm_adj hA hab) (symm_adj hA hmb)
  have nM := two_nbrs (t := t) (A := A) (hall (cn A a b) hm) hne_ab ha hb (symm_adj hA ham) hmb
  -- a fourth fixed vertex x
  have hpt : ∀ x, (if t x = x then (1 : Nat) else 0) =
      (if x = a then 1 else 0) + (if x = b then 1 else 0) + (if x = cn A a b then 1 else 0) +
        (if t x = x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ cn A a b then 1 else 0) := by
    intro x
    if hxa : x = a then
      rw [hxa, if_pos ha, if_pos rfl, if_neg hne_ab, if_neg hne_am,
        if_neg (fun h => h.2.1 rfl)]
    else if hxb : x = b then
      rw [hxb, if_pos hb, if_neg (fun e => hne_ab e.symm), if_pos rfl, if_neg hne_bm,
        if_neg (fun h => h.2.2.1 rfl)]
    else if hxm : x = cn A a b then
      rw [hxm, if_pos hm, if_neg (fun e => hne_am e.symm), if_neg (fun e => hne_bm e.symm),
        if_pos rfl, if_neg (fun h => h.2.2.2 rfl)]
    else
      rw [if_neg hxa, if_neg hxb, if_neg hxm]
      if hx : t x = x then
        rw [if_pos hx, if_pos ⟨hx, hxa, hxb, hxm⟩]
      else
        rw [if_neg hx, if_neg (fun h => hx h.1)]
  have hs := sumFin_congr hpt
  rw [sumFin_add, sumFin_add, sumFin_add, sumFin_eq_single a (fun _ => 1),
    sumFin_eq_single b (fun _ => 1), sumFin_eq_single (cn A a b) (fun _ => 1)] at hs
  obtain ⟨x, hx1⟩ := NoOrder5.exists_pos
    (f := fun x => if t x = x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ cn A a b then (1 : Nat) else 0) (by omega)
  have hx : t x = x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ cn A a b := by
    if c : t x = x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ cn A a b then exact c else
      rw [if_neg c] at hx1
      exact absurd hx1 (by decide)
  obtain ⟨hfx, hxa, hxb, hxm⟩ := hx
  have hxa0 : A x a = 0 := by
    rcases bin hA x a with h | h
    · exact h
    · rcases nA x hfx (symm_adj hA h) with e | e
      · exact absurd e hxb
      · exact absurd e hxm
  have hxb0 : A x b = 0 := by
    rcases bin hA x b with h | h
    · exact h
    · rcases nB x hfx (symm_adj hA h) with e | e
      · exact absurd e hxa
      · exact absurd e hxm
  have hxm0 : A x (cn A a b) = 0 := by
    rcases bin hA x (cn A a b) with h | h
    · exact h
    · rcases nM x hfx (symm_adj hA h) with e | e
      · exact absurd e hxa
      · exact absurd e hxb
  have hq : ∀ w, (if t w = w then A x w else 0) + (if w = a then 1 else 0) +
      (if w = b then 1 else 0) + (if w = cn A a b then 1 else 0) + (if w = x then 1 else 0) ≤
      (if t w = w then (1 : Nat) else 0) := by
    intro w
    if hwa : w = a then
      rw [hwa, if_pos ha, hxa0, if_pos rfl, if_neg hne_ab, if_neg hne_am,
        if_neg (fun e => hxa e.symm), if_pos ha]
      all_goals exact Nat.le_refl _
    else if hwb : w = b then
      rw [hwb, if_pos hb, hxb0, if_neg (fun e => hne_ab e.symm), if_pos rfl, if_neg hne_bm,
        if_neg (fun e => hxb e.symm), if_pos hb]
      all_goals exact Nat.le_refl _
    else if hwm : w = cn A a b then
      rw [hwm, if_pos hm, hxm0, if_neg (fun e => hne_am e.symm),
        if_neg (fun e => hne_bm e.symm), if_pos rfl, if_neg (fun e => hxm e.symm), if_pos hm]
      all_goals exact Nat.le_refl _
    else if hwx : w = x then
      rw [hwx, if_pos hfx, hA.1 x, if_neg hxa, if_neg hxb, if_neg hxm, if_pos rfl, if_pos hfx]
      all_goals exact Nat.le_refl _
    else
      rw [if_neg hwa, if_neg hwb, if_neg hwm, if_neg hwx]
      if hw : t w = w then
        rw [if_pos hw, if_pos hw]
        rcases bin hA x w with h | h <;> rw [h] <;> decide
      else
        rw [if_neg hw, if_neg hw]
        exact Nat.le_refl _
  have hs2 := sumFin_le hq
  rw [sumFin_add, sumFin_add, sumFin_add, sumFin_add, sumFin_eq_single a (fun _ => 1),
    sumFin_eq_single b (fun _ => 1), sumFin_eq_single (cn A a b) (fun _ => 1),
    sumFin_eq_single x (fun _ => 1)] at hs2
  have hDx : sumFin (fun w => if t w = w then A x w else 0) = 2 := hall x hfx
  omega

end special

/-! ## Arithmetic -/

theorem arith_small (a0 n1 n2 S1 c2 : Nat) (hodd : a0 % 2 = 1) (hle : a0 ≤ 8)
    (hS1 : S1 = 2 * c2) (hc2 : c2 ≤ a0) (hC : c2 = 0 ∨ 3 ≤ c2)
    (hE1 : S1 + n1 + 2 * n2 = 14 * a0) (hPV : 2 * a0 * a0 = 2 * a0 + 2 * S1 + 2 * n2)
    (hchar : (n1 + 4 * a0) % 7 = 4) : a0 = 1 ∨ (a0 = 5 ∧ c2 = 5) := by
  have h : a0 = 1 ∨ a0 = 3 ∨ a0 = 5 ∨ a0 = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso
    omega
  · right
    refine ⟨rfl, ?_⟩
    omega
  · exfalso
    omega

theorem arith_nine (n1 n2 S1 S2 c2 c4 : Nat) (hsum : c2 + c4 = 9)
    (hS1 : S1 = 2 * c2 + 4 * c4) (hS2 : S2 = 4 * c2 + 16 * c4)
    (hC2 : c2 = 0 ∨ 3 ≤ c2) (hC4 : c4 = 0 ∨ 5 ≤ c4)
    (hE1 : S1 + n1 + 2 * n2 = 14 * 9) (hPV : 2 * 9 * 9 = 2 * 9 + S2 + 2 * n2)
    (hchar : (n1 + 4 * 9) % 7 = 4) : False := by
  omega

theorem arith_big (a0 v n1 n2 S1 S2 : Nat) (hodd : a0 % 2 = 1) (h10 : 10 ≤ a0)
    (hv : v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 6 ∨ v = 8 ∨ v = 10 ∨ v = 12)
    (hw1 : v * v + 2 ≤ 2 * a0) (hw2 : 2 * a0 + v ≤ v * v + 16)
    (hS1 : S1 = v * a0) (hS2 : S2 = v * v * a0)
    (hE1 : S1 + n1 + 2 * n2 = 14 * a0) (hPV : 2 * a0 * a0 = 2 * a0 + S2 + 2 * n2)
    (hE3 : n1 + n2 + a0 ≤ 99) (hchar : (n1 + 4 * a0) % 7 = 4) : False := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · have h : a0 = 11 ∨ a0 = 13 := by omega
    rcases h with rfl | rfl <;> omega
  · have h : a0 = 19 ∨ a0 = 21 ∨ a0 = 23 := by omega
    rcases h with rfl | rfl | rfl <;> omega
  · have h : a0 = 33 ∨ a0 = 35 := by omega
    rcases h with rfl | rfl <;> omega
  · have h : a0 = 51 ∨ a0 = 53 := by omega
    rcases h with rfl | rfl <;> omega
  · have h : a0 = 73 := by omega
    subst h
    omega

theorem window_unique (u v a0 : Nat)
    (hu : u = 0 ∨ u = 2 ∨ u = 4 ∨ u = 6 ∨ u = 8 ∨ u = 10 ∨ u = 12)
    (hv : v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 6 ∨ v = 8 ∨ v = 10 ∨ v = 12)
    (hu1 : u * u + 2 ≤ 2 * a0) (hu2 : 2 * a0 + u ≤ u * u + 16)
    (hv1 : v * v + 2 ≤ 2 * a0) (hv2 : 2 * a0 + v ≤ v * v + 16) (h10 : 10 ≤ a0) : u = v := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem win_nine {v : Nat} (hv : v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 6 ∨ v = 8 ∨ v = 10 ∨ v = 12)
    (hw1 : v * v + 2 ≤ 2 * 9) (hw2 : 2 * 9 + v ≤ v * v + 16) : v = 2 ∨ v = 4 := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hw2 (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hw1 (by decide)
  · exact absurd hw1 (by decide)
  · exact absurd hw1 (by decide)
  · exact absurd hw1 (by decide)

theorem win_small {v a0 : Nat} (hv : v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 6 ∨ v = 8 ∨ v = 10 ∨ v = 12)
    (hw1 : v * v + 2 ≤ 2 * a0) (hle : a0 ≤ 8) : v = 0 ∨ v = 2 := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  all_goals
    exfalso
    omega

/-! ## Assembly -/

section assemble
variable {A : Matrix99 Nat} {t : Fin 99 → Fin 99}

/-- Number of fixed vertices b with D b = v. -/
def cnt (A : Matrix99 Nat) (t : Fin 99 → Fin 99) (v : Nat) : Nat :=
  sumFin (fun b => if t b = b ∧ fixedNbrs A t b = v then (1 : Nat) else 0)

/-- A value taken by D on Ω is taken at least D + 1 times. -/
theorem cnt_gap (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    (v : Nat) : cnt A t v = 0 ∨ v + 1 ≤ cnt A t v := by
  if h0 : cnt A t v = 0 then
    exact Or.inl h0
  else
    right
    obtain ⟨b, hb1⟩ := NoOrder5.exists_pos
      (f := fun b => if t b = b ∧ fixedNbrs A t b = v then (1 : Nat) else 0)
      (Nat.pos_of_ne_zero h0)
    have hb : t b = b ∧ fixedNbrs A t b = v := by
      if c : t b = b ∧ fixedNbrs A t b = v then
        exact c
      else
        rw [if_neg c] at hb1
        exact absurd hb1 (by decide)
    have hm := mult hA hiso h2 hb.1
    rw [hb.2] at hm
    exact hm

theorem sum_const (f : Nat → Nat) {v : Nat} (h : ∀ b, t b = b → fixedNbrs A t b = v) :
    sumFin (fun b => if t b = b then f (fixedNbrs A t b) else 0) = f v * alpha0 t := by
  have hpt : ∀ b, (if t b = b then f (fixedNbrs A t b) else 0) =
      f v * (if t b = b then (1 : Nat) else 0) := by
    intro b
    if hb : t b = b then
      rw [if_pos hb, if_pos hb, h b hb, Nat.mul_one]
    else
      rw [if_neg hb, if_neg hb, Nat.mul_zero]
  rw [sumFin_congr hpt, sumFin_mul_left]
  rfl

theorem split_two (f : Nat → Nat) {u v : Nat} (huv : u ≠ v)
    (h : ∀ b, t b = b → fixedNbrs A t b = u ∨ fixedNbrs A t b = v) :
    sumFin (fun b => if t b = b then f (fixedNbrs A t b) else 0) =
      f u * cnt A t u + f v * cnt A t v := by
  have hpt : ∀ b, (if t b = b then f (fixedNbrs A t b) else 0) =
      f u * (if t b = b ∧ fixedNbrs A t b = u then (1 : Nat) else 0) +
      f v * (if t b = b ∧ fixedNbrs A t b = v then (1 : Nat) else 0) := by
    intro b
    if hb : t b = b then
      rw [if_pos hb]
      rcases h b hb with e | e
      · have hn : ¬ (t b = b ∧ fixedNbrs A t b = v) := fun c => huv (e.symm.trans c.2)
        rw [if_pos ⟨hb, e⟩, if_neg hn, e, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      · have hn : ¬ (t b = b ∧ fixedNbrs A t b = u) := fun c => huv (c.2.symm.trans e)
        rw [if_neg hn, if_pos ⟨hb, e⟩, e, Nat.mul_one, Nat.mul_zero, Nat.zero_add]
    else
      have hn1 : ¬ (t b = b ∧ fixedNbrs A t b = u) := fun c => hb c.1
      have hn2 : ¬ (t b = b ∧ fixedNbrs A t b = v) := fun c => hb c.1
      rw [if_neg hb, if_neg hn1, if_neg hn2, Nat.mul_zero, Nat.mul_zero]
  unfold cnt
  rw [sumFin_congr hpt, sumFin_add, sumFin_mul_left, sumFin_mul_left]

theorem one_fixed_of_alpha0 (h1 : alpha0 t = 1) : HasExactlyOneFixedPoint t := by
  have h1' : sumFin (fun x => if t x = x then (1 : Nat) else 0) = 1 := h1
  obtain ⟨x, hx1⟩ := NoOrder5.exists_pos (f := fun x => if t x = x then (1 : Nat) else 0)
    (Nat.le_of_eq h1'.symm)
  have hx : t x = x := by
    if e : t x = x then
      exact e
    else
      rw [if_neg e] at hx1
      exact absurd hx1 (by decide)
  refine ⟨x, hx, ?_⟩
  intro i hi
  if e : i = x then
    exact e
  else
    exfalso
    have hge := sum_ge_two (fun x => if t x = x then (1 : Nat) else 0) e
      (by show 1 ≤ (if t i = i then (1 : Nat) else 0); rw [if_pos hi]; exact Nat.le_refl 1)
      (by show 1 ≤ (if t x = x then (1 : Nat) else 0); rw [if_pos hx]; exact Nat.le_refl 1)
    omega

/-- A nontrivial involutory automorphism has exactly one fixed vertex: α₀ = 1. -/
theorem alpha0_eq_one (hA : ConwayAdj A) (hbij : Function.CBijective t)
    (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id) (hnt : ∃ i, t i ≠ i) :
    alpha0 t = 1 := by
  obtain ⟨K, hK⟩ := fixed_count_eq (g := t) isPrime_two h2
  have hK' : 99 = alpha0 t + 2 * K := hK
  have hodd : alpha0 t % 2 = 1 := by omega
  obtain ⟨a, ha1⟩ := NoOrder5.exists_pos (f := fun x => if t x = x then (1 : Nat) else 0)
    (show 1 ≤ alpha0 t by omega)
  have ha : t a = a := by
    if e : t a = a then
      exact e
    else
      rw [if_neg e] at ha1
      exact absurd ha1 (by decide)
  have hE1 := edge_count hA hiso
  have hPV := pv_sum hA hiso h2
  have hE3 := count_le A t
  have hchar : (nI A t 1 + 4 * alpha0 t) % 7 = 4 := by
    have hc := CharInt.char_integrality hA t hbij hiso
    rw [alpha1_eq hA hiso h2] at hc
    exact hc
  have hwin : ∀ b, t b = b → fixedNbrs A t b * fixedNbrs A t b + 2 ≤ 2 * alpha0 t ∧
      2 * alpha0 t + fixedNbrs A t b ≤ fixedNbrs A t b * fixedNbrs A t b + 16 := by
    intro b hb
    obtain ⟨p1, p2⟩ := per_vertex hA hiso h2 hb
    constructor <;> omega
  if hbig : 10 ≤ alpha0 t then
    exfalso
    have hall : ∀ b, t b = b → fixedNbrs A t b = fixedNbrs A t a := fun b hb =>
      window_unique _ _ _ (deg_cases hA hiso h2 hnt hb) (deg_cases hA hiso h2 hnt ha)
        (hwin b hb).1 (hwin b hb).2 (hwin a ha).1 (hwin a ha).2 hbig
    have hS1 : sumFin (fun b => if t b = b then fixedNbrs A t b else 0) =
        fixedNbrs A t a * alpha0 t := sum_const (fun d => d) hall
    have hS2 : sumFin (fun b => if t b = b then fixedNbrs A t b * fixedNbrs A t b else 0) =
        fixedNbrs A t a * fixedNbrs A t a * alpha0 t := sum_const (fun d => d * d) hall
    exact arith_big _ _ _ _ _ _ hodd hbig (deg_cases hA hiso h2 hnt ha) (hwin a ha).1
      (hwin a ha).2 hS1 hS2 hE1 hPV hE3 hchar
  else if h9 : alpha0 t = 9 then
    exfalso
    have h24 : ∀ b, t b = b → fixedNbrs A t b = 2 ∨ fixedNbrs A t b = 4 := by
      intro b hb
      have hw := hwin b hb
      rw [h9] at hw
      exact win_nine (deg_cases hA hiso h2 hnt hb) hw.1 hw.2
    have hc : alpha0 t = 1 * cnt A t 2 + 1 * cnt A t 4 :=
      split_two (fun _ => 1) (by decide) h24
    have hS1 : sumFin (fun b => if t b = b then fixedNbrs A t b else 0) =
        2 * cnt A t 2 + 4 * cnt A t 4 := split_two (fun d => d) (by decide) h24
    have hS2 : sumFin (fun b => if t b = b then fixedNbrs A t b * fixedNbrs A t b else 0) =
        2 * 2 * cnt A t 2 + 4 * 4 * cnt A t 4 := split_two (fun d => d * d) (by decide) h24
    have hC2 : cnt A t 2 = 0 ∨ 3 ≤ cnt A t 2 := cnt_gap hA hiso h2 2
    have hC4 : cnt A t 4 = 0 ∨ 5 ≤ cnt A t 4 := cnt_gap hA hiso h2 4
    rw [h9] at hE1 hPV hchar
    exact arith_nine _ _ _ _ (cnt A t 2) (cnt A t 4) (by omega) hS1 (by omega) hC2 hC4
      hE1 hPV hchar
  else
    have hle : alpha0 t ≤ 8 := by omega
    have h02 : ∀ b, t b = b → fixedNbrs A t b = 0 ∨ fixedNbrs A t b = 2 := fun b hb =>
      win_small (deg_cases hA hiso h2 hnt hb) (hwin b hb).1 hle
    have hc : alpha0 t = 1 * cnt A t 0 + 1 * cnt A t 2 :=
      split_two (fun _ => 1) (by decide) h02
    have hS1 : sumFin (fun b => if t b = b then fixedNbrs A t b else 0) =
        0 * cnt A t 0 + 2 * cnt A t 2 := split_two (fun d => d) (by decide) h02
    have hS2 : sumFin (fun b => if t b = b then fixedNbrs A t b * fixedNbrs A t b else 0) =
        0 * 0 * cnt A t 0 + 2 * 2 * cnt A t 2 := split_two (fun d => d * d) (by decide) h02
    have hC : cnt A t 2 = 0 ∨ 3 ≤ cnt A t 2 := cnt_gap hA hiso h2 2
    have hres := arith_small (alpha0 t) (nI A t 1) (nI A t 2)
      (sumFin (fun b => if t b = b then fixedNbrs A t b else 0)) (cnt A t 2) hodd hle
      (by omega) (by omega) hC hE1 (by omega) hchar
    rcases hres with h1 | ⟨h5, hc5⟩
    · exact h1
    · exfalso
      have hall : ∀ b, t b = b → fixedNbrs A t b = 2 := by
        intro b hb
        rcases h02 b hb with e | e
        · have hm : 0 + 1 ≤ cnt A t 0 := by
            have hm0 := mult hA hiso h2 hb
            rw [e] at hm0
            exact hm0
          exfalso
          omega
        · exact e
      exact five_all_two_false hA hiso h5 hall

end assemble

/-- **Involution clause of hLit** (Makhnev–Minakova 2004, Thm 1(1)): a nontrivial involutory
automorphism of a Conway 99-graph has exactly one fixed vertex. -/
theorem conway_involution_fixed {A : Matrix99 Nat} (hA : ConwayAdj A) (t : Fin 99 → Fin 99)
    (hbij : Function.CBijective t) (hiso : ∀ i j, A (t i) (t j) = A i j)
    (h2 : t^[2] = id) (hnt : ∃ i, t i ≠ i) : HasExactlyOneFixedPoint t :=
  one_fixed_of_alpha0 (alpha0_eq_one hA hbij hiso h2 hnt)

#print axioms conway_involution_fixed
#print axioms R_total
#print axioms pv_sum
#print axioms mult
#print axioms five_all_two_false
#print axioms arith_small
#print axioms arith_nine
#print axioms arith_big
#print axioms window_unique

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
