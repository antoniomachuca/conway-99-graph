/-
  Conway/Order3Fixed.lean

  An automorphism of order 3 of a Conway 99-graph has no fixed points or
  exactly three (the `order3_fixed` clause of `ConwayLiteratureBoundsNarrow`;
  literature: Makhnev–Minakova 2004, Theorem 1).

  Let g be a nontrivial automorphism with g^[3] = id, Ω its fixed set and
  f_a the number of fixed neighbours of a fixed vertex a.
  * `nonfixed_two_fixed_false`: a non-fixed x is not adjacent to two distinct
    fixed vertices (x, g x, g (g x) would be three common neighbours).
    Hence (`common_fixed`) common neighbours of two fixed vertices are fixed.
  * `fixedNbrs_cases`: f_a ∈ {2, 8} (f_a even, f_a ≡ 14 mod 3, and f_a = 14
    would make g the identity).
  * `three_of_two`: if some fixed a has f_a = 2, with fixed neighbours b and
    c = cn a b, then Ω = {a, b, c}: a further fixed d is non-adjacent to a,
    so both common neighbours of a, d are fixed neighbours of a, i.e. b and c;
    then the edge b c has the two common neighbours a and d.
  * `all_eight_false`: if every fixed vertex has f = 8, double counting the
    edges between Ω and its complement gives 7 |Ω| ≤ 99, while a fixed vertex
    a, a fixed neighbour b and the 6 fixed neighbours of b outside
    N[a] ∪ {cn a b} give |Ω| ≥ 15.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.PrimeOrbits

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_eq_single sumFin_le sumFin_lt_of_lt
  zero_fun_sumFin sumFin_split)

namespace Order3Fixed
open PrimeOrbits

/-! ## Generic helpers -/

theorem isPrime_three : IsPrimeNat 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle := Nat.le_of_dvd (by decide) hd
  have hd0 : d ≠ 0 := by
    intro e
    rw [e] at hd
    exact absurd (Nat.eq_zero_of_zero_dvd hd) (by decide)
  have hc : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hc with h | h | h <;> subst h <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hd (by decide)

theorem one_le_of_eq_one {x : Nat} (h : x = 1) : 1 ≤ x := by omega

theorem mul_eq_one_of {x y : Nat} (hx : x = 1) (hy : y = 1) : x * y = 1 := by
  subst hx
  subst hy
  rfl

theorem o3_exists_pos {n : Nat} (f : Fin n → Nat) (h : 1 ≤ sumFin f) : ∃ i, 1 ≤ f i := by
  cases hf : (List.finRange n).find? (fun i => decide (1 ≤ f i)) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.mp hf
    have hz : sumFin f = 0 := by
      apply zero_fun_sumFin
      intro i
      have hi := hall i (List.mem_finRange i)
      have hlt : ¬ 1 ≤ f i := fun h1 => hi (decide_eq_true h1)
      omega
    omega
  | some i =>
    have hi := List.find?_some hf
    exact ⟨i, of_decide_eq_true hi⟩

theorem o3_exists_other {n : Nat} (f : Fin n → Nat) (w : Fin n) (h : f w + 1 ≤ sumFin f) :
    ∃ i, i ≠ w ∧ 1 ≤ f i := by
  have hs := sumFin_split f (fun j => j = w)
  rw [sumFin_eq_single w f] at hs
  obtain ⟨i, hi⟩ := o3_exists_pos (fun j => if ¬ j = w then f j else 0) (by omega)
  have hne : ¬ i = w := by
    intro e
    have hz : (if ¬ i = w then f i else 0) = 0 := if_neg (fun hn => hn e)
    have hi' : 1 ≤ (if ¬ i = w then f i else 0) := hi
    omega
  refine ⟨i, hne, ?_⟩
  have he : (if ¬ i = w then f i else 0) = f i := if_pos hne
  have hi' : 1 ≤ (if ¬ i = w then f i else 0) := hi
  omega

theorem sum_ge_three {n : Nat} (f : Fin n → Nat) {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : 1 ≤ f x) (hy : 1 ≤ f y) (hz : 1 ≤ f z) : 3 ≤ sumFin f := by
  have hpt : ∀ i, (if i = x then f i else 0) + (if i = y then f i else 0) +
      (if i = z then f i else 0) ≤ f i := by
    intro i
    if hix : i = x then
      have n2 : ¬ i = y := fun e => hxy (hix.symm.trans e)
      have n3 : ¬ i = z := fun e => hxz (hix.symm.trans e)
      have e1 : (if i = x then f i else 0) = f i := if_pos hix
      have e2 : (if i = y then f i else 0) = 0 := if_neg n2
      have e3 : (if i = z then f i else 0) = 0 := if_neg n3
      omega
    else if hiy : i = y then
      have n3 : ¬ i = z := fun e => hyz (hiy.symm.trans e)
      have e1 : (if i = x then f i else 0) = 0 := if_neg hix
      have e2 : (if i = y then f i else 0) = f i := if_pos hiy
      have e3 : (if i = z then f i else 0) = 0 := if_neg n3
      omega
    else
      have e1 : (if i = x then f i else 0) = 0 := if_neg hix
      have e2 : (if i = y then f i else 0) = 0 := if_neg hiy
      if hiz : i = z then
        have e3 : (if i = z then f i else 0) = f i := if_pos hiz
        omega
      else
        have e3 : (if i = z then f i else 0) = 0 := if_neg hiz
        omega
  have hs := sumFin_le hpt
  rw [sumFin_add, sumFin_add, sumFin_eq_single x f, sumFin_eq_single y f,
    sumFin_eq_single z f] at hs
  omega

/-! ## Graph facts -/

section graph
variable {A : Matrix99 Nat} {g : Fin 99 → Fin 99}

theorem prod_one (hA : ConwayAdj A) {u v w : Fin 99} (h : 1 ≤ A u v * A v w) :
    A u v = 1 ∧ A v w = 1 := by
  rcases binary_of hA u v with h1 | h1 <;> rcases binary_of hA v w with h2 | h2 <;>
    rw [h1, h2] at h <;> first | exact ⟨h1, h2⟩ | exact absurd h (by decide)

theorem ne_of_adj (hA : ConwayAdj A) {u v : Fin 99} (h : A u v = 1) : u ≠ v := by
  intro e
  rw [e, hA.1 v] at h
  exact absurd h (by decide)

theorem common_le_two (hA : ConwayAdj A) {a b : Fin 99} (hab : a ≠ b) :
    sumFin (fun w => A a w * A w b) ≤ 2 := by
  rcases binary_of hA a b with h0 | h1
  · have := common_sum_nonadj hA hab h0
    omega
  · have := common_sum_adj hA h1
    omega

theorem no_three_common (hA : ConwayAdj A) {a b : Fin 99} (hab : a ≠ b)
    {w1 w2 w3 : Fin 99} (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (e1 : A a w1 = 1) (f1 : A w1 b = 1) (e2 : A a w2 = 1) (f2 : A w2 b = 1)
    (e3 : A a w3 = 1) (f3 : A w3 b = 1) : False := by
  have h3 := sum_ge_three (fun w => A a w * A w b) h12 h13 h23
    (one_le_of_eq_one (mul_eq_one_of e1 f1)) (one_le_of_eq_one (mul_eq_one_of e2 f2))
    (one_le_of_eq_one (mul_eq_one_of e3 f3))
  have h2 := common_le_two hA hab
  omega

/-- Ingredients of the orbit of a non-fixed point under an order-3 map. -/
theorem orbit3_distinct (h3 : g^[3] = id) {x : Fin 99} (hx : g x ≠ x) :
    g (g x) ≠ x ∧ g (g x) ≠ g x := by
  have e : g (g (g x)) = x := congrFun h3 x
  constructor
  · intro h2
    apply hx
    have h := congrArg g h2
    rw [e] at h
    exact h.symm
  · intro h2
    apply hx
    have h := congrArg g h2
    rw [e, h2] at h
    exact h.symm

/-- A non-fixed vertex is not adjacent to two distinct fixed vertices. -/
theorem nonfixed_two_fixed_false (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (h3 : g^[3] = id) {x a b : Fin 99} (hx : g x ≠ x) (ha : g a = a) (hb : g b = b)
    (hab : a ≠ b) (hxa : A a x = 1) (hxb : A x b = 1) : False := by
  obtain ⟨n1, n2⟩ := orbit3_distinct h3 hx
  have inv_a : ∀ y, A a (g y) = A a y := fun y => by
    have h := hiso a y
    rw [ha] at h
    exact h
  have inv_b : ∀ y, A (g y) b = A y b := fun y => by
    have h := hiso y b
    rw [hb] at h
    exact h
  have e2 : A a (g x) = 1 := by rw [inv_a]; exact hxa
  have f2 : A (g x) b = 1 := by rw [inv_b]; exact hxb
  have e3 : A a (g (g x)) = 1 := by rw [inv_a, inv_a]; exact hxa
  have f3 : A (g (g x)) b = 1 := by rw [inv_b, inv_b]; exact hxb
  exact no_three_common hA hab (fun e => hx e.symm) (fun e => n1 e.symm) (fun e => n2 e.symm)
    hxa hxb e2 f2 e3 f3

/-- Common neighbours of two distinct fixed vertices are fixed. -/
theorem common_fixed (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (h3 : g^[3] = id) {a b w : Fin 99} (ha : g a = a) (hb : g b = b) (hab : a ≠ b)
    (hw1 : A a w = 1) (hw2 : A w b = 1) : g w = w := by
  if hgw : g w = w then
    exact hgw
  else
    exact (nonfixed_two_fixed_false hA hiso h3 hgw ha hb hab hw1 hw2).elim

theorem ite_pos_fixed (hA : ConwayAdj A) {y u v : Fin 99}
    (h : 1 ≤ (if g y = y then A u v else 0)) : g y = y ∧ A u v = 1 := by
  if hy : g y = y then
    have e : (if g y = y then A u v else 0) = A u v := if_pos hy
    refine ⟨hy, ?_⟩
    rcases binary_of hA u v with h0 | h1
    · omega
    · exact h1
  else
    have e : (if g y = y then A u v else 0) = 0 := if_neg hy
    omega

/-- If a fixed vertex has 14 fixed neighbours, all its neighbours are fixed. -/
theorem all_nbrs_fixed_of_14 (hA : ConwayAdj A) {a : Fin 99} (h14 : fixedNbrs A g a = 14) :
    ∀ x, A a x = 1 → g x = x := by
  intro x hx
  if hgx : g x = x then
    exact hgx
  else
    exfalso
    have hpt : ∀ y, (if g y = y then A a y else 0) ≤ A a y := by
      intro y
      if hy : g y = y then rw [if_pos hy]; exact Nat.le_refl _ else rw [if_neg hy]; exact Nat.zero_le _
    have hlt : (if g x = x then A a x else 0) < A a x := by
      rw [if_neg hgx, hx]
      exact Nat.zero_lt_one
    have hs : sumFin (fun y => if g y = y then A a y else 0) < sumFin (A a) :=
      sumFin_lt_of_lt hpt x hlt
    have hrow : sumFin (A a) = 14 := conway_row_sum A hA a
    unfold fixedNbrs at h14
    omega

/-- A fixed vertex with 14 fixed neighbours forces g = id (order 3). -/
theorem id_of_14 (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j) (h3 : g^[3] = id)
    {a : Fin 99} (ha : g a = a) (h14 : fixedNbrs A g a = 14) : ∀ x, g x = x := by
  have hall := all_nbrs_fixed_of_14 hA h14
  intro x
  if hxa : x = a then
    rw [hxa]
    exact ha
  else if hadj : A a x = 1 then
    exact hall x hadj
  else
    have hax0 : A a x = 0 := by
      rcases binary_of hA a x with h0 | h1
      · exact h0
      · exact absurd h1 hadj
    have hs := common_sum_nonadj hA (fun e => hxa e.symm) hax0
    obtain ⟨w1, hw1⟩ := o3_exists_pos (fun w => A a w * A w x) (by omega)
    obtain ⟨e1, f1⟩ := prod_one hA hw1
    obtain ⟨w2, hne, hw2⟩ := o3_exists_other (fun w => A a w * A w x) w1 (by
      show A a w1 * A w1 x + 1 ≤ sumFin (fun w => A a w * A w x)
      rw [mul_eq_one_of e1 f1]
      omega)
    obtain ⟨e2, f2⟩ := prod_one hA hw2
    if hgx : g x = x then
      exact hgx
    else
      exact (nonfixed_two_fixed_false hA hiso h3 hgx (hall w1 e1) (hall w2 e2)
        (fun e => hne e.symm) f1 (symm_adj hA f2)).elim

/-- f_a ∈ {2, 8} for every fixed vertex of a nontrivial order-3 automorphism. -/
theorem fixedNbrs_cases (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (h3 : g^[3] = id) (hnt : ∃ i, g i ≠ i) {a : Fin 99} (ha : g a = a) :
    fixedNbrs A g a = 2 ∨ fixedNbrs A g a = 8 := by
  obtain ⟨K, hK⟩ := fixed_nbr_count_eq hA hiso isPrime_three h3 ha
  obtain ⟨K', hK'⟩ := fixed_nbr_even hA hiso ha
  have hle := fixedNbrs_le (g := g) a hA
  have h14 : fixedNbrs A g a ≠ 14 := by
    intro e
    obtain ⟨i, hi⟩ := hnt
    exact hi (id_of_14 hA hiso h3 ha e i)
  omega

/-! ## Case f_a = 2: exactly three fixed points -/

theorem three_of_two (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (h3 : g^[3] = id) {a : Fin 99} (ha : g a = a) (h2 : fixedNbrs A g a = 2) :
    HasExactlyThreeFixedPoints g := by
  have h2' : sumFin (fun x => if g x = x then A a x else 0) = 2 := h2
  obtain ⟨b, hbpos⟩ := o3_exists_pos (fun x => if g x = x then A a x else 0) (by omega)
  obtain ⟨gb, hab⟩ := ite_pos_fixed hA hbpos
  obtain ⟨hac, hcb⟩ := cn_spec hA hab
  have hne_ab : a ≠ b := ne_of_adj hA hab
  have hne_ac : a ≠ cn A a b := ne_of_adj hA hac
  have hne_cb : cn A a b ≠ b := ne_of_adj hA hcb
  have gc : g (cn A a b) = cn A a b := common_fixed hA hiso h3 ha gb hne_ab hac hcb
  -- the fixed neighbours of a are exactly b and cn a b
  have hnbr : ∀ d, g d = d → A a d = 1 → d = b ∨ d = cn A a b := by
    intro d gd had
    if hdb : d = b then
      exact Or.inl hdb
    else if hdc : d = cn A a b then
      exact Or.inr hdc
    else
      exfalso
      have h3' := sum_ge_three (fun x => if g x = x then A a x else 0)
        (x := b) (y := cn A a b) (z := d) (fun e => hne_cb e.symm) (fun e => hdb e.symm)
        (fun e => hdc e.symm)
        (by show 1 ≤ (if g b = b then A a b else 0); rw [if_pos gb]; exact one_le_of_eq_one hab)
        (by show 1 ≤ (if g (cn A a b) = cn A a b then A a (cn A a b) else 0)
            rw [if_pos gc]; exact one_le_of_eq_one hac)
        (by show 1 ≤ (if g d = d then A a d else 0); rw [if_pos gd]; exact one_le_of_eq_one had)
      omega
  have hall : ∀ i, g i = i → i = a ∨ i = b ∨ i = cn A a b := by
    intro d gd
    if hda : d = a then
      exact Or.inl hda
    else if had : A a d = 1 then
      rcases hnbr d gd had with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
    else
      exfalso
      have had0 : A a d = 0 := by
        rcases binary_of hA a d with h0 | h1
        · exact h0
        · exact absurd h1 had
      have hs := common_sum_nonadj hA (fun e => hda e.symm) had0
      have hpt : ∀ w, A a w * A w d =
          (if w = b then A a w * A w d else 0) + (if w = cn A a b then A a w * A w d else 0) := by
        intro w
        if hwb : w = b then
          have hwc : ¬ w = cn A a b := fun e => hne_cb (e.symm.trans hwb)
          have t1 : (if w = b then A a w * A w d else 0) = A a w * A w d := if_pos hwb
          have t2 : (if w = cn A a b then A a w * A w d else 0) = 0 := if_neg hwc
          omega
        else if hwc : w = cn A a b then
          have t1 : (if w = b then A a w * A w d else 0) = 0 := if_neg hwb
          have t2 : (if w = cn A a b then A a w * A w d else 0) = A a w * A w d := if_pos hwc
          omega
        else
          have t1 : (if w = b then A a w * A w d else 0) = 0 := if_neg hwb
          have t2 : (if w = cn A a b then A a w * A w d else 0) = 0 := if_neg hwc
          rcases Nat.lt_or_ge (A a w * A w d) 1 with hlt | hge
          · omega
          · exfalso
            obtain ⟨e1, e2⟩ := prod_one hA hge
            have gw := common_fixed hA hiso h3 ha gd (fun e => hda e.symm) e1 e2
            rcases hnbr w gw e1 with e | e
            · exact hwb e
            · exact hwc e
      rw [sumFin_congr hpt, sumFin_add, sumFin_eq_single b (fun w => A a w * A w d),
        sumFin_eq_single (cn A a b) (fun w => A a w * A w d), hab, hac] at hs
      have hbd : A b d = 1 := by
        rcases binary_of hA b d with x | x <;> rcases binary_of hA (cn A a b) d with y | y <;> omega
      have hcd : A (cn A a b) d = 1 := by
        rcases binary_of hA b d with x | x <;> rcases binary_of hA (cn A a b) d with y | y <;> omega
      have hbc : A b (cn A a b) = 1 := symm_adj hA hcb
      have e := common_unique hA hbc (symm_adj hA hab) hac hbd (symm_adj hA hcd)
      exact hda e.symm
  exact ⟨a, b, cn A a b, hne_ab, fun e => hne_cb e.symm, hne_ac, ha, gb, gc, hall⟩

/-! ## Case: every fixed vertex has 8 fixed neighbours -/

/-- Number of non-fixed neighbours of `a`. -/
def nfNbrs (A : Matrix99 Nat) (g : Fin 99 → Fin 99) (a : Fin 99) : Nat :=
  sumFin (fun x => if g x = x then 0 else A a x)

theorem row_split (hA : ConwayAdj A) (a : Fin 99) : fixedNbrs A g a + nfNbrs A g a = 14 := by
  unfold fixedNbrs nfNbrs
  rw [← sumFin_add]
  have hpt : ∀ x, (if g x = x then A a x else 0) + (if g x = x then 0 else A a x) = A a x := by
    intro x
    if hx : g x = x then
      have e1 : (if g x = x then A a x else 0) = A a x := if_pos hx
      have e2 : (if g x = x then 0 else A a x) = 0 := if_pos hx
      omega
    else
      have e1 : (if g x = x then A a x else 0) = 0 := if_neg hx
      have e2 : (if g x = x then 0 else A a x) = A a x := if_neg hx
      omega
  rw [sumFin_congr hpt]
  exact conway_row_sum A hA a

/-- A non-fixed vertex has at most one fixed neighbour. -/
theorem fixed_nbr_le_one (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (h3 : g^[3] = id) {x : Fin 99} (hx : g x ≠ x) :
    sumFin (fun a => if g a = a then A a x else 0) ≤ 1 := by
  rcases Nat.lt_or_ge (sumFin (fun a => if g a = a then A a x else 0)) 2 with hlt | hge
  · omega
  · exfalso
    obtain ⟨a1, h1⟩ := o3_exists_pos (fun a => if g a = a then A a x else 0) (by omega)
    obtain ⟨ga1, ea1⟩ := ite_pos_fixed hA h1
    obtain ⟨a2, hne, h2⟩ := o3_exists_other (fun a => if g a = a then A a x else 0) a1 (by
      show (if g a1 = a1 then A a1 x else 0) + 1 ≤ sumFin (fun a => if g a = a then A a x else 0)
      have e : (if g a1 = a1 then A a1 x else 0) = A a1 x := if_pos ga1
      omega)
    obtain ⟨ga2, ea2⟩ := ite_pos_fixed hA h2
    exact nonfixed_two_fixed_false hA hiso h3 hx ga1 ga2 (fun e => hne e.symm) ea1
      (symm_adj hA ea2)

/-- Double count of edges between fixed and non-fixed vertices. -/
theorem double_count (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (h3 : g^[3] = id) :
    sumFin (fun a => if g a = a then nfNbrs A g a else 0) +
      sumFin (fun x => if g x = x then 1 else 0) ≤ 99 := by
  have e1 : sumFin (fun a => if g a = a then nfNbrs A g a else 0) =
      sumFin (fun a => sumFin (fun x => if g a = a then (if g x = x then 0 else A a x) else 0)) := by
    apply sumFin_congr
    intro a
    if ha : g a = a then
      rw [if_pos ha]
      unfold nfNbrs
      apply sumFin_congr
      intro x
      rw [if_pos ha]
    else
      rw [if_neg ha]
      exact (zero_fun_sumFin (fun x => if_neg ha)).symm
  rw [e1, sumFin_swap]
  have hin : ∀ x, sumFin (fun a => if g a = a then (if g x = x then 0 else A a x) else 0) ≤
      (if g x = x then 0 else 1) := by
    intro x
    if hx : g x = x then
      have e2 : (if g x = x then (0 : Nat) else 1) = 0 := if_pos hx
      have hz : sumFin (fun a => if g a = a then (if g x = x then 0 else A a x) else 0) = 0 := by
        apply zero_fun_sumFin
        intro a
        if ha : g a = a then rw [if_pos ha, if_pos hx] else rw [if_neg ha]
      omega
    else
      have e2 : (if g x = x then (0 : Nat) else 1) = 1 := if_neg hx
      have he : sumFin (fun a => if g a = a then (if g x = x then 0 else A a x) else 0) =
          sumFin (fun a => if g a = a then A a x else 0) := by
        apply sumFin_congr
        intro a
        if ha : g a = a then rw [if_pos ha, if_pos ha, if_neg hx] else rw [if_neg ha, if_neg ha]
      have hb := fixed_nbr_le_one hA hiso h3 hx
      omega
  have hsum := sumFin_le hin
  have hcount : sumFin (fun x => if g x = x then (0 : Nat) else 1) +
      sumFin (fun x => if g x = x then (1 : Nat) else 0) = 99 := by
    rw [← sumFin_add]
    have hpt : ∀ x, (if g x = x then (0 : Nat) else 1) + (if g x = x then (1 : Nat) else 0) = 1 := by
      intro x
      if hx : g x = x then
        have e2 : (if g x = x then (0 : Nat) else 1) = 0 := if_pos hx
        have e3 : (if g x = x then (1 : Nat) else 0) = 1 := if_pos hx
        omega
      else
        have e2 : (if g x = x then (0 : Nat) else 1) = 1 := if_neg hx
        have e3 : (if g x = x then (1 : Nat) else 0) = 0 := if_neg hx
        omega
    rw [sumFin_congr hpt]
    decide
  omega

/-- Fixed vertices outside N[a] adjacent to b (and not the common neighbour). -/
def tailCnt (A : Matrix99 Nat) (a b x : Fin 99) : Nat :=
  if x = a then 0 else if A a x = 1 then 0 else A b x

/-- For adjacent fixed a, b: 1 + f_a + f_b ≤ |Ω| + 2. -/
theorem alpha_lower (hA : ConwayAdj A) {a b : Fin 99} (ha : g a = a) (hab : A a b = 1) :
    1 + fixedNbrs A g a + fixedNbrs A g b ≤ sumFin (fun x => if g x = x then 1 else 0) + 2 := by
  have hpack : ∀ x, (if g x = x then (if x = a then 1 else 0) else 0) +
      (if g x = x then A a x else 0) + (if g x = x then tailCnt A a b x else 0) ≤
      (if g x = x then 1 else 0) := by
    intro x
    if hx : g x = x then
      have e1 : (if g x = x then (if x = a then (1 : Nat) else 0) else 0) =
          (if x = a then 1 else 0) := if_pos hx
      have e2 : (if g x = x then A a x else 0) = A a x := if_pos hx
      have e3 : (if g x = x then tailCnt A a b x else 0) = tailCnt A a b x := if_pos hx
      have e4 : (if g x = x then (1 : Nat) else 0) = 1 := if_pos hx
      if hxa : x = a then
        have t1 : (if x = a then (1 : Nat) else 0) = 1 := if_pos hxa
        have t2 : tailCnt A a b x = 0 := by unfold tailCnt; rw [if_pos hxa]
        have t3 : A a x = 0 := by rw [hxa]; exact hA.1 a
        omega
      else
        have t1 : (if x = a then (1 : Nat) else 0) = 0 := if_neg hxa
        if hax : A a x = 1 then
          have t2 : tailCnt A a b x = 0 := by unfold tailCnt; rw [if_neg hxa, if_pos hax]
          omega
        else
          have hax0 : A a x = 0 := by
            rcases binary_of hA a x with h0 | h1
            · exact h0
            · exact absurd h1 hax
          have t2 : tailCnt A a b x = A b x := by unfold tailCnt; rw [if_neg hxa, if_neg hax]
          have hb1 : A b x ≤ 1 := by rcases binary_of hA b x with e | e <;> omega
          omega
    else
      have e1 : (if g x = x then (if x = a then (1 : Nat) else 0) else 0) = 0 := if_neg hx
      have e2 : (if g x = x then A a x else 0) = 0 := if_neg hx
      have e3 : (if g x = x then tailCnt A a b x else 0) = 0 := if_neg hx
      have e4 : (if g x = x then (1 : Nat) else 0) = 0 := if_neg hx
      omega
  have hP := sumFin_le hpack
  rw [sumFin_add, sumFin_add] at hP
  have s1 : sumFin (fun x => if g x = x then (if x = a then (1 : Nat) else 0) else 0) = 1 := by
    have hpt : ∀ x, (if g x = x then (if x = a then (1 : Nat) else 0) else 0) =
        (if x = a then 1 else 0) := by
      intro x
      if hxa : x = a then
        have gx : g x = x := by rw [hxa]; exact ha
        rw [if_pos gx]
      else
        have t1 : (if x = a then (1 : Nat) else 0) = 0 := if_neg hxa
        if hx : g x = x then
          rw [if_pos hx]
        else
          rw [if_neg hx, t1]
    rw [sumFin_congr hpt]
    exact sumFin_eq_single a (fun _ => 1)
  have hpt2 : ∀ x, (if g x = x then A b x else 0) ≤
      (if x = a then 1 else 0) + A a x * A x b + (if g x = x then tailCnt A a b x else 0) := by
    intro x
    if hx : g x = x then
      have e1 : (if g x = x then A b x else 0) = A b x := if_pos hx
      have e3 : (if g x = x then tailCnt A a b x else 0) = tailCnt A a b x := if_pos hx
      if hxa : x = a then
        have t1 : (if x = a then (1 : Nat) else 0) = 1 := if_pos hxa
        have hb1 : A b x ≤ 1 := by rcases binary_of hA b x with e | e <;> omega
        omega
      else
        have t1 : (if x = a then (1 : Nat) else 0) = 0 := if_neg hxa
        if hax : A a x = 1 then
          have hm : A a x * A x b = A b x := by rw [hax, hA.2.1 x b, Nat.one_mul]
          omega
        else
          have t2 : tailCnt A a b x = A b x := by unfold tailCnt; rw [if_neg hxa, if_neg hax]
          omega
    else
      have e1 : (if g x = x then A b x else 0) = 0 := if_neg hx
      omega
  have hQ := sumFin_le hpt2
  rw [sumFin_add, sumFin_add] at hQ
  have s2 : sumFin (fun x => if x = a then (1 : Nat) else 0) = 1 := sumFin_eq_single a (fun _ => 1)
  have s3 : sumFin (fun x => A a x * A x b) = 1 := common_sum_adj hA hab
  have fa : fixedNbrs A g a = sumFin (fun x => if g x = x then A a x else 0) := rfl
  have fb : fixedNbrs A g b = sumFin (fun x => if g x = x then A b x else 0) := rfl
  omega

theorem all_eight_false (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (h3 : g^[3] = id) (H8 : ∀ a, g a = a → fixedNbrs A g a = 8) {a0 : Fin 99}
    (ha0 : g a0 = a0) : False := by
  have h8 := H8 a0 ha0
  have h8' : sumFin (fun x => if g x = x then A a0 x else 0) = 8 := h8
  obtain ⟨b, hbpos⟩ := o3_exists_pos (fun x => if g x = x then A a0 x else 0) (by omega)
  obtain ⟨gb, hab⟩ := ite_pos_fixed hA hbpos
  have hlow := alpha_lower hA ha0 hab
  have hb8 := H8 b gb
  have hdc := double_count hA hiso h3
  have h6 : sumFin (fun a => if g a = a then nfNbrs A g a else 0) =
      6 * sumFin (fun x => if g x = x then (1 : Nat) else 0) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro a
    if ha : g a = a then
      have hr := row_split (g := g) hA a
      have h8a := H8 a ha
      have e1 : (if g a = a then nfNbrs A g a else 0) = nfNbrs A g a := if_pos ha
      have e2 : (if g a = a then (1 : Nat) else 0) = 1 := if_pos ha
      omega
    else
      have e1 : (if g a = a then nfNbrs A g a else 0) = 0 := if_neg ha
      have e2 : (if g a = a then (1 : Nat) else 0) = 0 := if_neg ha
      omega
  omega

end graph

/-! ## Main theorem -/

/-- Order 3: either no fixed point or exactly three fixed points.
    Status: PROVED (see `#print axioms` below). -/
theorem conway_order3_fixed {A : Matrix99 Nat} (hA : ConwayAdj A) (h : Fin 99 → Fin 99)
    (_hbij : Function.CBijective h) (hiso : ∀ i j, A (h i) (h j) = A i j)
    (h3 : h^[3] = id) (hnt : ∃ i, h i ≠ i) : (∀ i, h i ≠ i) ∨ HasExactlyThreeFixedPoints h := by
  cases hf : (List.finRange 99).find? (fun a => decide (h a = a)) with
  | none =>
    left
    intro i hi
    exact List.find?_eq_none.mp hf i (List.mem_finRange i) (decide_eq_true hi)
  | some a0 =>
    have hfa := List.find?_some hf
    have ha0 : h a0 = a0 := of_decide_eq_true hfa
    right
    cases hf2 : (List.finRange 99).find?
        (fun a => decide (h a = a) && decide (fixedNbrs A h a = 2)) with
    | some a =>
      have hh := List.find?_some hf2
      rw [Bool.and_eq_true] at hh
      exact three_of_two hA hiso h3 (of_decide_eq_true hh.1) (of_decide_eq_true hh.2)
    | none =>
      exfalso
      have H8 : ∀ a, h a = a → fixedNbrs A h a = 8 := by
        intro a ha
        have hn := List.find?_eq_none.mp hf2 a (List.mem_finRange a)
        rcases fixedNbrs_cases hA hiso h3 hnt ha with e | e
        · exfalso
          apply hn
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true ha, decide_eq_true e⟩
        · exact e
      exact all_eight_false hA hiso h3 H8 ha0

#print axioms nonfixed_two_fixed_false
#print axioms fixedNbrs_cases
#print axioms three_of_two
#print axioms double_count
#print axioms alpha_lower
#print axioms all_eight_false
#print axioms conway_order3_fixed

end Order3Fixed
end Matrix99
