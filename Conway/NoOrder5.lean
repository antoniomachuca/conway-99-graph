/-
  Conway/NoOrder5.lean

  No automorphism of order 5 of a Conway 99-graph (srg(99, 14, 1, 2)).
  Literature: Makhnev–Minakova 2004, Proposition 1 (Fix(g) is the 3x3
  lattice) and Lemma 8 (the lattice is impossible, via the character χ₂).

  Proof (for a nontrivial g with g^[5] = id):
  1. `nonfixed_one_fixed_nbr`: a non-fixed x is adjacent to at most one fixed
     vertex.  Otherwise x, g x, g² x are three distinct common neighbours of
     two fixed vertices, but two vertices have at most 2 common neighbours.
  2. `nbrs14_identity`: a fixed vertex with 14 fixed neighbours forces g = id
     (a vertex non-adjacent to it has two fixed common neighbours with it,
     hence is fixed by 1).  So every fixed vertex has exactly 4 fixed
     neighbours (even, ≡ 14 mod 5, ≤ 14, ≠ 14).
  3. α₀ = #fixed ≡ 4 (mod 5) and α₀ > 0; double counting fixed/non-fixed
     edges gives 10 α₀ ≤ 99 − α₀, and α₀ ≥ 5 (a fixed vertex and its 4 fixed
     neighbours), so α₀ = 9 and every non-fixed vertex has exactly one fixed
     neighbour.
  4. α₁ = #{x : x ~ g x} = 0: if x ~ g x and a is the fixed neighbour of x,
     then x and g² x are both common neighbours of the adjacent pair a, g x,
     so g² x = x by λ = 1, impossible for order 5 (`no_aut_edge`).
  5. `CharInt.char_integrality`: (α₁ + 4 α₀) % 7 = 4, but 0 + 36 ≡ 1.

  Status: PROVED (choice-free): every `#print axioms` below lists [propext, Quot.sound]
  (checked 2026-10-16, Lean 4.33.1).
-/
import Conway.PrimeOrbits

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_eq_single sumFin_le sumFin_lt_of_lt
  zero_fun_sumFin)

namespace NoOrder5
open PrimeOrbits

theorem isPrime_five : IsPrimeNat 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle := Nat.le_of_dvd (by decide) hd
  have hd0 : d ≠ 0 := by
    intro e
    rw [e] at hd
    exact absurd (Nat.eq_zero_of_zero_dvd hd) (by decide)
  have hc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hc with h | h | h | h | h <;> subst h <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hd (by decide)

/-- A positive sum has a positive term (constructive search). -/
theorem exists_pos {f : Fin 99 → Nat} (h : 1 ≤ sumFin f) : ∃ w, 1 ≤ f w := by
  cases hf : (List.finRange 99).find? (fun w => decide (1 ≤ f w)) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.mp hf
    have hz : sumFin f = 0 := by
      apply zero_fun_sumFin
      intro w
      have hw := hall w (List.mem_finRange w)
      have hn : ¬ 1 ≤ f w := fun hp => hw (decide_eq_true hp)
      omega
    omega
  | some w =>
    have hw := List.find?_some hf
    exact ⟨w, of_decide_eq_true hw⟩

/-- A product of two 0/1 values that is ≥ 1 has both factors equal to 1. -/
theorem prod_pos {u v : Nat} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) (h : 1 ≤ u * v) :
    u = 1 ∧ v = 1 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

/-- Split off one term of a sum. -/
theorem sum_split_at (f : Fin 99 → Nat) (w1 : Fin 99) :
    sumFin f = f w1 + sumFin (fun w => if w = w1 then 0 else f w) := by
  have hpt : ∀ w, f w = (if w = w1 then f w else 0) + (if w = w1 then 0 else f w) := by
    intro w
    if e : w = w1 then
      rw [if_pos e, if_pos e]
      all_goals omega
    else
      rw [if_neg e, if_neg e]
      all_goals omega
  rw [sumFin_congr hpt, sumFin_add, sumFin_eq_single w1 f]

/-- A sum ≥ 2 of 0/1-bounded terms has two distinct positive terms. -/
theorem two_pos {f : Fin 99 → Nat} (h : 2 ≤ sumFin f) (hle : ∀ w, f w ≤ 1) :
    ∃ w1 w2, w1 ≠ w2 ∧ 1 ≤ f w1 ∧ 1 ≤ f w2 := by
  obtain ⟨w1, h1⟩ := exists_pos (f := f) (by omega)
  have hs := sum_split_at f w1
  have hb := hle w1
  obtain ⟨w2, h2⟩ := exists_pos (f := fun w => if w = w1 then 0 else f w) (by omega)
  if e : w2 = w1 then
    rw [if_pos e] at h2
    exact absurd h2 (by decide)
  else
    rw [if_neg e] at h2
    exact ⟨w1, w2, fun e' => e e'.symm, h1, h2⟩

variable {A : Matrix99 Nat} {g : Fin 99 → Fin 99}

theorem fixed_inv_left (hiso : ∀ i j, A (g i) (g j) = A i j) {a : Fin 99} (ha : g a = a)
    (y : Fin 99) : A a (g y) = A a y := by
  have h := hiso a y
  rw [ha] at h
  exact h

theorem fixed_inv_right (hiso : ∀ i j, A (g i) (g j) = A i j) {b : Fin 99} (hb : g b = b)
    (y : Fin 99) : A (g y) b = A y b := by
  have h := hiso y b
  rw [hb] at h
  exact h

/-- Three distinct common neighbours give a common-neighbour count ≥ 3. -/
theorem common_ge3 {a b w1 w2 w3 : Fin 99} (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (a1 : A a w1 = 1) (b1 : A w1 b = 1) (a2 : A a w2 = 1) (b2 : A w2 b = 1)
    (a3 : A a w3 = 1) (b3 : A w3 b = 1) :
    3 ≤ sumFin (fun w => A a w * A w b) := by
  have hpt : ∀ w, ((if w = w1 then (1 : Nat) else 0) + (if w = w2 then 1 else 0)) +
      (if w = w3 then 1 else 0) ≤ A a w * A w b := by
    intro w
    if e1 : w = w1 then
      rw [if_pos e1, if_neg (fun e => h12 (e1.symm.trans e)),
        if_neg (fun e => h13 (e1.symm.trans e)), e1, a1, b1]
      all_goals omega
    else if e2 : w = w2 then
      rw [if_neg e1, if_pos e2, if_neg (fun e => h23 (e2.symm.trans e)), e2, a2, b2]
      all_goals omega
    else if e3 : w = w3 then
      rw [if_neg e1, if_neg e2, if_pos e3, e3, a3, b3]
      all_goals omega
    else
      rw [if_neg e1, if_neg e2, if_neg e3]
      all_goals omega
  have hs := sumFin_le hpt
  have s1 : sumFin (fun w => if w = w1 then (1 : Nat) else 0) = 1 := sumFin_eq_single w1 (fun _ => 1)
  have s2 : sumFin (fun w => if w = w2 then (1 : Nat) else 0) = 1 := sumFin_eq_single w2 (fun _ => 1)
  have s3 : sumFin (fun w => if w = w3 then (1 : Nat) else 0) = 1 := sumFin_eq_single w3 (fun _ => 1)
  rw [sumFin_add, sumFin_add, s1, s2, s3] at hs
  exact hs

/-- Step 1: a non-fixed vertex is adjacent to at most one fixed vertex. -/
theorem nonfixed_one_fixed_nbr (hA : ConwayAdj A) (hbij : Function.CBijective g)
    (hiso : ∀ i j, A (g i) (g j) = A i j) (h5 : g^[5] = id)
    {x : Fin 99} (hx : g x ≠ x) {a b : Fin 99} (ha : g a = a) (hb : g b = b) (hab : a ≠ b)
    (hxa : A a x = 1) (hxb : A x b = 1) : False := by
  have hr2 : g^[2] x ≠ x := no_short_return isPrime_five h5 hx 2 (by decide) (by decide)
  have d12 : x ≠ g x := fun e => hx e.symm
  have d13 : x ≠ g (g x) := fun e => hr2 (show g (g x) = x from e.symm)
  have d23 : g x ≠ g (g x) := fun e => hx (hbij.1 e).symm
  have a2 : A a (g x) = 1 := by rw [fixed_inv_left hiso ha]; exact hxa
  have b2 : A (g x) b = 1 := by rw [fixed_inv_right hiso hb]; exact hxb
  have a3 : A a (g (g x)) = 1 := by rw [fixed_inv_left hiso ha]; exact a2
  have b3 : A (g (g x)) b = 1 := by rw [fixed_inv_right hiso hb]; exact b2
  have h3 := common_ge3 d12 d13 d23 hxa hxb a2 b2 a3 b3
  rcases binary_of hA a b with h0 | h1
  · have := common_sum_nonadj hA hab h0
    omega
  · have := common_sum_adj hA h1
    omega

/-- All neighbours of a fixed vertex with 14 fixed neighbours are fixed. -/
theorem nbrs_fixed_of_14 (hA : ConwayAdj A) {a : Fin 99} (h14 : fixedNbrs A g a = 14) :
    ∀ x, A a x = 1 → g x = x := by
  intro x hx
  if hgx : g x = x then
    exact hgx
  else
    exfalso
    have hpt : ∀ y, (if g y = y then A a y else 0) ≤ A a y := by
      intro y
      if hy : g y = y then
        rw [if_pos hy]
        exact Nat.le_refl _
      else
        rw [if_neg hy]
        exact Nat.zero_le _
    have hlt : (if g x = x then A a x else 0) < A a x := by
      rw [if_neg hgx, hx]
      exact Nat.zero_lt_one
    have hs : sumFin (fun y => if g y = y then A a y else 0) < sumFin (A a) :=
      sumFin_lt_of_lt hpt x hlt
    have hrow : sumFin (A a) = 14 := conway_row_sum A hA a
    unfold fixedNbrs at h14
    omega

/-- Step 2: a fixed vertex with 14 fixed neighbours forces g = id. -/
theorem nbrs14_identity (hA : ConwayAdj A) (hbij : Function.CBijective g)
    (hiso : ∀ i j, A (g i) (g j) = A i j) (h5 : g^[5] = id)
    {a : Fin 99} (ha : g a = a) (h14 : fixedNbrs A g a = 14) : ∀ y, g y = y := by
  have hnb := nbrs_fixed_of_14 hA h14
  intro y
  if hya : y = a then
    rw [hya]
    exact ha
  else if hadj : A a y = 1 then
    exact hnb y hadj
  else if hgy : g y = y then
    exact hgy
  else
    exfalso
    have hay0 : A a y = 0 := by
      rcases binary_of hA a y with h0 | h1
      · exact h0
      · exact absurd h1 hadj
    have hs := common_sum_nonadj hA (fun e => hya e.symm) hay0
    have hle : ∀ w, A a w * A w y ≤ 1 := by
      intro w
      rcases binary_of hA a w with h1 | h1 <;> rcases binary_of hA w y with h2 | h2 <;>
        rw [h1, h2] <;> decide
    obtain ⟨w1, w2, hne, p1, p2⟩ := two_pos (f := fun w => A a w * A w y) (by omega) hle
    have q1 : A a w1 = 1 ∧ A w1 y = 1 := prod_pos (binary_of hA a w1) (binary_of hA w1 y) p1
    have q2 : A a w2 = 1 ∧ A w2 y = 1 := prod_pos (binary_of hA a w2) (binary_of hA w2 y) p2
    have f1 := hnb w1 q1.1
    have f2 := hnb w2 q2.1
    have hyw2 : A y w2 = 1 := symm_adj hA q2.2
    exact nonfixed_one_fixed_nbr hA hbij hiso h5 hgy f1 f2 hne q1.2 hyw2

/-- Every fixed vertex has exactly 4 fixed neighbours (g nontrivial). -/
theorem fixedNbrs_four (hA : ConwayAdj A) (hbij : Function.CBijective g)
    (hiso : ∀ i j, A (g i) (g j) = A i j) (h5 : g^[5] = id) (hnt : ∃ i, g i ≠ i)
    {a : Fin 99} (ha : g a = a) : fixedNbrs A g a = 4 := by
  obtain ⟨K, hK⟩ := fixed_nbr_count_eq hA hiso isPrime_five h5 ha
  obtain ⟨K', hK'⟩ := fixed_nbr_even hA hiso ha
  have hle := fixedNbrs_le (g := g) a hA
  if h14 : fixedNbrs A g a = 14 then
    exfalso
    obtain ⟨i, hi⟩ := hnt
    exact hi (nbrs14_identity hA hbij hiso h5 ha h14 i)
  else
    omega

/-- Step 4: x ~ g x is impossible for a non-fixed x with a fixed neighbour. -/
theorem no_aut_edge (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (h5 : g^[5] = id) {x a : Fin 99} (hx : g x ≠ x) (ha : g a = a) (hax : A a x = 1)
    (hxg : A x (g x) = 1) : False := by
  have hab : A a (g x) = 1 := by rw [fixed_inv_left hiso ha]; exact hax
  have hw1 : A a (g (g x)) = 1 := by rw [fixed_inv_left hiso ha]; exact hab
  have hw2 : A (g (g x)) (g x) = 1 := by
    rw [hiso (g x) x]
    exact symm_adj hA hxg
  have e := common_unique hA hab hw1 hw2 hax hxg
  have hr2 : g^[2] x ≠ x := no_short_return isPrime_five h5 hx 2 (by decide) (by decide)
  exact hr2 e

/-- No automorphism of order 5. -/
theorem conway_no_order5 {A : Matrix99 Nat} (hA : ConwayAdj A) (h : Fin 99 → Fin 99)
    (hbij : Function.CBijective h) (hiso : ∀ i j, A (h i) (h j) = A i j)
    (h5 : h^[5] = id) (hnt : ∃ i, h i ≠ i) : False := by
  -- α₀ ≡ 4 (mod 5), so a fixed vertex exists
  obtain ⟨K, hK⟩ := fixed_count_eq (g := h) isPrime_five h5
  obtain ⟨a, ha1⟩ := exists_pos (f := fun x => if h x = x then 1 else 0) (by omega)
  have ha : h a = a := by
    if e : h a = a then
      exact e
    else
      rw [if_neg e] at ha1
      exact absurd ha1 (by decide)
  have h4 : ∀ b, h b = b → fixedNbrs A h b = 4 := fun b hb =>
    fixedNbrs_four hA hbij hiso h5 hnt hb
  -- α₀ ≥ 5: a and its 4 fixed neighbours
  have hge5 : fixedNbrs A h a + 1 ≤ sumFin (fun x => if h x = x then 1 else 0) := by
    have hpt : ∀ x, (if h x = x then A a x else 0) + (if x = a then 1 else 0) ≤
        (if h x = x then 1 else 0) := by
      intro x
      if hxa : x = a then
        rw [if_pos (hxa ▸ ha), if_pos hxa, if_pos (hxa ▸ ha), hxa, hA.1 a]
        all_goals omega
      else
        rw [if_neg hxa]
        if hx : h x = x then
          rw [if_pos hx, if_pos hx]
          rcases binary_of hA a x with e | e <;> rw [e]
          all_goals omega
        else
          rw [if_neg hx, if_neg hx]
          all_goals omega
    have hs := sumFin_le hpt
    have s1 : sumFin (fun x => if x = a then (1 : Nat) else 0) = 1 := sumFin_eq_single a (fun _ => 1)
    rw [sumFin_add, s1] at hs
    unfold fixedNbrs
    exact hs
  rw [h4 a ha] at hge5
  -- double count of fixed / non-fixed edges
  let S : Nat := sumFin (fun x => if h x = x then 0 else fixedNbrs A h x)
  have hrest : ∀ b, h b = b → sumFin (fun x => if h x = x then 0 else A b x) = 10 := by
    intro b hb
    have hsplit : ∀ x, A b x = (if h x = x then A b x else 0) + (if h x = x then 0 else A b x) := by
      intro x
      if hx : h x = x then
        rw [if_pos hx, if_pos hx]
        all_goals omega
      else
        rw [if_neg hx, if_neg hx]
        all_goals omega
    have hr : sumFin (fun x => A b x) = 14 := conway_row_sum A hA b
    rw [sumFin_congr hsplit, sumFin_add] at hr
    have hf := h4 b hb
    unfold fixedNbrs at hf
    omega
  have hdouble : 10 * sumFin (fun x => if h x = x then 1 else 0) = S := by
    have e1 : ∀ b, (if h b = b then 10 else 0) =
        sumFin (fun x => if h b = b then (if h x = x then 0 else A b x) else 0) := by
      intro b
      if hb : h b = b then
        rw [if_pos hb, ← hrest b hb]
        apply sumFin_congr
        intro x
        rw [if_pos hb]
      else
        rw [if_neg hb]
        exact (zero_fun_sumFin (fun x => by rw [if_neg hb])).symm
    have e2 : ∀ x, sumFin (fun b => if h b = b then (if h x = x then 0 else A b x) else 0) =
        (if h x = x then 0 else fixedNbrs A h x) := by
      intro x
      if hx : h x = x then
        rw [if_pos hx]
        apply zero_fun_sumFin
        intro b
        if hb : h b = b then rw [if_pos hb, if_pos hx] else rw [if_neg hb]
      else
        rw [if_neg hx]
        unfold fixedNbrs
        apply sumFin_congr
        intro b
        if hb : h b = b then rw [if_pos hb, if_pos hb, if_neg hx, hA.2.1 b x] else
          rw [if_neg hb, if_neg hb]
    have hl : 10 * sumFin (fun x => if h x = x then 1 else 0) =
        sumFin (fun b => if h b = b then 10 else 0) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro b
      if hb : h b = b then rw [if_pos hb, if_pos hb] else rw [if_neg hb, if_neg hb]
    rw [hl, sumFin_congr e1, sumFin_swap, sumFin_congr e2]
  -- each non-fixed vertex has at most one fixed neighbour
  have hle1 : ∀ x, (if h x = x then 0 else fixedNbrs A h x) ≤ (if h x = x then 0 else 1) := by
    intro x
    if hx : h x = x then
      rw [if_pos hx, if_pos hx]
      exact Nat.le_refl 0
    else
      rw [if_neg hx, if_neg hx]
      if h2 : 2 ≤ fixedNbrs A h x then
        exfalso
        have hb1 : ∀ w, (if h w = w then A x w else 0) ≤ 1 := by
          intro w
          if hw : h w = w then
            rw [if_pos hw]
            rcases binary_of hA x w with e | e <;> rw [e] <;> decide
          else
            rw [if_neg hw]
            decide
        obtain ⟨b1, b2, hne, p1, p2⟩ :=
          two_pos (f := fun w => if h w = w then A x w else 0) h2 hb1
        have q : ∀ w, 1 ≤ (if h w = w then A x w else 0) → h w = w ∧ A x w = 1 := by
          intro w hw
          if hfw : h w = w then
            rw [if_pos hfw] at hw
            rcases binary_of hA x w with e | e
            · rw [e] at hw
              exact absurd hw (by decide)
            · exact ⟨hfw, e⟩
          else
            rw [if_neg hfw] at hw
            exact absurd hw (by decide)
        obtain ⟨f1, e1⟩ := q b1 p1
        obtain ⟨f2, e2⟩ := q b2 p2
        exact nonfixed_one_fixed_nbr hA hbij hiso h5 hx f1 f2 hne (symm_adj hA e1) e2
      else
        omega
  have hcount : sumFin (fun x => if h x = x then (1 : Nat) else 0) +
      sumFin (fun x => if h x = x then 0 else 1) = 99 := by
    rw [← sumFin_add]
    have hp : ∀ x, (if h x = x then (1 : Nat) else 0) + (if h x = x then 0 else 1) = 1 := by
      intro x
      if hx : h x = x then rw [if_pos hx, if_pos hx] else rw [if_neg hx, if_neg hx]
    rw [sumFin_congr hp]
    decide
  have hS := sumFin_le hle1
  -- α₀ = 9
  have h9 : sumFin (fun x => if h x = x then 1 else 0) = 9 := by omega
  -- every non-fixed vertex has a fixed neighbour
  have hhas : ∀ x, h x ≠ x → ∃ b, h b = b ∧ A b x = 1 := by
    intro x hx
    if h0 : fixedNbrs A h x = 0 then
      exfalso
      have hlt : (if h x = x then 0 else fixedNbrs A h x) < (if h x = x then 0 else 1) := by
        rw [if_neg hx, if_neg hx, h0]
        exact Nat.zero_lt_one
      have := sumFin_lt_of_lt hle1 x hlt
      omega
    else
      obtain ⟨b, hb⟩ := exists_pos (f := fun w => if h w = w then A x w else 0) (by
        unfold fixedNbrs at h0
        omega)
      if hfb : h b = b then
        rw [if_pos hfb] at hb
        rcases binary_of hA x b with e | e
        · rw [e] at hb
          exact absurd hb (by decide)
        · exact ⟨b, hfb, symm_adj hA e⟩
      else
        rw [if_neg hfb] at hb
        exact absurd hb (by decide)
  -- α₁ = 0
  have hα1 : sumFin (fun x => A x (h x)) = 0 := by
    apply zero_fun_sumFin
    intro x
    if hx : h x = x then
      rw [hx]
      exact hA.1 x
    else
      rcases binary_of hA x (h x) with e | e
      · exact e
      · exfalso
        obtain ⟨b, hb, hbx⟩ := hhas x hx
        exact no_aut_edge hA hiso h5 hx hb hbx e
  -- character integrality
  have hchar := CharInt.char_integrality hA h hbij hiso
  rw [hα1, h9] at hchar
  exact absurd hchar (by decide)

#print axioms nonfixed_one_fixed_nbr
#print axioms nbrs14_identity
#print axioms fixedNbrs_four
#print axioms no_aut_edge
#print axioms conway_no_order5

end NoOrder5
end Matrix99
