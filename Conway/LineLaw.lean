import Conway.Z3FpfCounting

/-!
# The line law (docs/hz2_paths/23_kempty_vertex.md §1)

General and involution-free.  `A` is a Conway adjacency matrix and `p q r` a line (a
triangle; in a graph with λ = 1 every edge lies in exactly one).  With
`N = N(L)` (vertices off `L` adjacent to `L`) and `W` (vertices at distance 2 from `L`):

* `dL_le`: a vertex off `L` has at most one neighbour in `L`, so `N = N_p ⊔ N_q ⊔ N_r`.
* `cubic`, `w_two`: a vertex of `N` has exactly one neighbour in each `N_j`
  (`A_N` is cubic); a vertex of `W` has exactly two.
* `card_N`, `card_W`: |N| = 36, |W| = 60.
* `ctc`: the counting form of `CᵀC` (note 23 §1.2).
* `lineLaw1` (LL1): for `Γ ⊆ N` closed under `A_N`, |Γ ∩ N_j| = |Γ| / 3 for each `j`.
* `lineLaw` (LL3): for such `Γ` and every `w ∈ W`, 6 |N(w) ∩ Γ| = |Γ|.

LL3 is proved as a sum of squares in `Nat`: with `u w = |N(w) ∩ Γ|` and `h = |Γ|/3`,
Σ_W u = 10 |Γ| and Σ_W u² = 15 h² by double counting, |W| = 60, so
Σ_W (4u² + h²) = Σ_W 4hu, and each term has 4u² + h² ≥ 4hu with equality iff 2u = h.
`k = 14` enters through the degree and through λ = 1, μ = 2 (`sq`).
-/

namespace Matrix99

open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_le sumFin_eq_zero_of
  sumFin_elem_le sumFin_split sumFin_mul_sum)

namespace LineLaw

/-- `ind a x = [x = a]`. -/
def ind (a x : Fin 99) : Nat := if x = a then 1 else 0

/-- Indicator of the line `{p, q, r}`. -/
def inL (p q r x : Fin 99) : Nat := ind p x + ind q x + ind r x

/-- Indicator of `N_j`: vertices off the line adjacent to `j`. -/
def nb (A : Matrix99 Nat) (p q r j x : Fin 99) : Nat := (1 - inL p q r x) * A x j

/-- Indicator of `N = N(L)`. -/
def inN (A : Matrix99 Nat) (p q r x : Fin 99) : Nat :=
  nb A p q r p x + nb A p q r q x + nb A p q r r x

/-- Indicator of `W`, the vertices at distance 2 from the line. -/
def inW (A : Matrix99 Nat) (p q r x : Fin 99) : Nat := 1 - inL p q r x - inN A p q r x

/-- `ev j x = |N(x) ∩ N_j|`. -/
def ev (A : Matrix99 Nat) (p q r j x : Fin 99) : Nat :=
  sumFin (fun y => nb A p q r j y * A x y)

/-! ### Elementary helpers -/

/-- PROVED (choice-free), no axioms. -/
theorem ind_self (a : Fin 99) : ind a a = 1 := if_pos rfl

/-- PROVED (choice-free), no axioms. -/
theorem ind_ne {a x : Fin 99} (h : x ≠ a) : ind a x = 0 := if_neg h

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_ind (a : Fin 99) (f : Fin 99 → Nat) : sumFin (fun y => ind a y * f y) = f a := by
  have e : ∀ y, ind a y * f y = if y = a then f y else 0 := fun y => by
    unfold ind
    if h : y = a then rw [if_pos h, if_pos h, Nat.one_mul] else rw [if_neg h, if_neg h, Nat.zero_mul]
  rw [sumFin_congr e]
  exact sumFin_eq_single a f

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_inL (p q r : Fin 99) (F : Fin 99 → Nat) :
    sumFin (fun k => inL p q r k * F k) = F p + F q + F r := by
  have e : ∀ k, inL p q r k * F k = (ind p k * F k + ind q k * F k) + ind r k * F k :=
    fun k => by unfold inL; rw [Nat.add_mul, Nat.add_mul]
  rw [sumFin_congr e, sumFin_add, sumFin_add, sum_ind, sum_ind, sum_ind]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem le_one_cases {n : Nat} (h : n ≤ 1) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ m =>
    cases m with
    | zero => exact Or.inr rfl
    | succ k => exact absurd h (by omega)

/-- Two distinct terms of a sum.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pair_le {n : Nat} (f : Fin n → Nat) (a b : Fin n) (hab : a ≠ b) :
    f a + f b ≤ sumFin f := by
  have hs := sumFin_split f (fun j => j = a)
  have h1 : sumFin (fun j => if j = a then f j else 0) = f a := sumFin_eq_single a f
  have h2 : f b ≤ sumFin (fun j => if ¬ j = a then f j else 0) := by
    have := sumFin_elem_le (fun j => if ¬ j = a then f j else 0) b
    rw [if_pos (fun e => hab e.symm)] at this
    exact this
  omega

/-- Termwise equality from `f ≤ g` and `Σ g ≤ Σ f`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem squeezeL {n : Nat} {f g : Fin n → Nat} (h : ∀ j, f j ≤ g j)
    (hs : sumFin g ≤ sumFin f) (j : Fin n) : f j = g j := by
  have hd : sumFin (fun j => g j - f j) + sumFin f = sumFin g := by
    rw [← sumFin_add]
    exact sumFin_congr (fun j => by have := h j; omega)
  have h0 : sumFin (fun j => g j - f j) = 0 := by omega
  have hz : g j - f j = 0 := sumFin_eq_zero_of h0 j
  have := h j
  omega

/-- `4ab ≤ 4a² + b²`, with equality only for `2a = b`, on the range used below.
    PROVED (choice-free), no axioms. -/
theorem sq_tab : ∀ a : Fin 7, ∀ b : Fin 13,
    4 * b.val * a.val ≤ 4 * (a.val * a.val) + b.val * b.val ∧
    (4 * b.val * a.val = 4 * (a.val * a.val) + b.val * b.val → 2 * a.val = b.val) := by
  decide

/-! ### Facts about a Conway adjacency matrix -/

section adj

variable {A : Matrix99 Nat} (hA : ConwayAdj A)
include hA

/-- PROVED (choice-free), no axioms. -/
theorem zo (x y : Fin 99) : A x y = 0 ∨ A x y = 1 := hA.2.2.1 x y

/-- PROVED (choice-free), no axioms. -/
theorem symmA (x y : Fin 99) : A x y = A y x := hA.2.1 x y

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem le1 (x y : Fin 99) : A x y ≤ 1 := by
  rcases zo hA x y with h | h <;> omega

/-- PROVED (choice-free), no axioms. -/
theorem ne_of_adj {x y : Fin 99} (h : A x y = 1) : x ≠ y := fun e => by
  rw [e, hA.1 y] at h
  exact Nat.zero_ne_one h

/-- `Σ_k A x k A k y + A x y = 12 [x = y] + 2` (k = 14, λ = 1, μ = 2).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sq (x y : Fin 99) :
    sumFin (fun k => A x k * A k y) + A x y = 12 * ind x y + 2 := by
  have h := hA.2.2.2 x y
  rw [conway_target_formula] at h
  have e : sumFin (fun k => A x k * A k y) = mul A A x y := by
    rw [sumFin_eq_foldl]
    rfl
  have ei : (if x = y then 1 else 0) = ind x y := by
    unfold ind
    if hxy : x = y then rw [if_pos hxy, if_pos hxy.symm]
    else rw [if_neg hxy, if_neg (fun e => hxy e.symm)]
  rw [e, ← ei]
  exact h

/-- Degree 14.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem deg (x : Fin 99) : sumFin (fun k => A x k) = 14 := by
  have h := sq hA x x
  rw [hA.1 x, ind_self] at h
  have e : ∀ k, A x k * A k x = A x k := fun k => by
    rw [symmA hA k x]
    rcases zo hA x k with h | h <;> rw [h]
  rw [sumFin_congr e] at h
  omega

/-- Column degree 14.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem degc (y : Fin 99) : sumFin (fun k => A k y) = 14 := by
  rw [sumFin_congr (fun k => symmA hA k y)]
  exact deg hA y

/-- λ = 1: if `a b c` is a triangle and `x ≠ c`, then `x` is not adjacent to both `a`, `b`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem no_two {a b c : Fin 99} (hab : A a b = 1) (hac : A a c = 1) (hbc : A b c = 1)
    (x : Fin 99) (hx : x ≠ c) : A x a + A x b ≤ 1 := by
  have hs := sq hA a b
  rw [ind_ne (ne_of_adj hA hab).symm, hab] at hs
  have h2 : A a x * A x b + A a c * A c b ≤ sumFin (fun k => A a k * A k b) :=
    pair_le (fun k => A a k * A k b) x c hx
  have hc : A a c * A c b = 1 := by rw [hac, symmA hA c b, hbc]
  rw [hc, symmA hA a x] at h2
  rcases zo hA x a with h | h <;> rcases zo hA x b with h' | h' <;> rw [h, h'] at h2 ⊢ <;> omega

end adj

/-! ### A line and its neighbourhood -/

section line

variable {A : Matrix99 Nat} (hA : ConwayAdj A) {p q r : Fin 99}
  (hpq : A p q = 1) (hpr : A p r = 1) (hqr : A q r = 1)
include hA hpq hpr hqr

/-- PROVED (choice-free), no axioms. -/
theorem inL_le (x : Fin 99) : inL p q r x ≤ 1 := by
  have npq := ne_of_adj hA hpq
  have npr := ne_of_adj hA hpr
  have nqr := ne_of_adj hA hqr
  unfold inL ind
  if h1 : x = p then
    rw [if_pos h1, if_neg (fun e => npq (h1.symm.trans e)),
      if_neg (fun e => npr (h1.symm.trans e))]
    decide
  else if h2 : x = q then
    rw [if_neg h1, if_pos h2, if_neg (fun e => nqr (h2.symm.trans e))]
    decide
  else
    rw [if_neg h1, if_neg h2]
    if h3 : x = r then rw [if_pos h3]; decide else rw [if_neg h3]; exact Nat.zero_le _

omit hA hpq hpr hqr in
/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem off_line {x : Fin 99} (h : inL p q r x = 0) : x ≠ p ∧ x ≠ q ∧ x ≠ r := by
  unfold inL at h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e, ind_self] at h <;> omega

/-- `dL ≤ 1` off the line.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem dL_le {x : Fin 99} (h : inL p q r x = 0) : A x p + A x q + A x r ≤ 1 := by
  obtain ⟨xp, xq, xr⟩ := off_line h
  have h1 := no_two hA hpq hpr hqr x xr
  have h2 := no_two hA hpr hpq (by rw [symmA hA r q]; exact hqr) x xq
  have h3 := no_two hA hqr (by rw [symmA hA q p]; exact hpq) (by rw [symmA hA r p]; exact hpr) x xp
  omega

omit hA hpq hpr hqr in
/-- PROVED (choice-free), no axioms. -/
theorem inN_eq (x : Fin 99) :
    inN A p q r x = (1 - inL p q r x) * (A x p + A x q + A x r) := by
  unfold inN nb
  rw [Nat.mul_add, Nat.mul_add]

/-- A vertex of `N` is off the line with exactly one neighbour on it.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem inN_one {x : Fin 99} (h : inN A p q r x = 1) :
    inL p q r x = 0 ∧ A x p + A x q + A x r = 1 := by
  rw [inN_eq] at h
  rcases le_one_cases (inL_le hA hpq hpr hqr x) with h0 | h1
  · rw [h0, Nat.sub_zero, Nat.one_mul] at h
    exact ⟨h0, h⟩
  · rw [h1, Nat.sub_self, Nat.zero_mul] at h
    exact absurd h Nat.zero_ne_one

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem inLN_le (x : Fin 99) : inL p q r x + inN A p q r x ≤ 1 := by
  rw [inN_eq]
  rcases le_one_cases (inL_le hA hpq hpr hqr x) with h0 | h1
  · rw [h0, Nat.sub_zero, Nat.one_mul]
    have := dL_le hA hpq hpr hqr h0
    omega
  · rw [h1, Nat.sub_self, Nat.zero_mul]
    exact Nat.le_refl 1

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem inN_le (x : Fin 99) : inN A p q r x ≤ 1 := by
  have := inLN_le hA hpq hpr hqr x
  omega

/-- `L`, `N`, `W` partition the vertices.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem part (x : Fin 99) : inL p q r x + inN A p q r x + inW A p q r x = 1 := by
  have := inLN_le hA hpq hpr hqr x
  unfold inW
  omega

omit hA hpq hpr hqr in
/-- A vertex of `W` is off the line and has no neighbour on it.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem inW_one {x : Fin 99} (h : inW A p q r x = 1) :
    inL p q r x = 0 ∧ A x p + A x q + A x r = 0 := by
  have h0 : inL p q r x = 0 := by unfold inW at h; omega
  have h1 : inN A p q r x = 0 := by unfold inW at h; omega
  rw [inN_eq, h0, Nat.sub_zero, Nat.one_mul] at h1
  exact ⟨h0, h1⟩

omit hA hpq hpr hqr in
/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_part (hle : ∀ x, inL p q r x + inN A p q r x + inW A p q r x = 1)
    (F : Fin 99 → Nat) :
    sumFin F = sumFin (fun w => inL p q r w * F w) + sumFin (fun w => inN A p q r w * F w) +
      sumFin (fun w => inW A p q r w * F w) := by
  rw [← sumFin_add, ← sumFin_add]
  exact sumFin_congr (fun w => by rw [← Nat.add_mul, ← Nat.add_mul, hle w, Nat.one_mul])

/-- Splitting a column at the line.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem split_term (j k : Fin 99) (c : Nat) :
    A k j * c = nb A p q r j k * c + inL p q r k * (A k j * c) := by
  unfold nb
  rcases le_one_cases (inL_le hA hpq hpr hqr k) with h | h <;> rw [h]
  · rw [Nat.sub_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  · rw [Nat.sub_self, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.one_mul]

/-- `ev j x + A x j + Σ_{l ∈ L} A l j A x l = 2` for `x ≠ j` (note 23 §1.1, `C 1_{N_j}`).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem e_gen (j x : Fin 99) (hx : x ≠ j) :
    ev A p q r j x + A x j + (A p j * A x p + A q j * A x q + A r j * A x r) = 2 := by
  have hs := sq hA x j
  rw [ind_ne (fun e => hx e.symm), Nat.mul_zero, Nat.zero_add] at hs
  have e : ∀ k, A x k * A k j = nb A p q r j k * A x k + inL p q r k * (A k j * A x k) :=
    fun k => by rw [Nat.mul_comm]; exact split_term hA hpq hpr hqr j k (A x k)
  rw [sumFin_congr e, sumFin_add, sum_inL] at hs
  unfold ev
  omega

/-- For `x` off the line and `j` on it: `ev j x + dL x = 2`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem e_line {j : Fin 99} (hj : j = p ∨ j = q ∨ j = r) {x : Fin 99}
    (hx : inL p q r x = 0) : ev A p q r j x + (A x p + A x q + A x r) = 2 := by
  obtain ⟨xp, xq, xr⟩ := off_line hx
  have hqp : A q p = 1 := by rw [symmA hA]; exact hpq
  have hrp : A r p = 1 := by rw [symmA hA]; exact hpr
  have hrq : A r q = 1 := by rw [symmA hA]; exact hqr
  rcases hj with rfl | rfl | rfl
  · have := e_gen hA hpq hpr hqr j x xp
    rw [hA.1 j, hqp, hrp] at this
    omega
  · have := e_gen hA hpq hpr hqr j x xq
    rw [hA.1 j, hpq, hrq] at this
    omega
  · have := e_gen hA hpq hpr hqr j x xr
    rw [hA.1 j, hpr, hqr] at this
    omega

/-- `A_N` is cubic: a vertex of `N` has one neighbour in each `N_j`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cubic {j : Fin 99} (hj : j = p ∨ j = q ∨ j = r) {x : Fin 99}
    (hx : inN A p q r x = 1) : ev A p q r j x = 1 := by
  obtain ⟨h0, h1⟩ := inN_one hA hpq hpr hqr hx
  have := e_line hA hpq hpr hqr hj h0
  omega

/-- A vertex of `W` has two neighbours in each `N_j`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem w_two {j : Fin 99} (hj : j = p ∨ j = q ∨ j = r) {x : Fin 99}
    (hx : inW A p q r x = 1) : ev A p q r j x = 2 := by
  obtain ⟨h0, h1⟩ := inW_one hx
  have := e_line hA hpq hpr hqr hj h0
  omega

omit hA hpq hpr hqr in
/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_inN_row (x : Fin 99) :
    sumFin (fun y => inN A p q r y * A x y) =
      ev A p q r p x + ev A p q r q x + ev A p q r r x := by
  unfold ev
  rw [← sumFin_add, ← sumFin_add]
  exact sumFin_congr (fun y => by unfold inN; rw [Nat.add_mul, Nat.add_mul])

/-- `|N_j| = 12` when `j` has two neighbours on the line.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_nb (j : Fin 99) (hj : A p j + A q j + A r j = 2) :
    sumFin (fun y => nb A p q r j y) = 12 := by
  have h := degc hA j
  have e : ∀ k, A k j = nb A p q r j k + inL p q r k * A k j := fun k => by
    have := split_term hA hpq hpr hqr j k 1
    simp only [Nat.mul_one] at this
    exact this
  rw [sumFin_congr e, sumFin_add, sum_inL] at h
  show sumFin (nb A p q r j) = 12
  omega

/-- |N| = 36.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem card_N : sumFin (fun y => inN A p q r y) = 36 := by
  have hqp : A q p = 1 := by rw [symmA hA]; exact hpq
  have hrp : A r p = 1 := by rw [symmA hA]; exact hpr
  have hrq : A r q = 1 := by rw [symmA hA]; exact hqr
  have h1 := sum_nb hA hpq hpr hqr p (by rw [hA.1 p, hqp, hrp])
  have h2 := sum_nb hA hpq hpr hqr q (by rw [hA.1 q, hpq, hrq])
  have h3 := sum_nb hA hpq hpr hqr r (by rw [hA.1 r, hpr, hqr])
  unfold inN
  rw [sumFin_add, sumFin_add, h1, h2, h3]

/-- |W| = 60.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem card_W : sumFin (fun y => inW A p q r y) = 60 := by
  have h := sum_part (fun x => part hA hpq hpr hqr x) (fun _ => 1)
  have h99 : sumFin (fun _ : Fin 99 => 1) = 99 := by decide
  rw [h99, sum_inL] at h
  have e1 : sumFin (fun w => inN A p q r w * 1) = 36 := by
    rw [sumFin_congr (fun w => Nat.mul_one (inN A p q r w))]
    exact card_N hA hpq hpr hqr
  have e2 : sumFin (fun w => inW A p q r w * 1) = sumFin (fun y => inW A p q r y) :=
    sumFin_congr (fun w => Nat.mul_one _)
  rw [e1, e2] at h
  omega

/-- `CᵀC` as a counting identity (note 23 §1.2): for all `y z`,
    Σ_W A y w A w z + Σ_N A y w A w z + Σ_L A y l A l z + A y z = 12 [y = z] + 2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ctc (y z : Fin 99) :
    sumFin (fun w => inW A p q r w * (A y w * A w z)) +
      sumFin (fun w => inN A p q r w * (A y w * A w z)) +
      (A y p * A p z + A y q * A q z + A y r * A r z) + A y z = 12 * ind y z + 2 := by
  have h := sq hA y z
  rw [sum_part (fun x => part hA hpq hpr hqr x), sum_inL] at h
  omega

/-! ### Closed subsets of `N` -/

section closed

variable (g : Fin 99 → Nat) (hsub : ∀ x, g x ≤ inN A p q r x)
  (hcl : ∀ x y, inN A p q r x = 1 → inN A p q r y = 1 → A x y = 1 → g x = g y)

/-- `u w = |N(w) ∩ Γ|`. -/
def uu (A : Matrix99 Nat) (g : Fin 99 → Nat) (w : Fin 99) : Nat := sumFin (fun y => g y * A w y)

include hsub

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem g_cases (x : Fin 99) : g x = 0 ∨ (g x = 1 ∧ inN A p q r x = 1) := by
  have h := hsub x
  rcases le_one_cases (inN_le hA hpq hpr hqr x) with h0 | h1
  · left; omega
  · rcases le_one_cases (h1 ▸ h) with e | e
    · exact Or.inl e
    · exact Or.inr ⟨e, h1⟩

include hcl

/-- On `N`, `g y A w y = g w · inN y A w y`.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem g_row {w : Fin 99} (hw : inN A p q r w = 1) (y : Fin 99) :
    g y * A w y = g w * (inN A p q r y * A w y) := by
  rcases zo hA w y with h | h
  · rw [h, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  · rw [h]
    rcases le_one_cases (inN_le hA hpq hpr hqr y) with hy | hy
    · have := hsub y
      rw [hy] at this ⊢
      rw [Nat.le_zero.mp this, Nat.zero_mul, Nat.mul_zero]
    · rw [hy, hcl w y hw hy h]

/-- `u w = 3 g w` on `N`.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem u_N {w : Fin 99} (hw : inN A p q r w = 1) : uu A g w = g w * 3 := by
  unfold uu
  rw [sumFin_congr (g_row hA hpq hpr hqr g hsub hcl hw), sumFin_mul_left, sum_inN_row,
    cubic hA hpq hpr hqr (Or.inl rfl) hw, cubic hA hpq hpr hqr (Or.inr (Or.inl rfl)) hw,
    cubic hA hpq hpr hqr (Or.inr (Or.inr rfl)) hw]

omit hcl in
/-- `u j = |Γ ∩ N_j|` for `j` on the line.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem u_line (j : Fin 99) : uu A g j = sumFin (fun y => g y * nb A p q r j y) := by
  unfold uu
  refine sumFin_congr (fun y => ?_)
  rcases g_cases hA hpq hpr hqr g hsub y with h | ⟨h, hN⟩
  · rw [h, Nat.zero_mul, Nat.zero_mul]
  · unfold nb
    rw [h, (inN_one hA hpq hpr hqr hN).1, Nat.sub_zero, symmA hA j y]
    simp only [Nat.one_mul]

/-- LL1: `3 |Γ ∩ N_j| = |Γ|` for `j` on the line.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem lineLaw1 {j : Fin 99} (hj : j = p ∨ j = q ∨ j = r) :
    3 * sumFin (fun y => g y * nb A p q r j y) = sumFin g := by
  have hnb : ∀ x, nb A p q r j x ≤ inN A p q r x := fun x => by
    unfold inN
    rcases hj with rfl | rfl | rfl <;> omega
  -- first count: Σ_x nb j x · u x = Σ_y g y · ev j y = |Γ|
  have ha : sumFin (fun x => nb A p q r j x * uu A g x) = sumFin g := by
    unfold uu
    have e1 : ∀ x, nb A p q r j x * sumFin (fun y => g y * A x y) =
        sumFin (fun y => nb A p q r j x * (g y * A x y)) :=
      fun x => (sumFin_mul_left _ _).symm
    rw [sumFin_congr e1, sumFin_swap]
    refine sumFin_congr (fun y => ?_)
    have e2 : ∀ x, nb A p q r j x * (g y * A x y) = g y * (nb A p q r j x * A y x) :=
      fun x => by rw [Nat.mul_left_comm, symmA hA x y]
    rw [sumFin_congr e2, sumFin_mul_left]
    change g y * ev A p q r j y = g y
    rcases g_cases hA hpq hpr hqr g hsub y with h | ⟨h, hN⟩
    · rw [h, Nat.zero_mul]
    · rw [h, cubic hA hpq hpr hqr hj hN]
  -- second count: Σ_x nb j x · u x = 3 |Γ ∩ N_j|
  have hb : sumFin (fun x => nb A p q r j x * uu A g x) =
      3 * sumFin (fun y => g y * nb A p q r j y) := by
    rw [← sumFin_mul_left]
    refine sumFin_congr (fun x => ?_)
    if h0 : nb A p q r j x = 0 then
      rw [h0, Nat.zero_mul, Nat.mul_zero, Nat.mul_zero]
    else
      have hN : inN A p q r x = 1 := by
        have := hnb x; have := inN_le hA hpq hpr hqr x; omega
      have h1 : nb A p q r j x = 1 := by
        have := hnb x; omega
      rw [u_N hA hpq hpr hqr g hsub hcl hN, h1]
      omega
  omega

omit hpq hpr hqr hsub hcl in
/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_u : sumFin (fun w => uu A g w) = 14 * sumFin g := by
  unfold uu
  rw [sumFin_swap, ← sumFin_mul_left]
  refine sumFin_congr (fun y => ?_)
  rw [sumFin_mul_left, degc hA y, Nat.mul_comm]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_gu : sumFin (fun y => g y * uu A g y) = 3 * sumFin g := by
  rw [← sumFin_mul_left]
  refine sumFin_congr (fun y => ?_)
  rcases g_cases hA hpq hpr hqr g hsub y with h | ⟨h, hN⟩
  · rw [h, Nat.zero_mul]
  · rw [u_N hA hpq hpr hqr g hsub hcl hN, h]

/-- Σ_w u w² + 3|Γ| = 12|Γ| + 2|Γ|².  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_uu :
    sumFin (fun w => uu A g w * uu A g w) + 3 * sumFin g =
      12 * sumFin g + 2 * (sumFin g * sumFin g) := by
  -- Σ_w u w² = Σ_y Σ_z g y g z Σ_w A y w A w z
  have hq : sumFin (fun w => uu A g w * uu A g w) =
      sumFin (fun y => sumFin (fun z => g y * g z * sumFin (fun w => A y w * A w z))) := by
    unfold uu
    rw [sumFin_congr (fun w => (sumFin_mul_sum (fun y => g y * A w y)
      (fun z => g z * A w z)).symm), sumFin_swap]
    refine sumFin_congr (fun y => ?_)
    rw [sumFin_swap]
    refine sumFin_congr (fun z => ?_)
    rw [← sumFin_mul_left]
    exact sumFin_congr (fun w => by rw [Nat.mul_mul_mul_comm, symmA hA w y])
  -- Σ_y Σ_z g y g z A y z = Σ_y g y u y
  have ha : sumFin (fun y => sumFin (fun z => g y * g z * A y z)) =
      sumFin (fun y => g y * uu A g y) := by
    unfold uu
    refine sumFin_congr (fun y => ?_)
    rw [← sumFin_mul_left]
    exact sumFin_congr (fun z => Nat.mul_assoc _ _ _)
  -- the square identity, weighted by g y g z
  have hs : sumFin (fun y => sumFin (fun z => g y * g z * sumFin (fun w => A y w * A w z))) +
      sumFin (fun y => sumFin (fun z => g y * g z * A y z)) =
      12 * sumFin g + 2 * (sumFin g * sumFin g) := by
    rw [← sumFin_add]
    have e : ∀ y, sumFin (fun z => g y * g z * sumFin (fun w => A y w * A w z)) +
        sumFin (fun z => g y * g z * A y z) = 12 * g y + 2 * sumFin g * g y := by
      intro y
      rw [← sumFin_add]
      have e2 : ∀ z, g y * g z * sumFin (fun w => A y w * A w z) + g y * g z * A y z =
          g y * (12 * (ind y z * g z) + 2 * g z) := fun z => by
        rw [← Nat.mul_add, sq hA y z, Nat.mul_assoc, Nat.mul_add (g z),
          Nat.mul_left_comm (g z) 12, Nat.mul_comm (g z) (ind y z), Nat.mul_comm (g z) 2]
      rw [sumFin_congr e2, sumFin_mul_left, sumFin_add, sumFin_mul_left, sumFin_mul_left,
        sum_ind]
      rcases g_cases hA hpq hpr hqr g hsub y with h | ⟨h, _⟩
      · rw [h]; omega
      · rw [h]; omega
    rw [sumFin_congr e, sumFin_add, sumFin_mul_left, sumFin_mul_left]
    rw [Nat.mul_comm (sumFin g) (sumFin g), Nat.mul_assoc]
  rw [hq, ← sum_gu hA hpq hpr hqr g hsub hcl, ← ha]
  exact hs

/-- LL3, the line law: every `w ∈ W` has `6 |N(w) ∩ Γ| = |Γ|`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem lineLaw (w : Fin 99) (hw : inW A p q r w = 1) :
    6 * sumFin (fun y => g y * A w y) = sumFin g := by
  have hle := fun x => part hA hpq hpr hqr x
  have l1 := lineLaw1 hA hpq hpr hqr g hsub hcl (Or.inl rfl)
  have l2 := lineLaw1 hA hpq hpr hqr g hsub hcl (Or.inr (Or.inl rfl))
  have l3 := lineLaw1 hA hpq hpr hqr g hsub hcl (Or.inr (Or.inr rfl))
  rw [← u_line hA hpq hpr hqr g hsub] at l1 l2 l3
  -- first moment over W
  have m1 := sum_u hA g
  rw [sum_part hle, sum_inL] at m1
  have hN1 : sumFin (fun w => inN A p q r w * uu A g w) = 3 * sumFin g := by
    rw [← sumFin_mul_left]
    refine sumFin_congr (fun x => ?_)
    rcases g_cases hA hpq hpr hqr g hsub x with h | ⟨h, hN⟩
    · rcases le_one_cases (inN_le hA hpq hpr hqr x) with h0 | h0
      · rw [h, h0, Nat.zero_mul, Nat.mul_zero]
      · rw [h, h0, u_N hA hpq hpr hqr g hsub hcl h0, h]
    · rw [hN, u_N hA hpq hpr hqr g hsub hcl hN, h]
  rw [hN1] at m1
  -- second moment over W
  have m2 := sum_uu hA hpq hpr hqr g hsub hcl
  rw [sum_part hle, sum_inL] at m2
  have hN2 : sumFin (fun w => inN A p q r w * (uu A g w * uu A g w)) = 9 * sumFin g := by
    rw [← sumFin_mul_left]
    refine sumFin_congr (fun x => ?_)
    rcases g_cases hA hpq hpr hqr g hsub x with h | ⟨h, hN⟩
    · rcases le_one_cases (inN_le hA hpq hpr hqr x) with h0 | h0
      · rw [h, h0, Nat.zero_mul, Nat.mul_zero]
      · rw [h, h0, u_N hA hpq hpr hqr g hsub hcl h0, h]
    · rw [hN, u_N hA hpq hpr hqr g hsub hcl hN, h]
  rw [hN2] at m2
  have cW := card_W hA hpq hpr hqr
  -- bounds for the finite table
  have hub : ∀ x, inW A p q r x = 1 → uu A g x ≤ 6 := fun x hx => by
    have e : uu A g x ≤ sumFin (fun y => inN A p q r y * A x y) :=
      sumFin_le (fun y => Nat.mul_le_mul_right _ (hsub y))
    rw [sum_inN_row, w_two hA hpq hpr hqr (Or.inl rfl) hx,
      w_two hA hpq hpr hqr (Or.inr (Or.inl rfl)) hx,
      w_two hA hpq hpr hqr (Or.inr (Or.inr rfl)) hx] at e
    exact e
  have hhb : uu A g p ≤ 12 := by
    rw [u_line hA hpq hpr hqr g hsub]
    have e : sumFin (fun y => g y * nb A p q r p y) ≤ sumFin (fun y => nb A p q r p y) :=
      sumFin_le (fun y => by
        rcases g_cases hA hpq hpr hqr g hsub y with h | ⟨h, _⟩ <;> rw [h] <;> omega)
    have hqp : A q p = 1 := by rw [symmA hA]; exact hpq
    have hrp : A r p = 1 := by rw [symmA hA]; exact hpr
    rw [sum_nb hA hpq hpr hqr p (by rw [hA.1 p, hqp, hrp])] at e
    exact e
  -- name the quantities
  generalize hG : sumFin g = G at *
  generalize hH1 : uu A g p = H at *
  generalize hH2 : uu A g q = H2 at *
  generalize hH3 : uu A g r = H3 at *
  have e2 : H2 = H := by omega
  have e3 : H3 = H := by omega
  rw [e2, e3] at m2
  generalize hS1 : sumFin (fun w => inW A p q r w * uu A g w) = S1 at m1
  generalize hS2 : sumFin (fun w => inW A p q r w * (uu A g w * uu A g w)) = S2 at m2
  have hGG : G * G = 9 * (H * H) := by
    rw [show G = 3 * H by omega, Nat.mul_mul_mul_comm]
  rw [hGG] at m2
  have hS1v : S1 = 30 * H := by omega
  have hS2v : S2 = 15 * (H * H) := by omega
  -- the sum of squares
  have hf : ∀ x, inW A p q r x * (4 * H * uu A g x) ≤
      inW A p q r x * (4 * (uu A g x * uu A g x) + H * H) := fun x => by
    rcases le_one_cases (Nat.le_of_add_left_le (Nat.le_of_eq (part hA hpq hpr hqr x))) with h | h
    · rw [h, Nat.zero_mul, Nat.zero_mul]
      exact Nat.le_refl 0
    · rw [h, Nat.one_mul, Nat.one_mul]
      exact (sq_tab ⟨uu A g x, by have := hub x h; omega⟩ ⟨H, by omega⟩).1
  have hsF : sumFin (fun x => inW A p q r x * (4 * (uu A g x * uu A g x) + H * H)) =
      4 * S2 + H * H * 60 := by
    rw [← hS2, ← cW, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
    exact sumFin_congr (fun x => by rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm _ (H * H)])
  have hsf : sumFin (fun x => inW A p q r x * (4 * H * uu A g x)) = 4 * H * S1 := by
    rw [← hS1, ← sumFin_mul_left]
    exact sumFin_congr (fun x => Nat.mul_left_comm _ _ _)
  have heq := squeezeL hf (by
    have e120 : 4 * H * (30 * H) = 4 * 30 * (H * H) := Nat.mul_mul_mul_comm _ _ _ _
    rw [hsF, hsf, hS2v, hS1v, e120]
    omega) w
  rw [hw, Nat.one_mul, Nat.one_mul] at heq
  have h2u : 2 * uu A g w = H :=
    (sq_tab ⟨uu A g w, by have := hub w hw; omega⟩ ⟨H, by omega⟩).2 heq
  unfold uu at h2u
  omega

end closed

end line

end LineLaw

end Matrix99

#print axioms Matrix99.LineLaw.ind_self
#print axioms Matrix99.LineLaw.ind_ne
#print axioms Matrix99.LineLaw.sum_ind
#print axioms Matrix99.LineLaw.sum_inL
#print axioms Matrix99.LineLaw.le_one_cases
#print axioms Matrix99.LineLaw.pair_le
#print axioms Matrix99.LineLaw.squeezeL
#print axioms Matrix99.LineLaw.sq_tab
#print axioms Matrix99.LineLaw.zo
#print axioms Matrix99.LineLaw.symmA
#print axioms Matrix99.LineLaw.le1
#print axioms Matrix99.LineLaw.ne_of_adj
#print axioms Matrix99.LineLaw.sq
#print axioms Matrix99.LineLaw.deg
#print axioms Matrix99.LineLaw.degc
#print axioms Matrix99.LineLaw.no_two
#print axioms Matrix99.LineLaw.inL_le
#print axioms Matrix99.LineLaw.off_line
#print axioms Matrix99.LineLaw.dL_le
#print axioms Matrix99.LineLaw.inN_eq
#print axioms Matrix99.LineLaw.inN_one
#print axioms Matrix99.LineLaw.inLN_le
#print axioms Matrix99.LineLaw.inN_le
#print axioms Matrix99.LineLaw.part
#print axioms Matrix99.LineLaw.inW_one
#print axioms Matrix99.LineLaw.sum_part
#print axioms Matrix99.LineLaw.split_term
#print axioms Matrix99.LineLaw.e_gen
#print axioms Matrix99.LineLaw.e_line
#print axioms Matrix99.LineLaw.cubic
#print axioms Matrix99.LineLaw.w_two
#print axioms Matrix99.LineLaw.sum_inN_row
#print axioms Matrix99.LineLaw.sum_nb
#print axioms Matrix99.LineLaw.card_N
#print axioms Matrix99.LineLaw.card_W
#print axioms Matrix99.LineLaw.ctc
#print axioms Matrix99.LineLaw.g_cases
#print axioms Matrix99.LineLaw.g_row
#print axioms Matrix99.LineLaw.u_N
#print axioms Matrix99.LineLaw.u_line
#print axioms Matrix99.LineLaw.lineLaw1
#print axioms Matrix99.LineLaw.sum_u
#print axioms Matrix99.LineLaw.sum_gu
#print axioms Matrix99.LineLaw.sum_uu
#print axioms Matrix99.LineLaw.lineLaw
