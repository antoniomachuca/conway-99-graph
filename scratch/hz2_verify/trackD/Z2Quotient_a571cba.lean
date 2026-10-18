/-
  Conway/Z2Quotient.lean

  The 42-vertex even quotient of a `flip84`-invariant Conway residual (fact 3.2 and the
  equations (U), (Ue) of docs/hZ2_block_analysis.md §§3-4).  Forward direction only:
  from `ConwayAdj (block_A X)` (and `flip84`-invariance where stated) to the quotient
  equations.  The converse (quotient data rebuilds a residual) is not proved here.

  * `rep : Fin 42 → Fin 84`, `orb : Fin 84 → Fin 42`: literal tables.  The representative
    of an orbit is its pair whose smaller point is even.  Kernel checks (`rep_check`,
    `orb_check`): orb (rep o) = o, orb (flip84 y) = orb y, rep (orb y) ∈ {y, flip84 y}.
  * `sum84_orbits`: Σ_{u : Fin 84} f u = Σ_{o : Fin 42} (f (rep o) + f (flip84 (rep o))).
  * `incidence` (fact 3.2, no involution needed): for a point b and a far vertex y,
    #{z : b ∈ z, z ~ y} + [b ∈ y] + [b' ∈ y] = 2, b' the twin of b.
  * `Q X o o' = X (rep o) (rep o') + X (rep o) (flip84 (rep o'))`, the number of neighbours of
    rep o in the orbit o'.  `E v o` = 1 iff the matching edge v (points 2v, 2v+1) is one of
    the two edges of the orbit o; `Mq = Eᵀ E`, i.e. Mq o o' = |e(o) ∩ e(o')|.
  * `quotient_U`: Q² + Q + Mq = 12 I + 4 J (in Nat).
  * `quotient_Ue`: Σ_{o'} E v o' * Q o o' + 2 E v o = 4.
  * Entry facts: `Q_le_two`, `Q_diag`, `Q_symm`, `Q_row` (row sum 12), `Q_sq_row`
    (Σ_w Q o w ² = 14), `Q_two_unique` (exactly one entry 2 per row).
  * Odd part: `Sg X o o' = X (rep o) (rep o') - X (rep o) (flip84 (rep o'))` in Int,
    `g i o` = ±1 by the end of the matching edge i met by rep o, `G = Σ_i g_i g_iᵀ`.
    `quotient_S`: Σ² + Σ = 12 I - G.  `quotient_So`: Σ_w g i w * Sg o w = 0.
    `Sg_diag`, `Sg_symm`, `Sg_range` (entries in {-1, 0, 1}, 0 at the partner),
    `Q_one_iff` (Q = 1 iff Sg ≠ 0).
  * `QuotientSystem Q S` bundles these facts; `quotient_forward` and
    `noInvolution_of_noQuotient` (¬∃ quotient system → hZ2 body) are one-directional.
    Nonexistence of a quotient system is PENDING; it is not claimed here.

  Status: every theorem below is PROVED (choice-free); its docstring records the exact
  axiom set printed by the `#print axioms` lines at the end of the file.
-/
import Conway.Z2Partner
import Conway.OrbitReindex
import Conway.Z3FpfCounting

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_split sumFin_le
  sumFin_elem_le)

namespace Z2Quotient
open Z2Block

/-! ## The orbit tables -/

/-- Representatives of the 42 `flip84`-orbits: the pairs (p, q) with p even, in `nePairs`
    order. -/
def repTab : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 44, 45, 46,
   47, 48, 49, 50, 51, 60, 61, 62, 63, 64, 65, 72, 73, 74, 75, 80, 81]

/-- The orbit index of each far vertex. -/
def orbTab : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 12, 13, 14, 15,
   16, 17, 18, 19, 20, 21, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 22, 23, 24, 25, 26, 27, 28,
   29, 23, 22, 25, 24, 27, 26, 29, 28, 30, 31, 32, 33, 34, 35, 31, 30, 33, 32, 35, 34, 36, 37,
   38, 39, 37, 36, 39, 38, 40, 41, 41, 40]

def rep (o : Fin 42) : Fin 84 := ⟨repTab.getD o.val 0 % 84, Nat.mod_lt _ (by decide)⟩

def orb (y : Fin 84) : Fin 42 := ⟨orbTab.getD y.val 0 % 42, Nat.mod_lt _ (by decide)⟩

def repCheck (o : Fin 42) : Bool :=
  (orb (rep o)).val == o.val && (nePair (rep o)).1 % 2 == 0

/-- Kernel check of the representative table.
    PROVED (choice-free): axioms [propext]. -/
theorem rep_check : (List.finRange 42).all repCheck = true := by decide +kernel

def orbCheck (y : Fin 84) : Bool :=
  ((rep (orb y)).val == y.val || (rep (orb y)).val == (flip84 y).val) &&
  (orb (flip84 y)).val == (orb y).val

/-- Kernel check of the orbit table.
    PROVED (choice-free): axioms [propext]. -/
theorem orb_check : (List.finRange 84).all orbCheck = true := by decide +kernel

/-- PROVED (choice-free): no axioms. -/
theorem bool_or_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem orb_rep (o : Fin 42) : orb (rep o) = o := by
  have h := all_of_mem rep_check (List.mem_finRange o)
  unfold repCheck at h
  rw [Bool.and_eq_true_iff] at h
  exact Fin.ext (beq_iff_eq.mp h.1)

/-- The representative is the pair of the orbit whose smaller point is even.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem rep_even (o : Fin 42) : (nePair (rep o)).1 % 2 = 0 := by
  have h := all_of_mem rep_check (List.mem_finRange o)
  unfold repCheck at h
  rw [Bool.and_eq_true_iff] at h
  exact beq_iff_eq.mp h.2

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem orb_flip (y : Fin 84) : orb (flip84 y) = orb y := by
  have h := all_of_mem orb_check (List.mem_finRange y)
  unfold orbCheck at h
  rw [Bool.and_eq_true_iff] at h
  exact Fin.ext (beq_iff_eq.mp h.2)

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem rep_orb (y : Fin 84) : rep (orb y) = y ∨ rep (orb y) = flip84 y := by
  have h := all_of_mem orb_check (List.mem_finRange y)
  unfold orbCheck at h
  rw [Bool.and_eq_true_iff] at h
  rcases bool_or_true h.1 with e | e
  · exact Or.inl (Fin.ext (beq_iff_eq.mp e))
  · exact Or.inr (Fin.ext (beq_iff_eq.mp e))

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem rep_inj (o o' : Fin 42) (h : rep o = rep o') : o = o' := by
  rw [← orb_rep o, h, orb_rep]

/-- Orbit sums: every far vertex is rep o or flip84 (rep o) for exactly one o.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sum84_orbits (f : Fin 84 → Nat) :
    sumFin f = sumFin (fun o : Fin 42 => f (rep o) + f (flip84 (rep o))) := by
  have h1 : sumFin (fun o : Fin 42 => f (rep o)) =
      sumFin (fun u : Fin 84 => if rep (orb u) = u then f u else 0) := by
    have hr := sumFin_reindex_support rep rep_inj
      (fun u : Fin 84 => if rep (orb u) = u then f u else 0)
      (fun v hv => if_neg (fun e => hv (orb v) e))
    rw [← hr]
    apply sumFin_congr
    intro o
    show f (rep o) = if rep (orb (rep o)) = rep o then f (rep o) else 0
    rw [orb_rep, if_pos rfl]
  have h2 : sumFin (fun o : Fin 42 => f (flip84 (rep o))) =
      sumFin (fun u : Fin 84 => if ¬ rep (orb u) = u then f u else 0) := by
    have hinj : ∀ o o' : Fin 42, flip84 (rep o) = flip84 (rep o') → o = o' := by
      intro o o' e
      apply rep_inj
      rw [← flip84_invol (rep o), e, flip84_invol]
    have hr := sumFin_reindex_support (fun o => flip84 (rep o)) hinj
      (fun u : Fin 84 => if ¬ rep (orb u) = u then f u else 0) (by
        intro v hv
        show (if ¬ rep (orb v) = v then f v else 0) = 0
        rcases rep_orb v with e | e
        · rw [if_neg (fun hn => hn e)]
        · exact (hv (orb v) (by show flip84 (rep (orb v)) = v; rw [e, flip84_invol])).elim)
    rw [← hr]
    apply sumFin_congr
    intro o
    show f (flip84 (rep o)) =
      if ¬ rep (orb (flip84 (rep o))) = flip84 (rep o) then f (flip84 (rep o)) else 0
    rw [orb_flip, orb_rep, if_pos (fun e => flip84_ne (rep o) e.symm)]
  rw [sumFin_add, h1, h2]
  exact sumFin_split f (fun u => rep (orb u) = u)

/-! ## Edge incidence -/

/-- 1 iff the matching edge v is one of the two edges met by the pair p. -/
def eInc (v : Nat) (p : Nat × Nat) : Nat := if p.1 / 2 == v || p.2 / 2 == v then 1 else 0

/-- Edge incidence of a far vertex. -/
def Ev (v : Fin 7) (u : Fin 84) : Nat := eInc v.val (nePair u)

/-- Edge incidence of an orbit: E v o = 1 iff v ∈ e(o). -/
def E (v : Fin 7) (o : Fin 42) : Nat := Ev v (rep o)

/-- The edge-pair intersection matrix M = Eᵀ E: Mq o o' = |e(o) ∩ e(o')|. -/
def Mq (o o' : Fin 42) : Nat := sumFin (fun v : Fin 7 => E v o * E v o')

/-- The two ends 2v, 2v+1 of the matching edge v. -/
def pt0 (v : Fin 7) : Fin 14 := ⟨2 * v.val, by have := v.isLt; omega⟩
def pt1 (v : Fin 7) : Fin 14 := ⟨2 * v.val + 1, by have := v.isLt; omega⟩

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem tw_pt0 (v : Fin 7) : tw14 (pt0 v) = pt1 v :=
  Fin.ext (by show twin14 (2 * v.val) = 2 * v.val + 1; unfold twin14; omega)

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem tw_pt1 (v : Fin 7) : tw14 (pt1 v) = pt0 v :=
  Fin.ext (by show twin14 (2 * v.val + 1) = 2 * v.val; unfold twin14; omega)

def eCheck (v : Fin 7) (y : Fin 84) : Bool :=
  (eInc v.val (nePair y) == ind (2 * v.val) (nePair y) + ind (2 * v.val + 1) (nePair y)) &&
  (eInc v.val (nePair (flip84 y)) == eInc v.val (nePair y))

/-- Kernel check of the edge-incidence table.
    PROVED (choice-free): axioms [propext]. -/
theorem e_check : (List.finRange 7).all (fun v => (List.finRange 84).all (eCheck v)) = true := by
  decide +kernel

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem eCheck_of (v : Fin 7) (y : Fin 84) : eCheck v y = true := by
  have h0 := all_of_mem (p := fun c => (List.finRange 84).all (eCheck c)) e_check
    (List.mem_finRange v)
  exact all_of_mem (p := eCheck v) h0 (List.mem_finRange y)

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Ev_B (v : Fin 7) (y : Fin 84) : Ev v y = B_val (pt0 v) y + B_val (pt1 v) y := by
  have h := eCheck_of v y
  unfold eCheck at h
  rw [Bool.and_eq_true_iff] at h
  rw [B_val_eq, B_val_eq]
  exact beq_iff_eq.mp h.1

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Ev_flip (v : Fin 7) (y : Fin 84) : Ev v (flip84 y) = Ev v y := by
  have h := eCheck_of v y
  unfold eCheck at h
  rw [Bool.and_eq_true_iff] at h
  exact beq_iff_eq.mp h.2

/-! ## Finite identities of K, M and B -/

/-- Each point is adjacent, inside N(a), only to its twin.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem M_eq_twin : ∀ b c : Fin 14, M_val b c = if c = tw14 b then 1 else 0 := by
  decide +kernel

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sum_M_B (b : Fin 14) (y : Fin 84) :
    sumFin (fun k : Fin 14 => M_val b k * B_val k y) = B_val (tw14 b) y := by
  rw [sumFin_congr (g := fun k => if k = tw14 b then B_val k y else 0) (fun k => by
    rw [M_eq_twin b k]
    if h : k = tw14 b then rw [if_pos h, if_pos h, Nat.one_mul]
    else rw [if_neg h, if_neg h, Nat.zero_mul])]
  exact sumFin_eq_single (tw14 b) (fun k => B_val k y)

def kqCheck (o o' : Fin 42) : Bool :=
  kEntry (nePair (rep o)) (nePair (rep o')) +
    kEntry (nePair (rep o)) (nePair (flip84 (rep o'))) + Mq o o' ==
  (if o == o' then 16 else 4)

/-- Kernel check of K(y, z) + K(y, flip z) + M = 12 δ + 4 on representatives.
    PROVED (choice-free): axioms [propext]. -/
theorem kq_check :
    (List.finRange 42).all (fun o => (List.finRange 42).all (kqCheck o)) = true := by
  decide +kernel

/-- K(y, z) + K(y, flip z) + |e(o) ∩ e(o')| = 12 δ + 4 on representatives.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem kq (o o' : Fin 42) :
    K_val (rep o) (rep o') + K_val (rep o) (flip84 (rep o')) + Mq o o' =
      if o = o' then 16 else 4 := by
  have h0 := all_of_mem (p := fun c => (List.finRange 42).all (kqCheck c)) kq_check
    (List.mem_finRange o)
  have h : kqCheck o o' = true := all_of_mem (p := kqCheck o) h0 (List.mem_finRange o')
  unfold kqCheck at h
  rw [K_val_eq, K_val_eq, ← fin_beq_if o o' 16 4]
  exact beq_iff_eq.mp h

/-- PROVED (choice-free): axioms [propext]. -/
theorem Mq_diag : ∀ o : Fin 42, Mq o o = 2 := by decide +kernel

/-! ## Graph consequences without the involution -/

section graph
variable {X : Matrix 84 84}

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sq_eq (hX : ConwayAdj (block_A X)) (y z : Fin 84) :
    sumFin (fun k => X y k * X k z) + X y z = K_val y z := by
  have h := ((second_subconstituent_reduction X).mp hX).2.2.2.2.1 y z
  have e : sumFin (fun k => X y k * X k z) =
      (List.finRange 84).foldl (fun acc k => acc + X y k * X k z) 0 := sumFin_eq_foldl _
  rw [e]
  exact h

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem row12 (hX : ConwayAdj (block_A X)) (y : Fin 84) : sumFin (fun z => X y z) = 12 := by
  have h := ((second_subconstituent_reduction X).mp hX).2.2.2.1 y
  have e : sumFin (fun z => X y z) = (List.finRange 84).foldl (fun acc j => acc + X y j) 0 :=
    sumFin_eq_foldl _
  rw [e]
  exact h

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem X_le_one (hX : ConwayAdj (block_A X)) (y z : Fin 84) : X y z ≤ 1 := by
  rcases ((second_subconstituent_reduction X).mp hX).2.2.1 y z with h | h <;> omega

/-- Fact 3.2 (incidence counts).  For a point b and a far vertex y, the number of
    neighbours of y through b, plus [b ∈ y], plus [twin b ∈ y], is 2.  So it is 1 for the
    four points of y and flip84 y, and 2 for the other ten points.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem incidence (hX : ConwayAdj (block_A X)) (b : Fin 14) (y : Fin 84) :
    sumFin (fun z => B_val b z * X y z) + B_val b y + B_val (tw14 b) y = 2 := by
  obtain ⟨_, xs, _, _, _, hnf⟩ := (second_subconstituent_reduction X).mp hX
  have h := hnf b y
  have e1 : (List.finRange 14).foldl (fun acc k => acc + M_val b k * B_val k y) 0 =
      B_val (tw14 b) y := by
    rw [← sum_M_B b y]
    exact (sumFin_eq_foldl _).symm
  have e2 : (List.finRange 84).foldl (fun acc k => acc + B_val b k * X k y) 0 =
      sumFin (fun z => B_val b z * X y z) := by
    have e : sumFin (fun k => B_val b k * X k y) =
        (List.finRange 84).foldl (fun acc k => acc + B_val b k * X k y) 0 :=
      sumFin_eq_foldl _
    rw [← e]
    exact sumFin_congr (fun z => by rw [xs z y])
  rw [e1, e2] at h
  have hb := B_le_one b y
  omega

end graph

/-! ## The even quotient Q -/

/-- Q X o o' = number of neighbours of rep o in the orbit o'. -/
def Q (X : Matrix 84 84) (o o' : Fin 42) : Nat :=
  X (rep o) (rep o') + X (rep o) (flip84 (rep o'))

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem expand4 (a b c d : Nat) : (a + b) * (c + d) = a * c + a * d + (b * d + b * c) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

section quotient
variable {X : Matrix 84 84}

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Q_mul (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (o w o' : Fin 42) :
    Q X o w * Q X w o' =
      (X (rep o) (rep w) * X (rep w) (rep o') +
          X (rep o) (rep w) * X (rep w) (flip84 (rep o'))) +
        (X (rep o) (flip84 (rep w)) * X (flip84 (rep w)) (rep o') +
          X (rep o) (flip84 (rep w)) * X (flip84 (rep w)) (flip84 (rep o'))) := by
  unfold Q
  have e1 : X (flip84 (rep w)) (rep o') = X (rep w) (flip84 (rep o')) := by
    rw [← hinv (rep w) (flip84 (rep o')), flip84_invol]
  have e2 : X (flip84 (rep w)) (flip84 (rep o')) = X (rep w) (rep o') := hinv _ _
  rw [e1, e2, expand4]

/-- Equation (U): Q² + Q + M = 12 I + 4 J on the 42 orbits.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem quotient_U (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (o o' : Fin 42) :
    sumFin (fun w => Q X o w * Q X w o') + Q X o o' + Mq o o' =
      (if o = o' then 12 else 0) + 4 := by
  have hs : sumFin (fun w => Q X o w * Q X w o') =
      sumFin (fun u => X (rep o) u * X u (rep o')) +
        sumFin (fun u => X (rep o) u * X u (flip84 (rep o'))) := by
    rw [← sumFin_add, sum84_orbits]
    exact sumFin_congr (fun w => Q_mul hinv o w o')
  have h1 := sq_eq hX (rep o) (rep o')
  have h2 := sq_eq hX (rep o) (flip84 (rep o'))
  have hk := kq o o'
  rw [hs]
  unfold Q
  if h : o = o' then
    rw [if_pos h] at hk ⊢
    omega
  else
    rw [if_neg h] at hk ⊢
    omega

/-- Equation (Ue): for each matching edge v, Σ_{o' : v ∈ e(o')} Q o o' = 4 - 2 [v ∈ e(o)].
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem quotient_Ue (hX : ConwayAdj (block_A X))
    (o : Fin 42) (v : Fin 7) :
    sumFin (fun w => E v w * Q X o w) + 2 * E v o = 4 := by
  have hs : sumFin (fun w => E v w * Q X o w) =
      sumFin (fun u => B_val (pt0 v) u * X (rep o) u) +
        sumFin (fun u => B_val (pt1 v) u * X (rep o) u) := by
    rw [← sumFin_add, sum84_orbits]
    apply sumFin_congr
    intro w
    show Ev v (rep w) * (X (rep o) (rep w) + X (rep o) (flip84 (rep w))) =
      (B_val (pt0 v) (rep w) * X (rep o) (rep w) + B_val (pt1 v) (rep w) * X (rep o) (rep w)) +
        (B_val (pt0 v) (flip84 (rep w)) * X (rep o) (flip84 (rep w)) +
          B_val (pt1 v) (flip84 (rep w)) * X (rep o) (flip84 (rep w)))
    rw [← Nat.add_mul, ← Nat.add_mul, ← Ev_B, ← Ev_B, Ev_flip, Nat.mul_add]
  have i0 := incidence hX (pt0 v) (rep o)
  have i1 := incidence hX (pt1 v) (rep o)
  rw [tw_pt0] at i0
  rw [tw_pt1] at i1
  have he : E v o = B_val (pt0 v) (rep o) + B_val (pt1 v) (rep o) := Ev_B v (rep o)
  rw [hs, he]
  omega

/-! ## Entry facts -/

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Q_le_two (hX : ConwayAdj (block_A X)) (o o' : Fin 42) : Q X o o' ≤ 2 := by
  have h1 := X_le_one hX (rep o) (rep o')
  have h2 := X_le_one hX (rep o) (flip84 (rep o'))
  unfold Q
  omega

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Q_diag (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (o : Fin 42) : Q X o o = 0 := by
  have h1 : X (rep o) (rep o) = 0 := ((second_subconstituent_reduction X).mp hX).1 (rep o)
  have h2 := X_self_flip hX hinv (rep o)
  unfold Q
  rw [h1, h2]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Q_symm (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (o o' : Fin 42) :
    Q X o o' = Q X o' o := by
  have xs := ((second_subconstituent_reduction X).mp hX).2.1
  unfold Q
  have e : X (rep o') (flip84 (rep o)) = X (rep o) (flip84 (rep o')) := by
    rw [xs, ← hinv (rep o) (flip84 (rep o')), flip84_invol]
  rw [e, xs (rep o') (rep o)]

/-- Row sums: each far vertex has 12 far neighbours.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Q_row (hX : ConwayAdj (block_A X)) (o : Fin 42) : sumFin (fun w => Q X o w) = 12 := by
  have h := row12 hX (rep o)
  rw [sum84_orbits] at h
  exact h

/-- Diagonal of (U): Σ_w Q o w ² = 14.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Q_sq_row (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (o : Fin 42) :
    sumFin (fun w => Q X o w * Q X o w) = 14 := by
  have h := quotient_U hX hinv o o
  rw [if_pos rfl, Q_diag hX hinv o, Mq_diag o] at h
  have e : sumFin (fun w => Q X o w * Q X w o) = sumFin (fun w => Q X o w * Q X o w) :=
    sumFin_congr (fun w => by rw [Q_symm hX hinv w o])
  omega

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sq_of_le_two (q : Nat) (h : q ≤ 2) :
    q * q = q + 2 * (if q = 2 then 1 else 0) := by
  if h2 : q = 2 then
    rw [if_pos h2, h2]
  else
    rw [if_neg h2]
    have : q = 0 ∨ q = 1 := by omega
    rcases this with e | e <;> rw [e]

/-- Two distinct terms are bounded by the sum.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem two_le_sum {n : Nat} (f : Fin n → Nat) (a b : Fin n) (hab : a ≠ b) :
    f a + f b ≤ sumFin f := by
  have hs := sumFin_split f (fun j => j = a)
  have h1 : sumFin (fun j => if j = a then f j else 0) = f a := sumFin_eq_single a f
  have h2 : f b ≤ sumFin (fun j => if ¬ j = a then f j else 0) := by
    have := sumFin_elem_le (fun j => if ¬ j = a then f j else 0) b
    rw [if_pos (fun e => hab e.symm)] at this
    exact this
  omega

/-- Exactly one entry 2 per row of Q: the partner orbit.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Q_two_unique (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (o : Fin 42) :
    ∃ w, Q X o w = 2 ∧ ∀ w', Q X o w' = 2 → w' = w := by
  have hsq := Q_sq_row hX hinv o
  have hrow := Q_row hX o
  have e : sumFin (fun w => Q X o w * Q X o w) =
      sumFin (fun w => Q X o w) + 2 * sumFin (fun w => if Q X o w = 2 then 1 else 0) := by
    rw [← sumFin_mul_left, ← sumFin_add]
    exact sumFin_congr (fun w => sq_of_le_two _ (Q_le_two hX o w))
  have hc : sumFin (fun w => if Q X o w = 2 then 1 else 0) = 1 := by omega
  have hex : ∃ w, Q X o w = 2 := by
    if h : ∃ w, Q X o w = 2 then exact h
    else
      exfalso
      have hz : sumFin (fun w => if Q X o w = 2 then 1 else 0) =
          sumFin (fun _ : Fin 42 => 0) :=
        sumFin_congr (fun w => if_neg (fun e => h ⟨w, e⟩))
      have h0 : sumFin (fun _ : Fin 42 => 0) = 0 := by decide
      omega
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, hw, fun w' hw' => ?_⟩
  if hne : w' = w then exact hne
  else
    exfalso
    have := two_le_sum (fun j => if Q X o j = 2 then 1 else 0) w' w hne
    rw [if_pos hw', if_pos hw] at this
    omega

end quotient

/-! ## The odd quotient Σ -/

/-- Integer sums over Fin n. -/
def sumI {n : Nat} (f : Fin n → Int) : Int := ((List.finRange n).map f).sum

/-- PROVED (choice-free): axioms [Quot.sound]. -/
theorem sumI_congr {n : Nat} {f g : Fin n → Int} (h : ∀ j, f j = g j) : sumI f = sumI g :=
  congrArg sumI (funext h)

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem list_sum_sub {α : Type} (l : List α) (a b : α → Nat) :
    (l.map (fun x => (a x : Int) - (b x : Int))).sum =
      ((l.map a).sum : Int) - ((l.map b).sum : Int) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, ih, Int.natCast_add, Int.natCast_add]
    omega

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumI_sub {n : Nat} (a b : Fin n → Nat) :
    sumI (fun j => (a j : Int) - (b j : Int)) = (sumFin a : Int) - (sumFin b : Int) :=
  list_sum_sub (List.finRange n) a b

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem mul_sub4 (a b c d : Nat) :
    ((a : Int) - b) * ((c : Int) - d) =
      ((a * c + b * d : Nat) : Int) - ((a * d + b * c : Nat) : Int) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.natCast_add, Int.natCast_add,
    Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  omega

/-- Sg X o o' = +1 if rep o ~ rep o', -1 if rep o ~ flip84 (rep o'), 0 otherwise. -/
def Sg (X : Matrix 84 84) (o o' : Fin 42) : Int :=
  (X (rep o) (rep o') : Int) - (X (rep o) (flip84 (rep o')) : Int)

/-- g i o = +1 or -1 according to which end (2i or 2i+1) of the matching edge i lies in
    rep o, and 0 if i ∉ e(o). -/
def g (i : Fin 7) (o : Fin 42) : Int :=
  (ind (2 * i.val) (nePair (rep o)) : Int) - (ind (2 * i.val + 1) (nePair (rep o)) : Int)

/-- G = Σ_i g_i g_iᵀ. -/
def G (o o' : Fin 42) : Int := sumI (fun i : Fin 7 => g i o * g i o')

def kgCheck (o o' : Fin 42) : Bool :=
  ((kEntry (nePair (rep o)) (nePair (rep o')) : Int) -
      (kEntry (nePair (rep o)) (nePair (flip84 (rep o'))) : Int)) ==
    (if o == o' then 12 else 0) - G o o'

/-- Kernel check of K(y, z) - K(y, flip z) = 12 δ - G on representatives.
    PROVED (choice-free): axioms [propext]. -/
theorem kg_check :
    (List.finRange 42).all (fun o => (List.finRange 42).all (kgCheck o)) = true := by
  decide +kernel

/-- K(y, z) - K(y, flip z) = 12 δ - G on representatives.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem kg (o o' : Fin 42) :
    (K_val (rep o) (rep o') : Int) - (K_val (rep o) (flip84 (rep o')) : Int) =
      (if o = o' then 12 else 0) - G o o' := by
  have h0 := all_of_mem (p := fun c => (List.finRange 42).all (kgCheck c)) kg_check
    (List.mem_finRange o)
  have h : kgCheck o o' = true := all_of_mem (p := kgCheck o) h0 (List.mem_finRange o')
  unfold kgCheck at h
  have hb : (if (o == o') = true then (12 : Int) else 0) = if o = o' then 12 else 0 := by
    if hh : o = o' then rw [if_pos (beq_iff_eq.mpr hh), if_pos hh]
    else rw [if_neg (fun e => hh (beq_iff_eq.mp e)), if_neg hh]
  rw [K_val_eq, K_val_eq, ← hb]
  exact beq_iff_eq.mp h

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem g_B (i : Fin 7) (w : Fin 42) :
    g i w = (B_val (pt0 i) (rep w) : Int) - (B_val (pt1 i) (rep w) : Int) := by
  rw [B_val_eq, B_val_eq]
  rfl

section odd
variable {X : Matrix 84 84}

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Sg_mul (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (o w o' : Fin 42) :
    Sg X o w * Sg X w o' =
      ((X (rep o) (rep w) * X (rep w) (rep o') +
          X (rep o) (flip84 (rep w)) * X (flip84 (rep w)) (rep o') : Nat) : Int) -
        ((X (rep o) (rep w) * X (rep w) (flip84 (rep o')) +
          X (rep o) (flip84 (rep w)) * X (flip84 (rep w)) (flip84 (rep o')) : Nat) : Int) := by
  unfold Sg
  have e1 : X (flip84 (rep w)) (rep o') = X (rep w) (flip84 (rep o')) := by
    rw [← hinv (rep w) (flip84 (rep o')), flip84_invol]
  have e2 : X (flip84 (rep w)) (flip84 (rep o')) = X (rep w) (rep o') := hinv _ _
  rw [e1, e2]
  exact mul_sub4 _ _ _ _

/-- Equation (S): Σ² + Σ = 12 I - G on the 42 orbits (in Int).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem quotient_S (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (o o' : Fin 42) :
    sumI (fun w => Sg X o w * Sg X w o') + Sg X o o' = (if o = o' then 12 else 0) - G o o' := by
  have hs : sumI (fun w => Sg X o w * Sg X w o') =
      (sumFin (fun u => X (rep o) u * X u (rep o')) : Int) -
        (sumFin (fun u => X (rep o) u * X u (flip84 (rep o'))) : Int) := by
    rw [sumI_congr (fun w => Sg_mul hinv o w o'), sumI_sub,
      sum84_orbits (fun u => X (rep o) u * X u (rep o')),
      sum84_orbits (fun u => X (rep o) u * X u (flip84 (rep o')))]
  have h1 := sq_eq hX (rep o) (rep o')
  have h2 := sq_eq hX (rep o) (flip84 (rep o'))
  have hk := kg o o'
  rw [hs]
  unfold Sg
  if h : o = o' then
    rw [if_pos h] at hk ⊢
    omega
  else
    rw [if_neg h] at hk ⊢
    omega

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem g_Sg (o w : Fin 42) (i : Fin 7) :
    g i w * Sg X o w =
      ((B_val (pt0 i) (rep w) * X (rep o) (rep w) +
          B_val (pt0 i) (flip84 (rep w)) * X (rep o) (flip84 (rep w)) : Nat) : Int) -
        ((B_val (pt1 i) (rep w) * X (rep o) (rep w) +
          B_val (pt1 i) (flip84 (rep w)) * X (rep o) (flip84 (rep w)) : Nat) : Int) := by
  have e0 : B_val (pt0 i) (flip84 (rep w)) = B_val (pt1 i) (rep w) := by
    rw [← tw_pt1, B_flip]
  have e1 : B_val (pt1 i) (flip84 (rep w)) = B_val (pt0 i) (rep w) := by
    rw [← tw_pt0, B_flip]
  rw [g_B, e0, e1]
  unfold Sg
  rw [mul_sub4, Nat.add_comm (B_val (pt0 i) (rep w) * X (rep o) (flip84 (rep w)))]

/-- Equation (So): Σ g_i = 0 for each matching edge i.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem quotient_So (hX : ConwayAdj (block_A X)) (o : Fin 42) (i : Fin 7) :
    sumI (fun w => g i w * Sg X o w) = 0 := by
  rw [sumI_congr (fun w => g_Sg o w i), sumI_sub,
    ← sum84_orbits (fun u => B_val (pt0 i) u * X (rep o) u),
    ← sum84_orbits (fun u => B_val (pt1 i) u * X (rep o) u)]
  have i0 := incidence hX (pt0 i) (rep o)
  have i1 := incidence hX (pt1 i) (rep o)
  rw [tw_pt0] at i0
  rw [tw_pt1] at i1
  omega

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Sg_diag (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (o : Fin 42) : Sg X o o = 0 := by
  have h1 : X (rep o) (rep o) = 0 := ((second_subconstituent_reduction X).mp hX).1 (rep o)
  have h2 := X_self_flip hX hinv (rep o)
  unfold Sg
  rw [h1, h2]
  rfl

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Sg_symm (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (o o' : Fin 42) :
    Sg X o o' = Sg X o' o := by
  have xs := ((second_subconstituent_reduction X).mp hX).2.1
  unfold Sg
  have e : X (rep o') (flip84 (rep o)) = X (rep o) (flip84 (rep o')) := by
    rw [xs, ← hinv (rep o) (flip84 (rep o')), flip84_invol]
  rw [e, xs (rep o') (rep o)]

/-- Σ has entries in {-1, 0, 1}, and the partner entry (Q = 2) of Σ is 0.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Sg_range (hX : ConwayAdj (block_A X)) (o o' : Fin 42) :
    (Sg X o o' = -1 ∨ Sg X o o' = 0 ∨ Sg X o o' = 1) ∧ (Q X o o' = 2 → Sg X o o' = 0) := by
  have h1 := X_le_one hX (rep o) (rep o')
  have h2 := X_le_one hX (rep o) (flip84 (rep o'))
  unfold Sg Q
  refine ⟨?_, fun h => by omega⟩
  have c1 : X (rep o) (rep o') = 0 ∨ X (rep o) (rep o') = 1 := by omega
  have c2 : X (rep o) (flip84 (rep o')) = 0 ∨ X (rep o) (flip84 (rep o')) = 1 := by omega
  rcases c1 with e1 | e1 <;> rcases c2 with e2 | e2 <;> rw [e1, e2]
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

/-- Q = 1 exactly where Σ ≠ 0.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Q_one_iff (hX : ConwayAdj (block_A X)) (o o' : Fin 42) :
    Q X o o' = 1 ↔ Sg X o o' ≠ 0 := by
  have h1 := X_le_one hX (rep o) (rep o')
  have h2 := X_le_one hX (rep o) (flip84 (rep o'))
  unfold Sg Q
  constructor
  · intro h e
    omega
  · intro h
    have c1 : X (rep o) (rep o') = 0 ∨ X (rep o) (rep o') = 1 := by omega
    have c2 : X (rep o) (flip84 (rep o')) = 0 ∨ X (rep o) (flip84 (rep o')) = 1 := by omega
    rcases c1 with e1 | e1 <;> rcases c2 with e2 | e2 <;> rw [e1, e2] at h ⊢ <;>
      first | rfl | exact absurd rfl h

end odd

/-! ## The quotient system and the reduction of hZ2 -/

/-- The 42-vertex quotient system of docs/hZ2_block_analysis.md §4: an even part Q with
    entries ≤ 2, zero diagonal, symmetric, row sum 12, (U) and (Ue); an odd part S with
    entries in {-1, 0, 1}, symmetric, (S) and (So); and the link Q = 1 iff S ≠ 0. -/
def QuotientSystem (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) : Prop :=
  (∀ o o', Q o o' ≤ 2) ∧ (∀ o, Q o o = 0) ∧ (∀ o o', Q o o' = Q o' o) ∧
  (∀ o, sumFin (fun w => Q o w) = 12) ∧
  (∀ o o', sumFin (fun w => Q o w * Q w o') + Q o o' + Mq o o' =
    (if o = o' then 12 else 0) + 4) ∧
  (∀ o (v : Fin 7), sumFin (fun w => E v w * Q o w) + 2 * E v o = 4) ∧
  (∀ o o', S o o' = -1 ∨ S o o' = 0 ∨ S o o' = 1) ∧ (∀ o o', S o o' = S o' o) ∧
  (∀ o o', sumI (fun w => S o w * S w o') + S o o' = (if o = o' then 12 else 0) - G o o') ∧
  (∀ o (i : Fin 7), sumI (fun w => g i w * S o w) = 0) ∧
  (∀ o o', Q o o' = 1 ↔ S o o' ≠ 0)

/-- Every `flip84`-invariant Conway residual gives a quotient system (forward direction).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem quotient_forward {X : Matrix 84 84} (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) : QuotientSystem (Q X) (Sg X) :=
  ⟨Q_le_two hX, Q_diag hX hinv, Q_symm hX hinv, Q_row hX, quotient_U hX hinv,
    quotient_Ue hX, fun o o' => (Sg_range hX o o').1, Sg_symm hX hinv, quotient_S hX hinv,
    quotient_So hX, Q_one_iff hX⟩

/-- Reduction of hZ2 (the body of `GrandClassification.NoInvolutionOneFixed`) to the
    nonexistence of a 42-vertex quotient system.  The converse is not proved.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem noInvolution_of_noQuotient (hno : ¬ ∃ Q S, QuotientSystem Q S) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.Bijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  rw [noInvolution_iff_noFlipResidual]
  intro ⟨X, hX, hinv⟩
  exact hno ⟨Q X, Sg X, quotient_forward hX hinv⟩

#print axioms rep_check
#print axioms orb_check
#print axioms bool_or_true
#print axioms orb_rep
#print axioms rep_even
#print axioms orb_flip
#print axioms rep_orb
#print axioms rep_inj
#print axioms sum84_orbits
#print axioms tw_pt0
#print axioms tw_pt1
#print axioms e_check
#print axioms eCheck_of
#print axioms Ev_B
#print axioms Ev_flip
#print axioms M_eq_twin
#print axioms sum_M_B
#print axioms kq_check
#print axioms kq
#print axioms Mq_diag
#print axioms sq_eq
#print axioms row12
#print axioms X_le_one
#print axioms incidence
#print axioms expand4
#print axioms Q_mul
#print axioms quotient_U
#print axioms quotient_Ue
#print axioms Q_le_two
#print axioms Q_diag
#print axioms Q_symm
#print axioms Q_row
#print axioms Q_sq_row
#print axioms sq_of_le_two
#print axioms two_le_sum
#print axioms Q_two_unique
#print axioms sumI_congr
#print axioms list_sum_sub
#print axioms sumI_sub
#print axioms mul_sub4
#print axioms kg_check
#print axioms kg
#print axioms g_B
#print axioms Sg_mul
#print axioms quotient_S
#print axioms g_Sg
#print axioms quotient_So
#print axioms Sg_diag
#print axioms Sg_symm
#print axioms Sg_range
#print axioms Q_one_iff
#print axioms quotient_forward
#print axioms noInvolution_of_noQuotient

end Z2Quotient
end Matrix99

/-! ## Track F audit appendix (not part of the commit) -/
namespace Matrix99.Z2Quotient
#check @quotient_S
#check @quotient_So
#check @Sg_range
#check @Q_one_iff
#check @quotient_forward
#check @noInvolution_of_noQuotient
#print QuotientSystem
#print Sg
#print g
#print G
#print Q
-- g on the 42 representatives, and G diagonal / G = 12 Π₀ consequence: G² = 12 G
#eval (List.finRange 42).map fun o => ((rep o).val, nePair (rep o), (List.finRange 7).map fun i => g i o)
#eval (List.finRange 42).all fun o => G o o == 2
#eval (List.finRange 42).all fun o => (List.finRange 42).all fun o' =>
  sumI (fun w => G o w * G w o') == 12 * G o o'
#eval (List.finRange 42).all fun o => (List.finRange 42).all fun o' => Mq o o' == Mq o' o
#eval (List.finRange 42).all fun o => Mq o o == 2
end Matrix99.Z2Quotient
