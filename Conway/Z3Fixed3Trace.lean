/-
  Conway/Z3Fixed3Trace.lean

  Orbit-matrix consequences for an order-3 automorphism with 3 fixed points
  (35 x 35 quotient `Z3Fixed3OrbitMatrix`, orbit sizes n = (1,1,1,3,...,3)).

  * `fixed_triangle`: the three fixed points are pairwise adjacent
    (B 0 1 = B 0 2 = B 1 2 = 1).  From the quotient equation (a, b) for two
    fixed points: the tail over size-3 orbits is a multiple of 3.
  * `trace_mod7`: tr B ≡ 4 (mod 7).  With N = diag(n), the matrix
    Y = B + 4 I + 3 J N satisfies Y² = 7 (B + 4 I + 143 J N), so it is
    square-zero mod 7 (`SquareZero.sqzero_trace`), and tr Y = tr B + 437.
  * `trace_le_40`: each fixed point has 4 neighbour orbits (pairwise disjoint,
    no internal edge), so tr B ≤ 2 * 20.  With parity: `trace_cases`
    tr B ∈ {4, 18, 32}.
  * `trace_le_28`: every neighbour-orbit row has exactly one off-diagonal 2,
    lying in a column with no fixed neighbour; a non-triangle W-row has at most
    two 2s and a triangle W-row none.  Double counting: 12 ≤ 40 - tr B.
    `trace_cases'`: tr B ∈ {4, 18}.  The branches 4 and 18 remain open
    (hF3 is EXPLORED).

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.SquareZeroTrace
import Conway.Z3Fixed3OrbitMatrix
import Conway.Z3FpfCounting

namespace Matrix99
open ConwayOrbit

namespace Z3Fixed3OrbitMatrix

open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_eq_single)

variable (M : Z3Fixed3OrbitMatrix)

theorem size_fixed {i : Fin 35} (h : i.val < 3) : z3Fixed3OrbitSizes i = 1 := by
  unfold z3Fixed3OrbitSizes
  rw [if_pos h]

theorem size_orbit {i : Fin 35} (h : ¬ i.val < 3) : z3Fixed3OrbitSizes i = 3 := by
  unfold z3Fixed3OrbitSizes
  rw [if_neg h]

theorem row_sf (i : Fin 35) : sumFin (fun j => M.B i j) = 14 := by
  rw [sumFin_eq_foldl]
  exact M.row_sum i

theorem srg_sf (i j : Fin 35) :
    sumFin (fun k => M.B i k * M.B k j) + M.B i j =
      12 * delta35 i j + 2 * z3Fixed3OrbitSizes j := by
  have h := M.srg_equation i j
  unfold mul35 at h
  rw [← sumFin_eq_foldl] at h
  exact h

/-- Split a `Fin 35` sum into the three fixed indices and the size-3 tail. -/
theorem split3 (f : Fin 35 → Nat) :
    sumFin f = f 0 + f 1 + f 2 + sumFin (fun k => if k.val < 3 then 0 else f k) := by
  have hpt : ∀ k : Fin 35, f k =
      ((if k = 0 then f k else 0) + (if k = 1 then f k else 0) + (if k = 2 then f k else 0)) +
        (if k.val < 3 then 0 else f k) := by
    intro k
    have hv := k.isLt
    if h0 : k = 0 then
      subst h0
      rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      omega
    else if h1 : k = 1 then
      subst h1
      rw [if_neg (by decide), if_pos rfl, if_neg (by decide), if_pos (by decide)]
      omega
    else if h2 : k = 2 then
      subst h2
      rw [if_neg (by decide), if_neg (by decide), if_pos rfl, if_pos (by decide)]
      omega
    else
      have h3 : ¬ k.val < 3 := by
        intro hk
        have e0 : k.val ≠ 0 := fun e => h0 (Fin.ext e)
        have e1 : k.val ≠ 1 := fun e => h1 (Fin.ext e)
        have e2 : k.val ≠ 2 := fun e => h2 (Fin.ext e)
        omega
      rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]
      omega
  rw [sumFin_congr hpt, sumFin_add, sumFin_add, sumFin_add, sumFin_eq_single 0 f,
    sumFin_eq_single 1 f, sumFin_eq_single 2 f]

/-- For a fixed point `a` and a size-3 orbit `k`: B a k = 3 * B k a. -/
theorem fixed_row_mul3 {a k : Fin 35} (ha : a.val < 3) (hk : ¬ k.val < 3) :
    M.B a k = 3 * M.B k a := by
  have h := M.degree_symmetry a k
  rw [size_fixed ha, size_orbit hk, Nat.one_mul] at h
  exact h

theorem fixed_col_le_one {i b : Fin 35} (hb : b.val < 3) : M.B i b ≤ 1 := by
  have h := M.entry_bound i b
  rw [size_fixed hb] at h
  exact h

/-- The size-3 tail of the quotient equation between two fixed points is ≡ 0 mod 3. -/
theorem tail_mul3 {a b : Fin 35} (ha : a.val < 3) :
    sumFin (fun k => if k.val < 3 then 0 else M.B a k * M.B k b) =
      3 * sumFin (fun k => if k.val < 3 then 0 else M.B k a * M.B k b) := by
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro k
  if hk : k.val < 3 then
    rw [if_pos hk, if_pos hk]
  else
    rw [if_neg hk, if_neg hk, fixed_row_mul3 M ha hk, Nat.mul_assoc]

theorem delta35_ne {i j : Fin 35} (h : i ≠ j) : delta35 i j = 0 := by
  unfold delta35
  rw [if_neg h]

/-- Two fixed points `a`, `b` with third fixed point `c` are adjacent. -/
theorem fixed_adj_aux (a b c : Fin 35) (ha : a.val < 3) (hb : b.val < 3) (hc : c.val < 3)
    (hab : a ≠ b)
    (hsplit : sumFin (fun k => M.B a k * M.B k b) =
      M.B a a * M.B a b + M.B a b * M.B b b + M.B a c * M.B c b +
        sumFin (fun k => if k.val < 3 then 0 else M.B a k * M.B k b)) :
    M.B a b = 1 := by
  have hs := srg_sf M a b
  rw [hsplit, delta35_ne hab, size_fixed hb, tail_mul3 M ha] at hs
  rw [M.diag_fixed a ha, M.diag_fixed b hb, Nat.zero_mul, Nat.mul_zero] at hs
  have hac : M.B a c ≤ 1 := fixed_col_le_one M hc
  have hcb : M.B c b ≤ 1 := fixed_col_le_one M hb
  have hab1 : M.B a b ≤ 1 := fixed_col_le_one M hb
  have hprod : M.B a c * M.B c b ≤ 1 := Nat.mul_le_mul hac hcb
  omega

theorem fixed_triangle :
    M.B 0 1 = 1 ∧ M.B 0 2 = 1 ∧ M.B 1 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply fixed_adj_aux M 0 1 2 (by decide) (by decide) (by decide) (by decide)
    rw [split3]
  · apply fixed_adj_aux M 0 2 1 (by decide) (by decide) (by decide) (by decide)
    rw [split3]
    omega
  · apply fixed_adj_aux M 1 2 0 (by decide) (by decide) (by decide) (by decide)
    rw [split3]
    omega

/-! ## tr B ≡ 4 (mod 7) -/

section mod7
open SquareZero

def allMask35 : Fin 35 → Bool := fun _ => true

theorem msum_all (f : Fin 35 → Int) : msum allMask35 f = lsum (List.finRange 35) f :=
  lsum_congr _ (fun _ => rfl)

theorem lsum_natCast35 {α : Type} (l : List α) (f : α → Nat) :
    lsum l (fun x => ((f x : Nat) : Int)) = (((l.map f).sum : Nat) : Int) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [lsum_cons, ih, List.map_cons, List.sum_cons]
    omega

theorem msum_natCast (f : Fin 35 → Nat) :
    msum allMask35 (fun l => ((f l : Nat) : Int)) = ((sumFin f : Nat) : Int) := by
  rw [msum_all, lsum_natCast35]
  rfl

def dI (i k : Fin 35) : Int := if i = k then 1 else 0

/-- Orbit size as an integer. -/
def nI (k : Fin 35) : Int := ((z3Fixed3OrbitSizes k : Nat) : Int)

theorem msum_mul_dI_right (c : Fin 35 → Int) (k : Fin 35) :
    msum allMask35 (fun l => c l * dI l k) = c k := by
  have hpt : ∀ l, c l * dI l k = if l = k then c k else 0 := by
    intro l
    unfold dI
    if h : l = k then
      subst h
      rw [if_pos rfl, if_pos rfl, Int.mul_one]
    else
      rw [if_neg h, if_neg h, Int.mul_zero]
  rw [msum_all, lsum_congr _ hpt]
  exact lsum_single _ (List.nodup_finRange 35) k (List.mem_finRange k) (c k)

theorem msum_mul_dI_left (c : Fin 35 → Int) (i : Fin 35) :
    msum allMask35 (fun l => dI i l * c l) = c i := by
  have hpt : ∀ l, dI i l * c l = c l * dI l i := by
    intro l
    unfold dI
    if h : i = l then
      subst h
      exact Int.mul_comm _ _
    else
      rw [if_neg h, if_neg (fun h' => h h'.symm), Int.zero_mul, Int.mul_zero]
  rw [msum_congr allMask35 (fun l _ => hpt l)]
  exact msum_mul_dI_right c i

theorem msum_const (c : Int) : msum allMask35 (fun _ => c) = 35 * c := by
  have h1 : msum allMask35 (fun _ => c) = c * msum allMask35 (fun _ => (1 : Int)) := by
    rw [← msum_mul_left]
    apply msum_congr
    intro l _
    exact (Int.mul_one c).symm
  have h2 : msum allMask35 (fun _ => ((1 : Nat) : Int)) =
      ((sumFin (fun _ : Fin 35 => (1 : Nat)) : Nat) : Int) := msum_natCast (fun _ => 1)
  have h35 : sumFin (fun _ : Fin 35 => (1 : Nat)) = 35 := by decide
  rw [h35] at h2
  have h2' : msum allMask35 (fun _ => (1 : Int)) = 35 := h2
  rw [h1, h2', Int.mul_comm]

theorem msum_sizes : msum allMask35 (fun l => nI l) = 99 := by
  have h := msum_natCast (fun l => z3Fixed3OrbitSizes l)
  have h99 : sumFin (fun l : Fin 35 => z3Fixed3OrbitSizes l) = 99 := by decide
  rw [h99] at h
  exact h

theorem poly9 (b1 d1 m1 b2 d2 m2 p q : Int) :
    (b1 + p * d1 + q * m1) * (b2 + p * d2 + q * m2) =
      b1 * b2 + p * (b1 * d2) + q * (m2 * b1) + p * (d1 * b2) + p * p * (d1 * d2)
        + p * q * (m2 * d1) + q * (m1 * b2) + q * p * (m1 * d2) + q * q * m2 * m1 := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

def Bi (i k : Fin 35) : Int := ((M.B i k : Nat) : Int)

/-- `Y = B + 4 I + 3 J N`. -/
def Ymat (i k : Fin 35) : Int := Bi M i k + 4 * dI i k + 3 * nI k

theorem msum_row (i : Fin 35) : msum allMask35 (fun l => Bi M i l) = 14 := by
  unfold Bi
  rw [msum_natCast, row_sf]
  rfl

/-- Weighted column sum: Σ_l n_l B l k = 14 n_k. -/
theorem msum_wcol (k : Fin 35) : msum allMask35 (fun l => nI l * Bi M l k) = 14 * nI k := by
  have hpt : ∀ l, nI l * Bi M l k = nI k * Bi M k l := by
    intro l
    unfold nI Bi
    rw [← Int.natCast_mul, ← Int.natCast_mul, M.degree_symmetry l k]
  rw [msum_congr allMask35 (fun l _ => hpt l), msum_mul_left, msum_row, Int.mul_comm]

theorem msum_BB (i k : Fin 35) :
    msum allMask35 (fun l => Bi M i l * Bi M l k) = 12 * dI i k + 2 * nI k - Bi M i k := by
  have hpt : ∀ l, Bi M i l * Bi M l k = ((M.B i l * M.B l k : Nat) : Int) :=
    fun l => (Int.natCast_mul _ _).symm
  rw [msum_congr allMask35 (fun l _ => hpt l), msum_natCast]
  have h := srg_sf M i k
  have hd : ((delta35 i k : Nat) : Int) = dI i k := by
    unfold delta35 dI
    if hik : i = k then
      rw [if_pos hik, if_pos hik]
      rfl
    else
      rw [if_neg hik, if_neg hik]
      rfl
  unfold nI Bi
  omega

theorem Ymat_sqzero : SqZero allMask35 (Ymat M) := by
  intro i k _ _
  have hpt : ∀ l, Ymat M i l * Ymat M l k =
      Bi M i l * Bi M l k + 4 * (Bi M i l * dI l k) + 3 * (nI k * Bi M i l)
        + 4 * (dI i l * Bi M l k) + 4 * 4 * (dI i l * dI l k)
        + 4 * 3 * (nI k * dI i l) + 3 * (nI l * Bi M l k) + 3 * 4 * (nI l * dI l k)
        + 3 * 3 * nI k * nI l :=
    fun l => poly9 _ _ _ _ _ _ 4 3
  rw [msum_congr allMask35 (fun l _ => hpt l)]
  simp only [msum_add, msum_mul_left]
  rw [msum_BB, msum_mul_dI_right, msum_row, msum_mul_dI_left, msum_mul_dI_left,
    msum_wcol, msum_mul_dI_right, msum_sizes]
  have hrow : msum allMask35 (fun l => dI i l) = 1 := by
    have h := msum_mul_dI_left (fun _ => (1 : Int)) i
    have hp : ∀ l, dI i l * (fun _ => (1 : Int)) l = dI i l := fun l => Int.mul_one _
    rw [msum_congr allMask35 (fun l _ => hp l)] at h
    exact h
  rw [hrow]
  exact ⟨Bi M i k + 4 * dI i k + 143 * nI k, by
    unfold dI
    omega⟩

theorem trace_sf : topologicalTrace35 M.B = sumFin (fun i => M.B i i) := by
  unfold topologicalTrace35
  rw [← sumFin_eq_foldl]

/-- tr B ≡ 4 (mod 7). -/
theorem trace_mod7 : topologicalTrace35 M.B % 7 = 4 := by
  have h := sqzero_trace allMask35 (Ymat M) (Ymat_sqzero M)
  have hpt : ∀ i, Ymat M i i = Bi M i i + 4 * dI i i + 3 * nI i := fun _ => rfl
  rw [msum_congr allMask35 (fun i _ => hpt i)] at h
  simp only [msum_add, msum_mul_left] at h
  have hd : ∀ i, dI i i = 1 := fun i => by unfold dI; rw [if_pos rfl]
  rw [msum_congr allMask35 (fun i _ => hd i), msum_const, msum_sizes] at h
  have htr : msum allMask35 (fun i => Bi M i i) = ((sumFin (fun i => M.B i i) : Nat) : Int) :=
    msum_natCast (fun i => M.B i i)
  rw [htr, ← trace_sf] at h
  omega

end mod7


/-! ## Neighbourhoods of the fixed points and tr B ≤ 40 -/

section nbhd
open Z3FpfOrbitMatrix (sumFin_le sumFin_elem_le)

theorem fixed_cases (a : Fin 35) (ha : a.val < 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have h0 : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  rcases h0 with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem fixed_sym {a b : Fin 35} (ha : a.val < 3) (hb : b.val < 3) : M.B a b = M.B b a := by
  have h := M.degree_symmetry a b
  rw [size_fixed ha, size_fixed hb, Nat.one_mul, Nat.one_mul] at h
  exact h

theorem fixed_adj {a b : Fin 35} (ha : a.val < 3) (hb : b.val < 3) (hab : a ≠ b) :
    M.B a b = 1 := by
  obtain ⟨t01, t02, t12⟩ := fixed_triangle M
  have s01 : M.B 1 0 = 1 := by rw [← fixed_sym M (by decide) (by decide)]; exact t01
  have s02 : M.B 2 0 = 1 := by rw [← fixed_sym M (by decide) (by decide)]; exact t02
  have s12 : M.B 2 1 = 1 := by rw [← fixed_sym M (by decide) (by decide)]; exact t12
  rcases fixed_cases a ha with rfl | rfl | rfl <;> rcases fixed_cases b hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | assumption

/-- Fixed rows take values 0 or 3 on size-3 orbits. -/
theorem fixed_entry {a k : Fin 35} (ha : a.val < 3) (hk : ¬ k.val < 3) :
    M.B a k = 0 ∨ M.B a k = 3 := by
  have h := fixed_row_mul3 M ha hk
  have hle : M.B k a ≤ 1 := fixed_col_le_one M ha
  omega

theorem ne_of_val {a k : Fin 35} (ha : a.val < 3) (hk : ¬ k.val < 3) : a ≠ k :=
  fun h => hk (h ▸ ha)

/-- An orbit adjacent to a fixed point contains no edge. -/
theorem nbr_diag_zero {a k : Fin 35} (ha : a.val < 3) (hk : ¬ k.val < 3) (h3 : M.B a k = 3) :
    M.B k k = 0 := by
  have hs := srg_sf M a k
  rw [delta35_ne (ne_of_val ha hk), size_orbit hk, h3] at hs
  have hterm : M.B a k * M.B k k ≤ sumFin (fun l => M.B a l * M.B l k) :=
    sumFin_elem_le (fun l => M.B a l * M.B l k) k
  rw [h3] at hterm
  have hp := M.diag_parity k
  omega

/-- No size-3 orbit is adjacent to two fixed points. -/
theorem nbr_disjoint {a b k : Fin 35} (ha : a.val < 3) (hb : b.val < 3) (hab : a ≠ b)
    (hk : ¬ k.val < 3) (h3a : M.B a k = 3) (h3b : M.B b k = 3) : False := by
  have hs := srg_sf M a b
  rw [delta35_ne hab, size_fixed hb, fixed_adj M ha hb hab] at hs
  have hterm : M.B a k * M.B k b ≤ sumFin (fun l => M.B a l * M.B l b) :=
    sumFin_elem_le (fun l => M.B a l * M.B l b) k
  have hkb : M.B b k = 3 * M.B k b := fixed_row_mul3 M hb hk
  rw [h3a] at hterm
  omega

def adj3 (a k : Fin 35) : Nat := if M.B a k = 3 then 1 else 0

def tail (f : Fin 35 → Nat) : Nat := sumFin (fun k => if k.val < 3 then 0 else f k)

/-- Each fixed point has exactly 4 neighbouring size-3 orbits. -/
theorem nbr_count {a : Fin 35} (ha : a.val < 3) : tail (adj3 M a) = 4 := by
  have hr := row_sf M a
  rw [split3] at hr
  have hfix : M.B a 0 + M.B a 1 + M.B a 2 = 2 := by
    rcases fixed_cases a ha with rfl | rfl | rfl
    · rw [M.diag_fixed 0 (by decide), fixed_adj M (by decide) (by decide) (by decide),
        fixed_adj M (by decide) (by decide) (by decide)]
    · rw [M.diag_fixed 1 (by decide), fixed_adj M (by decide) (by decide) (by decide),
        fixed_adj M (by decide) (by decide) (by decide)]
    · rw [M.diag_fixed 2 (by decide), fixed_adj M (by decide) (by decide) (by decide),
        fixed_adj M (by decide) (by decide) (by decide)]
  have hpt : ∀ k : Fin 35, (if k.val < 3 then 0 else M.B a k) =
      3 * (if k.val < 3 then 0 else adj3 M a k) := by
    intro k
    if hk : k.val < 3 then
      rw [if_pos hk, if_pos hk]
    else
      rw [if_neg hk, if_neg hk]
      unfold adj3
      rcases fixed_entry M ha hk with h | h
      · rw [h, if_neg (by decide)]
      · rw [h, if_pos rfl]
  rw [sumFin_congr hpt, sumFin_mul_left] at hr
  unfold tail
  omega

theorem diag_le_two (k : Fin 35) : M.B k k ≤ 2 ∨ k.val < 3 := by
  if hk : k.val < 3 then
    exact Or.inr hk
  else
    left
    have hb := M.entry_bound k k
    rw [size_orbit hk] at hb
    have hp := M.diag_parity k
    omega

theorem trace_tail : sumFin (fun i => M.B i i) =
    sumFin (fun k : Fin 35 => if k.val < 3 then 0 else M.B k k) := by
  rw [split3 (fun i => M.B i i)]
  rw [M.diag_fixed 0 (by decide), M.diag_fixed 1 (by decide), M.diag_fixed 2 (by decide)]
  omega

/-- tr B ≤ 40: the 12 neighbour orbits of the fixed points have B k k = 0. -/
theorem trace_le_40 : topologicalTrace35 M.B ≤ 40 := by
  have hpt : ∀ k : Fin 35,
      (if k.val < 3 then 0 else M.B k k) +
        2 * ((if k.val < 3 then 0 else adj3 M 0 k) + (if k.val < 3 then 0 else adj3 M 1 k) +
          (if k.val < 3 then 0 else adj3 M 2 k)) ≤
      (if k.val < 3 then 0 else 2) := by
    intro k
    if hk : k.val < 3 then
      rw [if_pos hk, if_pos hk, if_pos hk, if_pos hk, if_pos hk]
      omega
    else
      rw [if_neg hk, if_neg hk, if_neg hk, if_neg hk, if_neg hk]
      have hd : M.B k k ≤ 2 := by
        rcases diag_le_two M k with h | h
        · exact h
        · exact absurd h hk
      unfold adj3
      if h0 : M.B 0 k = 3 then
        have hz := nbr_diag_zero M (by decide) hk h0
        have n1 : ¬ M.B 1 k = 3 := fun h1 => nbr_disjoint M (by decide) (by decide) (by decide) hk h0 h1
        have n2 : ¬ M.B 2 k = 3 := fun h2 => nbr_disjoint M (by decide) (by decide) (by decide) hk h0 h2
        rw [if_pos h0, if_neg n1, if_neg n2, hz]
        omega
      else if h1 : M.B 1 k = 3 then
        have hz := nbr_diag_zero M (by decide) hk h1
        have n2 : ¬ M.B 2 k = 3 := fun h2 => nbr_disjoint M (by decide) (by decide) (by decide) hk h1 h2
        rw [if_neg h0, if_pos h1, if_neg n2, hz]
        omega
      else if h2 : M.B 2 k = 3 then
        have hz := nbr_diag_zero M (by decide) hk h2
        rw [if_neg h0, if_neg h1, if_pos h2, hz]
        omega
      else
        rw [if_neg h0, if_neg h1, if_neg h2]
        omega
  have hsum := sumFin_le hpt
  rw [sumFin_add, sumFin_mul_left, sumFin_add, sumFin_add] at hsum
  have c0 := nbr_count M (a := 0) (by decide)
  have c1 := nbr_count M (a := 1) (by decide)
  have c2 := nbr_count M (a := 2) (by decide)
  have h64 : sumFin (fun k : Fin 35 => if k.val < 3 then 0 else 2) = 64 := by decide
  unfold tail at c0 c1 c2
  rw [trace_sf, trace_tail]
  omega

theorem trace_even : topologicalTrace35 M.B % 2 = 0 := by
  have hpt : ∀ i, M.B i i = 2 * (M.B i i / 2) := fun i => by
    have := M.diag_parity i
    omega
  rw [trace_sf, sumFin_congr hpt, sumFin_mul_left]
  omega

/-- The spectral-trace branches: tr B ∈ {4, 18, 32}. -/
theorem trace_cases :
    topologicalTrace35 M.B = 4 ∨ topologicalTrace35 M.B = 18 ∨ topologicalTrace35 M.B = 32 := by
  have h7 := trace_mod7 M
  have h2 := trace_even M
  have h40 := trace_le_40 M
  omega

end nbhd

/-! ## Counting the 2-entries: tr B ≤ 28, hence tr B ∈ {4, 18} -/

section twos
open Z3FpfOrbitMatrix (sumFin_le sumFin_elem_le)

/-- Number of fixed points adjacent to the orbit `j` (0 or 1 for size-3 orbits). -/
def nb (j : Fin 35) : Nat := adj3 M 0 j + adj3 M 1 j + adj3 M 2 j

theorem adj3_le_one (a j : Fin 35) : adj3 M a j ≤ 1 := by
  unfold adj3
  if h : M.B a j = 3 then
    rw [if_pos h]
    exact Nat.le_refl 1
  else
    rw [if_neg h]
    exact Nat.zero_le 1

/-- For a fixed point `b` and a size-3 orbit `j`: B j b = [B b j = 3]. -/
theorem fixed_col_eq {b j : Fin 35} (hb : b.val < 3) (hj : ¬ j.val < 3) :
    M.B j b = adj3 M b j := by
  have h := fixed_row_mul3 M hb hj
  unfold adj3
  rcases fixed_entry M hb hj with h0 | h3
  · rw [h0] at h ⊢
    rw [if_neg (by decide)]
    omega
  · rw [h3, if_pos rfl]
    rw [h3] at h
    omega

theorem nb_le_one {j : Fin 35} (hj : ¬ j.val < 3) : nb M j ≤ 1 := by
  unfold nb adj3
  if h0 : M.B 0 j = 3 then
    have n1 : ¬ M.B 1 j = 3 := fun h1 => nbr_disjoint M (by decide) (by decide) (by decide) hj h0 h1
    have n2 : ¬ M.B 2 j = 3 := fun h2 => nbr_disjoint M (by decide) (by decide) (by decide) hj h0 h2
    rw [if_pos h0, if_neg n1, if_neg n2]
    omega
  else if h1 : M.B 1 j = 3 then
    have n2 : ¬ M.B 2 j = 3 := fun h2 => nbr_disjoint M (by decide) (by decide) (by decide) hj h1 h2
    rw [if_neg h0, if_pos h1, if_neg n2]
    omega
  else
    rw [if_neg h0, if_neg h1]
    if h2 : M.B 2 j = 3 then
      rw [if_pos h2]
      omega
    else
      rw [if_neg h2]
      omega

theorem sym3 {j k : Fin 35} (hj : ¬ j.val < 3) (hk : ¬ k.val < 3) : M.B k j = M.B j k := by
  have h := M.degree_symmetry j k
  rw [size_orbit hj, size_orbit hk] at h
  omega

theorem adj3_sq (a j : Fin 35) : adj3 M a j * (3 * adj3 M a j) = 3 * adj3 M a j := by
  have h := adj3_le_one M a j
  have : adj3 M a j = 0 ∨ adj3 M a j = 1 := by omega
  rcases this with e | e <;> rw [e]

/-- Row sum split: tail of row `j` plus nb = 14. -/
theorem row_tail {j : Fin 35} (hj : ¬ j.val < 3) : tail (fun k => M.B j k) + nb M j = 14 := by
  have hr := row_sf M j
  rw [split3] at hr
  rw [fixed_col_eq M (by decide) hj, fixed_col_eq M (by decide) hj,
    fixed_col_eq M (by decide) hj] at hr
  dsimp only [tail, nb]
  omega

/-- Diagonal quotient equation: tail of squares + 3 nb + B j j = 18. -/
theorem sq_tail {j : Fin 35} (hj : ¬ j.val < 3) :
    tail (fun k => M.B j k * M.B j k) + 3 * nb M j + M.B j j = 18 := by
  have hs := srg_sf M j j
  rw [split3] at hs
  have hd : delta35 j j = 1 := by unfold delta35; rw [if_pos rfl]
  rw [hd, size_orbit hj] at hs
  have e : ∀ b : Fin 35, b.val < 3 → M.B j b * M.B b j = 3 * adj3 M b j := by
    intro b hb
    rw [fixed_col_eq M hb hj, fixed_row_mul3 M hb hj, fixed_col_eq M hb hj]
    exact adj3_sq M b j
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide)] at hs
  have ht : sumFin (fun k => if k.val < 3 then 0 else M.B j k * M.B k j) =
      tail (fun k => M.B j k * M.B j k) := by
    dsimp only [tail]
    apply sumFin_congr
    intro k
    if hk : k.val < 3 then rw [if_pos hk, if_pos hk]
    else rw [if_neg hk, if_neg hk, sym3 M hj hk]
  rw [ht] at hs
  unfold nb
  omega

/-- Off-diagonal 2-entries between size-3 orbits. -/
def two (j k : Fin 35) : Nat :=
  if ¬ j.val < 3 ∧ ¬ k.val < 3 ∧ j ≠ k ∧ M.B j k = 2 then 1 else 0

def c2 (j : Fin 35) : Nat := sumFin (fun k => two M j k)

def c3 (j : Fin 35) : Nat := tail (fun k => if M.B j k = 3 then 1 else 0)

theorem two_symm (j k : Fin 35) : two M j k = two M k j := by
  unfold two
  if hj : j.val < 3 then
    rw [if_neg (fun h => h.1 hj), if_neg (fun h => h.2.1 hj)]
  else if hk : k.val < 3 then
    rw [if_neg (fun h => h.2.1 hk), if_neg (fun h => h.1 hk)]
  else
    rw [sym3 M hj hk]
    if hjk : j = k then
      rw [if_neg (fun h => h.2.2.1 hjk), if_neg (fun h => h.2.2.1 hjk.symm)]
    else if h2 : M.B j k = 2 then
      rw [if_pos ⟨hj, hk, hjk, h2⟩, if_pos ⟨hk, hj, fun e => hjk e.symm, h2⟩]
    else
      rw [if_neg (fun h => h2 h.2.2.2), if_neg (fun h => h2 h.2.2.2)]

theorem sq_point (b : Nat) (hb : b ≤ 3) :
    b * b = b + 2 * (if b = 2 then 1 else 0) + 6 * (if b = 3 then 1 else 0) := by
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

/-- (A): c2 j + 3 c3 j + nb j + B j j = 2 for a size-3 orbit. -/
theorem row_twos {j : Fin 35} (hj : ¬ j.val < 3) :
    c2 M j + 3 * c3 M j + nb M j + M.B j j = 2 := by
  have hsq := sq_tail M hj
  have hrow := row_tail M hj
  have hpt : ∀ k : Fin 35, (if k.val < 3 then 0 else M.B j k * M.B j k) =
      (if k.val < 3 then 0 else M.B j k) +
        2 * (if k.val < 3 then 0 else (if M.B j k = 2 then 1 else 0)) +
        6 * (if k.val < 3 then 0 else (if M.B j k = 3 then 1 else 0)) := by
    intro k
    if hk : k.val < 3 then rw [if_pos hk, if_pos hk, if_pos hk, if_pos hk]
    else
      rw [if_neg hk, if_neg hk, if_neg hk, if_neg hk]
      have hb := M.entry_bound j k
      rw [size_orbit hk] at hb
      exact sq_point _ hb
  have hsq' := hsq
  dsimp only [tail] at hsq'
  rw [sumFin_congr hpt, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left] at hsq'
  -- 2-entries on the tail = off-diagonal ones + the diagonal one
  have h2 : sumFin (fun k : Fin 35 => if k.val < 3 then 0 else (if M.B j k = 2 then 1 else 0)) =
      c2 M j + (if M.B j j = 2 then 1 else 0) := by
    have hp2 : ∀ k : Fin 35, (if k.val < 3 then 0 else (if M.B j k = 2 then 1 else 0)) =
        two M j k + (if k = j then (if M.B j k = 2 then 1 else 0) else 0) := by
      intro k
      unfold two
      if hk : k.val < 3 then
        have hc : ¬ (¬ j.val < 3 ∧ ¬ k.val < 3 ∧ j ≠ k ∧ M.B j k = 2) := fun h => h.2.1 hk
        have hkj : ¬ k = j := fun e => hj (by rw [← e]; exact hk)
        rw [if_pos hk, if_neg hc, if_neg hkj]
      else if hkj : k = j then
        subst hkj
        have hc : ¬ (¬ k.val < 3 ∧ ¬ k.val < 3 ∧ k ≠ k ∧ M.B k k = 2) := fun h => h.2.2.1 rfl
        rw [if_neg hk, if_neg hc, if_pos rfl, Nat.zero_add]
      else
        rw [if_neg hk, if_neg hkj, Nat.add_zero]
        if h22 : M.B j k = 2 then
          rw [if_pos h22, if_pos ⟨hj, hk, fun e => hkj e.symm, h22⟩]
        else
          rw [if_neg h22, if_neg (fun h => h22 h.2.2.2)]
    rw [sumFin_congr hp2, sumFin_add]
    unfold c2
    rw [Z3FpfOrbitMatrix.sumFin_eq_single j (fun k => if M.B j k = 2 then 1 else 0)]
  rw [h2] at hsq'
  have hjj : 2 * (if M.B j j = 2 then 1 else 0) = M.B j j := by
    have hp := M.diag_parity j
    have hb := M.entry_bound j j
    rw [size_orbit hj] at hb
    if h : M.B j j = 2 then rw [if_pos h, h] else
      rw [if_neg h]
      omega
  dsimp only [tail] at hrow
  dsimp only [c3, tail]
  omega

/-- (B): for a size-3 orbit `j` and a fixed point `b`. -/
theorem fixed_col_count {j b : Fin 35} (hj : ¬ j.val < 3) (hb : b.val < 3) :
    tail (fun k => M.B j k * adj3 M b k) + nb M j = 2 := by
  have hs := srg_sf M j b
  rw [split3, delta35_ne (fun e : j = b => hj (by rw [e]; exact hb)), size_fixed hb] at hs
  have htail : sumFin (fun k => if k.val < 3 then 0 else M.B j k * M.B k b) =
      tail (fun k => M.B j k * adj3 M b k) := by
    dsimp only [tail]
    apply sumFin_congr
    intro k
    if hk : k.val < 3 then rw [if_pos hk, if_pos hk]
    else rw [if_neg hk, if_neg hk, fixed_col_eq M hb hk]
  rw [htail, fixed_col_eq M (by decide) hj, fixed_col_eq M (by decide) hj,
    fixed_col_eq M (by decide) hj, fixed_col_eq M hb hj] at hs
  unfold nb
  rcases fixed_cases b hb with rfl | rfl | rfl
  · rw [M.diag_fixed 0 (by decide), fixed_adj M (by decide) (by decide) (by decide),
      fixed_adj M (by decide) (by decide) (by decide)] at hs
    omega
  · rw [M.diag_fixed 1 (by decide), fixed_adj M (by decide) (by decide) (by decide),
      fixed_adj M (by decide) (by decide) (by decide)] at hs
    omega
  · rw [M.diag_fixed 2 (by decide), fixed_adj M (by decide) (by decide) (by decide),
      fixed_adj M (by decide) (by decide) (by decide)] at hs
    omega

/-- The 2-entry of a neighbour orbit lies in a column with no fixed neighbour. -/
theorem nrow_two_in_W {j k : Fin 35} (hj : ¬ j.val < 3) (hnj : nb M j = 1)
    (hk : ¬ k.val < 3) (h2 : M.B j k = 2) : nb M k = 0 := by
  have hb : ∀ b : Fin 35, b.val < 3 → adj3 M b k = 0 := by
    intro b hb
    have hc := fixed_col_count M hj hb
    have hel := sumFin_elem_le (fun k => if k.val < 3 then 0 else M.B j k * adj3 M b k) k
    rw [if_neg hk, h2] at hel
    dsimp only [tail] at hc
    have := adj3_le_one M b k
    omega
  unfold nb
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide)]

def isN (j : Fin 35) : Nat := if ¬ j.val < 3 ∧ nb M j = 1 then 1 else 0
def isW (j : Fin 35) : Nat := if ¬ j.val < 3 ∧ nb M j = 0 then 1 else 0

theorem count_N : sumFin (fun j => isN M j) = 12 := by
  have hpt : ∀ j : Fin 35, isN M j = (if j.val < 3 then 0 else nb M j) := by
    intro j
    unfold isN
    if hj : j.val < 3 then rw [if_neg (fun h => h.1 hj), if_pos hj]
    else
      rw [if_neg hj]
      have := nb_le_one M hj
      if h1 : nb M j = 1 then rw [if_pos ⟨hj, h1⟩, h1]
      else rw [if_neg (fun h => h1 h.2)]; omega
  have hn : ∀ j : Fin 35, (if j.val < 3 then 0 else nb M j) =
      (if j.val < 3 then 0 else adj3 M 0 j) + (if j.val < 3 then 0 else adj3 M 1 j) +
        (if j.val < 3 then 0 else adj3 M 2 j) := by
    intro j
    if hj : j.val < 3 then rw [if_pos hj, if_pos hj, if_pos hj, if_pos hj]
    else rw [if_neg hj, if_neg hj, if_neg hj, if_neg hj]; rfl
  rw [sumFin_congr hpt, sumFin_congr hn, sumFin_add, sumFin_add]
  have c0 := nbr_count M (a := 0) (by decide)
  have c1 := nbr_count M (a := 1) (by decide)
  have c2' := nbr_count M (a := 2) (by decide)
  dsimp only [tail] at c0 c1 c2'
  omega

theorem count_NW : sumFin (fun j => isN M j) + sumFin (fun j => isW M j) = 32 := by
  rw [← sumFin_add]
  have hpt : ∀ j : Fin 35, isN M j + isW M j = (if j.val < 3 then 0 else 1) := by
    intro j
    unfold isN isW
    if hj : j.val < 3 then
      rw [if_neg (fun h => h.1 hj), if_neg (fun h => h.1 hj), if_pos hj]
    else
      rw [if_neg hj]
      have := nb_le_one M hj
      if h1 : nb M j = 1 then
        rw [if_pos ⟨hj, h1⟩, if_neg (fun h => by omega)]
      else
        have h0 : nb M j = 0 := by omega
        rw [if_neg (fun h => h1 h.2), if_pos ⟨hj, h0⟩]
  rw [sumFin_congr hpt]
  decide

/-- tr B ≤ 28. -/
theorem trace_le_28 : topologicalTrace35 M.B ≤ 28 := by
  -- every N-row has exactly one off-diagonal 2
  have hNc : ∀ j, isN M j * c2 M j = isN M j := by
    intro j
    unfold isN
    if h : ¬ j.val < 3 ∧ nb M j = 1 then
      rw [if_pos h]
      have hA := row_twos M h.1
      have hz : M.B j j = 0 := by
        unfold nb adj3 at h
        if h0 : M.B 0 j = 3 then exact nbr_diag_zero M (by decide) h.1 h0
        else if h1 : M.B 1 j = 3 then exact nbr_diag_zero M (by decide) h.1 h1
        else if h2 : M.B 2 j = 3 then exact nbr_diag_zero M (by decide) h.1 h2
        else
          rw [if_neg h0, if_neg h1, if_neg h2] at h
          exact absurd h.2 (by decide)
      omega
    else
      rw [if_neg h, Nat.zero_mul]
  -- pointwise: an N-row 2 sits in a W column
  have hle : ∀ j k, isN M j * two M j k ≤ isW M k * two M j k := by
    intro j k
    unfold isN isW
    if hN : ¬ j.val < 3 ∧ nb M j = 1 then
      rw [if_pos hN]
      unfold two
      if ht : ¬ j.val < 3 ∧ ¬ k.val < 3 ∧ j ≠ k ∧ M.B j k = 2 then
        rw [if_pos ht, if_pos ⟨ht.2.1, nrow_two_in_W M hN.1 hN.2 ht.2.1 ht.2.2.2⟩]
        exact Nat.le_refl _
      else
        rw [if_neg ht, Nat.mul_zero, Nat.mul_zero]
        exact Nat.le_refl 0
    else
      rw [if_neg hN, Nat.zero_mul]
      exact Nat.zero_le _
  -- every W-row: c2 + B k k ≤ 2
  have hW : ∀ k, isW M k * c2 M k + isW M k * M.B k k ≤ 2 * isW M k := by
    intro k
    unfold isW
    if h : ¬ k.val < 3 ∧ nb M k = 0 then
      rw [if_pos h]
      have hA := row_twos M h.1
      omega
    else
      rw [if_neg h]
      omega
  have hNsum : sumFin (fun j => isN M j * c2 M j) = 12 := by
    rw [sumFin_congr hNc]
    exact count_N M
  have hswap : sumFin (fun j => isN M j * c2 M j) ≤ sumFin (fun k => isW M k * c2 M k) := by
    have e1 : sumFin (fun j => isN M j * c2 M j) =
        sumFin (fun j => sumFin (fun k => isN M j * two M j k)) := by
      apply sumFin_congr; intro j; unfold c2
      exact (sumFin_mul_left (isN M j) (fun k => two M j k)).symm
    have e2 : sumFin (fun k => isW M k * c2 M k) =
        sumFin (fun j => sumFin (fun k => isW M k * two M j k)) := by
      rw [sumFin_swap]
      apply sumFin_congr; intro k; unfold c2
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j
      rw [two_symm M k j]
    rw [e1, e2]
    apply sumFin_le; intro j
    apply sumFin_le; intro k
    exact hle j k
  have hWsum := sumFin_le hW
  rw [sumFin_add, sumFin_mul_left] at hWsum
  have hNW := count_NW M
  have hN := count_N M
  -- trace = Σ_W B k k
  have htr : topologicalTrace35 M.B = sumFin (fun k => isW M k * M.B k k) := by
    rw [trace_sf]
    apply sumFin_congr
    intro k
    unfold isW
    if hk : k.val < 3 then
      rw [if_neg (fun h => h.1 hk), Nat.zero_mul, M.diag_fixed k hk]
    else
      have := nb_le_one M hk
      if h0 : nb M k = 0 then rw [if_pos ⟨hk, h0⟩, Nat.one_mul]
      else
        rw [if_neg (fun h => h0 h.2), Nat.zero_mul]
        have h1 : nb M k = 1 := by omega
        unfold nb adj3 at h1
        if a0 : M.B 0 k = 3 then exact nbr_diag_zero M (by decide) hk a0
        else if a1 : M.B 1 k = 3 then exact nbr_diag_zero M (by decide) hk a1
        else if a2 : M.B 2 k = 3 then exact nbr_diag_zero M (by decide) hk a2
        else
          rw [if_neg a0, if_neg a1, if_neg a2] at h1
          exact absurd h1 (by decide)
  have hW20 : sumFin (isW M) = 20 := (by omega : sumFin (fun j => isW M j) = 20)
  rw [htr]
  omega

/-- The two remaining spectral-trace branches: tr B ∈ {4, 18}. -/
theorem trace_cases' : topologicalTrace35 M.B = 4 ∨ topologicalTrace35 M.B = 18 := by
  have h := trace_cases M
  have h28 := trace_le_28 M
  omega

end twos

#print axioms split3
#print axioms fixed_triangle
#print axioms Ymat_sqzero
#print axioms trace_mod7
#print axioms trace_le_40
#print axioms trace_cases
#print axioms trace_le_28
#print axioms trace_cases'

end Z3Fixed3OrbitMatrix
end Matrix99
