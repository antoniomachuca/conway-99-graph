/-
  Conway/Z3FpfTraceDichotomy.lean

  Trace dichotomy for a fixed-point-free order-3 automorphism g of a Conway
  99-graph: the number T of triangle orbits satisfies T ∈ {6, 27}, so the
  number of automorphism edges x ~ g x is 18 or 81.

  Two independent congruences, both proved on the group-ring frame
  `Z3FpfGroupRing` (constructed from (A, g) by `fpfGroupRing`):

  * T ≡ 6 (mod 7).  For the orbit matrix B (B² + B = 12 I + 6 J, row sums 14)
    the matrix Y = B + 4 I + 2 J satisfies Y² = 7 (B + 4 I + 30 J), so Y is
    square-zero over F_7 and `SquareZero.sqzero_trace` gives
    7 ∣ tr Y = 2 T + 198.

  * T ≡ 0 (mod 3).  Count the tuples (i, j, s, k, u) with
    S i j s ∧ S i k u ∧ S k j (s - u)  (triangles through vertex (i, 0)).
    The `eq` field gives 462 such tuples.  The relabelling
    φ (i, j, s, k, u) = (j, k, u - s, i, -s) has order 3, preserves the
    count, and its fixed tuples contribute exactly 2 T.  Hence
    462 ≡ 2 T (mod 3).

  Since T ≤ 33, T ∈ {6, 27}.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.SquareZeroTrace
import Conway.Z3FpfGroupRing

namespace Matrix99
open ConwayOrbit

namespace Z3FpfGroupRing

/-- Number of triangle orbits of the frame. -/
def triCount (G : Z3FpfGroupRing) : Nat :=
  sumFin (fun k : Fin 33 => if G.S k k 1 = true then (1 : Nat) else 0)

theorem diag_B_eq (G : Z3FpfGroupRing) (i : Fin 33) :
    G.toOrbitMatrix.B i i = 2 * (if G.S i i 1 = true then (1 : Nat) else 0) := by
  rw [toOrbitMatrix_B, sumFin_fin3, G.loopless i, ← G.diag i]
  cases G.S i i 1
  · rfl
  · rfl

theorem triCount_le (G : Z3FpfGroupRing) : G.triCount ≤ 33 := by
  have h : G.triCount ≤ sumFin (fun _ : Fin 33 => (1 : Nat)) := by
    apply Z3FpfOrbitMatrix.sumFin_le
    intro k
    cases G.S k k 1
    · exact Nat.zero_le 1
    · exact Nat.le_refl 1
  have h33 : sumFin (fun _ : Fin 33 => (1 : Nat)) = 33 := by decide
  omega

/-! ## Part A: T ≡ 6 (mod 7) -/

section mod7
open SquareZero

def allMask : Fin 33 → Bool := fun _ => true

theorem msum_all (f : Fin 33 → Int) : msum allMask f = lsum (List.finRange 33) f :=
  lsum_congr _ (fun _ => rfl)

theorem lsum_natCast {α : Type} (l : List α) (f : α → Nat) :
    lsum l (fun x => ((f x : Nat) : Int)) = (((l.map f).sum : Nat) : Int) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [lsum_cons, ih, List.map_cons, List.sum_cons]
    omega

theorem msum_all_natCast (f : Fin 33 → Nat) :
    msum allMask (fun l => ((f l : Nat) : Int)) = ((sumFin f : Nat) : Int) := by
  rw [msum_all, lsum_natCast]
  rfl

def dI (i k : Fin 33) : Int := if i = k then 1 else 0

theorem msum_mul_dI_right (c : Fin 33 → Int) (k : Fin 33) :
    msum allMask (fun l => c l * dI l k) = c k := by
  have hpt : ∀ l, c l * dI l k = if l = k then c k else 0 := by
    intro l
    unfold dI
    if h : l = k then
      subst h
      rw [if_pos rfl, if_pos rfl, Int.mul_one]
    else
      rw [if_neg h, if_neg h, Int.mul_zero]
  rw [msum_all, lsum_congr _ hpt]
  exact lsum_single _ (List.nodup_finRange 33) k (List.mem_finRange k) (c k)

theorem msum_mul_dI_left (c : Fin 33 → Int) (i : Fin 33) :
    msum allMask (fun l => dI i l * c l) = c i := by
  have hpt : ∀ l, dI i l * c l = c l * dI l i := by
    intro l
    unfold dI
    if h : i = l then
      subst h
      exact Int.mul_comm _ _
    else
      rw [if_neg h, if_neg (fun h' => h h'.symm), Int.zero_mul, Int.mul_zero]
  rw [msum_congr allMask (fun l _ => hpt l)]
  exact msum_mul_dI_right c i

theorem poly_Y (b1 d1 b2 d2 : Int) :
    (b1 + 4 * d1 + 2) * (b2 + 4 * d2 + 2) =
      b1 * b2 + 4 * (b1 * d2) + 2 * b1 + 4 * (d1 * b2) + 16 * (d1 * d2) + 8 * d1
        + 2 * b2 + 8 * d2 + 4 := by
  simp only [Int.add_mul, Int.mul_add]
  have e1 : b1 * (4 * d2) = 4 * (b1 * d2) := by
    rw [← Int.mul_assoc, Int.mul_comm b1 4, Int.mul_assoc]
  have e2 : 4 * d1 * b2 = 4 * (d1 * b2) := Int.mul_assoc 4 d1 b2
  have e3 : 4 * d1 * (4 * d2) = 16 * (d1 * d2) := by
    rw [Int.mul_assoc, ← Int.mul_assoc d1 4 d2, Int.mul_comm d1 4, Int.mul_assoc,
      ← Int.mul_assoc]
    rfl
  have e4 : 4 * d1 * 2 = 8 * d1 := by
    rw [Int.mul_comm, ← Int.mul_assoc]
    rfl
  have e5 : 2 * (4 * d2) = 8 * d2 := by
    rw [← Int.mul_assoc]
    rfl
  have e6 : b1 * 2 = 2 * b1 := Int.mul_comm b1 2
  rw [e1, e2, e3, e4, e5, e6]
  omega

variable (G : Z3FpfGroupRing)

/-- `Y = B + 4 I + 2 J` over `Int`. -/
def Ymat (i k : Fin 33) : Int := ((G.toOrbitMatrix.B i k : Nat) : Int) + 4 * dI i k + 2

theorem msum_row (i : Fin 33) :
    msum allMask (fun l => ((G.toOrbitMatrix.B i l : Nat) : Int)) = 14 := by
  rw [msum_all_natCast, Z3FpfOrbitMatrix.row_sum_sf]
  rfl

theorem msum_col (k : Fin 33) :
    msum allMask (fun l => ((G.toOrbitMatrix.B l k : Nat) : Int)) = 14 := by
  have hpt : ∀ l, ((G.toOrbitMatrix.B l k : Nat) : Int) = ((G.toOrbitMatrix.B k l : Nat) : Int) :=
    fun l => by rw [G.toOrbitMatrix.degree_symmetry l k]
  rw [msum_congr allMask (fun l _ => hpt l)]
  exact msum_row G k

theorem msum_BB (i k : Fin 33) :
    msum allMask (fun l => ((G.toOrbitMatrix.B i l : Nat) : Int) *
      ((G.toOrbitMatrix.B l k : Nat) : Int)) =
      12 * dI i k + 6 - ((G.toOrbitMatrix.B i k : Nat) : Int) := by
  have hpt : ∀ l, ((G.toOrbitMatrix.B i l : Nat) : Int) * ((G.toOrbitMatrix.B l k : Nat) : Int) =
      ((G.toOrbitMatrix.B i l * G.toOrbitMatrix.B l k : Nat) : Int) :=
    fun l => (Int.natCast_mul _ _).symm
  rw [msum_congr allMask (fun l _ => hpt l), msum_all_natCast]
  have h := Z3FpfOrbitMatrix.srg_sf G.toOrbitMatrix i k
  have hd : ((delta33 i k : Nat) : Int) = dI i k := by
    unfold delta33 dI
    if hik : i = k then
      rw [if_pos hik, if_pos hik]
      rfl
    else
      rw [if_neg hik, if_neg hik]
      rfl
  omega

theorem msum_dI_row (i : Fin 33) : msum allMask (fun l => dI i l) = 1 := by
  have h := msum_mul_dI_left (fun _ => (1 : Int)) i
  have hpt : ∀ l, dI i l * (fun _ => (1 : Int)) l = dI i l := fun l => Int.mul_one _
  rw [msum_congr allMask (fun l _ => hpt l)] at h
  exact h

theorem msum_dI_col (k : Fin 33) : msum allMask (fun l => dI l k) = 1 := by
  have h := msum_mul_dI_right (fun _ => (1 : Int)) k
  have hpt : ∀ l, (fun _ => (1 : Int)) l * dI l k = dI l k := fun l => Int.one_mul _
  rw [msum_congr allMask (fun l _ => hpt l)] at h
  exact h

theorem msum_const (c : Int) : msum allMask (fun _ => c) = 33 * c := by
  have h1 : msum allMask (fun _ => c) = c * msum allMask (fun _ => (1 : Int)) := by
    rw [← msum_mul_left]
    apply msum_congr
    intro l _
    exact (Int.mul_one c).symm
  have h2 : msum allMask (fun _ => ((1 : Nat) : Int)) = ((sumFin (fun _ : Fin 33 => (1 : Nat)) : Nat) : Int) :=
    msum_all_natCast (fun _ => 1)
  have h33 : sumFin (fun _ : Fin 33 => (1 : Nat)) = 33 := by decide
  rw [h33] at h2
  have h2' : msum allMask (fun _ => (1 : Int)) = 33 := h2
  rw [h1, h2', Int.mul_comm]

theorem Ymat_sqzero : SqZero allMask (Ymat G) := by
  intro i k _ _
  have hpt : ∀ l, Ymat G i l * Ymat G l k =
      ((G.toOrbitMatrix.B i l : Nat) : Int) * ((G.toOrbitMatrix.B l k : Nat) : Int)
        + 4 * (((G.toOrbitMatrix.B i l : Nat) : Int) * dI l k)
        + 2 * ((G.toOrbitMatrix.B i l : Nat) : Int)
        + 4 * (dI i l * ((G.toOrbitMatrix.B l k : Nat) : Int))
        + 16 * (dI i l * dI l k) + 8 * dI i l
        + 2 * ((G.toOrbitMatrix.B l k : Nat) : Int) + 8 * dI l k + 4 :=
    fun l => poly_Y _ _ _ _
  rw [msum_congr allMask (fun l _ => hpt l)]
  simp only [msum_add, msum_mul_left]
  rw [msum_BB, msum_mul_dI_right, msum_row, msum_mul_dI_left, msum_mul_dI_left,
    msum_dI_row, msum_col, msum_dI_col, msum_const]
  exact ⟨((G.toOrbitMatrix.B i k : Nat) : Int) + 4 * dI i k + 30, by
    unfold dI
    omega⟩

theorem triCount_mod7 : G.triCount % 7 = 6 := by
  have h := sqzero_trace allMask (Ymat G) (Ymat_sqzero G)
  have hpt : ∀ i, Ymat G i i = ((G.toOrbitMatrix.B i i : Nat) : Int) + 4 * dI i i + 2 :=
    fun _ => rfl
  rw [msum_congr allMask (fun i _ => hpt i)] at h
  simp only [msum_add, msum_mul_left] at h
  have hd : ∀ i, dI i i = 1 := fun i => by unfold dI; rw [if_pos rfl]
  rw [msum_congr allMask (fun i _ => hd i), msum_const, msum_const,
    msum_all_natCast (fun i => G.toOrbitMatrix.B i i)] at h
  have htr : sumFin (fun i => G.toOrbitMatrix.B i i) = 2 * G.triCount := by
    rw [Z3FpfOrbitMatrix.sumFin_congr (diag_B_eq G), sumFin_mul_left]
    rfl
  rw [htr] at h
  omega

end mod7

/-! ## Part B: T ≡ 0 (mod 3) -/

section mod3

/-- Index tuples (i, j, s, k, u). -/
abbrev Tup := Fin 33 × Fin 33 × Fin 3 × Fin 33 × Fin 3

def tsum (F : Tup → Nat) : Nat :=
  sumFin fun i => sumFin fun j => sumFin fun s => sumFin fun k => sumFin fun u =>
    F (i, j, s, k, u)

theorem tsum_congr {F H : Tup → Nat} (h : ∀ x, F x = H x) : tsum F = tsum H := by
  have : F = H := funext h
  rw [this]

theorem tsum_add (F H : Tup → Nat) : tsum (fun x => F x + H x) = tsum F + tsum H := by
  unfold tsum
  rw [← Z3FpfOrbitMatrix.sumFin_add]
  apply Z3FpfOrbitMatrix.sumFin_congr; intro i
  rw [← Z3FpfOrbitMatrix.sumFin_add]
  apply Z3FpfOrbitMatrix.sumFin_congr; intro j
  rw [← Z3FpfOrbitMatrix.sumFin_add]
  apply Z3FpfOrbitMatrix.sumFin_congr; intro s
  rw [← Z3FpfOrbitMatrix.sumFin_add]
  apply Z3FpfOrbitMatrix.sumFin_congr; intro k
  rw [← Z3FpfOrbitMatrix.sumFin_add]

/-- The relabelling of a triangle through (i,0),(j,s),(k,u) based at (j,s). -/
def phi : Tup → Tup := fun ⟨i, j, s, k, u⟩ => (j, k, u - s, i, -s)

theorem fin3_phi3b : ∀ u : Fin 3, - -u = u := by decide
theorem fin3_phi2b : ∀ s u : Fin 3, -(u - s) = s - u := by decide

theorem fin3_phi3a : ∀ s u : Fin 3, -(u - s) - (-s - (u - s)) = s := by decide
theorem fin3_phi3c : ∀ s u : Fin 3, -(-s - (u - s)) = u := by decide

theorem phi3 (x : Tup) : phi (phi (phi x)) = x := by
  obtain ⟨i, j, s, k, u⟩ := x
  show (i, j, -(u - s) - (-s - (u - s)), k, -(-s - (u - s))) = (i, j, s, k, u)
  rw [fin3_phi3a, fin3_phi3c]

/-- `tsum` is invariant under the relabelling φ. -/
theorem tsum_phi (F : Tup → Nat) : tsum (fun x => F (phi x)) = tsum F := by
  unfold tsum
  -- inner reindexings: u ↦ u + s, then s ↦ -s
  have step1 : ∀ i j s k, sumFin (fun u : Fin 3 => F (phi (i, j, s, k, u))) =
      sumFin (fun u : Fin 3 => F (j, k, u, i, -s)) := by
    intro i j s k
    exact sumFin_sub3 s (fun u => F (j, k, u, i, -s))
  have step2 : ∀ i j, sumFin (fun s : Fin 3 => sumFin (fun k : Fin 33 =>
        sumFin (fun u : Fin 3 => F (j, k, u, i, -s)))) =
      sumFin (fun s : Fin 3 => sumFin (fun k : Fin 33 =>
        sumFin (fun u : Fin 3 => F (j, k, u, i, s)))) := by
    intro i j
    exact sumFin_neg3 (fun s => sumFin (fun k : Fin 33 => sumFin (fun u : Fin 3 => F (j, k, u, i, s))))
  calc sumFin (fun i => sumFin fun j => sumFin fun s => sumFin fun k => sumFin fun u =>
          F (phi (i, j, s, k, u)))
      = sumFin (fun i : Fin 33 => sumFin fun j : Fin 33 => sumFin fun s : Fin 3 =>
          sumFin fun k : Fin 33 => sumFin fun u : Fin 3 => F (j, k, u, i, s)) := by
        apply Z3FpfOrbitMatrix.sumFin_congr; intro i
        apply Z3FpfOrbitMatrix.sumFin_congr; intro j
        rw [← step2 i j]
        apply Z3FpfOrbitMatrix.sumFin_congr; intro s
        apply Z3FpfOrbitMatrix.sumFin_congr; intro k
        exact step1 i j s k
    -- (i,j,s,k,u) → (j,i,s,k,u)
    _ = sumFin (fun j : Fin 33 => sumFin fun i : Fin 33 => sumFin fun s : Fin 3 =>
          sumFin fun k : Fin 33 => sumFin fun u : Fin 3 => F (j, k, u, i, s)) :=
        sumFin_swap_rect _
    -- → (j,s,i,k,u)
    _ = sumFin (fun j : Fin 33 => sumFin fun s : Fin 3 => sumFin fun i : Fin 33 =>
          sumFin fun k : Fin 33 => sumFin fun u : Fin 3 => F (j, k, u, i, s)) := by
        apply Z3FpfOrbitMatrix.sumFin_congr; intro j
        exact sumFin_swap_rect _
    -- → (j,s,k,i,u)
    _ = sumFin (fun j : Fin 33 => sumFin fun s : Fin 3 => sumFin fun k : Fin 33 =>
          sumFin fun i : Fin 33 => sumFin fun u : Fin 3 => F (j, k, u, i, s)) := by
        apply Z3FpfOrbitMatrix.sumFin_congr; intro j
        apply Z3FpfOrbitMatrix.sumFin_congr; intro s
        exact sumFin_swap_rect _
    -- → (j,k,s,i,u)
    _ = sumFin (fun j : Fin 33 => sumFin fun k : Fin 33 => sumFin fun s : Fin 3 =>
          sumFin fun i : Fin 33 => sumFin fun u : Fin 3 => F (j, k, u, i, s)) := by
        apply Z3FpfOrbitMatrix.sumFin_congr; intro j
        exact sumFin_swap_rect _
    -- → (j,k,i,s,u)
    _ = sumFin (fun j : Fin 33 => sumFin fun k : Fin 33 => sumFin fun i : Fin 33 =>
          sumFin fun s : Fin 3 => sumFin fun u : Fin 3 => F (j, k, u, i, s)) := by
        apply Z3FpfOrbitMatrix.sumFin_congr; intro j
        apply Z3FpfOrbitMatrix.sumFin_congr; intro k
        exact sumFin_swap_rect _
    -- → (j,k,i,u,s)
    _ = sumFin (fun j : Fin 33 => sumFin fun k : Fin 33 => sumFin fun i : Fin 33 =>
          sumFin fun u : Fin 3 => sumFin fun s : Fin 3 => F (j, k, u, i, s)) := by
        apply Z3FpfOrbitMatrix.sumFin_congr; intro j
        apply Z3FpfOrbitMatrix.sumFin_congr; intro k
        apply Z3FpfOrbitMatrix.sumFin_congr; intro i
        exact sumFin_swap_rect _
    -- → (j,k,u,i,s)
    _ = sumFin (fun j : Fin 33 => sumFin fun k : Fin 33 => sumFin fun u : Fin 3 =>
          sumFin fun i : Fin 33 => sumFin fun s : Fin 3 => F (j, k, u, i, s)) := by
        apply Z3FpfOrbitMatrix.sumFin_congr; intro j
        apply Z3FpfOrbitMatrix.sumFin_congr; intro k
        exact sumFin_swap_rect _

/-- Mixed-radix key of a tuple. -/
def key (x : Tup) : Nat :=
  (((x.1.val * 33 + x.2.1.val) * 3 + x.2.2.1.val) * 33 + x.2.2.2.1.val) * 3 + x.2.2.2.2.val

theorem key_inj (x y : Tup) (h : key x = key y) : x = y := by
  obtain ⟨i, j, s, k, u⟩ := x
  obtain ⟨i', j', s', k', u'⟩ := y
  unfold key at h
  simp only at h
  have hi := i.isLt; have hj := j.isLt; have hs := s.isLt; have hk := k.isLt; have hu := u.isLt
  have hi' := i'.isLt; have hj' := j'.isLt; have hs' := s'.isLt; have hk' := k'.isLt
  have hu' := u'.isLt
  have e1 : u.val = u'.val := by omega
  have e2 : k.val = k'.val := by omega
  have e3 : s.val = s'.val := by omega
  have e4 : j.val = j'.val := by omega
  have e5 : i.val = i'.val := by omega
  rw [Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4, Fin.ext e5]

/-- Indicator that `a` is below both `b` and `c` (nested, atomic tests only). -/
def below2 (a b c : Nat) : Nat := if a < b then (if a < c then 1 else 0) else 0

/-- Exactly one of three distinct naturals is the minimum (constructive case split). -/
theorem min3_unique (a b c : Nat) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    below2 a b c + below2 b c a + below2 c a b = 1 := by
  unfold below2
  if h1 : a < b then
    if h2 : a < c then
      rewrite [if_pos h1, if_pos h2, if_neg (show ¬ b < a by omega),
        if_neg (show ¬ c < a by omega), ite_self]
      rfl
    else
      have h3 : c < a := by omega
      rewrite [if_pos h1, if_neg h2, if_neg (show ¬ b < a by omega), if_pos h3,
        if_pos (show c < b by omega), ite_self]
      rfl
  else
    have h1' : b < a := by omega
    if h4 : b < c then
      rewrite [if_neg h1, if_pos h4, if_pos h1', if_neg (show ¬ c < b by omega), ite_self]
      rfl
    else
      have h5 : c < b := by omega
      rewrite [if_neg h1, if_neg h4, if_pos (show c < a by omega), if_pos h5]
      rfl

/-- Orbit-minimum indicator. -/
def omin (x : Tup) : Nat :=
  if phi x = x then 0 else below2 (key x) (key (phi x)) (key (phi (phi x)))

theorem omin_orbit (x : Tup) :
    omin x + omin (phi x) + omin (phi (phi x)) = if phi x = x then 0 else 1 := by
  have h3 := phi3 x
  if hfix : phi x = x then
    have h1 : phi (phi x) = phi x := congrArg phi hfix
    have h2 : phi (phi (phi x)) = phi (phi x) := congrArg phi h1
    unfold omin
    rw [if_pos hfix, if_pos h1, if_pos h2, if_pos hfix]
  else
    have h1 : phi (phi x) ≠ phi x := fun h => hfix (by
      have e := congrArg phi h
      rw [h3, h] at e
      exact e.symm)
    have h2 : phi (phi (phi x)) ≠ phi (phi x) := by
      rw [h3]
      intro h
      apply hfix
      have e := congrArg phi h
      rw [h3] at e
      exact e
    have ka : key x ≠ key (phi x) := fun h => hfix (key_inj _ _ h).symm
    have kb : key (phi x) ≠ key (phi (phi x)) := fun h => h1 (key_inj _ _ h).symm
    have kc : key (phi (phi x)) ≠ key x := by
      intro h
      have hx := key_inj _ _ h
      apply hfix
      have e := congrArg phi hx
      rw [h3] at e
      exact e.symm
    unfold omin
    rw [if_neg hfix, if_neg h1, if_neg h2, if_neg hfix, h3]
    exact min3_unique _ _ _ ka kb kc

/-- For a φ-invariant weight, the total is ≡ the fixed-point part (mod 3). -/
theorem tsum_orbit (F : Tup → Nat) (hF : ∀ x, F (phi x) = F x) :
    tsum F = tsum (fun x => if phi x = x then F x else 0) + 3 * tsum (fun x => F x * omin x) := by
  have hpt : ∀ x, F x = (if phi x = x then F x else 0) +
      (F x * omin x + F (phi x) * omin (phi x) + F (phi (phi x)) * omin (phi (phi x))) := by
    intro x
    have ho := omin_orbit x
    rw [hF (phi x), hF x]
    rw [← Nat.mul_add, ← Nat.mul_add, ho]
    if h : phi x = x then
      rw [if_pos h, if_pos h, Nat.mul_zero, Nat.add_zero]
    else
      rw [if_neg h, if_neg h, Nat.mul_one, Nat.zero_add]
  rw [tsum_congr hpt, tsum_add, tsum_add, tsum_add]
  have e1 : tsum (fun x => F (phi x) * omin (phi x)) = tsum (fun x => F x * omin x) :=
    tsum_phi (fun x => F x * omin x)
  have e2 : tsum (fun x => F (phi (phi x)) * omin (phi (phi x))) =
      tsum (fun x => F x * omin x) := by
    rw [tsum_phi (fun x => F (phi x) * omin (phi x))]
    exact e1
  rw [e1, e2]
  omega

variable (G : Z3FpfGroupRing)

/-- Triangles through (i,0), (j,s), (k,u). -/
def triW (x : Tup) : Nat :=
  if G.S x.1 x.2.1 x.2.2.1 = true ∧ G.S x.1 x.2.2.2.1 x.2.2.2.2 = true ∧
      G.S x.2.2.2.1 x.2.1 (x.2.2.1 - x.2.2.2.2) = true then 1 else 0

theorem fin3_sub_sub_neg : ∀ s u : Fin 3, (u - s) - -s = u := by decide

theorem triW_phi (x : Tup) : triW G (phi x) = triW G x := by
  obtain ⟨i, j, s, k, u⟩ := x
  show (if G.S j k (u - s) = true ∧ G.S j i (-s) = true ∧ G.S i k ((u - s) - -s) = true
      then 1 else 0) =
    (if G.S i j s = true ∧ G.S i k u = true ∧ G.S k j (s - u) = true then 1 else 0)
  rw [fin3_sub_sub_neg, G.sym k j, G.sym i j, fin3_phi3b, fin3_phi2b]
  apply if_congr_prop
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, h1⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h3, h1, h2⟩

/-- The `eq` field counts 462 triangle tuples. -/
theorem tsum_triW : tsum (triW G) = 462 := by
  have hinner : ∀ i j s, sumFin (fun k : Fin 33 => sumFin (fun u : Fin 3 => triW G (i, j, s, k, u))) =
      (if G.S i j s = true then (1 : Nat) else 0) := by
    intro i j s
    have hpt : ∀ k u, triW G (i, j, s, k, u) =
        (if G.S i j s = true then 1 else 0) *
          (if G.S i k u = true ∧ G.S k j (s - u) = true then 1 else 0) :=
      fun k u => if_and_mul
    rw [Z3FpfOrbitMatrix.sumFin_congr (fun k => Z3FpfOrbitMatrix.sumFin_congr (hpt k))]
    rw [Z3FpfOrbitMatrix.sumFin_congr (fun k => sumFin_mul_left _ _), sumFin_mul_left]
    have heq := G.eq i j s
    cases hS : G.S i j s
    · rw [if_neg Bool.false_ne_true, Nat.zero_mul]
    · rw [if_pos rfl, Nat.one_mul]
      have hne : ¬ (i = j ∧ s = 0) := by
        rintro ⟨rfl, rfl⟩
        rw [G.loopless i] at hS
        exact Bool.false_ne_true hS
      rw [hS, if_pos rfl, if_neg hne] at heq
      omega
  unfold tsum
  rw [Z3FpfOrbitMatrix.sumFin_congr (fun i => Z3FpfOrbitMatrix.sumFin_congr (fun j => Z3FpfOrbitMatrix.sumFin_congr (fun s => hinner i j s)))]
  rw [Z3FpfOrbitMatrix.sumFin_congr (fun i => G.deg i)]
  decide

theorem fin3_fix : ∀ s u : Fin 3, (u - s = s ∧ -s = u) ↔ u = -s := by decide

/-- The φ-fixed tuples contribute exactly `2 T`. -/
theorem tsum_fixed :
    tsum (fun x => if phi x = x then triW G x else 0) = 2 * G.triCount := by
  have hfix : ∀ i j s k u, (phi (i, j, s, k, u) = (i, j, s, k, u)) ↔
      (j = i ∧ k = j ∧ u = -s) := by
    intro i j s k u
    show ((j, k, u - s, i, -s) = (i, j, s, k, u)) ↔ _
    simp only [Prod.mk.injEq]
    rw [← fin3_fix s u]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h5⟩
    · rintro ⟨h1, h2, h3, h5⟩
      exact ⟨h1, h2, h3, (h2.trans h1).symm, h5⟩
  have hpt : ∀ i j s k u, (if phi (i, j, s, k, u) = (i, j, s, k, u) then triW G (i, j, s, k, u) else 0) =
      if j = i then (if k = j then (if u = -s then triW G (i, i, s, i, -s) else 0) else 0) else 0 := by
    intro i j s k u
    rw [if_congr_prop (hfix i j s k u)]
    if h1 : j = i then
      subst h1
      if h2 : k = j then
        subst h2
        if h3 : u = -s then
          subst h3
          rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos rfl, if_pos rfl, if_pos rfl]
        else
          rw [if_neg (fun h => h3 h.2.2), if_pos rfl, if_pos rfl, if_neg h3]
      else
        rw [if_neg (fun h => h2 h.2.1), if_pos rfl, if_neg h2]
    else
      rw [if_neg (fun h => h1 h.1), if_neg h1]
  unfold tsum
  rw [Z3FpfOrbitMatrix.sumFin_congr (fun i => Z3FpfOrbitMatrix.sumFin_congr (fun j => Z3FpfOrbitMatrix.sumFin_congr (fun s =>
    Z3FpfOrbitMatrix.sumFin_congr (fun k => Z3FpfOrbitMatrix.sumFin_congr (fun u => hpt i j s k u)))))]
  -- collapse u, then k, then j
  have hu : ∀ (i j : Fin 33) (s : Fin 3) (k : Fin 33),
      sumFin (fun u : Fin 3 => if j = i then (if k = j then
        (if u = -s then triW G (i, i, s, i, -s) else 0) else 0) else 0) =
      if j = i then (if k = j then triW G (i, i, s, i, -s) else 0) else 0 := by
    intro i j s k
    if h1 : j = i then
      if h2 : k = j then
        simp only [if_pos h1, if_pos h2]
        exact Z3FpfOrbitMatrix.sumFin_eq_single (-s) (fun _ => triW G (i, i, s, i, -s))
      else
        simp only [if_pos h1, if_neg h2]
        exact Z3FpfOrbitMatrix.zero_fun_sumFin (fun _ => rfl)
    else
      simp only [if_neg h1]
      exact Z3FpfOrbitMatrix.zero_fun_sumFin (fun _ => rfl)
  rw [Z3FpfOrbitMatrix.sumFin_congr (fun i => Z3FpfOrbitMatrix.sumFin_congr (fun j => Z3FpfOrbitMatrix.sumFin_congr (fun s =>
    Z3FpfOrbitMatrix.sumFin_congr (fun k => hu i j s k))))]
  have hk : ∀ (i j : Fin 33) (s : Fin 3),
      sumFin (fun k : Fin 33 => if j = i then (if k = j then triW G (i, i, s, i, -s) else 0) else 0) =
      if j = i then triW G (i, i, s, i, -s) else 0 := by
    intro i j s
    if h1 : j = i then
      simp only [if_pos h1]
      exact Z3FpfOrbitMatrix.sumFin_eq_single j (fun _ => triW G (i, i, s, i, -s))
    else
      simp only [if_neg h1]
      exact Z3FpfOrbitMatrix.zero_fun_sumFin (fun _ => rfl)
  rw [Z3FpfOrbitMatrix.sumFin_congr (fun i => Z3FpfOrbitMatrix.sumFin_congr (fun j => Z3FpfOrbitMatrix.sumFin_congr (fun s => hk i j s)))]
  have hj : ∀ i : Fin 33,
      sumFin (fun j : Fin 33 => sumFin (fun s : Fin 3 => if j = i then triW G (i, i, s, i, -s) else 0)) =
      sumFin (fun s : Fin 3 => triW G (i, i, s, i, -s)) := by
    intro i
    rw [sumFin_swap_rect]
    apply Z3FpfOrbitMatrix.sumFin_congr
    intro s
    exact Z3FpfOrbitMatrix.sumFin_eq_single i (fun _ => triW G (i, i, s, i, -s))
  rw [Z3FpfOrbitMatrix.sumFin_congr hj]
  have hs : ∀ i : Fin 33, sumFin (fun s : Fin 3 => triW G (i, i, s, i, -s)) =
      2 * (if G.S i i 1 = true then 1 else 0) := by
    intro i
    rw [sumFin_fin3]
    unfold triW
    dsimp only
    have n0 : (-0 : Fin 3) = 0 := by decide
    have n1 : (-1 : Fin 3) = 2 := by decide
    have n2 : (-2 : Fin 3) = 1 := by decide
    have m0 : (0 - 0 : Fin 3) = 0 := by decide
    have m1 : (1 - 2 : Fin 3) = 2 := by decide
    have m2 : (2 - 1 : Fin 3) = 1 := by decide
    simp only [n0, n1, n2, m0, m1, m2]
    rw [G.loopless i, ← G.diag i]
    cases G.S i i 1
    · rfl
    · rfl
  rw [Z3FpfOrbitMatrix.sumFin_congr hs, sumFin_mul_left]
  rfl

theorem triCount_mod3 : G.triCount % 3 = 0 := by
  have h := tsum_orbit (triW G) (triW_phi G)
  have h1 : tsum (triW G) = 462 := tsum_triW G
  have h2 : tsum (fun x => if phi x = x then triW G x else 0) = 2 * G.triCount :=
    tsum_fixed G
  generalize tsum (triW G) = a at h h1
  generalize tsum (fun x => if phi x = x then triW G x else 0) = b at h h2
  generalize tsum (fun x => triW G x * omin x) = c at h
  generalize G.triCount = t at h2 ⊢
  omega

end mod3

/-- Trace dichotomy on the group-ring frame: T ∈ {6, 27}. -/
theorem triCount_dichotomy (G : Z3FpfGroupRing) : G.triCount = 6 ∨ G.triCount = 27 := by
  have h7 := triCount_mod7 G
  have h3 := triCount_mod3 G
  have hle := triCount_le G
  omega

end Z3FpfGroupRing

/-- Trace dichotomy at the graph level: a fixed-point-free order-3 automorphism
    of a Conway adjacency matrix has 18 or 81 automorphism edges. -/
theorem conway_z3_fpf_trace_dichotomy (A : Matrix99 Nat) (g : Fin 99 → Fin 99)
    (hA : ConwayAdj A) (hg : IsZ3FpfAutomorphism A g) :
    sumFin (fun x : Fin 99 => if A x (g x) = 1 then (1 : Nat) else 0) = 18 ∨
    sumFin (fun x : Fin 99 => if A x (g x) = 1 then (1 : Nat) else 0) = 81 := by
  have hc := conway_z3_fpf_triangle_edge_count A hA g hg
  have hd := Z3FpfGroupRing.triCount_dichotomy (fpfGroupRing A hA g hg)
  unfold Z3FpfGroupRing.triCount at hd
  omega

#print axioms Z3FpfGroupRing.triCount_mod7
#print axioms Z3FpfGroupRing.triCount_mod3
#print axioms Z3FpfGroupRing.triCount_dichotomy
#print axioms conway_z3_fpf_trace_dichotomy

end Matrix99
