/-
  Conway/Z2BlockLaw.lean

  The block law at the lines through the root (docs/hz2_paths/23_kempty_vertex.md §2).

  Block labelling: the root a = `rootV`, its neighbours `nbrV b` (b ∈ 0..13, matching edges
  e = {2e, 2e+1}), the far vertices `farV y` (y = a non-matching pair of points).  For the edge i
  the line is L₀ = {a, 2i, 2i+1}; its N-groups are the 12 points off edge i and the far vertices
  {2i, z}, {2i+1, z}.  For a far vertex y with one point on edge i, `ot i y` is the edge of its
  other point.

  * `BlockClosed X i T` (T a set of edges): every X-edge between far vertices meeting edge i
    stays inside or outside P_T = the points of T.  These X-edges are μ_{2i}, μ_{2i+1} and ν̃_{2i},
    so this says that T is a union of blocks.
  * `bl1` (BL1, k-general): `BlockClosed X i T` iff the indicator `gT i T` of
    Γ_T = P_T ∪ {2i, P_T} ∪ {2i+1, P_T} is closed under the adjacency of N(L₀).
  * `blockLaw` (LL3 at L₀, k = 14 through `LineLaw.lineLaw`): for v avoiding edge i,
    |v ∩ P_T| + |N(v) ∩ ({2i, P_T} ∪ {2i+1, P_T})| = |T|.
  * `bl2` (BL2, k-general): for s ≠ i, {s} is a block (`BlockClosed X i (single s)`) iff the
    edge-pair {i, s} is kind 2.  Proved at edge 0 (`bl2_0_mp`, `bl2_0_mpr`) and moved to edge i
    by `swapE i` (`blockClosed_pull`).

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line at
  the end of the file is a subset of [propext, Quot.sound]; the docstrings record the printed
  sets.  Nothing here refutes a residual or proves hZ2.
-/
import Conway.LineLaw
import Conway.Z2Q0Deg3

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_le sumFin_eq_zero_of
  sumFin_mul_sum)

namespace Z2BlockLaw
open Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge Z2Q0Deg3

/-! ## Edges, blocks and their indicators -/

/-- The even point 2e of edge e. -/
def p0 (e : Fin 7) : Fin 14 := ⟨2 * e.val, by omega⟩

/-- The odd point 2e+1 of edge e. -/
def p1 (e : Fin 7) : Fin 14 := ⟨2 * e.val + 1, by omega⟩

/-- The number of points of edge e in the far vertex y (0 or 1). -/
def onI (e : Fin 7) (y : Fin 84) : Nat := pin (p0 e).val y + pin (p1 e).val y

/-- The edges of the two points of y. -/
def ea (y : Fin 84) : Fin 7 := half (np1 y)
def eb (y : Fin 84) : Fin 7 := half (np2 y)

/-- For y meeting edge i: the edge of the other point of y. -/
def ot (i : Fin 7) (y : Fin 84) : Fin 7 := if ea y = i then eb y else ea y

/-- `tb T e = [e ∈ T]`. -/
def tb (T : Fin 7 → Bool) (e : Fin 7) : Nat := if T e = true then 1 else 0

/-- |T|. -/
def cardT (T : Fin 7 → Bool) : Nat := sumFin (tb T)

/-- |v ∩ P_T|. -/
def tcv (T : Fin 7 → Bool) (v : Fin 84) : Nat := tb T (ea v) + tb T (eb v)

/-- T is a union of blocks at edge i: every X-edge between far vertices meeting edge i joins
    two vertices whose other points both lie in P_T or both lie outside it. -/
def BlockClosed (X : Matrix 84 84) (i : Fin 7) (T : Fin 7 → Bool) : Prop :=
  ∀ y z : Fin 84, onI i y = 1 → onI i z = 1 → X y z = 1 → T (ot i y) = T (ot i z)

/-- The one-edge set {s}. -/
def single (s : Fin 7) (e : Fin 7) : Bool := decide (e = s)

/-- The indicator of Γ_T = P_T ∪ {2i, P_T} ∪ {2i+1, P_T} on the 99 vertices. -/
def gT (i : Fin 7) (T : Fin 7 → Bool) (x : Fin 99) : Nat :=
  if x.val = 0 then 0
  else if h : x.val ≤ 14 then tb T (half ⟨x.val - 1, by omega⟩)
  else onI i ⟨x.val - 15, by have := x.isLt; omega⟩ *
    tb T (ot i ⟨x.val - 15, by have := x.isLt; omega⟩)

/-! ## Kernel checks -/

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem onI_le : ∀ (i : Fin 7) (y : Fin 84), onI i y ≤ 1 := by decide +kernel

/-- For y meeting edge i, `ot i y` is the only other edge met by y.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ot_data : ∀ (i : Fin 7) (y : Fin 84), onI i y = 1 →
    ot i y ≠ i ∧ onI (ot i y) y = 1 ∧ ∀ e : Fin 7, onI e y = 1 → e ≠ i → e = ot i y := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem onI_flip : ∀ (e : Fin 7) (y : Fin 84), onI e (flip84 y) = onI e y := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ot_flip : ∀ (i : Fin 7) (y : Fin 84), onI i y = 1 → ot i (flip84 y) = ot i y := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem pin_np : ∀ (b : Fin 14) (y : Fin 84),
    pin b.val y = (if b = np1 y then 1 else 0) + (if b = np2 y then 1 else 0) := by decide +kernel

/-- The neighbour of the point b in N(L₀) meeting edge i is {2i or 2i+1, b}.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem nbr_ot : ∀ (i : Fin 7) (b : Fin 14) (y : Fin 84), pin b.val y = 1 → onI i y = 1 →
    half b ≠ i → ot i y = half b := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem half_cnt : ∀ e : Fin 7,
    sumFin (fun b : Fin 14 => if e = half b then 1 else 0) = 2 := by decide +kernel

/-- Four far vertices meet edge i and edge e ≠ i.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ot_cnt : ∀ i e : Fin 7,
    sumFin (fun y : Fin 84 => onI i y * (if e = ot i y then 1 else 0)) =
      if e = i then 0 else 4 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem half_tw : ∀ b : Fin 14, half (tw14 b) = half b := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tw_p0 : ∀ e : Fin 7, tw14 (p0 e) = p1 e := by decide +kernel

/-- The neighbours of the root in L₀ and in N(L₀).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem nbr_data : ∀ (i : Fin 7) (b : Fin 14),
    (1 - (LineLaw.ind rootV (nbrV b) + LineLaw.ind (nbrV (p0 i)) (nbrV b) +
        LineLaw.ind (nbrV (p1 i)) (nbrV b))) * 1 +
      (1 - (LineLaw.ind rootV (nbrV b) + LineLaw.ind (nbrV (p0 i)) (nbrV b) +
        LineLaw.ind (nbrV (p1 i)) (nbrV b))) * (if p0 i = tw14 b then 1 else 0) +
      (1 - (LineLaw.ind rootV (nbrV b) + LineLaw.ind (nbrV (p0 i)) (nbrV b) +
        LineLaw.ind (nbrV (p1 i)) (nbrV b))) * (if p1 i = tw14 b then 1 else 0) =
    if half b = i then 0 else 1 := by decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem etr_fst : ∀ x y : Fin 7, etr x y x = y := by decide +kernel

/-- `swapE i` is the point map of the edge transposition 0 ↔ i.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem swap_p : ∀ (i e : Fin 7), swapE i (p0 e) = p0 (etr 0 i e) ∧
    swapE i (p1 e) = p1 (etr 0 i e) := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem rho_invol : ∀ (i : Fin 7) (y : Fin 84), rhoP (swapE i) (rhoP (swapE i) y) = y := by
  decide +kernel

/-- `swapE i` sends the two orbits over c ∋ i to mates over `swb i c`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem swap_back : ∀ i : Fin 7, ∀ c : Fin 21, inB i c = true →
    bs (orb (rhoP (swapE i) (rep (lo c)))) = swb i c ∧
      orb (rhoP (swapE i) (rep (hi c))) = mt (orb (rhoP (swapE i) (rep (lo c)))) := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem bidx_data : ∀ i s : Fin 7, s ≠ i → inB i (bidx i s) = true ∧ oth i (bidx i s) = s := by
  decide +kernel

/-- Facts at edge 0 for y = {0, u}: the twin pair {0, u'} and {1, u} lie over the same edge.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem e0_data : ∀ y : Fin 84, pin 0 y = 1 →
    onI 0 y = 1 ∧ pin 1 y = 0 ∧ bs (orb y) = bidx 0 (ot 0 y) ∧
      pin 0 (twinPair y) = 1 ∧ ot 0 (twinPair y) = ot 0 y ∧
      pin 1 (flip84 (twinPair y)) = 1 ∧ ot 0 (flip84 (twinPair y)) = ot 0 y := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem same0_data : ∀ y z : Fin 84, pin 0 y = 1 → pin 0 z = 1 → ot 0 z = ot 0 y →
    z = y ∨ z = twinPair y := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem same1_data : ∀ y z : Fin 84, pin 0 y = 1 → pin 1 z = 1 → ot 0 z = ot 0 y →
    z = flip84 y ∨ z = flip84 (twinPair y) := by decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem flip1_data : ∀ y : Fin 84, pin 1 y = 1 → pin 0 (flip84 y) = 1 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem rep0_data : ∀ s : Fin 7, s ≠ 0 → pin 0 (rep (lo (bidx 0 s))) = 1 ∧
    ot 0 (rep (lo (bidx 0 s))) = s ∧ twinPair (rep (lo (bidx 0 s))) = rep (hi (bidx 0 s)) := by
  decide +kernel

/-! ## Helpers -/

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem onI0 (y : Fin 84) : onI 0 y = pin 0 y + pin 1 y := rfl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sumI {n : Nat} (a : Fin n) (f : Fin n → Nat) :
    sumFin (fun k => (if k = a then 1 else 0) * f k) = f a :=
  (sumFin_congr (fun k => ind_mul (k = a) (f k))).trans (sumFin_eq_single a f)

/-- PROVED (choice-free), no axioms. -/
theorem tb_le (T : Fin 7 → Bool) (e : Fin 7) : tb T e ≤ 1 := by
  unfold tb
  cases T e
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

/-- PROVED (choice-free), no axioms. -/
theorem tb_false {T : Fin 7 → Bool} {e : Fin 7} (h : T e = false) : tb T e = 0 := by
  unfold tb
  rw [h]
  rfl

/-- PROVED (choice-free), no axioms. -/
theorem tb_inj {T : Fin 7 → Bool} {a b : Fin 7} (h : tb T a = tb T b) : T a = T b := by
  unfold tb at h
  cases ha : T a <;> cases hb : T b
  · rfl
  · rw [ha, hb] at h; exact absurd h (by decide)
  · rw [ha, hb] at h; exact absurd h (by decide)
  · rfl

/-- PROVED (choice-free), no axioms. -/
theorem single_etr (x y s e : Fin 7) : single s (etr x y e) = single (etr x y s) e := by
  unfold single
  if h : e = etr x y s then
    rw [decide_eq_true (show etr x y e = s by rw [h, etr_invol]), decide_eq_true h]
  else
    rw [decide_eq_false h, decide_eq_false (fun h' => h (by rw [← h', etr_invol]))]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem blockClosed_congr {X : Matrix 84 84} {i : Fin 7} {T T' : Fin 7 → Bool}
    (h : ∀ e, T e = T' e) (hB : BlockClosed X i T) : BlockClosed X i T' :=
  fun y z hy hz hyz => by rw [← h, ← h]; exact hB y z hy hz hyz

/-! ## The line L₀ = {a, 2i, 2i+1} in the block labelling -/

/-- Sums over the 99 vertices split along the block labelling.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum99 (f : Fin 99 → Nat) :
    sumFin f = f rootV + sumFin (fun b => f (nbrV b)) + sumFin (fun y => f (farV y)) := by
  rw [sumFin_eq_foldl f, sumFin_eq_foldl (fun b => f (nbrV b)),
    sumFin_eq_foldl (fun y => f (farV y))]
  exact sum99_split f

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem gT_root (i : Fin 7) (T : Fin 7 → Bool) : gT i T rootV = 0 := by
  unfold gT
  rw [if_pos rootV_val]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem gT_nbr (i : Fin 7) (T : Fin 7 → Bool) (b : Fin 14) : gT i T (nbrV b) = tb T (half b) := by
  unfold gT
  rw [if_neg (nbrV_ne_zero_val b), dif_pos (nbrV_val_le b)]
  have e : ∀ h, (⟨(nbrV b).val - 1, h⟩ : Fin 14) = b :=
    fun _ => Fin.ext (by show (nbrV b).val - 1 = b.val; rw [nbrV_val]; omega)
  rw [e]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem gT_far (i : Fin 7) (T : Fin 7 → Bool) (y : Fin 84) :
    gT i T (farV y) = onI i y * tb T (ot i y) := by
  unfold gT
  rw [if_neg (farV_ne_zero_val y), dif_neg (farV_val_gt y)]
  have e : ∀ h, (⟨(farV y).val - 15, h⟩ : Fin 84) = y :=
    fun _ => Fin.ext (by show (farV y).val - 15 = y.val; rw [farV_val]; omega)
  rw [e]

section line
variable {X : Matrix 84 84}

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem inN_root (i : Fin 7) :
    LineLaw.inN (block_A X) rootV (nbrV (p0 i)) (nbrV (p1 i)) rootV = 0 := by
  unfold LineLaw.inN LineLaw.nb LineLaw.inL
  rw [LineLaw.ind_self, LineLaw.ind_ne (rootV_ne_nbrV _), LineLaw.ind_ne (rootV_ne_nbrV _)]
  simp only [Nat.add_zero, Nat.sub_self, Nat.zero_mul]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem inN_nbr (i : Fin 7) (b : Fin 14) :
    LineLaw.inN (block_A X) rootV (nbrV (p0 i)) (nbrV (p1 i)) (nbrV b) =
      if half b = i then 0 else 1 := by
  unfold LineLaw.inN LineLaw.nb LineLaw.inL
  rw [eval_nr, eval_nn, eval_nn, M_eq_twin, M_eq_twin]
  exact nbr_data i b

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem inN_far (i : Fin 7) (y : Fin 84) :
    LineLaw.inN (block_A X) rootV (nbrV (p0 i)) (nbrV (p1 i)) (farV y) = onI i y := by
  unfold LineLaw.inN LineLaw.nb LineLaw.inL
  rw [LineLaw.ind_ne (fun e => rootV_ne_farV y e.symm),
    LineLaw.ind_ne (fun e => nbrV_ne_farV (p0 i) y e.symm),
    LineLaw.ind_ne (fun e => nbrV_ne_farV (p1 i) y e.symm), eval_fr, eval_fn, eval_fn,
    B_val_eq, B_val_eq]
  simp only [Nat.add_zero, Nat.sub_zero, Nat.one_mul, Nat.zero_add]
  rfl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem inW_far (i : Fin 7) (v : Fin 84) (hv : onI i v = 0) :
    LineLaw.inW (block_A X) rootV (nbrV (p0 i)) (nbrV (p1 i)) (farV v) = 1 := by
  unfold LineLaw.inW
  rw [inN_far, hv]
  unfold LineLaw.inL
  rw [LineLaw.ind_ne (fun e => rootV_ne_farV v e.symm),
    LineLaw.ind_ne (fun e => nbrV_ne_farV (p0 i) v e.symm),
    LineLaw.ind_ne (fun e => nbrV_ne_farV (p1 i) v e.symm)]

/-- L₀ is a line: a, 2i, 2i+1 are pairwise adjacent.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem line_qr (i : Fin 7) : block_A X (nbrV (p0 i)) (nbrV (p1 i)) = 1 := by
  rw [eval_nn, M_eq_twin, if_pos (tw_p0 i).symm]

/-- Γ_T ⊆ N(L₀) when i ∉ T.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem gT_sub {i : Fin 7} {T : Fin 7 → Bool} (hTi : T i = false) (x : Fin 99) :
    gT i T x ≤ LineLaw.inN (block_A X) rootV (nbrV (p0 i)) (nbrV (p1 i)) x := by
  rcases fin99_cases x with h | ⟨b, h⟩ | ⟨y, h⟩ <;> subst h
  · rw [gT_root]; exact Nat.zero_le _
  · rw [gT_nbr, inN_nbr]
    if h : half b = i then
      rw [if_pos h, h, tb_false hTi]; exact Nat.le_refl 0
    else
      rw [if_neg h]; exact tb_le T _
  · rw [gT_far, inN_far]
    have := Nat.mul_le_mul_left (onI i y) (tb_le T (ot i y))
    rwa [Nat.mul_one] at this

/-- BL1 (k-general): T is a union of blocks iff Γ_T is closed in N(L₀).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bl1 {i : Fin 7} {T : Fin 7 → Bool} :
    BlockClosed X i T ↔ ∀ x y : Fin 99,
      LineLaw.inN (block_A X) rootV (nbrV (p0 i)) (nbrV (p1 i)) x = 1 →
      LineLaw.inN (block_A X) rootV (nbrV (p0 i)) (nbrV (p1 i)) y = 1 →
      block_A X x y = 1 → gT i T x = gT i T y := by
  constructor
  · intro hB x y hx hy hxy
    rcases fin99_cases x with h | ⟨b, h⟩ | ⟨u, h⟩ <;> subst h <;>
      rcases fin99_cases y with h | ⟨c, h⟩ | ⟨w, h⟩ <;> subst h
    · exact absurd ((inN_root i).symm.trans hx) (by decide)
    · exact absurd ((inN_root i).symm.trans hx) (by decide)
    · exact absurd ((inN_root i).symm.trans hx) (by decide)
    · exact absurd ((inN_root i).symm.trans hy) (by decide)
    · rw [eval_nn, M_eq_twin] at hxy
      rw [gT_nbr, gT_nbr]
      if h : c = tw14 b then
        rw [h, half_tw]
      else
        rw [if_neg h] at hxy; exact absurd hxy (by decide)
    · rw [eval_nf, B_val_eq] at hxy
      rw [inN_nbr] at hx
      rw [inN_far] at hy
      have hb : half b ≠ i := fun e => by rw [if_pos e] at hx; exact absurd hx (by decide)
      rw [gT_nbr, gT_far, hy, Nat.one_mul, nbr_ot i b w hxy hy hb]
    · exact absurd ((inN_root i).symm.trans hy) (by decide)
    · rw [eval_fn, B_val_eq] at hxy
      rw [inN_nbr] at hy
      rw [inN_far] at hx
      have hb : half c ≠ i := fun e => by rw [if_pos e] at hy; exact absurd hy (by decide)
      rw [gT_nbr, gT_far, hx, Nat.one_mul, nbr_ot i c u hxy hx hb]
    · rw [eval_ff] at hxy
      rw [inN_far] at hx hy
      rw [gT_far, gT_far, hx, hy]
      unfold tb
      rw [hB u w hx hy hxy]
  · intro hcl y z hy hz hyz
    have h := hcl (farV y) (farV z) (by rw [inN_far]; exact hy) (by rw [inN_far]; exact hz)
      (by rw [eval_ff]; exact hyz)
    rw [gT_far, gT_far, hy, hz, Nat.one_mul, Nat.one_mul] at h
    exact tb_inj h

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_half (T : Fin 7 → Bool) :
    sumFin (fun b : Fin 14 => tb T (half b)) = 2 * cardT T := by
  have e1 : ∀ b : Fin 14,
      tb T (half b) = sumFin (fun e => (if e = half b then 1 else 0) * tb T e) :=
    fun b => (sumI (half b) (tb T)).symm
  rw [sumFin_congr e1, sumFin_swap_rect]
  have e2 : ∀ e : Fin 7,
      sumFin (fun b : Fin 14 => (if e = half b then 1 else 0) * tb T e) = 2 * tb T e := by
    intro e
    rw [sumFin_mul_right, half_cnt e]
  rw [sumFin_congr e2, sumFin_mul_left]
  rfl

/-- |{2i, P_T} ∪ {2i+1, P_T}| = 4 |T| when i ∉ T.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_far {i : Fin 7} {T : Fin 7 → Bool} (hTi : T i = false) :
    sumFin (fun y => onI i y * tb T (ot i y)) = 4 * cardT T := by
  have e1 : ∀ y, onI i y * tb T (ot i y) =
      sumFin (fun e => onI i y * (if e = ot i y then 1 else 0) * tb T e) := by
    intro y
    have h := sumI (ot i y) (tb T)
    rw [← h, ← sumFin_mul_left]
    exact sumFin_congr (fun e => (Nat.mul_assoc _ _ _).symm)
  rw [sumFin_congr e1, sumFin_swap_rect]
  have e2 : ∀ e : Fin 7,
      sumFin (fun y => onI i y * (if e = ot i y then 1 else 0) * tb T e) = 4 * tb T e := by
    intro e
    rw [sumFin_mul_right, ot_cnt i e]
    if h : e = i then
      rw [if_pos h, h, tb_false hTi]
    else
      rw [if_neg h, Nat.mul_comm]
  rw [sumFin_congr e2, sumFin_mul_left]
  rfl

/-- The block law (LL3 at L₀, k = 14): for a union of blocks T at edge i and v avoiding edge i,
    |v ∩ P_T| + |N(v) ∩ ({2i, P_T} ∪ {2i+1, P_T})| = |T|.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem blockLaw (hX : ConwayAdj (block_A X)) {i : Fin 7} {T : Fin 7 → Bool}
    (hTi : T i = false) (hB : BlockClosed X i T) (v : Fin 84) (hv : onI i v = 0) :
    tcv T v + sumFin (fun y => onI i y * tb T (ot i y) * X v y) = cardT T := by
  have hL := LineLaw.lineLaw hX (eval_rn X (p0 i)) (eval_rn X (p1 i)) (line_qr i) (gT i T)
    (gT_sub hTi) ((bl1 (X := X) (i := i) (T := T)).mp hB) (farV v) (inW_far i v hv)
  have h1 : sumFin (fun y => gT i T y * block_A X (farV v) y) =
      tcv T v + sumFin (fun y => onI i y * tb T (ot i y) * X v y) := by
    refine (sum99 _).trans ?_
    show gT i T rootV * block_A X (farV v) rootV +
        sumFin (fun b => gT i T (nbrV b) * block_A X (farV v) (nbrV b)) +
        sumFin (fun y => gT i T (farV y) * block_A X (farV v) (farV y)) = _
    have s1 : sumFin (fun b => gT i T (nbrV b) * block_A X (farV v) (nbrV b)) = tcv T v := by
      have e : ∀ b, gT i T (nbrV b) * block_A X (farV v) (nbrV b) =
          (if b = np1 v then 1 else 0) * tb T (half b) +
            (if b = np2 v then 1 else 0) * tb T (half b) := by
        intro b
        rw [gT_nbr, eval_fn, B_val_eq]
        show tb T (half b) * pin b.val v = _
        rw [pin_np, Nat.mul_add, Nat.mul_comm (tb T (half b)),
          Nat.mul_comm (tb T (half b))]
      rw [sumFin_congr e, sumFin_add, sumI, sumI]
      rfl
    have s2 : sumFin (fun y => gT i T (farV y) * block_A X (farV v) (farV y)) =
        sumFin (fun y => onI i y * tb T (ot i y) * X v y) :=
      sumFin_congr (fun y => by rw [gT_far, eval_ff])
    rw [gT_root, s1, s2, Nat.zero_mul, Nat.zero_add]
  have h2 : sumFin (gT i T) = 6 * cardT T := by
    rw [sum99]
    have s1 : sumFin (fun b => gT i T (nbrV b)) = 2 * cardT T := by
      rw [sumFin_congr (fun b => gT_nbr i T b)]
      exact sum_half T
    have s2 : sumFin (fun y => gT i T (farV y)) = 4 * cardT T := by
      rw [sumFin_congr (fun y => gT_far i T y)]
      exact sum_far hTi
    rw [gT_root, s1, s2]
    omega
  rw [h1, h2] at hL
  omega

end line

/-! ## Relabelling by an edge permutation -/

section pull
variable (π : Fin 14 → Fin 14) (hinj : ∀ a b, π a = π b → a = b)
  (htw : ∀ a, π (tw14 a) = tw14 (π a)) (σ σ' : Fin 7 → Fin 7) (hσ : ∀ e, σ (σ' e) = e)
  (hπ : ∀ e, π (p0 e) = p0 (σ e) ∧ π (p1 e) = p1 (σ e))

include hinj htw hπ in
/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem onI_pull (e : Fin 7) (y : Fin 84) : onI (σ e) (rhoP π y) = onI e y := by
  unfold onI pin
  rw [← (hπ e).1, ← (hπ e).2, ← B_val_eq, ← B_val_eq, B_rho π hinj htw, B_rho π hinj htw,
    B_val_eq, B_val_eq]

include hinj htw hσ hπ in
/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ot_pull {i : Fin 7} {y : Fin 84} (hy : onI i y = 1) :
    ot (σ i) (rhoP π y) = σ (ot i y) := by
  have h1 : onI (σ i) (rhoP π y) = 1 := (onI_pull π hinj htw σ hπ i y).trans hy
  obtain ⟨n1, o1, _⟩ := ot_data (σ i) (rhoP π y) h1
  have ha : onI (σ' (ot (σ i) (rhoP π y))) y = 1 := by
    rw [← onI_pull π hinj htw σ hπ (σ' (ot (σ i) (rhoP π y))) y, hσ]
    exact o1
  have hb : σ' (ot (σ i) (rhoP π y)) ≠ i := fun e =>
    n1 (by rw [← hσ (ot (σ i) (rhoP π y)), e])
  obtain ⟨_, _, u⟩ := ot_data i y hy
  have h := u _ ha hb
  rw [← h, hσ]

include hinj htw hσ hπ in
/-- Unions of blocks move along a matching-preserving relabelling.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem blockClosed_pull {X : Matrix 84 84} {i : Fin 7} {T : Fin 7 → Bool}
    (hB : BlockClosed X (σ i) T) : BlockClosed (pullX X (rhoP π)) i (fun e => T (σ e)) := by
  intro y z hy hz hyz
  have h := hB (rhoP π y) (rhoP π z) ((onI_pull π hinj htw σ hπ i y).trans hy)
    ((onI_pull π hinj htw σ hπ i z).trans hz) hyz
  rw [ot_pull π hinj htw σ σ' hσ hπ hy, ot_pull π hinj htw σ σ' hσ hπ hz] at h
  exact h

end pull

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pull_pull (X : Matrix 84 84) (i : Fin 7) :
    pullX (pullX X (rhoP (swapE i))) (rhoP (swapE i)) = X :=
  funext (fun y => funext (fun z => by
    show X (rhoP (swapE i) (rhoP (swapE i) y)) (rhoP (swapE i) (rhoP (swapE i) z)) = X y z
    rw [rho_invol, rho_invol]))

/-! ## BL2: singleton blocks are kind-2 pairs -/

section bl2
variable {X : Matrix 84 84}

/-- A kind-2 edge-pair over y = {0, u} makes y adjacent to {0, u'} and {1, u}.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pairAt_of_K2 (hC : FlipConway X) {j : Fin 84} (hj : pin 0 j = 1)
    (hk : K2 X (bs (orb j))) : PairAt X j (twinPair j) := by
  obtain ⟨_, hcase⟩ := k2_data j hj
  have hq : Q X (lo (bs (orb j))) (hi (bs (orb j))) = 2 := hk
  unfold Q at hq
  have x1 := X_le_one hC.1 (rep (lo (bs (orb j)))) (rep (hi (bs (orb j))))
  have x2 := X_le_one hC.1 (rep (lo (bs (orb j)))) (flip84 (rep (hi (bs (orb j)))))
  have e1 : X (rep (lo (bs (orb j)))) (rep (hi (bs (orb j)))) = 1 := by omega
  have e2 : X (rep (lo (bs (orb j)))) (flip84 (rep (hi (bs (orb j))))) = 1 := by omega
  rcases hcase with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b] at e1 e2
    exact ⟨e1, e2⟩
  · rw [a, b] at e1 e2
    refine ⟨by rw [X_symm hC.1]; exact e1, ?_⟩
    rw [← hC.2 j (flip84 (twinPair j)), flip84_invol, X_symm hC.1]
    exact e2

/-- With {0, s} of kind 2, an N(L₀)-neighbour of y = {0, u}, u ∈ edge s, lies over edge s.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem over0 (hC : FlipConway X) {s : Fin 7} (hk : K2 X (bidx 0 s)) {y z : Fin 84}
    (hy0 : pin 0 y = 1) (hys : ot 0 y = s) (hz : onI 0 z = 1) (hyz : X y z = 1) :
    ot 0 z = s := by
  obtain ⟨_, hy1, hbs, t0, tot, t1, tot1⟩ := e0_data y hy0
  rw [hys] at hbs
  have hP := pairAt_of_K2 hC hy0 (by rw [hbs]; exact hk)
  have hpz := part_data z
  rw [onI0] at hz
  rcases LineLaw.le_one_cases (show pin 0 z ≤ 1 by omega) with h0 | h0
  · have h1 : pin 1 z = 1 := by omega
    have h : sumFin (fun k => pin 1 k * X y k) + pin 1 y + pin 0 y = 2 := inc hC.1 1 y
    rw [hy0, hy1] at h
    have hs1 : sumFin (fun k => pin 1 k * X y k) = 1 := by omega
    have e : pin 1 z * X y z = if z = flip84 (twinPair y) then 1 else 0 :=
      single_of_sum (f := fun k => pin 1 k * X y k) hs1
        (show pin 1 (flip84 (twinPair y)) * X y (flip84 (twinPair y)) = 1 by rw [t1, hP.2]) z
    rw [h1, hyz] at e
    if hzt : z = flip84 (twinPair y) then
      rw [hzt, tot1, hys]
    else
      rw [if_neg hzt] at e; exact absurd e (by decide)
  · have h : sumFin (fun k => pin 0 k * X y k) + pin 0 y + pin 1 y = 2 := inc hC.1 0 y
    rw [hy0, hy1] at h
    have hs1 : sumFin (fun k => pin 0 k * X y k) = 1 := by omega
    have e : pin 0 z * X y z = if z = twinPair y then 1 else 0 :=
      single_of_sum (f := fun k => pin 0 k * X y k) hs1
        (show pin 0 (twinPair y) * X y (twinPair y) = 1 by rw [t0, hP.1]) z
    rw [h0, hyz] at e
    if hzt : z = twinPair y then
      rw [hzt, tot, hys]
    else
      rw [if_neg hzt] at e; exact absurd e (by decide)

/-- BL2 (⇐) at edge 0: a kind-2 pair {0, s} makes {s} a block.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bl2_0_mpr (hC : FlipConway X) {s : Fin 7} (hk : K2 X (bidx 0 s)) :
    BlockClosed X 0 (single s) := by
  have key : ∀ y z, onI 0 y = 1 → ot 0 y = s → onI 0 z = 1 → X y z = 1 → ot 0 z = s := by
    intro y z hy hys hz hyz
    have hpy := part_data y
    have hy' := hy
    rw [onI0] at hy'
    rcases LineLaw.le_one_cases (show pin 0 y ≤ 1 by omega) with h0 | h0
    · have h1 : pin 1 y = 1 := by omega
      have hfy : ot 0 (flip84 y) = s := by rw [ot_flip 0 y hy]; exact hys
      have hfz : onI 0 (flip84 z) = 1 := by rw [onI_flip]; exact hz
      have hfyz : X (flip84 y) (flip84 z) = 1 := by rw [hC.2]; exact hyz
      have r := over0 hC hk (flip1_data y h1) hfy hfz hfyz
      rwa [ot_flip 0 z hz] at r
    · exact over0 hC hk h0 hys hz hyz
  intro y z hy hz hyz
  unfold single
  if h1 : ot 0 y = s then
    rw [decide_eq_true h1, decide_eq_true (key y z hy h1 hz hyz)]
  else if h2 : ot 0 z = s then
    exact absurd (key z y hz h2 hy (by rw [X_symm hC.1]; exact hyz)) h1
  else
    rw [decide_eq_false h1, decide_eq_false h2]

/-- If {s} is a block at edge 0, y = {0, u} (u ∈ edge s) is adjacent to {0, u'} and {1, u}.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pair_of_closed (hC : FlipConway X) {s : Fin 7} (hB : BlockClosed X 0 (single s))
    {y : Fin 84} (hy0 : pin 0 y = 1) (hys : ot 0 y = s) : PairAt X y (twinPair y) := by
  obtain ⟨hyI, hy1, _, _, _, _, _⟩ := e0_data y hy0
  have hdiag : X y y = 0 := by
    have h := hC.1.1 (farV y)
    rwa [eval_ff] at h
  have hself := X_self_flip hC.1 hC.2 y
  have cl : ∀ k, onI 0 k = 1 → X y k = 1 → ot 0 k = s := by
    intro k hk hyk
    have h := hB y k hyI hk hyk
    unfold single at h
    rw [decide_eq_true hys] at h
    exact of_decide_eq_true h.symm
  constructor
  · have h : sumFin (fun k => pin 0 k * X y k) + pin 0 y + pin 1 y = 2 := inc hC.1 0 y
    rw [hy0, hy1] at h
    have hb : ∀ k, pin 0 k * X y k ≤ (if k = twinPair y then 1 else 0) * X y k := by
      intro k
      have hp := part_data k
      rcases LineLaw.le_one_cases (show pin 0 k ≤ 1 by omega) with a | a
      · rw [a, Nat.zero_mul]; exact Nat.zero_le _
      · rcases LineLaw.le_one_cases (X_le_one hC.1 y k) with b | b
        · rw [b, Nat.mul_zero, Nat.mul_zero]; exact Nat.le_refl 0
        · have hk1 : onI 0 k = 1 := by rw [onI0]; omega
          have hks := cl k hk1 b
          rcases same0_data y k hy0 a (by rw [hks, hys]) with e | e
          · rw [e, hdiag] at b; exact absurd b (by decide)
          · rw [if_pos e, a, b]; exact Nat.le_refl 1
    have hs := sumFin_le hb
    have hs2 : sumFin (fun k => (if k = twinPair y then 1 else 0) * X y k) = X y (twinPair y) :=
      sum_ind _ _
    have := X_le_one hC.1 y (twinPair y)
    omega
  · have h : sumFin (fun k => pin 1 k * X y k) + pin 1 y + pin 0 y = 2 := inc hC.1 1 y
    rw [hy0, hy1] at h
    have hb : ∀ k, pin 1 k * X y k ≤
        (if k = flip84 (twinPair y) then 1 else 0) * X y k := by
      intro k
      have hp := part_data k
      rcases LineLaw.le_one_cases (show pin 1 k ≤ 1 by omega) with a | a
      · rw [a, Nat.zero_mul]; exact Nat.zero_le _
      · rcases LineLaw.le_one_cases (X_le_one hC.1 y k) with b | b
        · rw [b, Nat.mul_zero, Nat.mul_zero]; exact Nat.le_refl 0
        · have hk1 : onI 0 k = 1 := by rw [onI0]; omega
          have hks := cl k hk1 b
          rcases same1_data y k hy0 a (by rw [hks, hys]) with e | e
          · rw [e, hself] at b; exact absurd b (by decide)
          · rw [if_pos e, a, b]; exact Nat.le_refl 1
    have hs := sumFin_le hb
    have hs2 : sumFin (fun k => (if k = flip84 (twinPair y) then 1 else 0) * X y k) =
        X y (flip84 (twinPair y)) := sum_ind _ _
    have := X_le_one hC.1 y (flip84 (twinPair y))
    omega

/-- BL2 (⇒) at edge 0: if {s} is a block, the pair {0, s} is kind 2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bl2_0_mp (hC : FlipConway X) {s : Fin 7} (hs : s ≠ 0)
    (hB : BlockClosed X 0 (single s)) : K2 X (bidx 0 s) := by
  obtain ⟨hy0, hys, htw⟩ := rep0_data s hs
  have hP := pair_of_closed hC hB hy0 hys
  rw [htw] at hP
  show X (rep (lo (bidx 0 s))) (rep (hi (bidx 0 s))) +
    X (rep (lo (bidx 0 s))) (flip84 (rep (hi (bidx 0 s)))) = 2
  rw [hP.1, hP.2]

/-- BL2 (k-general): for s ≠ i, {s} is a block at edge i iff the edge-pair {i, s} is kind 2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bl2 (hC : FlipConway X) {i s : Fin 7} (hs : s ≠ i) :
    BlockClosed X i (single s) ↔ K2 X (bidx i s) := by
  obtain ⟨hin, hoth⟩ := bidx_data i s hs
  obtain ⟨a1, m1, _, _⟩ := swap_data i (bidx i s) hin
  obtain ⟨a2, m2⟩ := swap_back i (bidx i s) hin
  have hY := relabel (swapE i) (swap_inj i) (fun b => ⟨swapE i b, swap_invol i b⟩) (swap_tw i) X
    hC.1 hC.2
  have hs' : etr 0 i s ≠ 0 := fun e => hs (etr_inj 0 i _ _ (e.trans (etr_snd 0 i).symm))
  have hsw : swb i (bidx i s) = bidx 0 (etr 0 i s) := by unfold swb; rw [hoth]
  constructor
  · intro hB
    have h0 : BlockClosed X (etr 0 i 0) (single s) := by rw [etr_fst]; exact hB
    have hY0 := blockClosed_pull (swapE i) (swap_inj i) (swap_tw i) (etr 0 i) (etr 0 i)
      (etr_invol 0 i) (swap_p i) h0
    have hY1 : BlockClosed (pullX X (rhoP (swapE i))) 0 (single (etr 0 i s)) :=
      blockClosed_congr (fun e => single_etr 0 i s e) hY0
    have hk := bl2_0_mp hY hs' hY1
    rw [← hsw] at hk
    have h := K2_pull hY (swapE i) (swap_inj i) (swap_tw i) a2 m2 hk
    rwa [pull_pull] at h
  · intro hk
    have hk' := K2_pull hC (swapE i) (swap_inj i) (swap_tw i) a1 m1 hk
    rw [hsw] at hk'
    have hY0 := bl2_0_mpr hY hk'
    have h1 : BlockClosed (pullX X (rhoP (swapE i))) (etr 0 i i) (single (etr 0 i s)) := by
      rw [etr_snd]; exact hY0
    have h2 := blockClosed_pull (swapE i) (swap_inj i) (swap_tw i) (etr 0 i) (etr 0 i)
      (etr_invol 0 i) (swap_p i) h1
    rw [pull_pull] at h2
    exact blockClosed_congr (fun e => (single_etr 0 i (etr 0 i s) e).trans
      (by rw [etr_invol])) h2

end bl2

end Z2BlockLaw
end Matrix99

#print axioms Matrix99.Z2BlockLaw.onI_le
#print axioms Matrix99.Z2BlockLaw.ot_data
#print axioms Matrix99.Z2BlockLaw.onI_flip
#print axioms Matrix99.Z2BlockLaw.ot_flip
#print axioms Matrix99.Z2BlockLaw.pin_np
#print axioms Matrix99.Z2BlockLaw.nbr_ot
#print axioms Matrix99.Z2BlockLaw.half_cnt
#print axioms Matrix99.Z2BlockLaw.ot_cnt
#print axioms Matrix99.Z2BlockLaw.half_tw
#print axioms Matrix99.Z2BlockLaw.tw_p0
#print axioms Matrix99.Z2BlockLaw.nbr_data
#print axioms Matrix99.Z2BlockLaw.etr_fst
#print axioms Matrix99.Z2BlockLaw.swap_p
#print axioms Matrix99.Z2BlockLaw.rho_invol
#print axioms Matrix99.Z2BlockLaw.swap_back
#print axioms Matrix99.Z2BlockLaw.bidx_data
#print axioms Matrix99.Z2BlockLaw.e0_data
#print axioms Matrix99.Z2BlockLaw.same0_data
#print axioms Matrix99.Z2BlockLaw.same1_data
#print axioms Matrix99.Z2BlockLaw.flip1_data
#print axioms Matrix99.Z2BlockLaw.rep0_data
#print axioms Matrix99.Z2BlockLaw.onI0
#print axioms Matrix99.Z2BlockLaw.sumI
#print axioms Matrix99.Z2BlockLaw.tb_le
#print axioms Matrix99.Z2BlockLaw.tb_false
#print axioms Matrix99.Z2BlockLaw.tb_inj
#print axioms Matrix99.Z2BlockLaw.single_etr
#print axioms Matrix99.Z2BlockLaw.blockClosed_congr
#print axioms Matrix99.Z2BlockLaw.sum99
#print axioms Matrix99.Z2BlockLaw.gT_root
#print axioms Matrix99.Z2BlockLaw.gT_nbr
#print axioms Matrix99.Z2BlockLaw.gT_far
#print axioms Matrix99.Z2BlockLaw.inN_root
#print axioms Matrix99.Z2BlockLaw.inN_nbr
#print axioms Matrix99.Z2BlockLaw.inN_far
#print axioms Matrix99.Z2BlockLaw.inW_far
#print axioms Matrix99.Z2BlockLaw.line_qr
#print axioms Matrix99.Z2BlockLaw.gT_sub
#print axioms Matrix99.Z2BlockLaw.bl1
#print axioms Matrix99.Z2BlockLaw.sum_half
#print axioms Matrix99.Z2BlockLaw.sum_far
#print axioms Matrix99.Z2BlockLaw.blockLaw
#print axioms Matrix99.Z2BlockLaw.onI_pull
#print axioms Matrix99.Z2BlockLaw.ot_pull
#print axioms Matrix99.Z2BlockLaw.blockClosed_pull
#print axioms Matrix99.Z2BlockLaw.pull_pull
#print axioms Matrix99.Z2BlockLaw.pairAt_of_K2
#print axioms Matrix99.Z2BlockLaw.over0
#print axioms Matrix99.Z2BlockLaw.bl2_0_mpr
#print axioms Matrix99.Z2BlockLaw.pair_of_closed
#print axioms Matrix99.Z2BlockLaw.bl2_0_mp
#print axioms Matrix99.Z2BlockLaw.bl2
