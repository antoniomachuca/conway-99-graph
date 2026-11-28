/-
  Conway/Z2TTSGrid.lean

  Integrated from Batch 2 Direction 6 (`scratch/r00_batch2_20261127/dir6_nonanchor_views/`):
  the triangle tight-set law (TTS) and grid perfection at m = 7 (k = 14), plus the
  full graph-level proof `conway_grid_perfect` directly on `Matrix99.ConwayAdj`.

  Contents:
  * `isum`, `var_zero`, `tts_m7`, `grid_perfect`, `tts_sums_m7`, `grid_sums_m7`,
    `grid_var_zero_only_m7` — zero-variance algebraic cores (Dir 6).
  * `IsGrid A Γ` — an injective 3×3 rook's graph `K₃ □ K₃` inside `A : Matrix99 Nat`.
  * `conway_lam1`, `conway_mu2`, `conway_deg_14` — choice-free SRG properties from `ConwayAdj A`.
  * `grid_nonadj_diag` — in any `ConwayAdj A`, a 3×3 rook's subgraph is automatically induced.
  * `grid_outside_le_one` — every vertex outside a 3×3 grid has at most 1 neighbour in it.
  * `conway_grid_perfect` — at k = 14 (n = 99), EVERY vertex outside any 3×3 grid `Γ` has
    EXACTLY ONE neighbour in `Γ`.

  Scope: this is a t-free structural theorem on any `srg(99, 14, 1, 2)`.  It does not refute
  hZ2 or r00 (K = ∅ remains PENDING; G = 0 is consistent with grid perfection).

  Status: `var_zero`, `tts_m7`, `grid_perfect`, `tts_sums_m7`, `grid_sums_m7`,
  `grid_var_zero_only_m7`, `conway_deg_14`, `grid_nonadj_diag`, `grid_outside_le_one` are
  PROVED (choice-free) (`[propext, Quot.sound]` or no axioms); `conway_grid_perfect` is
  PROVED (classical) (`[propext, Classical.choice, Quot.sound]`).  See `#print axioms` below.
-/
import Conway.Matrix

namespace Matrix99
namespace Z2TTSGrid

/-! ## Part 1. Zero-variance algebraic cores (Dir 6) -/

/-- Integer sum over `Fin n`. -/
def isum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => isum n (fun i => f i.castSucc) + f (Fin.last n)

theorem isum_add (n : Nat) (f g : Fin n → Int) :
    isum n (fun i => f i + g i) = isum n f + isum n g := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    simp only [isum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem isum_smul (n : Nat) (c : Int) (f : Fin n → Int) :
    isum n (fun i => c * f i) = c * isum n f := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    simp only [isum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem isum_const (n : Nat) (c : Int) : isum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    simp only [isum]
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem isum_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ isum n f := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    simp only [isum]
    have h1 := ih (fun i => f i.castSucc) (fun i => h _)
    have h2 := h (Fin.last n)
    omega

theorem isum_zero (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) (hs : isum n f = 0) :
    ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    simp only [isum] at hs
    have h1 := isum_nonneg n (fun i => f i.castSucc) (fun i => h _)
    have h2 := h (Fin.last n)
    have hl : f (Fin.last n) = 0 := by omega
    have hr : isum n (fun i => f i.castSucc) = 0 := by omega
    intro i
    cases i using Fin.lastCases with
    | last => exact hl
    | cast j => exact ih (fun i => f i.castSucc) (fun i => h _) hr j

private theorem sq_nonneg' (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

private theorem sq_expand (x c : Int) : (x - c) * (x - c) = x * x + (-2 * c) * x + c * c := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm c x]
  have : (-2 * c) * x = -(2 * (x * c)) := by
    rw [Int.mul_assoc, Int.mul_comm c x]; omega
  rw [this]
  omega

/-- Zero variance: if Σ f = n·c and Σ f² = n·c², then f i = c for every i. -/
theorem var_zero (n : Nat) (f : Fin n → Int) (c : Int)
    (h1 : isum n f = n * c) (h2 : isum n (fun i => f i * f i) = n * (c * c)) :
    ∀ i, f i = c := by
  have hs : isum n (fun i => (f i - c) * (f i - c)) = 0 := by
    have e : (fun i => (f i - c) * (f i - c))
        = (fun i => (fun i => f i * f i + (-2 * c) * f i) i + c * c) := by
      funext i; rw [sq_expand]
    rw [e, isum_add, isum_add, isum_smul, isum_const, h1, h2]
    have : (-2 * c) * (↑n * c) = -(2 * (↑n * (c * c))) := by
      rw [Int.mul_assoc, Int.mul_left_comm c (↑n) c]; omega
    rw [this]
    omega
  intro i
  have h0 := isum_zero n (fun i => (f i - c) * (f i - c)) (fun i => sq_nonneg' _) hs i
  have : f i - c = 0 := by
    rcases Int.mul_eq_zero.mp h0 with h | h <;> exact h
  omega

/-- Triangle tight-set law at m = 7 (core). -/
theorem tts_m7 (f : Fin 60 → Int) (t : Int)
    (h1 : isum 60 f = 60 * t) (h2 : isum 60 (fun i => f i * f i) = 60 * (t * t)) :
    ∀ w, f w = t :=
  var_zero 60 f t h1 h2

/-- Grid perfection at m = 7 (core). -/
theorem grid_perfect (f : Fin 90 → Int)
    (h1 : isum 90 f = 90) (h2 : isum 90 (fun i => f i * f i) = 90) :
    ∀ x, f x = 1 :=
  var_zero 90 f 1 (by rw [h1]; rfl) (by rw [h2]; rfl)

theorem tts_sums_m7 (t : Int) :
    6 * t * (2 * 7 - 4) = 60 * t ∧ 12 * t * 7 - 84 * t + 60 * (t * t) = 60 * (t * t)
      ∧ 2 * (7 - 1) * (7 - 2) = (60 : Int) :=
  ⟨by omega, by omega, by decide⟩

theorem grid_sums_m7 :
    9 * (2 * 7 - 4) = (90 : Int) ∧ 18 * 7 - 36 = (90 : Int) ∧ 2 * 7 * 7 - 8 = (90 : Int) := by
  decide

theorem grid_var_zero_only_m7 :
    ∀ m : Fin 41, 3 ≤ m.val →
      (36 * ((m.val : Int) - 2) * ((m.val : Int) - 2) * ((m.val : Int) - 7) = 0 ↔ m.val = 7) := by
  decide

/-! ## Part 2. Choice-free Nat sums and `ConwayAdj` graph properties -/

/-- Nat sum over a list via `map` + `sum`. -/
def sum99 (f : Fin99 → Nat) : Nat := ((List.finRange 99).map f).sum

private theorem foldl_add_eq (f : Fin99 → Nat) (l : List Fin99) (a : Nat) :
    l.foldl (fun acc k => acc + f k) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

theorem mul_eq_sum99 (A B : Matrix99 Nat) (i j : Fin99) :
    mul A B i j = sum99 (fun k => A i k * B k j) := by
  unfold mul sum99
  rw [foldl_add_eq, Nat.zero_add]

theorem targetRHS_diag (i : Fin99) : targetRHS i i = 14 := by
  unfold targetRHS add smul eye allOnes
  rw [if_pos (beq_iff_eq.mpr rfl)]

theorem targetRHS_off {i j : Fin99} (h : i ≠ j) : targetRHS i j = 2 := by
  unfold targetRHS add smul eye allOnes
  have hne : (i.val == j.val) = false := by
    cases hb : (i.val == j.val) with
    | false => rfl
    | true => exact absurd (Fin.ext (beq_iff_eq.mp hb)) h
  rw [hne]
  decide

private theorem list_sum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sum99_congr {f g : Fin99 → Nat} (h : ∀ k, f k = g k) : sum99 f = sum99 g :=
  list_sum_congr (fun k _ => h k)

private theorem list_sum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum99_add (f g : Fin99 → Nat) : sum99 (fun k => f k + g k) = sum99 f + sum99 g :=
  list_sum_add (List.finRange 99) f g

private theorem list_sum_ge_of_mem {α : Type} {l : List α} {f : α → Nat} {x : α} (hx : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    cases hx with
    | head => omega
    | tail _ h => have := ih h; omega

private theorem list_sum_ge_two {α : Type} {l : List α} (hnd : l.Nodup) {f : α → Nat}
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    f x + f y ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hnd
    cases hx with
    | head =>
      cases hy with
      | head => exact absurd rfl hxy
      | tail _ hy' =>
        have := list_sum_ge_of_mem (f := f) hy'
        omega
    | tail _ hx' =>
      cases hy with
      | head =>
        have := list_sum_ge_of_mem (f := f) hx'
        omega
      | tail _ hy' =>
        have := ih hnd.2 hx' hy'
        omega

private theorem list_sum_ge_three {α : Type} {l : List α} (hnd : l.Nodup) {f : α → Nat}
    {x y z : α} (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    f x + f y + f z ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hnd
    cases hx with
    | head =>
      cases hy with
      | head => exact absurd rfl hxy
      | tail _ hy' =>
        cases hz with
        | head => exact absurd rfl hxz
        | tail _ hz' =>
          have := list_sum_ge_two hnd.2 (f := f) hy' hz' hyz
          omega
    | tail _ hx' =>
      cases hy with
      | head =>
        cases hz with
        | head => exact absurd rfl hyz
        | tail _ hz' =>
          have := list_sum_ge_two hnd.2 (f := f) hx' hz' hxz
          omega
      | tail _ hy' =>
        cases hz with
        | head =>
          have := list_sum_ge_two hnd.2 (f := f) hx' hy' hxy
          omega
        | tail _ hz' =>
          have := ih hnd.2 hx' hy' hz'
          omega

private theorem list_sum_le_of_all {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem list_sum_eq_of_le_and_sum_eq {α : Type} {l : List α} {f g : α → Nat}
    (hle : ∀ x ∈ l, f x ≤ g x) (heq : (l.map f).sum = (l.map g).sum) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons] at heq
    have hy := hle y (List.mem_cons_self ..)
    have hys : (ys.map f).sum ≤ (ys.map g).sum :=
      list_sum_le_of_all (fun z hz => hle z (List.mem_cons_of_mem _ hz))
    have hy_eq : f y = g y := by omega
    have hys_eq : (ys.map f).sum = (ys.map g).sum := by omega
    intro x hx
    cases hx with
    | head => exact hy_eq
    | tail _ hx' => exact ih (fun z hz => hle z (List.mem_cons_of_mem _ hz)) hys_eq x hx'

/-- Every vertex in a Conway adjacency matrix has degree 14. -/
theorem conway_deg_14 {A : Matrix99 Nat} (hA : ConwayAdj A) (i : Fin99) :
    sum99 (fun k => A i k) = 14 := by
  have hsrg := hA.2.2.2 i i
  rw [mul_eq_sum99, hA.1 i, Nat.add_zero, targetRHS_diag i] at hsrg
  have hsq : sum99 (fun k => A i k * A k i) = sum99 (fun k => A i k) := by
    apply sum99_congr
    intro k
    rw [hA.2.1 k i]
    rcases hA.2.2.1 i k with h | h <;> rw [h] <;> decide
  rw [← hsq]
  exact hsrg

/-- Common neighbour count for adjacent vertices is 1 (`λ = 1`). -/
theorem conway_cn_adj {A : Matrix99 Nat} (hA : ConwayAdj A) {u v : Fin99} (huv : A u v = 1) :
    sum99 (fun k => A u k * A k v) = 1 := by
  have hne : u ≠ v := fun e => by subst e; rw [hA.1 u] at huv; exact absurd huv (by decide)
  have hsrg := hA.2.2.2 u v
  rw [mul_eq_sum99, huv, targetRHS_off hne] at hsrg
  omega

/-- Common neighbour count for distinct non-adjacent vertices is 2 (`μ = 2`). -/
theorem conway_cn_nonadj {A : Matrix99 Nat} (hA : ConwayAdj A) {u v : Fin99}
    (hne : u ≠ v) (h0 : A u v = 0) :
    sum99 (fun k => A u k * A k v) = 2 := by
  have hsrg := hA.2.2.2 u v
  rw [mul_eq_sum99, h0, Nat.add_zero, targetRHS_off hne] at hsrg
  exact hsrg

/-- `λ = 1` uniqueness: adjacent `u, v` cannot have two distinct common neighbours. -/
theorem conway_lam1 {A : Matrix99 Nat} (hA : ConwayAdj A) {u v p q : Fin99}
    (huv : A u v = 1) (hup : A u p = 1) (hvp : A v p = 1)
    (huq : A u q = 1) (hvq : A v q = 1) : p = q := by
  if hpq : p = q then
    exact hpq
  else
    exfalso
    have hge := list_sum_ge_two (List.nodup_finRange 99) (f := fun k => A u k * A k v)
      (List.mem_finRange p) (List.mem_finRange q) hpq
    have hcn := conway_cn_adj hA huv
    unfold sum99 at hcn
    rw [hup, hA.2.1 p v, hvp, huq, hA.2.1 q v, hvq, hcn] at hge
    omega

/-- `μ = 2` upper bound: distinct non-adjacent `u, v` cannot have three distinct common neighbours. -/
theorem conway_mu2 {A : Matrix99 Nat} (hA : ConwayAdj A) {u v p q r : Fin99}
    (hne : u ≠ v) (h0 : A u v = 0)
    (hup : A u p = 1) (hvp : A v p = 1)
    (huq : A u q = 1) (hvq : A v q = 1)
    (hur : A u r = 1) (hvr : A v r = 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : False := by
  have hge := list_sum_ge_three (List.nodup_finRange 99) (f := fun k => A u k * A k v)
    (List.mem_finRange p) (List.mem_finRange q) (List.mem_finRange r)
    hpq hpr hqr
  have hcn := conway_cn_nonadj hA hne h0
  unfold sum99 at hcn
  rw [hup, hA.2.1 p v, hvp, huq, hA.2.1 q v, hvq, hur, hA.2.1 r v, hvr, hcn] at hge
  omega

/-! ## Part 3. Full graph-level grid perfection on `Matrix99.ConwayAdj` -/

/-- The 9 grid coordinates `(r, c) ∈ Fin 3 × Fin 3`. -/
def gridCoords : List (Fin 3 × Fin 3) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- A 3×3 grid `K₃ □ K₃` inside `A : Matrix99 Nat`: an injective embedding `Γ : Fin 3 × Fin 3 → Fin99`
    carrying all row and column edges.  (Non-adjacency on diagonals follows from `λ = 1`.) -/
structure IsGrid (A : Matrix99 Nat) (Γ : Fin 3 × Fin 3 → Fin99) : Prop where
  inj : ∀ p q, Γ p = Γ q → p = q
  row_adj : ∀ (r c1 c2 : Fin 3), c1 ≠ c2 → A (Γ (r, c1)) (Γ (r, c2)) = 1
  col_adj : ∀ (r1 r2 c : Fin 3), r1 ≠ r2 → A (Γ (r1, c)) (Γ (r2, c)) = 1

/-- Boolean membership test for `x ∈ im Γ`. -/
def inGridBool (Γ : Fin 3 × Fin 3 → Fin99) (x : Fin99) : Bool :=
  gridCoords.any (fun p => Γ p == x)

private theorem mem_gridCoords_aux : ∀ (r c : Fin 3), (r, c) ∈ gridCoords := by decide

private theorem mem_gridCoords (p : Fin 3 × Fin 3) : p ∈ gridCoords :=
  mem_gridCoords_aux p.1 p.2

theorem inGridBool_eq_true_iff (Γ : Fin 3 × Fin 3 → Fin99) (x : Fin99) :
    inGridBool Γ x = true ↔ ∃ p : Fin 3 × Fin 3, Γ p = x := by
  unfold inGridBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, _, hp⟩
    exact ⟨p, beq_iff_eq.mp hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, mem_gridCoords p, beq_iff_eq.mpr hp⟩

/-- Diagonal pairs in a 3×3 grid are automatically non-adjacent (from `λ = 1`). -/
theorem grid_nonadj_diag {A : Matrix99 Nat} (hA : ConwayAdj A) {Γ : Fin 3 × Fin 3 → Fin99}
    (hG : IsGrid A Γ) {r1 r2 c1 c2 : Fin 3} (hr : r1 ≠ r2) (hc : c1 ≠ c2) :
    A (Γ (r1, c1)) (Γ (r2, c2)) = 0 := by
  rcases hA.2.2.1 (Γ (r1, c1)) (Γ (r2, c2)) with h0 | h1
  · exact h0
  · exfalso
    have hp := hG.row_adj r1 c1 c2 hc
    have hq := hG.col_adj r2 r1 c2 hr.symm
    have hp2 := hG.col_adj r1 r2 c1 hr
    have hq2 := hG.row_adj r2 c2 c1 hc.symm
    have heq := conway_lam1 hA h1 hp hq hp2 hq2
    have hpair := hG.inj _ _ heq
    exact hr (congrArg Prod.fst hpair)

/-- Distinct coordinates in `Fin 3` have a third distinct coordinate. -/
private theorem third_fin3 : ∀ {a b : Fin 3}, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  decide

/-- Number of neighbours of `x` in the 3×3 grid `Γ`. -/
def gridDeg (A : Matrix99 Nat) (Γ : Fin 3 × Fin 3 → Fin99) (x : Fin99) : Nat :=
  (gridCoords.map (fun p => A x (Γ p))).sum

/-- A vertex outside `Γ` cannot be adjacent to two distinct vertices of `Γ`. -/
theorem grid_outside_adj_unique {A : Matrix99 Nat} (hA : ConwayAdj A)
    {Γ : Fin 3 × Fin 3 → Fin99} (hG : IsGrid A Γ) {x : Fin99}
    (hout : ∀ p, Γ p ≠ x) {p q : Fin 3 × Fin 3}
    (hp : A x (Γ p) = 1) (hq : A x (Γ q) = 1) : p = q := by
  rcases p with ⟨r1, c1⟩
  rcases q with ⟨r2, c2⟩
  if hr : r1 = r2 then
    subst hr
    if hc : c1 = c2 then
      subst hc; rfl
    else
      exfalso
      obtain ⟨c3, hc31, hc32⟩ := third_fin3 hc
      have heq := conway_lam1 hA (hG.row_adj r1 c1 c2 hc)
        (hG.row_adj r1 c1 c3 hc31.symm) (hG.row_adj r1 c2 c3 hc32.symm)
        (by rw [hA.2.1]; exact hp) (by rw [hA.2.1]; exact hq)
      exact hout (r1, c3) heq
  else
    if hc : c1 = c2 then
      subst hc
      exfalso
      obtain ⟨r3, hr31, hr32⟩ := third_fin3 hr
      have heq := conway_lam1 hA (hG.col_adj r1 r2 c1 hr)
        (hG.col_adj r1 r3 c1 hr31.symm) (hG.col_adj r2 r3 c1 hr32.symm)
        (by rw [hA.2.1]; exact hp) (by rw [hA.2.1]; exact hq)
      exact hout (r3, c1) heq
    else
      exfalso
      have hne : Γ (r1, c1) ≠ Γ (r2, c2) := fun e => hr (congrArg Prod.fst (hG.inj _ _ e))
      have h0 := grid_nonadj_diag hA hG hr hc
      have hne12 : Γ (r1, c2) ≠ Γ (r2, c1) := fun e => hr (congrArg Prod.fst (hG.inj _ _ e))
      exact conway_mu2 hA hne h0
        (hG.row_adj r1 c1 c2 hc) (hG.col_adj r2 r1 c2 (fun e => hr e.symm))
        (hG.col_adj r1 r2 c1 hr) (hG.row_adj r2 c2 c1 (fun e => hc e.symm))
        (by rw [hA.2.1]; exact hp) (by rw [hA.2.1]; exact hq)
        hne12 (hout (r1, c2)) (hout (r2, c1))

private theorem list_sum_le_one_of_unique {α : Type} {l : List α} (hnd : l.Nodup) {f : α → Nat}
    (hbin : ∀ a ∈ l, f a = 0 ∨ f a = 1)
    (huniq : ∀ a ∈ l, ∀ b ∈ l, f a = 1 → f b = 1 → a = b) :
    (l.map f).sum ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le 1
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hnd
    rcases hbin x (List.mem_cons_self ..) with h0 | h1
    · rw [h0, Nat.zero_add]
      exact ih hnd.2 (fun a ha => hbin a (List.mem_cons_of_mem _ ha))
        (fun a ha b hb => huniq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    · have hzs : (xs.map f).sum = 0 := by
        have hall0 : ∀ y ∈ xs, f y = 0 := by
          intro y hy
          rcases hbin y (List.mem_cons_of_mem _ hy) with hy0 | hy1
          · exact hy0
          · have heq := huniq x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) h1 hy1
            subst heq
            exact absurd hy hnd.1
        have hzero : (xs.map f).sum = (xs.map (fun _ => 0)).sum := list_sum_congr hall0
        rw [hzero]
        clear hzero hall0 h1 hbin huniq ih hnd
        induction xs with
        | nil => rfl
        | cons _ ys ihy => simp [ihy]
      omega

private theorem gridCoords_nodup : gridCoords.Nodup := by decide

/-- Every vertex outside `Γ` has at most 1 neighbour in `Γ`. -/
theorem grid_outside_le_one {A : Matrix99 Nat} (hA : ConwayAdj A)
    {Γ : Fin 3 × Fin 3 → Fin99} (hG : IsGrid A Γ) {x : Fin99}
    (hout : ∀ p, Γ p ≠ x) : gridDeg A Γ x ≤ 1 := by
  unfold gridDeg
  exact list_sum_le_one_of_unique gridCoords_nodup
    (fun p _ => hA.2.2.1 x (Γ p))
    (fun p _ q _ hp hq => grid_outside_adj_unique hA hG hout hp hq)

private theorem grid_inside_deg_eval_aux :
    ∀ (r c : Fin 3),
      (gridCoords.map (fun q =>
        if r = q.1 then (if c = q.2 then 0 else 1) else (if c = q.2 then 1 else 0))).sum = 4 := by
  decide

private theorem grid_inside_deg_eval (p : Fin 3 × Fin 3) :
    (gridCoords.map (fun q =>
      if p.1 = q.1 then (if p.2 = q.2 then 0 else 1) else (if p.2 = q.2 then 1 else 0))).sum = 4 :=
  grid_inside_deg_eval_aux p.1 p.2

/-- Every vertex of `Γ` has exactly 4 neighbours inside `Γ`. -/
theorem grid_inside_deg {A : Matrix99 Nat} (hA : ConwayAdj A)
    {Γ : Fin 3 × Fin 3 → Fin99} (hG : IsGrid A Γ) (p : Fin 3 × Fin 3) :
    gridDeg A Γ (Γ p) = 4 := by
  have hpt : ∀ q : Fin 3 × Fin 3, A (Γ p) (Γ q) =
      if p.1 = q.1 then (if p.2 = q.2 then 0 else 1) else (if p.2 = q.2 then 1 else 0) := by
    intro q
    rcases p with ⟨r1, c1⟩; rcases q with ⟨r2, c2⟩
    if hr : r1 = r2 then
      subst hr
      if hc : c1 = c2 then
        subst hc; simp [hA.1]
      else
        simp [hc, hG.row_adj r1 c1 c2 hc]
    else
      if hc : c1 = c2 then
        subst hc; simp [hr, hG.col_adj r1 r2 c1 hr]
      else
        simp [hr, hc, grid_nonadj_diag hA hG hr hc]
  unfold gridDeg
  rw [list_sum_congr (fun q _ => hpt q)]
  exact grid_inside_deg_eval p

private theorem list_sum_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum =
      (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction l2 with
    | nil => rfl
    | cons _ ys ih =>
      simp only [List.map_cons, List.sum_cons, Nat.zero_add]
      exact ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hr : (l2.map (fun b => f x b + (xs.map (fun a => f a b)).sum)).sum =
        (l2.map (fun b => f x b)).sum + (l2.map (fun b => (xs.map (fun a => f a b)).sum)).sum :=
      list_sum_add l2 (fun b => f x b) (fun b => (xs.map (fun a => f a b)).sum)
    rw [← hr]

private theorem sum99_single (y : Fin99) (v : Nat) :
    sum99 (fun x => if x == y then v else 0) = v := by
  unfold sum99
  have hmem : y ∈ List.finRange 99 := List.mem_finRange y
  have hnd : (List.finRange 99).Nodup := List.nodup_finRange 99
  generalize List.finRange 99 = l at hmem hnd
  induction l with
  | nil => cases hmem
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hnd
    cases hmem with
    | head =>
      rw [if_pos (beq_iff_eq.mpr rfl)]
      have h0 : ∀ w ∈ zs, (if w == y then v else 0) = 0 := by
        intro w hw
        cases hb : (w == y) with
        | false => rfl
        | true =>
          have heq := beq_iff_eq.mp hb
          subst heq
          exact absurd hw hnd.1
      rw [list_sum_congr h0]
      clear h0 ih hnd
      induction zs with
      | nil => simp
      | cons _ ts iht => simp at iht ⊢; omega
    | tail _ hm =>
      have hne : (z == y) = false := by
        cases hb : (z == y) with
        | false => rfl
        | true =>
          have heq := beq_iff_eq.mp hb
          subst heq
          exact absurd hm hnd.1
      rw [hne, if_neg (by decide), Nat.zero_add]
      exact ih hm hnd.2

private theorem sum99_indicator_grid {Γ : Fin 3 × Fin 3 → Fin99}
    (hinj : ∀ p q, Γ p = Γ q → p = q) (f : Fin99 → Nat) :
    sum99 (fun x => if inGridBool Γ x then f x else 0) =
      (gridCoords.map (fun p => f (Γ p))).sum := by
  have hpt : ∀ x : Fin99, (if inGridBool Γ x then f x else 0) =
      (gridCoords.map (fun p => if x == Γ p then f (Γ p) else 0)).sum := by
    intro x
    cases hb : inGridBool Γ x with
    | false =>
      rw [if_neg (by decide)]
      have hall : ∀ p ∈ gridCoords, (if x == Γ p then f (Γ p) else 0) = 0 := by
        intro p _
        cases hxp : (x == Γ p) with
        | false => rfl
        | true =>
          have heq : Γ p = x := (beq_iff_eq.mp hxp).symm
          have htrue := (inGridBool_eq_true_iff Γ x).mpr ⟨p, heq⟩
          rw [hb] at htrue
          exact absurd htrue (by decide)
      rw [list_sum_congr hall]
      decide
    | true =>
      rw [if_pos rfl]
      obtain ⟨p0, hp0⟩ := (inGridBool_eq_true_iff Γ x).mp hb
      have hnd := gridCoords_nodup
      have hmem := mem_gridCoords p0
      generalize gridCoords = l at hnd hmem
      induction l with
      | nil => cases hmem
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [List.nodup_cons] at hnd
        cases hmem with
        | head =>
          rw [if_pos (beq_iff_eq.mpr hp0.symm), hp0]
          have hall : ∀ r ∈ qs, (if x == Γ r then f (Γ r) else 0) = 0 := by
            intro r hr
            cases hxr : (x == Γ r) with
            | false => rfl
            | true =>
              have hrp : r = p0 := hinj r p0 ((beq_iff_eq.mp hxr).symm.trans hp0.symm)
              subst hrp
              exact absurd hr hnd.1
          rw [list_sum_congr hall]
          clear hall ih hnd
          induction qs with
          | nil => simp
          | cons _ ts iht => simp at iht ⊢; omega
        | tail _ hm =>
          have hne : (x == Γ q) = false := by
            cases hxq : (x == Γ q) with
            | false => rfl
            | true =>
              have hqp : q = p0 := hinj q p0 ((beq_iff_eq.mp hxq).symm.trans hp0.symm)
              subst hqp
              exact absurd hm hnd.1
          rw [hne, if_neg (by decide), Nat.zero_add]
          exact ih hnd.2 hm
  rw [sum99_congr hpt]
  unfold sum99
  rw [list_sum_swap]
  apply list_sum_congr
  intro p _
  exact sum99_single (Γ p) (f (Γ p))

/-- **Grid perfection on Conway's 99-graph (`ConwayAdj`)**:
    for ANY `ConwayAdj A`, ANY 3×3 grid `Γ`, and ANY vertex `x` outside `Γ`,
    `x` has **EXACTLY ONE** neighbour in `Γ`.
    PROVED (classical): axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem conway_grid_perfect {A : Matrix99 Nat} (hA : ConwayAdj A)
    {Γ : Fin 3 × Fin 3 → Fin99} (hG : IsGrid A Γ) {x : Fin99}
    (hout : ∀ p, Γ p ≠ x) : gridDeg A Γ x = 1 := by
  -- 1. Total sum of gridDeg over all 99 vertices = 9 * 14 = 126
  have htot : sum99 (fun y => gridDeg A Γ y) = 126 := by
    unfold sum99 gridDeg
    rw [list_sum_swap]
    have hrow : ∀ p ∈ gridCoords,
        ((List.finRange 99).map (fun y => A y (Γ p))).sum = 14 := by
      intro p _
      have hsym : ((List.finRange 99).map (fun y => A y (Γ p))).sum =
          sum99 (fun y => A (Γ p) y) :=
        list_sum_congr (fun y _ => hA.2.1 y (Γ p))
      rw [hsym, conway_deg_14 hA (Γ p)]
    rw [list_sum_congr hrow]
    decide
  -- 2. Split sum99 into inside Γ (sum = 9 * 4 = 36) and outside Γ (sum = 90)
  have hsplit : sum99 (fun y => gridDeg A Γ y) =
      sum99 (fun y => if inGridBool Γ y then gridDeg A Γ y else 0) +
      sum99 (fun y => if inGridBool Γ y then 0 else gridDeg A Γ y) := by
    rw [← sum99_add]
    apply sum99_congr
    intro y
    cases inGridBool Γ y <;> simp
  have hins : sum99 (fun y => if inGridBool Γ y then gridDeg A Γ y else 0) = 36 := by
    rw [sum99_indicator_grid hG.inj (fun y => gridDeg A Γ y)]
    rw [list_sum_congr (fun p _ => grid_inside_deg hA hG p)]
    decide
  have hout_sum : sum99 (fun y => if inGridBool Γ y then 0 else gridDeg A Γ y) = 90 := by
    omega
  -- 3. Count of outside vertices = 99 - 9 = 90
  have hcnt_all : sum99 (fun _ => 1) = 99 := by decide
  have hcnt_split : sum99 (fun _ => 1) =
      sum99 (fun y => if inGridBool Γ y then 1 else 0) +
      sum99 (fun y => if inGridBool Γ y then 0 else 1) := by
    rw [← sum99_add]
    apply sum99_congr
    intro y
    cases inGridBool Γ y <;> simp
  have hcnt_in : sum99 (fun y => if inGridBool Γ y then 1 else 0) = 9 := by
    rw [sum99_indicator_grid hG.inj (fun _ => 1)]
    decide
  have hcnt_out : sum99 (fun y => if inGridBool Γ y then 0 else 1) = 90 := by
    omega
  -- 4. Pointwise bound: outside vertices have gridDeg ≤ 1, summing to 90 = count → all equal 1!
  have hle : ∀ y ∈ List.finRange 99,
      (if inGridBool Γ y then 0 else gridDeg A Γ y) ≤
      (if inGridBool Γ y then 0 else 1) := by
    intro y _
    cases hb : inGridBool Γ y with
    | true => exact Nat.le_refl 0
    | false =>
      have hy_out : ∀ p, Γ p ≠ y := fun p hp => by
        have ht := (inGridBool_eq_true_iff Γ y).mpr ⟨p, hp⟩
        rw [hb] at ht; exact absurd ht (by decide)
      exact grid_outside_le_one hA hG hy_out
  have heq_all := list_sum_eq_of_le_and_sum_eq hle (by
    unfold sum99 at hout_sum hcnt_out
    exact hout_sum.trans hcnt_out.symm)
  have hx_false : inGridBool Γ x = false := by
    cases hb : inGridBool Γ x with
    | false => rfl
    | true =>
      obtain ⟨p, hp⟩ := (inGridBool_eq_true_iff Γ x).mp hb
      exact absurd hp (hout p)
  have hres := heq_all x (List.mem_finRange x)
  rw [hx_false] at hres
  exact hres

end Z2TTSGrid
end Matrix99

#print axioms Matrix99.Z2TTSGrid.var_zero
#print axioms Matrix99.Z2TTSGrid.tts_m7
#print axioms Matrix99.Z2TTSGrid.grid_perfect
#print axioms Matrix99.Z2TTSGrid.tts_sums_m7
#print axioms Matrix99.Z2TTSGrid.grid_sums_m7
#print axioms Matrix99.Z2TTSGrid.grid_var_zero_only_m7
#print axioms Matrix99.Z2TTSGrid.conway_deg_14
#print axioms Matrix99.Z2TTSGrid.grid_nonadj_diag
#print axioms Matrix99.Z2TTSGrid.grid_outside_le_one
#print axioms Matrix99.Z2TTSGrid.conway_grid_perfect
