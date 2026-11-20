/-
  Conway/Z2RowIdentity.lean

  The row identity (F) of the round-5 skeleton report
  (~conway_scratch/finalw_p65/INFORME_DIAG2.md §1, §3.1), stated and proved in the
  42-orbit quotient formalism of Conway/Z2Quotient.lean:

        Σ_{k ∈ U(o)} s⁺(o,k) + 2 · Q o (mate o) = 4

  for every orbit `o` with its two own anchors `i ≠ j` (`o ∈ P_ij`).

  Modelling, at the layer that exists in Lean (no skeleton layer is invented):

  * The seven matching edges of `N(a)` are the seven anchors.  An orbit of the 42
    flip84-orbits meets exactly the two edges of its own class P_ij: `E i o = 1`,
    `E j o = 1`, `E k o = 0` for `k ∉ {i,j}` (derived here from `edge_count`).  The two
    orbits of one class are the `mate` pair of Conway/Z2TwinQuotient.lean, so the
    co-orbit `co(o)` of the report IS `mate o`, and the third anchors of `U(o)` are
    the five `k ≠ i, j`.
  * `sPlus Q o i j k` is the funnel mass read at the even quotient: the `Q`-mass of
    the row `o` over the line `L(o,k) = P_ik ⊔ P_jk`, i.e. over the orbits whose
    anchor pair is `{i,k}` or `{j,k}`.  The two summands of `sPlus` are the `s_a` and
    `s_b` of INFORME_THEO34 §2.2 ('s⁺ = s_a + s_b (masa Q local)'), summed over the
    four orbits of the line.  (F) is therefore the exact even-quotient content of
    the report's `s⁺`; it holds for EVERY QuotientSystem, hence for every
    flip84-invariant Conway residual (`row_identity_residual`).
  * NOT in Lean, and NOT claimed here (report §3.1, 'Piezas Lean que faltan'): the
    bit layer of the theo34 skeleton — the bits `(a_w, b_w) = (X(x_O, rep^k w),
    X(x_O, twin^k w))`, the per-anchor matchings `M_a`, `P_a`, the gauge `ε_a(o)`,
    the involution `τ` with its `τ_Kn` reading, the half-edge bookkeeping, the mod-4
    law (iii) and the B-gauge conservation 3B.  Mapping Python-side skeleton rows
    onto these quotient rows needs that layer; until it exists, the corollary c₁ of
    the report (a row violating (F) kills the skeleton without L2) is a Python-side
    filter whose Lean soundness certificate is exactly the present theorem.

  Derivation (report §1: two (Ue) instances plus bookkeeping): equation (Ue) of the
  quotient system at each own anchor `v ∈ {i,j}` gives the mass of the row `o` over
  the anchor class `{w : E v w = 1}` as `2`; the class splits into the own class
  `{o, mate o}` and the five classes `P_vk`, and the mate entry is counted once by
  each anchor equation.  Summing the two: Σ_k s⁺(o,k) + 2 · Q o (mate o) = 4.  All
  steps below are per-orbit re-groupings of those two (Ue) instances.

  Status: every theorem below is PROVED (choice-free); the docstring records the
  exact axiom set printed by the `#print axioms` lines at the end of the file.
  Nothing here refutes a QuotientSystem; hZ2 stays PENDING.
-/
import Conway.Z2QuotientMate

namespace Matrix99
namespace Z2RowIdentity

open ConwayOrbit
open Z2Block
open Z2Quotient
open Z2TwinQuotient
open Z2QuotientMate
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_eq_single
  sumFin_eq_zero_of)

/-! ## Finite-sum bookkeeping -/

/-- A sum of zeros is zero (any `Fin` size).
    PROVED (choice-free): axioms [propext]. -/
theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : Nat)) = 0 := by
  unfold sumFin
  exact sum_map_zero (List.finRange n)

/-- A finite sum is the sum of two named terms plus the masked rest.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sum_split_two_points {n : Nat} (F : Fin n → Nat) (i j : Fin n) (hij : i ≠ j) :
    sumFin F = F i + F j + sumFin (fun k => if k ≠ i ∧ k ≠ j then F k else 0) := by
  have e : sumFin F = sumFin (fun k =>
      (if k = i then F i else 0) + (if k = j then F j else 0) +
        (if k ≠ i ∧ k ≠ j then F k else 0)) := by
    apply sumFin_congr
    intro k
    if hki : k = i then
      rw [hki, if_pos rfl, if_neg (fun e => hij e), if_neg (fun e => e.1 rfl)]
      omega
    else if hkj : k = j then
      rw [hkj, if_neg (fun e => hij e.symm), if_pos rfl, if_neg (fun e => e.2 rfl)]
      omega
    else
      rw [if_neg hki, if_neg hkj, if_pos ⟨hki, hkj⟩]
      omega
  have hA : sumFin (fun k : Fin n => if k = i then F i else 0) = F i := by
    have h : sumFin (fun k : Fin n => if k = i then F i else 0) =
        sumFin (fun k : Fin n => if k = i then (fun _ => F i) k else 0) := rfl
    rw [h]
    exact sumFin_eq_single i (fun _ => F i)
  have hB : sumFin (fun k : Fin n => if k = j then F j else 0) = F j := by
    have h : sumFin (fun k : Fin n => if k = j then F j else 0) =
        sumFin (fun k : Fin n => if k = j then (fun _ => F j) k else 0) := rfl
    rw [h]
    exact sumFin_eq_single j (fun _ => F j)
  rw [e, sumFin_add, sumFin_add, hA, hB]

/-- The points `a`, `b` carry `x`, `y` and every other point is zero.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sum_two_values {n : Nat} (f : Fin n → Nat) (a b : Fin n) (hab : a ≠ b)
    (x y : Nat) (h1 : f a = x) (h2 : f b = y)
    (h0 : ∀ v, v ≠ a → v ≠ b → f v = 0) :
    sumFin f = x + y := by
  have s := sum_split_two_points f a b hab
  have hm : sumFin (fun v => if v ≠ a ∧ v ≠ b then f v else 0) = 0 := by
    have hz : sumFin (fun v => if v ≠ a ∧ v ≠ b then f v else 0) =
        sumFin (fun _ : Fin n => (0 : Nat)) := by
      apply sumFin_congr
      intro v
      if hv : v ≠ a ∧ v ≠ b then
        rw [if_pos hv]
        exact h0 v hv.1 hv.2
      else rw [if_neg hv]
    rw [hz, sumFin_zero]
  rw [s, h1, h2, hm]
  omega

/-! ## The two own anchors of an orbit -/

/-- Each orbit meets exactly two matching edges (`edge_count`), so its anchor mass
    splits into the two own anchors plus the mass on the third anchors.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem third_mass (i j : Fin 7) (hij : i ≠ j) (w : Fin 42) :
    E i w + E j w + sumFin (fun k => if k ≠ i ∧ k ≠ j then E k w else 0) = 2 := by
  have e : sumFin (fun v => E v w) =
      E i w + E j w + sumFin (fun v => if v ≠ i ∧ v ≠ j then E v w else 0) :=
    sum_split_two_points (fun v => E v w) i j hij
  have h := edge_count w
  omega

/-- An orbit with two named anchors has no third anchor.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem no_third (i j : Fin 7) (hij : i ≠ j) (w : Fin 42) (v : Fin 7)
    (hv1 : v ≠ i) (hv2 : v ≠ j) (hw1 : E i w = 1) (hw2 : E j w = 1) : E v w = 0 := by
  have h := third_mass i j hij w
  have hm : sumFin (fun k => if k ≠ i ∧ k ≠ j then E k w else 0) = 0 := by omega
  have hv := sumFin_eq_zero_of hm v
  rw [if_pos ⟨hv1, hv2⟩] at hv
  exact hv

/-- An orbit whose anchor support is the support of `o` is `o` or its mate: the two
    orbits of the own class.  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem same_anchors (i j : Fin 7) (hij : i ≠ j) {o w : Fin 42}
    (hi : E i o = 1) (hj : E j o = 1) (hw1 : E i w = 1) (hw2 : E j w = 1) :
    w = o ∨ w = mate o := by
  have ez0 (v : Fin 7) (hv1 : v ≠ i) (hv2 : v ≠ j) : E v o = 0 :=
    no_third i j hij o v hv1 hv2 hi hj
  have ew0 (v : Fin 7) (hv1 : v ≠ i) (hv2 : v ≠ j) : E v w = 0 :=
    no_third i j hij w v hv1 hv2 hw1 hw2
  have hbm : bm (base w) (base o) = 2 := by
    rw [← Mq_base w o]
    show sumFin (fun v : Fin 7 => E v w * E v o) = 2
    apply sum_two_values (fun v => E v w * E v o) i j hij 1 1
    · show E i w * E i o = 1
      rw [hw1, hi]
    · show E j w * E j o = 1
      rw [hw2, hj]
    · intro v hv1 hv2
      show E v w * E v o = 0
      rw [ez0 v hv1 hv2, ew0 v hv1 hv2]
  have hbase : base w = base o := bm_two_eq (base w) (base o) hbm
  rcases same_base w o hbase with e | e
  · exact Or.inl e.symm
  · right
    have h1 : mate o = mate (mate w) := congrArg mate e
    rw [mate_mate] at h1
    exact h1.symm

/-! ## The own-class mass of a row -/

/-- The Q-mass of the row `o` over its own class, the orbits with both own anchors
    (`{o, mate o}` by `same_anchors`), is the mate entry plus the diagonal zero.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem own_mass {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (i j : Fin 7) (hij : i ≠ j) (o : Fin 42)
    (hi : E i o = 1) (hj : E j o = 1) :
    sumFin (fun w => if E i w = 1 ∧ E j w = 1 then Q o w else 0) = Q o (mate o) := by
  have e : sumFin (fun w => if E i w = 1 ∧ E j w = 1 then Q o w else 0) =
      sumFin (fun w => if w = o ∨ w = mate o then Q o w else 0) := by
    apply sumFin_congr
    intro w
    if hwo : w = o then
      rw [hwo, if_pos ⟨hi, hj⟩, if_pos (Or.inl rfl)]
    else if hwm : w = mate o then
      rw [hwm, E_mate, E_mate, hi, hj, if_pos ⟨rfl, rfl⟩, if_pos (Or.inr rfl)]
    else
      rw [if_neg (fun hc => match same_anchors i j hij hi hj hc.1 hc.2 with
        | Or.inl le => absurd le hwo
        | Or.inr re => absurd re hwm),
        if_neg (fun hc => match hc with
        | Or.inl le => absurd le hwo
        | Or.inr re => absurd re hwm)]
  have ev : sumFin (fun w => if w = o ∨ w = mate o then Q o w else 0) =
      Q o o + Q o (mate o) := by
    apply sum_two_values (fun w => if w = o ∨ w = mate o then Q o w else 0) o (mate o)
      (Ne.symm (mate_ne o)) (Q o o) (Q o (mate o))
    · show (if o = o ∨ o = mate o then Q o o else 0) = Q o o
      rw [if_pos (Or.inl rfl)]
    · show (if mate o = o ∨ mate o = mate o then Q o (mate o) else 0) = Q o (mate o)
      rw [if_pos (Or.inr rfl)]
    · intro v hv1 hv2
      show (if v = o ∨ v = mate o then Q o v else 0) = 0
      rw [if_neg (fun hc => match hc with
        | Or.inl le => absurd le hv1
        | Or.inr re => absurd re hv2)]
  rw [e, ev]
  have hd : Q o o = 0 := h.2.1 o
  omega

/-! ## The funnel mass of a row -/

/-- One side of the funnel: the mass `c` of the row over the `P_vk` part of the line,
    through the third anchors, is `c` times the third-anchor mass of the row.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem side_mass (i j : Fin 7) (w : Fin 42) (v : Fin 7) (c : Nat) :
    sumFin (fun k => if k ≠ i ∧ k ≠ j then (if E v w = 1 ∧ E k w = 1 then c else 0) else 0) =
      (if E v w = 1 then
          c * sumFin (fun k => if k ≠ i ∧ k ≠ j then E k w else 0) else 0) := by
  if hv : E v w = 1 then
    have e : sumFin (fun k => if k ≠ i ∧ k ≠ j then
        (if E v w = 1 ∧ E k w = 1 then c else 0) else 0) =
        sumFin (fun k => c * (if k ≠ i ∧ k ≠ j then E k w else 0)) := by
      apply sumFin_congr
      intro k
      if hk : k ≠ i ∧ k ≠ j then
        rw [if_pos hk, if_pos hk, hv]
        rcases E_bit k w with eb | eb
        · rw [eb, if_neg (fun hc => Nat.noConfusion hc.2)]
          omega
        · rw [eb, if_pos ⟨rfl, rfl⟩]
          omega
      else
        rw [if_neg hk, if_neg hk]
        omega
    rw [e, sumFin_mul_left, if_pos hv]
  else
    have e : sumFin (fun k => if k ≠ i ∧ k ≠ j then
        (if E v w = 1 ∧ E k w = 1 then c else 0) else 0) = 0 := by
      have hz : sumFin (fun k => if k ≠ i ∧ k ≠ j then
          (if E v w = 1 ∧ E k w = 1 then c else 0) else 0) =
          sumFin (fun _ : Fin 7 => (0 : Nat)) := by
        apply sumFin_congr
        intro k
        if hk : k ≠ i ∧ k ≠ j then
          rw [if_pos hk, if_neg (fun hc => hv hc.1)]
        else rw [if_neg hk]
      rw [hz, sumFin_zero]
    rw [e, if_neg hv]

/-- Per-orbit row bookkeeping: the two funnel sides of the row plus twice its
    own-class entry equal the sum of the two own-anchor masses of the row.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem row_mass_eq (i j : Fin 7) (hij : i ≠ j) {Q : Fin 42 → Fin 42 → Nat} (o w : Fin 42) :
    sumFin (fun k => if k ≠ i ∧ k ≠ j then (if E i w = 1 ∧ E k w = 1 then Q o w else 0) else 0)
      + sumFin (fun k => if k ≠ i ∧ k ≠ j then (if E j w = 1 ∧ E k w = 1 then Q o w else 0) else 0)
      + 2 * (if E i w = 1 ∧ E j w = 1 then Q o w else 0) = (E i w + E j w) * Q o w := by
  have h1 := side_mass i j w i (Q o w)
  have h2 := side_mass i j w j (Q o w)
  have h3 := third_mass i j hij w
  rcases E_bit i w with ei | ei <;> rcases E_bit j w with ej | ej
  · rw [ei] at h1 h3
    rw [ej] at h2 h3
    rw [ei, ej]
    rw [if_neg (by decide : ¬ ((0 : Nat) = 1))] at h1
    rw [if_neg (by decide : ¬ ((0 : Nat) = 1))] at h2
    rw [h1]
    rw [if_neg (fun hc => Nat.noConfusion hc.1)]
    omega
  · rw [ei] at h1 h3
    rw [ej] at h2 h3
    rw [ei, ej]
    rw [if_neg (by decide : ¬ ((0 : Nat) = 1))] at h1
    rw [if_pos rfl] at h2
    rw [h1]
    rw [h2]
    rw [if_neg (fun hc => Nat.noConfusion hc.1)]
    have hm : sumFin (fun k => if k ≠ i ∧ k ≠ j then E k w else 0) = 1 := by omega
    rw [hm]
    omega
  · rw [ei] at h1 h3
    rw [ej] at h2 h3
    rw [ei, ej]
    rw [if_pos rfl] at h1
    rw [if_neg (by decide : ¬ ((0 : Nat) = 1))] at h2
    rw [h1]
    rw [h2]
    rw [if_neg (fun hc => Nat.noConfusion hc.2)]
    have hm : sumFin (fun k => if k ≠ i ∧ k ≠ j then E k w else 0) = 1 := by omega
    rw [hm]
    omega
  · rw [ei] at h1 h3
    rw [ej] at h2 h3
    rw [ei, ej]
    rw [if_pos rfl] at h1
    rw [if_pos rfl] at h2
    rw [h1]
    rw [if_pos ⟨rfl, rfl⟩]
    have hm : sumFin (fun k => if k ≠ i ∧ k ≠ j then E k w else 0) = 0 := by omega
    rw [hm]
    omega

/-- The funnel mass `s⁺(o,k)` of the report: the Q-mass of the row `o` over the line
    `L(o,k) = P_ik ⊔ P_jk`, the orbits whose anchor pair is `{i,k}` or `{j,k}`, read
    as `s_a + s_b` (INFORME_THEO34 §2.2): the `i`-summand is the mass over `P_ik`
    (`s_a`), the `j`-summand the mass over `P_jk` (`s_b`).  Definition (data, no
    axioms); the `s_a`/`s_b` bit decomposition itself is the missing skeleton layer. -/
def sPlus (Q : Fin 42 → Fin 42 → Nat) (o : Fin 42) (i j : Fin 7) (k : Fin 7) : Nat :=
  sumFin (fun w => if E i w = 1 ∧ E k w = 1 then Q o w else 0) +
  sumFin (fun w => if E j w = 1 ∧ E k w = 1 then Q o w else 0)

/-- The funnel sum over the third anchors is the sum, over all orbits, of the two
    funnel sides.  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem third_sum (i j : Fin 7) (_hij : i ≠ j) (Q : Fin 42 → Fin 42 → Nat) (o : Fin 42) :
    sumFin (fun k => if k ≠ i ∧ k ≠ j then sPlus Q o i j k else 0) =
      sumFin (fun w => sumFin (fun k =>
          if k ≠ i ∧ k ≠ j then (if E i w = 1 ∧ E k w = 1 then Q o w else 0) else 0)) +
      sumFin (fun w => sumFin (fun k =>
          if k ≠ i ∧ k ≠ j then (if E j w = 1 ∧ E k w = 1 then Q o w else 0) else 0)) := by
  have ek : ∀ k : Fin 7, (if k ≠ i ∧ k ≠ j then sPlus Q o i j k else 0) =
      (sumFin (fun w => if k ≠ i ∧ k ≠ j then
          (if E i w = 1 ∧ E k w = 1 then Q o w else 0) else 0) +
      sumFin (fun w => if k ≠ i ∧ k ≠ j then
          (if E j w = 1 ∧ E k w = 1 then Q o w else 0) else 0)) := by
    intro k
    if hk : k ≠ i ∧ k ≠ j then
      have a1 : sumFin (fun w => if k ≠ i ∧ k ≠ j then
          (if E i w = 1 ∧ E k w = 1 then Q o w else 0) else 0) =
          sumFin (fun w => if E i w = 1 ∧ E k w = 1 then Q o w else 0) := by
        apply sumFin_congr
        intro w
        rw [if_pos hk]
      have b1 : sumFin (fun w => if k ≠ i ∧ k ≠ j then
          (if E j w = 1 ∧ E k w = 1 then Q o w else 0) else 0) =
          sumFin (fun w => if E j w = 1 ∧ E k w = 1 then Q o w else 0) := by
        apply sumFin_congr
        intro w
        rw [if_pos hk]
      rw [if_pos hk, a1, b1]
      rfl
    else
      have a0 : sumFin (fun w => if k ≠ i ∧ k ≠ j then
          (if E i w = 1 ∧ E k w = 1 then Q o w else 0) else 0) = 0 := by
        have hz : sumFin (fun w => if k ≠ i ∧ k ≠ j then
            (if E i w = 1 ∧ E k w = 1 then Q o w else 0) else 0) =
            sumFin (fun _ : Fin 42 => (0 : Nat)) := by
          apply sumFin_congr
          intro w
          rw [if_neg hk]
        rw [hz, sumFin_zero]
      have b0 : sumFin (fun w => if k ≠ i ∧ k ≠ j then
          (if E j w = 1 ∧ E k w = 1 then Q o w else 0) else 0) = 0 := by
        have hz : sumFin (fun w => if k ≠ i ∧ k ≠ j then
            (if E j w = 1 ∧ E k w = 1 then Q o w else 0) else 0) =
            sumFin (fun _ : Fin 42 => (0 : Nat)) := by
          apply sumFin_congr
          intro w
          rw [if_neg hk]
        rw [hz, sumFin_zero]
      rw [a0, b0, if_neg hk]
  rw [sumFin_congr ek, sumFin_add]
  have ei : sumFin (fun k => sumFin (fun w => if k ≠ i ∧ k ≠ j then
      (if E i w = 1 ∧ E k w = 1 then Q o w else 0) else 0)) =
      sumFin (fun w => sumFin (fun k => if k ≠ i ∧ k ≠ j then
          (if E i w = 1 ∧ E k w = 1 then Q o w else 0) else 0)) :=
    sumFin_swap_rect (fun (k : Fin 7) (w : Fin 42) =>
      if k ≠ i ∧ k ≠ j then (if E i w = 1 ∧ E k w = 1 then Q o w else 0) else 0)
  have ej : sumFin (fun k => sumFin (fun w => if k ≠ i ∧ k ≠ j then
      (if E j w = 1 ∧ E k w = 1 then Q o w else 0) else 0)) =
      sumFin (fun w => sumFin (fun k => if k ≠ i ∧ k ≠ j then
          (if E j w = 1 ∧ E k w = 1 then Q o w else 0) else 0)) :=
    sumFin_swap_rect (fun (k : Fin 7) (w : Fin 42) =>
      if k ≠ i ∧ k ≠ j then (if E j w = 1 ∧ E k w = 1 then Q o w else 0) else 0)
  rw [ei, ej]

/-! ## The row identity (F) -/

/-- **(F) Row identity** (INFORME_DIAG2 §1): for every orbit `o ∈ P_ij` of a 42-vertex
    quotient system, the sum of the five funnel masses of its row plus twice its mate
    entry is 4: `Σ_{k ≠ i,j} s⁺(o,k) + 2 · Q o (mate o) = 4`.  Soundness chain: two
    instances of (Ue) — the row masses over the two own anchor classes — regrouped per
    orbit; the mate entry is counted once by each of them.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem row_identity {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (i j : Fin 7) (hij : i ≠ j) (o : Fin 42)
    (hi : E i o = 1) (hj : E j o = 1) :
    sumFin (fun k => if k ≠ i ∧ k ≠ j then sPlus Q o i j k else 0) +
      2 * Q o (mate o) = 4 := by
  have Uei := Ue_at h o i
  have Uej := Ue_at h o j
  rw [hi] at Uei
  rw [hj] at Uej
  have hown := own_mass h i j hij o hi hj
  have hswap := third_sum i j hij Q o
  have hcomb : sumFin (fun w => (E i w + E j w) * Q o w) = 4 := by
    have e : sumFin (fun w => (E i w + E j w) * Q o w) =
        sumFin (fun w => E i w * Q o w + E j w * Q o w) :=
      sumFin_congr (fun w => Nat.add_mul (E i w) (E j w) (Q o w))
    rw [e, sumFin_add]
    omega
  have erow : sumFin (fun w => (E i w + E j w) * Q o w) =
      sumFin (fun w =>
        sumFin (fun k => if k ≠ i ∧ k ≠ j then
            (if E i w = 1 ∧ E k w = 1 then Q o w else 0) else 0) +
        sumFin (fun k => if k ≠ i ∧ k ≠ j then
            (if E j w = 1 ∧ E k w = 1 then Q o w else 0) else 0) +
        2 * (if E i w = 1 ∧ E j w = 1 then Q o w else 0)) :=
    sumFin_congr (fun w => (row_mass_eq i j hij o w).symm)
  have esp : sumFin (fun w =>
        sumFin (fun k => if k ≠ i ∧ k ≠ j then
            (if E i w = 1 ∧ E k w = 1 then Q o w else 0) else 0) +
        sumFin (fun k => if k ≠ i ∧ k ≠ j then
            (if E j w = 1 ∧ E k w = 1 then Q o w else 0) else 0) +
        2 * (if E i w = 1 ∧ E j w = 1 then Q o w else 0)) =
      sumFin (fun w => sumFin (fun k => if k ≠ i ∧ k ≠ j then
          (if E i w = 1 ∧ E k w = 1 then Q o w else 0) else 0)) +
      sumFin (fun w => sumFin (fun k => if k ≠ i ∧ k ≠ j then
          (if E j w = 1 ∧ E k w = 1 then Q o w else 0) else 0)) +
      2 * sumFin (fun w => if E i w = 1 ∧ E j w = 1 then Q o w else 0) := by
    rw [sumFin_add, sumFin_add, sumFin_mul_left]
  omega

/-- **(F) at the graph**: every flip84-invariant Conway residual satisfies the row
    identity (F) on every orbit row of its even quotient, by `quotient_forward`.
    The kernel-level use of the identity — c₁ of the report, a row violating (F)
    kills the candidate — needs the skeleton bit layer, which is out of scope here;
    this corollary is the quotient-side soundness statement that any such use
    inherits.  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem row_identity_residual {X : Matrix 84 84} (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (i j : Fin 7) (hij : i ≠ j)
    (o : Fin 42) (hi : E i o = 1) (hj : E j o = 1) :
    sumFin (fun k => if k ≠ i ∧ k ≠ j then sPlus (Q X) o i j k else 0) +
      2 * Q X o (mate o) = 4 :=
  row_identity (quotient_forward hX hinv) i j hij o hi hj

/-! ## Axiom audit -/

#print axioms sumFin_zero
#print axioms sum_split_two_points
#print axioms sum_two_values
#print axioms third_mass
#print axioms no_third
#print axioms same_anchors
#print axioms own_mass
#print axioms side_mass
#print axioms row_mass_eq
#print axioms third_sum
#print axioms row_identity
#print axioms row_identity_residual

end Z2RowIdentity
end Matrix99
