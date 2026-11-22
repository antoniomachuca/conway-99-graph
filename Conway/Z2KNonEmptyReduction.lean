/-
  Conway/Z2KNonEmptyReduction.lean

  Universal choice-free reduction of EVERY nonempty-K quotient (`K ≠ ∅`, types `r01`–`r28`)
  of Conway's 99-graph under a 1-fixed-point involution (`QuotientSystem Q S`) to the
  `B_K(2) ∪ A(10) ⊔ B(10)` decomposition anchored at any `K`-edge `c₀ = (0, 1)` (`Q 0 1 = 2`).

  Main results (all PROVED (choice-free), axioms ⊆ `[propext, Quot.sound]`, independent of
  Djematene Dj2 §3):
  1. `Q01_R_zero`: on `R₀(10) ∪ R₁(10)` (`2 ≤ x < 22`), `Q 0 x = 0`, `Q 1 x = 0`,
     `S 0 x = 0`, `S 1 x = 0`.
  2. `S1_D01`: on `D₀₁(20)` (`22 ≤ z < 42`), `Q 0 z + Q 1 z = 1`, partitioning
     `D₀₁ = A(10) ⊔ B(10)` with `A = {z ≥ 22 : Q 0 z = 1}`, `B = {z ≥ 22 : Q 1 z = 1}`,
     and `|A ∩ line(v)| = |B ∩ line(v)| = 4` for every line `v ∈ {2,3,4,5,6}`.
  3. `no_internal_K_edge`: **universal for all `K ≠ ∅`**, no pair of mates (`Mq u v = 2`)
     sharing a common neighbor (in particular inside `A` or inside `B`) can satisfy `Q u v = 2`.
  4. `row_sum_A_Q`, `row_sum_A_S`: `Q|_{A,A}` has row sum `3` and
     `Σ_{z ∈ A} S 0 z * S u z = -S 0 u` (and symmetrically on `B`).
  5. `cross_AB_QS`: every `w ∈ B` has `Σ_{z ∈ A} Q w z = 2` and
     `Σ_{z ∈ A} S 0 z * S w z = 0`.
  6. `cross_R_QS`: every `x ∈ R₀ ∪ R₁` has `Σ_{z ∈ A} Q x z = 3` and
     `Σ_{z ∈ A} S 0 z * S x z = -G 0 x`.
  7. `b1_G_sig_inv` & `b1_gauge_quad`: `G 1 u = 0` for all `u ∈ ({0, 1} ∪ D₀₁) \ {1}`, so
     negating row/col `1` in `S` on `{0, 1} ∪ D₀₁` is an exact diagonal-congruence `ℤ₂` gauge
     symmetry preserving `M_sS` and `M_rS` quadratic forms (justifying `S 1 w₀ = +1` on `B_ord[0]`).
-/
import Conway.Z2AnchorC2
import Conway.Z2CD08
import Conway.Z2R02Reduction
import Conway.Z2KNonEmptyData

namespace Matrix99
namespace Z2KNonEmptyReduction
open Z2Quotient Z2QuotientSpectrum Z2AnchorC2 Z2CD08 Z2R02Reduction Z2KNonEmptyData ConwayOrbit
open Z2Block Z2NoTwin Z2TwoTwin Z2Q0Deg3
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_split sumFin_le
  sumFin_elem_le)

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

/-! ## 1. Finite kernel tables for `B_K(2) = {0, 1}`, `R₀ ∪ R₁ = {2..21}`, `D₀₁ = {22..41}` -/

abbrev o0 : Fin 42 := ⟨0, by decide⟩
abbrev o1 : Fin 42 := ⟨1, by decide⟩

theorem b01_geom :
    Mq o0 o1 = 2 ∧ Mq o1 o0 = 2 ∧
    E ⟨0, by decide⟩ o0 = 1 ∧ E ⟨1, by decide⟩ o0 = 1 ∧
    E ⟨0, by decide⟩ o1 = 1 ∧ E ⟨1, by decide⟩ o1 = 1 ∧
    G o0 o1 = 0 ∧ G o1 o0 = 0 := by decide +kernel

theorem R_on_01 : ∀ x : Fin 42, 2 ≤ x.val → x.val < 22 →
    (E ⟨0, by decide⟩ x = 1 ∨ E ⟨1, by decide⟩ x = 1) ∧ Mq o0 x = 1 ∧ Mq o1 x = 1 := by
  decide +kernel

theorem D01_geom : ∀ z : Fin 42, 22 ≤ z.val →
    E ⟨0, by decide⟩ z = 0 ∧ E ⟨1, by decide⟩ z = 0 ∧
    Mq o0 z = 0 ∧ Mq o1 z = 0 ∧ G o0 z = 0 ∧ G o1 z = 0 := by
  decide +kernel

theorem lines26_on_01 : ∀ v : Fin 7, 2 ≤ v.val →
    E v o0 = 0 ∧ E v o1 = 0 ∧ g v o0 = 0 ∧ g v o1 = 0 := by
  decide +kernel

theorem D01_count : sumFin (fun z : Fin 42 => if 22 ≤ z.val then 1 else 0) = 20 := by
  decide +kernel

/-! ## 2. Exact `R₀ ∪ R₁` vanishing and `S1` partition `D₀₁ = A(10) ⊔ B(10)` -/

/-- Split a `sumFin` by extracting a single term `a`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem sumFin_extract {n : Nat} (f : Fin n → Nat) (a : Fin n) :
    sumFin f = f a + sumFin (fun w => if w = a then 0 else f w) := by
  have h := sumFin_add (fun w => if w = a then f w else 0) (fun w => if w = a then 0 else f w)
  rw [sumFin_eq_single a f] at h
  rw [← h]
  exact sumFin_congr (fun w => by if hw : w = a then simp [hw] else simp [hw])

/-- For `h : QuotientSystem Q S` with `Q 0 1 = 2`, `Q 0 x = 0` on `R₀ ∪ R₁`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem Q0_R_zero (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (x : Fin 42) (hx1 : 2 ≤ x.val) (hx2 : x.val < 22) : Q o0 x = 0 := by
  have hR := (R_on_01 x hx1 hx2).1
  have hUe := h.2.2.2.2.2.1
  have hg := b01_geom
  have hne : x ≠ o1 := fun e => by have : x.val = 1 := congrArg Fin.val e; omega
  rcases hR with hE0 | hE1
  · have hsum := hUe o0 ⟨0, by decide⟩
    rw [hg.2.2.1, sumFin_extract (fun w => E ⟨0, by decide⟩ w * Q o0 w) o1,
        hg.2.2.2.2.1, hK] at hsum
    have hle := sumFin_elem_le (fun w => if w = o1 then 0 else E ⟨0, by decide⟩ w * Q o0 w) x
    rw [if_neg hne, hE0] at hle
    omega
  · have hsum := hUe o0 ⟨1, by decide⟩
    rw [hg.2.2.2.1, sumFin_extract (fun w => E ⟨1, by decide⟩ w * Q o0 w) o1,
        hg.2.2.2.2.2.1, hK] at hsum
    have hle := sumFin_elem_le (fun w => if w = o1 then 0 else E ⟨1, by decide⟩ w * Q o0 w) x
    rw [if_neg hne, hE1] at hle
    omega

/-- Identically `Q 1 x = 0` on `R₀ ∪ R₁`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem Q1_R_zero (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (x : Fin 42) (hx1 : 2 ≤ x.val) (hx2 : x.val < 22) : Q o1 x = 0 := by
  have hK1 : Q o1 o0 = 2 := by rw [h.2.2.1, hK]
  have hR := (R_on_01 x hx1 hx2).1
  have hUe := h.2.2.2.2.2.1
  have hg := b01_geom
  have hne : x ≠ o0 := fun e => by have : x.val = 0 := congrArg Fin.val e; omega
  rcases hR with hE0 | hE1
  · have hsum := hUe o1 ⟨0, by decide⟩
    rw [hg.2.2.2.2.1, sumFin_extract (fun w => E ⟨0, by decide⟩ w * Q o1 w) o0,
        hg.2.2.1, hK1] at hsum
    have hle := sumFin_elem_le (fun w => if w = o0 then 0 else E ⟨0, by decide⟩ w * Q o1 w) x
    rw [if_neg hne, hE0] at hle
    omega
  · have hsum := hUe o1 ⟨1, by decide⟩
    rw [hg.2.2.2.2.2.1, sumFin_extract (fun w => E ⟨1, by decide⟩ w * Q o1 w) o0,
        hg.2.2.2.1, hK1] at hsum
    have hle := sumFin_elem_le (fun w => if w = o0 then 0 else E ⟨1, by decide⟩ w * Q o1 w) x
    rw [if_neg hne, hE1] at hle
    omega

/-- Helper: `Q o w ≠ 1 → S o w = 0`. PROVED (choice-free), axioms `[propext]`. -/
theorem S_eq_zero_of_Q_ne_one (h : QuotientSystem Q S) (o w : Fin 42) (hne : Q o w ≠ 1) :
    S o w = 0 := by
  have hiff := h.2.2.2.2.2.2.2.2.2.2 o w
  have hr := h.2.2.2.2.2.2.1 o w
  rcases hr with e | e | e
  · exfalso; exact hne (hiff.mpr (by rw [e]; decide))
  · exact e
  · exfalso; exact hne (hiff.mpr (by rw [e]; decide))

/-- `Q 0 x = 0`, `Q 1 x = 0`, `S 0 x = 0`, `S 1 x = 0` on `R₀ ∪ R₁`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem Q01_R_zero (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (x : Fin 42) (hx1 : 2 ≤ x.val) (hx2 : x.val < 22) :
    Q o0 x = 0 ∧ Q o1 x = 0 ∧ S o0 x = 0 ∧ S o1 x = 0 := by
  have h0 := Q0_R_zero h hK x hx1 hx2
  have h1 := Q1_R_zero h hK x hx1 hx2
  exact ⟨h0, h1, S_eq_zero_of_Q_ne_one h o0 x (by omega), S_eq_zero_of_Q_ne_one h o1 x (by omega)⟩

/-- `Q 0 w * Q 1 w = 0` for every orbit `w : Fin 42`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem Q0_Q1_prod_zero (h : QuotientSystem Q S) (hK : Q o0 o1 = 2) (w : Fin 42) :
    Q o0 w * Q o1 w = 0 := by
  have hU := h.2.2.2.2.1 o0 o1
  have hne : o0 ≠ o1 := by decide
  rw [if_neg hne, hK, b01_geom.1] at hU
  have hle := sumFin_elem_le (fun z => Q o0 z * Q z o1) w
  rw [h.2.2.1 w o1] at hle
  omega

/-- On `D₀₁` (`22 ≤ z`), `Q 0 z ≤ 1` and `Q 1 z ≤ 1`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem Q01_le_one_D01 (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (z : Fin 42) (hz : 22 ≤ z.val) : Q o0 z ≤ 1 ∧ Q o1 z ≤ 1 := by
  have he := evenSys_of h
  have hle0 := h.1 o0 z
  have hle1 := h.1 o1 z
  constructor
  · if h2 : Q o0 z = 2 then
      have eq := partner_unique he o0 o1 z hK h2
      have : z.val = 1 := congrArg Fin.val eq
      omega
    else omega
  · if h2 : Q o1 z = 2 then
      have hK1 : Q o1 o0 = 2 := by rw [h.2.2.1, hK]
      have eq := partner_unique he o1 o0 z hK1 h2
      have : z.val = 0 := congrArg Fin.val eq
      omega
    else omega

/-- Sum of `Q 0 z` over `D₀₁` is `10`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem sum_Q0_D01 (h : QuotientSystem Q S) (hK : Q o0 o1 = 2) :
    sumFin (fun z : Fin 42 => if 22 ≤ z.val then Q o0 z else 0) = 10 := by
  have hrow := h.2.2.2.1 o0
  rw [sumFin_extract (fun z => Q o0 z) o1, hK] at hrow
  have heq : sumFin (fun z : Fin 42 => if z = o1 then 0 else Q o0 z) =
      sumFin (fun z : Fin 42 => if 22 ≤ z.val then Q o0 z else 0) := by
    apply sumFin_congr; intro z
    if h1 : z = o1 then
      subst h1; rw [if_pos rfl, if_neg (by decide)]
    else if h0 : z = o0 then
      subst h0; rw [if_neg h1, if_neg (by decide), h.2.1]
    else if h22 : 22 ≤ z.val then
      rw [if_neg h1, if_pos h22]
    else
      have hx1 : 2 ≤ z.val := by
        have h0v : z.val ≠ 0 := fun e => h0 (Fin.ext e)
        have h1v : z.val ≠ 1 := fun e => h1 (Fin.ext e)
        omega
      rw [if_neg h1, if_neg h22, Q0_R_zero h hK z hx1 (by omega)]
  rw [heq] at hrow
  omega

/-- Sum of `Q 1 z` over `D₀₁` is `10`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem sum_Q1_D01 (h : QuotientSystem Q S) (hK : Q o0 o1 = 2) :
    sumFin (fun z : Fin 42 => if 22 ≤ z.val then Q o1 z else 0) = 10 := by
  have hrow := h.2.2.2.1 o1
  have hK1 : Q o1 o0 = 2 := by rw [h.2.2.1, hK]
  rw [sumFin_extract (fun z => Q o1 z) o0, hK1] at hrow
  have heq : sumFin (fun z : Fin 42 => if z = o0 then 0 else Q o1 z) =
      sumFin (fun z : Fin 42 => if 22 ≤ z.val then Q o1 z else 0) := by
    apply sumFin_congr; intro z
    if h0 : z = o0 then
      subst h0; rw [if_pos rfl, if_neg (by decide)]
    else if h1 : z = o1 then
      subst h1; rw [if_neg h0, if_neg (by decide), h.2.1]
    else if h22 : 22 ≤ z.val then
      rw [if_neg h0, if_pos h22]
    else
      have hx1 : 2 ≤ z.val := by
        have h0v : z.val ≠ 0 := fun e => h0 (Fin.ext e)
        have h1v : z.val ≠ 1 := fun e => h1 (Fin.ext e)
        omega
      rw [if_neg h0, if_neg h22, Q1_R_zero h hK z hx1 (by omega)]
  rw [heq] at hrow
  omega

/-- Exact `S1` partition on `D₀₁(20)`: every `z ≥ 22` satisfies `Q 0 z + Q 1 z = 1`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem S1_D01 (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (z : Fin 42) (hz : 22 ≤ z.val) : Q o0 z + Q o1 z = 1 := by
  have hle : ∀ w : Fin 42, (if 22 ≤ w.val then Q o0 w + Q o1 w else 0) ≤
      (if 22 ≤ w.val then 1 else 0) := by
    intro w
    if hw : 22 ≤ w.val then
      rw [if_pos hw, if_pos hw]
      have ⟨h0, h1⟩ := Q01_le_one_D01 h hK w hw
      have hp := Q0_Q1_prod_zero h hK w
      have c0 : Q o0 w = 0 ∨ Q o0 w = 1 := by omega
      have c1 : Q o1 w = 0 ∨ Q o1 w = 1 := by omega
      rcases c0 with e0 | e0 <;> rcases c1 with e1 | e1
      · omega
      · omega
      · omega
      · rw [e0, e1] at hp; omega
    else
      rw [if_neg hw, if_neg hw]
      exact Nat.le_refl 0
  have hs : sumFin (fun w : Fin 42 => if 22 ≤ w.val then 1 else 0) ≤
      sumFin (fun w : Fin 42 => if 22 ≤ w.val then Q o0 w + Q o1 w else 0) := by
    have hadd : sumFin (fun w : Fin 42 => if 22 ≤ w.val then Q o0 w + Q o1 w else 0) =
        sumFin (fun w : Fin 42 => if 22 ≤ w.val then Q o0 w else 0) +
        sumFin (fun w : Fin 42 => if 22 ≤ w.val then Q o1 w else 0) := by
      rw [← sumFin_add]
      exact sumFin_congr (fun w => by if hw : 22 ≤ w.val then simp [hw] else simp [hw])
    rw [hadd, sum_Q0_D01 h hK, sum_Q1_D01 h hK, D01_count]
    omega
  have heq := sumFin_eq_of_le _ _ hle hs z
  rw [if_pos hz, if_pos hz] at heq
  exact heq

/-- Each line `v ∈ {2..6}` meets `A` in exactly `4` orbits and `B` in exactly `4` orbits.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem AB_line_count (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (v : Fin 7) (hv : 2 ≤ v.val) :
    sumFin (fun z : Fin 42 => if 22 ≤ z.val then E v z * Q o0 z else 0) = 4 ∧
    sumFin (fun z : Fin 42 => if 22 ≤ z.val then E v z * Q o1 z else 0) = 4 := by
  have hUe := h.2.2.2.2.2.1
  have hl := lines26_on_01 v hv
  constructor
  · have h0 := hUe o0 v
    rw [hl.1] at h0
    have heq : sumFin (fun z : Fin 42 => E v z * Q o0 z) =
        sumFin (fun z : Fin 42 => if 22 ≤ z.val then E v z * Q o0 z else 0) := by
      apply sumFin_congr; intro z
      if hz : 22 ≤ z.val then rw [if_pos hz]
      else
        rw [if_neg hz]
        if hz0 : z = o0 then subst hz0; rw [hl.1]; simp
        else if hz1 : z = o1 then subst hz1; rw [hl.2.1]; simp
        else
          have hx1 : 2 ≤ z.val := by
            have a : z.val ≠ 0 := fun e => hz0 (Fin.ext e)
            have b : z.val ≠ 1 := fun e => hz1 (Fin.ext e)
            omega
          rw [Q0_R_zero h hK z hx1 (by omega)]; simp
    rw [← heq]; omega
  · have h1 := hUe o1 v
    rw [hl.2.1] at h1
    have heq : sumFin (fun z : Fin 42 => E v z * Q o1 z) =
        sumFin (fun z : Fin 42 => if 22 ≤ z.val then E v z * Q o1 z else 0) := by
      apply sumFin_congr; intro z
      if hz : 22 ≤ z.val then rw [if_pos hz]
      else
        rw [if_neg hz]
        if hz0 : z = o0 then subst hz0; rw [hl.1]; simp
        else if hz1 : z = o1 then subst hz1; rw [hl.2.1]; simp
        else
          have hx1 : 2 ≤ z.val := by
            have a : z.val ≠ 0 := fun e => hz0 (Fin.ext e)
            have b : z.val ≠ 1 := fun e => hz1 (Fin.ext e)
            omega
          rw [Q1_R_zero h hK z hx1 (by omega)]; simp
    rw [← heq]; omega

/-! ## 3. Universal `no internal K-edge` theorem (valid for ALL `K ≠ ∅`, `r01`–`r28`!) -/

/-- Universal theorem: in ANY `QuotientSystem Q S`, if `u` and `v` share a common neighbor `b`
    with `Q b u ≥ 1` and `Q b v ≥ 1` and `Mq u v = 2` (mate pair), then `Q u v ≤ 1`.
    In particular, NO `K`-edge can lie inside `A = N_Q(0)` or inside `B = N_Q(1)`!
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem no_internal_K_edge (h : QuotientSystem Q S) (b u v : Fin 42)
    (hu : 1 ≤ Q b u) (hv : 1 ≤ Q b v) (hm : Mq u v = 2) : Q u v ≤ 1 := by
  have hle := h.1 u v
  if h2 : Q u v = 2 then
    exfalso
    have hne : u ≠ v := fun e => by subst e; have := h.2.1 u; omega
    have hU := h.2.2.2.2.1 u v
    rw [if_neg hne, h2, hm] at hU
    have hterm := sumFin_elem_le (fun w => Q u w * Q w v) b
    rw [h.2.2.1 u b] at hterm
    have hpos : 1 ≤ Q b u * Q b v := Nat.mul_le_mul hu hv
    omega
  else omega

/-! ## 4. Exact row sums on `A`, cross `A`–`B`, and cross `A`–`(R₀ ∪ R₁)` -/

/-- For every `u ∈ A` (`22 ≤ u` and `Q 0 u = 1`), `Σ_{z ∈ A} Q u z = 3`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem row_sum_A_Q (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (u : Fin 42) (hu22 : 22 ≤ u.val) (huA : Q o0 u = 1) :
    sumFin (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o0 z = 1 then Q u z else 0) = 3 := by
  have hU := h.2.2.2.2.1 o0 u
  have hne : o0 ≠ u := fun e => by have : 0 = u.val := congrArg Fin.val e; omega
  have hmq := (D01_geom u hu22).2.2.1
  rw [if_neg hne, huA, hmq] at hU
  have hQ1u : Q o1 u = 0 := by have := S1_D01 h hK u hu22; omega
  have heq : sumFin (fun w : Fin 42 => Q o0 w * Q w u) =
      sumFin (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o0 z = 1 then Q u z else 0) := by
    apply sumFin_congr; intro z
    if h0 : z = o0 then
      subst h0; rw [h.2.1, if_neg (fun hp => by have : (0 : Nat) ≥ 22 := hp.1; omega)]; simp
    else if h1 : z = o1 then
      subst h1; rw [hQ1u, if_neg (fun hp => by have : (1 : Nat) ≥ 22 := hp.1; omega)]; simp
    else if h22 : 22 ≤ z.val then
      have hle := (Q01_le_one_D01 h hK z h22).1
      if hzA : Q o0 z = 1 then
        rw [if_pos ⟨h22, hzA⟩, hzA, Nat.one_mul, h.2.2.1]
      else
        have hz0 : Q o0 z = 0 := by omega
        rw [if_neg (fun hp => hzA hp.2), hz0]; simp
    else
      have hx1 : 2 ≤ z.val := by
        have a : z.val ≠ 0 := fun e => h0 (Fin.ext e)
        have b : z.val ≠ 1 := fun e => h1 (Fin.ext e)
        omega
      rw [Q0_R_zero h hK z hx1 (by omega), if_neg (fun hp => h22 hp.1)]; simp
  rw [← heq]; omega

/-- For every `u ∈ A`, `Σ_{z ∈ A} S 0 z * S u z = -S 0 u`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem row_sum_A_S (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (u : Fin 42) (hu22 : 22 ≤ u.val) (_huA : Q o0 u = 1) :
    sumI (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o0 z = 1 then S o0 z * S u z else 0) = -S o0 u := by
  have hS := h.2.2.2.2.2.2.2.2.1 o0 u
  have hne : o0 ≠ u := fun e => by have : 0 = u.val := congrArg Fin.val e; omega
  have hG := (D01_geom u hu22).2.2.2.2.1
  rw [if_neg hne, hG] at hS
  have heq : sumI (fun w : Fin 42 => S o0 w * S w u) =
      sumI (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o0 z = 1 then S o0 z * S u z else 0) := by
    apply sumI_congr; intro z
    if h0 : z = o0 then
      subst h0; rw [S_eq_zero_of_Q_ne_one h o0 o0 (by rw [h.2.1]; decide), if_neg (fun hp => by have : (0 : Nat) ≥ 22 := hp.1; omega)]; simp
    else if h1 : z = o1 then
      subst h1; rw [S_eq_zero_of_Q_ne_one h o0 o1 (by rw [hK]; decide), if_neg (fun hp => by have : (1 : Nat) ≥ 22 := hp.1; omega)]; simp
    else if h22 : 22 ≤ z.val then
      if hzA : Q o0 z = 1 then
        rw [if_pos ⟨h22, hzA⟩, h.2.2.2.2.2.2.2.1 z u]
      else
        rw [S_eq_zero_of_Q_ne_one h o0 z hzA, if_neg (fun hp => hzA hp.2)]; simp
    else
      have hx1 : 2 ≤ z.val := by
        have a : z.val ≠ 0 := fun e => h0 (Fin.ext e)
        have b : z.val ≠ 1 := fun e => h1 (Fin.ext e)
        omega
      rw [(Q01_R_zero h hK z hx1 (by omega)).2.2.1, if_neg (fun hp => h22 hp.1)]; simp
  rw [← heq]; omega

/-- For every `w ∈ B` (`22 ≤ w` and `Q 1 w = 1`), `Σ_{z ∈ A} Q w z = 2` and
    `Σ_{z ∈ A} S 0 z * S w z = 0`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem cross_AB_QS (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (w : Fin 42) (hw22 : 22 ≤ w.val) (hwB : Q o1 w = 1) :
    sumFin (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o0 z = 1 then Q w z else 0) = 2 ∧
    sumI (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o0 z = 1 then S o0 z * S w z else 0) = 0 := by
  have hQ0w : Q o0 w = 0 := by have := S1_D01 h hK w hw22; omega
  have hS0w : S o0 w = 0 := S_eq_zero_of_Q_ne_one h o0 w (by omega)
  have hne : o0 ≠ w := fun e => by have : 0 = w.val := congrArg Fin.val e; omega
  constructor
  · have hU := h.2.2.2.2.1 o0 w
    rw [if_neg hne, hQ0w, (D01_geom w hw22).2.2.1,
        sumFin_extract (fun z => Q o0 z * Q z w) o1, hK, hwB] at hU
    have heq : sumFin (fun z : Fin 42 => if z = o1 then 0 else Q o0 z * Q z w) =
        sumFin (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o0 z = 1 then Q w z else 0) := by
      apply sumFin_congr; intro z
      if h1 : z = o1 then
        subst h1; rw [if_pos rfl, if_neg (fun hp => by have : (1 : Nat) ≥ 22 := hp.1; omega)]
      else if h0 : z = o0 then
        subst h0; rw [if_neg h1, if_neg (fun hp => by have : (0 : Nat) ≥ 22 := hp.1; omega), h.2.1]; simp
      else if h22 : 22 ≤ z.val then
        have hle := (Q01_le_one_D01 h hK z h22).1
        if hzA : Q o0 z = 1 then
          rw [if_neg h1, if_pos ⟨h22, hzA⟩, hzA, Nat.one_mul, h.2.2.1]
        else
          have hz0 : Q o0 z = 0 := by omega
          rw [if_neg h1, if_neg (fun hp => hzA hp.2), hz0]; simp
      else
        have hx1 : 2 ≤ z.val := by
          have a : z.val ≠ 0 := fun e => h0 (Fin.ext e)
          have b : z.val ≠ 1 := fun e => h1 (Fin.ext e)
          omega
        rw [if_neg h1, if_neg (fun hp => h22 hp.1), Q0_R_zero h hK z hx1 (by omega)]; simp
    rw [heq] at hU
    omega
  · have hS := h.2.2.2.2.2.2.2.2.1 o0 w
    rw [if_neg hne, hS0w, (D01_geom w hw22).2.2.2.2.1] at hS
    have heq : sumI (fun z : Fin 42 => S o0 z * S z w) =
        sumI (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o0 z = 1 then S o0 z * S w z else 0) := by
      apply sumI_congr; intro z
      if h0 : z = o0 then
        subst h0; rw [S_eq_zero_of_Q_ne_one h o0 o0 (by rw [h.2.1]; decide), if_neg (fun hp => by have : (0 : Nat) ≥ 22 := hp.1; omega)]; simp
      else if h1 : z = o1 then
        subst h1; rw [S_eq_zero_of_Q_ne_one h o0 o1 (by rw [hK]; decide), if_neg (fun hp => by have : (1 : Nat) ≥ 22 := hp.1; omega)]; simp
      else if h22 : 22 ≤ z.val then
        if hzA : Q o0 z = 1 then
          rw [if_pos ⟨h22, hzA⟩, h.2.2.2.2.2.2.2.1 z w]
        else
          rw [S_eq_zero_of_Q_ne_one h o0 z hzA, if_neg (fun hp => hzA hp.2)]; simp
      else
        have hx1 : 2 ≤ z.val := by
          have a : z.val ≠ 0 := fun e => h0 (Fin.ext e)
          have b : z.val ≠ 1 := fun e => h1 (Fin.ext e)
          omega
        rw [(Q01_R_zero h hK z hx1 (by omega)).2.2.1, if_neg (fun hp => h22 hp.1)]; simp
    rw [← heq]; omega

/-- For every `x ∈ R₀ ∪ R₁` (`2 ≤ x < 22`), `Σ_{z ∈ A} Q x z = 3` and
    `Σ_{z ∈ A} S 0 z * S x z = -G 0 x`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem cross_R_QS (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (x : Fin 42) (hx1 : 2 ≤ x.val) (hx2 : x.val < 22) :
    sumFin (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o0 z = 1 then Q x z else 0) = 3 ∧
    sumI (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o0 z = 1 then S o0 z * S x z else 0) = -G o0 x := by
  have ⟨hQ0x, hQ1x, hS0x, _⟩ := Q01_R_zero h hK x hx1 hx2
  have hne : o0 ≠ x := fun e => by have : 0 = x.val := congrArg Fin.val e; omega
  constructor
  · have hU := h.2.2.2.2.1 o0 x
    rw [if_neg hne, hQ0x, (R_on_01 x hx1 hx2).2.1] at hU
    have heq : sumFin (fun z : Fin 42 => Q o0 z * Q z x) =
        sumFin (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o0 z = 1 then Q x z else 0) := by
      apply sumFin_congr; intro z
      if h0 : z = o0 then
        subst h0; rw [h.2.1, if_neg (fun hp => by have : (0 : Nat) ≥ 22 := hp.1; omega)]; simp
      else if h1 : z = o1 then
        subst h1; rw [hQ1x, if_neg (fun hp => by have : (1 : Nat) ≥ 22 := hp.1; omega)]; simp
      else if h22 : 22 ≤ z.val then
        have hle := (Q01_le_one_D01 h hK z h22).1
        if hzA : Q o0 z = 1 then
          rw [if_pos ⟨h22, hzA⟩, hzA, Nat.one_mul, h.2.2.1]
        else
          have hz0 : Q o0 z = 0 := by omega
          rw [if_neg (fun hp => hzA hp.2), hz0]; simp
      else
        have hz1 : 2 ≤ z.val := by
          have a : z.val ≠ 0 := fun e => h0 (Fin.ext e)
          have b : z.val ≠ 1 := fun e => h1 (Fin.ext e)
          omega
        rw [Q0_R_zero h hK z hz1 (by omega), if_neg (fun hp => h22 hp.1)]; simp
    rw [← heq]; omega
  · have hS := h.2.2.2.2.2.2.2.2.1 o0 x
    rw [if_neg hne, hS0x] at hS
    have heq : sumI (fun z : Fin 42 => S o0 z * S z x) =
        sumI (fun z : Fin 42 => if 22 ≤ z.val ∧ Q o0 z = 1 then S o0 z * S x z else 0) := by
      apply sumI_congr; intro z
      if h0 : z = o0 then
        subst h0; rw [S_eq_zero_of_Q_ne_one h o0 o0 (by rw [h.2.1]; decide), if_neg (fun hp => by have : (0 : Nat) ≥ 22 := hp.1; omega)]; simp
      else if h1 : z = o1 then
        subst h1; rw [S_eq_zero_of_Q_ne_one h o0 o1 (by rw [hK]; decide), if_neg (fun hp => by have : (1 : Nat) ≥ 22 := hp.1; omega)]; simp
      else if h22 : 22 ≤ z.val then
        if hzA : Q o0 z = 1 then
          rw [if_pos ⟨h22, hzA⟩, h.2.2.2.2.2.2.2.1 z x]
        else
          rw [S_eq_zero_of_Q_ne_one h o0 z hzA, if_neg (fun hp => hzA hp.2)]; simp
      else
        have hz1 : 2 ≤ z.val := by
          have a : z.val ≠ 0 := fun e => h0 (Fin.ext e)
          have b : z.val ≠ 1 := fun e => h1 (Fin.ext e)
          omega
        rw [(Q01_R_zero h hK z hz1 (by omega)).2.2.1, if_neg (fun hp => h22 hp.1)]; simp
    rw [← heq]; omega

/-! ## 5. Exact `ℤ₂` gauge symmetry `S 1 w₀ = +1` on `U22 = {0, 1} ∪ D₀₁` -/

/-- Diagonal sign vector `σ(u) = -1` if `u = 1` else `+1`. -/
def sigB1 (u : Fin 42) : Int := if u = o1 then -1 else 1

/-- On `U22 = {0, 1} ∪ D₀₁`, `G u v` is invariant under diagonal conjugation by `sigB1`
    (because `G 1 u = 0` for all `u ∈ U22 \ {1}`).
    PROVED (choice-free), axioms `[propext]`. -/
theorem b1_G_sig_inv : ∀ u v : Fin 42,
    (u = o0 ∨ u = o1 ∨ 22 ≤ u.val) → (v = o0 ∨ v = o1 ∨ 22 ≤ v.val) →
    sigB1 u * sigB1 v * G u v = G u v := by decide +kernel

/-- Conjugating `S` by `sigB1` on any subset `I : Fin m → Fin 42` contained in `U22`
    preserves quadratic forms of `M_sS = 12 I - G - 4 S` and `M_rS = 12 I - G + 3 S`
    identically (`vᵀ M(S') v = (σ⊙v)ᵀ M(S) (σ⊙v)`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem b1_gauge_quad {m : Nat} (I : Fin m → Fin 42)
    (hI : ∀ a, I a = o0 ∨ I a = o1 ∨ 22 ≤ (I a).val)
    (S : Fin 42 → Fin 42 → Int) (c : Int) (v : Fin m → Int) :
    let S' : Fin 42 → Fin 42 → Int := fun x y => sigB1 x * sigB1 y * S x y
    let M : Fin 42 → Fin 42 → Int := fun x y => (if x = y then 12 else 0) - G x y + c * S x y
    let M' : Fin 42 → Fin 42 → Int := fun x y => (if x = y then 12 else 0) - G x y + c * S' x y
    quad M' I v = quad M I (fun a => sigB1 (I a) * v a) := by
  intro S' M M'
  unfold quad
  apply sumI_congr; intro a
  apply sumI_congr; intro b
  have hG : sigB1 (I a) * sigB1 (I b) * G (I a) (I b) = G (I a) (I b) :=
    b1_G_sig_inv (I a) (I b) (hI a) (hI b)
  have hsq : ∀ x : Fin 42, sigB1 x * sigB1 x = 1 := fun x => by
    unfold sigB1; split <;> decide
  have hdiag : sigB1 (I a) * sigB1 (I b) * (if I a = I b then (12 : Int) else 0) =
      (if I a = I b then (12 : Int) else 0) := by
    if hab : I a = I b then
      rw [if_pos hab, hab, hsq (I b), Int.one_mul]
    else
      rw [if_neg hab, Int.mul_zero]
  dsimp only [M, M', S']
  have hS_term : (sigB1 (I a) * v a) * (sigB1 (I b) * v b) * (c * S (I a) (I b)) =
      v a * v b * (c * (sigB1 (I a) * sigB1 (I b) * S (I a) (I b))) := by ac_rfl
  have hG_term : (sigB1 (I a) * v a) * (sigB1 (I b) * v b) * G (I a) (I b) =
      v a * v b * (sigB1 (I a) * sigB1 (I b) * G (I a) (I b)) := by ac_rfl
  have hD_term : (sigB1 (I a) * v a) * (sigB1 (I b) * v b) * (if I a = I b then (12 : Int) else 0) =
      v a * v b * (sigB1 (I a) * sigB1 (I b) * (if I a = I b then (12 : Int) else 0)) := by ac_rfl
  rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, hS_term, hG_term, hD_term, hG, hdiag]

/-! ## 6. Kernel check: `(So)` eliminates 5/9 canonical `A(10)` classes; exact valid-`η` counts -/

/-- Allocation-free bit-mask `(So)` check on a precomputed `5 × 10` matrix `rows` of `g v o`. -/
def rowSumMask (row : List Int) (mask : Nat) : Int :=
  match row with
  | [] => 0
  | x :: xs => (if mask % 2 == 1 then x else -x) + rowSumMask xs (mask / 2)

def countSoLoop (rows : List (List Int)) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
      let ok := rows.all fun r => rowSumMask r n == 0
      countSoLoop rows n (if ok then acc + 1 else acc)

/-- Precompute the `5 × 10` matrix of `g v o` for `v ∈ {2,3,4,5,6}` and `o ∈ A`, then count
    all `1024` sign vectors `η ∈ {-1, +1}^10` satisfying `(So)` on all 5 lines. -/
def countSoEtas (A : List Nat) : Nat :=
  let lines : List (Fin 7) :=
    [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]
  let rows : List (List Int) := lines.map fun v =>
    A.map fun o => if h : o < 42 then g v ⟨o, h⟩ else 0
  countSoLoop rows 1024 0

/-- Per-class kernel checks (split across 9 declarations so kernel footprint stays minimal).
    5/9 classes have `0` valid `(So)` sign vectors; the 4 surviving classes have exact counts
    `12, 12, 12, 14` (collapsing under `Stab(A)` to the `9` canonical `(A, η)` cases).
    All PROVED (choice-free), axioms `[propext]` (or none). -/
theorem canA_so_0_dead : countSoEtas [22, 23, 24, 25, 32, 33, 38, 39, 40, 41] = 0 := by decide +kernel
theorem canA_so_1_dead : countSoEtas [22, 23, 24, 25, 32, 34, 36, 38, 40, 41] = 0 := by decide +kernel
theorem canA_so_2_live : countSoEtas [22, 23, 24, 25, 32, 34, 36, 39, 40, 41] = 12 := by decide +kernel
theorem canA_so_3_live : countSoEtas [22, 23, 24, 26, 30, 34, 36, 38, 40, 41] = 12 := by decide +kernel
theorem canA_so_4_dead : countSoEtas [22, 23, 24, 26, 30, 34, 36, 39, 40, 41] = 0 := by decide +kernel
theorem canA_so_5_live : countSoEtas [22, 24, 26, 28, 30, 32, 34, 36, 38, 40] = 12 := by decide +kernel
theorem canA_so_6_dead : countSoEtas [22, 24, 26, 28, 30, 32, 34, 36, 38, 41] = 0 := by decide +kernel
theorem canA_so_7_live : countSoEtas [22, 24, 26, 28, 30, 32, 34, 36, 39, 41] = 14 := by decide +kernel
theorem canA_so_8_dead : countSoEtas [22, 24, 26, 28, 30, 32, 35, 37, 38, 41] = 0 := by decide +kernel

/-! ## 7. Gap 1 — WLOG relabelling of an arbitrary `K`-edge to `(0, 1)` (`o0 = 0, o1 = 1`) -/

/-- Edge-index endpoints `(i, j)` (`0 ≤ i < j < 7`) of base `c : Fin 21`. -/
def baseE1 (c : Fin 21) : Fin 7 :=
  if c.val < 6 then ⟨0, by decide⟩
  else if c.val < 11 then ⟨1, by decide⟩
  else if c.val < 15 then ⟨2, by decide⟩
  else if c.val < 18 then ⟨3, by decide⟩
  else if c.val < 20 then ⟨4, by decide⟩
  else ⟨5, by decide⟩

def baseE2 (c : Fin 21) : Fin 7 :=
  if h1 : c.val < 6 then ⟨c.val + 1, by omega⟩
  else if h2 : c.val < 11 then ⟨c.val - 4, by omega⟩
  else if h3 : c.val < 15 then ⟨c.val - 8, by omega⟩
  else if h4 : c.val < 18 then ⟨c.val - 11, by omega⟩
  else if h5 : c.val < 20 then ⟨c.val - 13, by omega⟩
  else ⟨6, by decide⟩

/-- Involution of `Fin 7` mapping `{0, 1}` onto `{baseE1 c, baseE2 c}`. -/
def toBase0 (c : Fin 21) (e : Fin 7) : Fin 7 :=
  let i := baseE1 c
  let j := baseE2 c
  if i.val = 0 then etr ⟨1, by decide⟩ j e
  else if i.val = 1 then etr ⟨0, by decide⟩ j e
  else etr ⟨0, by decide⟩ i (etr ⟨1, by decide⟩ j e)

/-- Induced matching-preserving permutation `Fin 14 → Fin 14` in `W(B_7)`. -/
def piToBase0 (c : Fin 21) : Fin 14 → Fin 14 := pperm (toBase0 c)

theorem piToBase0_invol : ∀ (c : Fin 21) (a : Fin 14), piToBase0 c (piToBase0 c a) = a := by
  decide +kernel

theorem piToBase0_tw : ∀ (c : Fin 21) (a : Fin 14), piToBase0 c (tw14 a) = tw14 (piToBase0 c a) := by
  decide +kernel

theorem piToBase0_maps_01 : ∀ c : Fin 21,
    (actOrb (piToBase0 c) o0 = lo c ∧ actOrb (piToBase0 c) o1 = hi c) ∨
    (actOrb (piToBase0 c) o0 = hi c ∧ actOrb (piToBase0 c) o1 = lo c) := by
  decide +kernel

/-- Gap 1 (WLOG): if a `flip84`-invariant Conway residual `X` has ANY `K`-edge `c : Fin 21`
    (`Q X (lo c) (hi c) = 2`), then there is a `W(B_7)`-relabelled residual `X'` with
    `FlipConway X'`, `Q X' 0 1 = 2`, and `Sg X' 0 1 = 0`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem WLOG_K_edge_to_01 {X : Matrix 84 84} (hC : FlipConway X)
    (hK : ∃ c : Fin 21, Z2Quotient.Q X (lo c) (hi c) = 2) :
    ∃ X' : Matrix 84 84, FlipConway X' ∧
      Z2Quotient.Q X' o0 o1 = 2 ∧ Z2Quotient.Sg X' o0 o1 = 0 := by
  obtain ⟨c, hc⟩ := hK
  let π := piToBase0 c
  have hinv := piToBase0_invol c
  have htw := piToBase0_tw c
  have hinj : Function.Injective π := fun a b e => by
    have h1 := congrArg π e; dsimp only [π] at h1; rw [hinv a, hinv b] at h1; exact h1
  have hC' : FlipConway (pullX X (rhoP π)) :=
    r02_relabel_preserves hinv hinv htw hC
  have hQ' : Z2Quotient.Q (pullX X (rhoP π)) o0 o1 = 2 := by
    rw [Q_pullX hinj htw hC.2 o0 o1]
    rcases piToBase0_maps_01 c with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact hc
    · rw [h0, h1, Q_symm hC.1 hC.2]; exact hc
  have hS' : Z2Quotient.Sg (pullX X (rhoP π)) o0 o1 = 0 :=
    S_eq_zero_of_Q_ne_one (quotient_forward hC'.1 hC'.2) o0 o1 (by omega)
  exact ⟨pullX X (rhoP π), hC', hQ', hS'⟩

/-! ## 8. Gap 3 & Gap 4 — `Stab(A, η)` invariance, global `s(b1, w0) = +1` on `U22`, and `(So)` on `B ∩ L_v` -/

/-- Gap 3 (`Stab(A, η)` invariance): any `W(B_7)` relabelling `π` fixing `{o0, o1}` pointwise,
    stabilizing `A = {z ∈ D₀₁ : Q 0 z = 1}`, and preserving `η` (`actSgn π 0 * actSgn π z * S 0 (actOrb π z) = S 0 z`)
    preserves `FlipConway`, `QuotientSystem`, `Q 0 1 = 2`, `A`, and `η`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem stab_preserves_case {π π_inv : Fin 14 → Fin 14}
    (hl : ∀ a, π_inv (π a) = a) (hr : ∀ a, π (π_inv a) = a)
    (htw : ∀ a, π (tw14 a) = tw14 (π a))
    {X : Matrix 84 84} (hC : FlipConway X) (hK : Z2Quotient.Q X o0 o1 = 2)
    (h0 : actOrb π o0 = o0) (h1 : actOrb π o1 = o1)
    (hA : ∀ z : Fin 42, 22 ≤ z.val → Z2Quotient.Q X o0 (actOrb π z) = Z2Quotient.Q X o0 z)
    (hEta : ∀ z : Fin 42, 22 ≤ z.val → Z2Quotient.Q X o0 z = 1 →
      actSgn π o0 * actSgn π z * Z2Quotient.Sg X o0 (actOrb π z) = Z2Quotient.Sg X o0 z) :
    let X' := pullX X (rhoP π)
    FlipConway X' ∧ QuotientSystem (Z2Quotient.Q X') (Z2Quotient.Sg X') ∧
      Z2Quotient.Q X' o0 o1 = 2 ∧
      (∀ z : Fin 42, 22 ≤ z.val → Z2Quotient.Q X' o0 z = Z2Quotient.Q X o0 z) ∧
      (∀ z : Fin 42, 22 ≤ z.val → Z2Quotient.Q X o0 z = 1 →
        Z2Quotient.Sg X' o0 z = Z2Quotient.Sg X o0 z) := by
  have hinj : Function.Injective π := fun a b e => by
    have := congrArg π_inv e; rw [hl a, hl b] at this; exact this
  have hC' : FlipConway (pullX X (rhoP π)) := r02_relabel_preserves hl hr htw hC
  refine ⟨hC', quotient_forward hC'.1 hC'.2, ?_, ?_, ?_⟩
  · rw [Q_pullX hinj htw hC.2 o0 o1, h0, h1]; exact hK
  · intro z hz; rw [Q_pullX hinj htw hC.2 o0 z, h0]; exact hA z hz
  · intro z hz hzA; rw [Sg_pullX hinj htw hC.2 o0 z, h0]; exact hEta z hz hzA

/-- Gap 4 mathematical equation: `(So)` restricted to `B ∩ L_v` (`v ∈ {2..6}`):
    `Σ_{w ∈ B} g v w * S 1 w = 0`, derived directly from `(So)`, `Q01_R_zero`, and `S1_D01`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem So_B_line (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (v : Fin 7) (hv : 2 ≤ v.val) :
    sumI (fun w : Fin 42 => if 22 ≤ w.val ∧ Q o1 w = 1 then g v w * S o1 w else 0) = 0 := by
  have hSo := h.2.2.2.2.2.2.2.2.2.1 o1 v
  have hl := lines26_on_01 v hv
  have heq : sumI (fun w : Fin 42 => g v w * S o1 w) =
      sumI (fun w : Fin 42 => if 22 ≤ w.val ∧ Q o1 w = 1 then g v w * S o1 w else 0) := by
    apply sumI_congr; intro w
    if h0 : w = o0 then
      subst h0; rw [hl.2.2.1, if_neg (fun hp => by have : (0 : Nat) ≥ 22 := hp.1; omega)]; simp
    else if h1 : w = o1 then
      subst h1; rw [hl.2.2.2, if_neg (fun hp => by have : (1 : Nat) ≥ 22 := hp.1; omega)]; simp
    else if h22 : 22 ≤ w.val then
      if hwB : Q o1 w = 1 then
        rw [if_pos ⟨h22, hwB⟩]
      else
        rw [S_eq_zero_of_Q_ne_one h o1 w hwB, if_neg (fun hp => hwB hp.2)]; simp
    else
      have hx1 : 2 ≤ w.val := by
        have a : w.val ≠ 0 := fun e => h0 (Fin.ext e)
        have b : w.val ≠ 1 := fun e => h1 (Fin.ext e)
        omega
      rw [(Q01_R_zero h hK w hx1 (by omega)).2.2.2, if_neg (fun hp => h22 hp.1)]; simp
  rw [← heq]; exact hSo

/-- Gap 3 global gauge on `U22 = {0, 1} ∪ D₀₁`: negating row/col `1` in `S` via `sigB1`
    leaves `S` unchanged on `B_K ∪ A` (fixing `η` and `S|_{A,A}`), negates `S 1 w` on `B`,
    preserves `(So)` on `B ∩ L_v`, preserves `M_sS`/`M_rS` quadratic forms on `U22`, and
    forces `S' 1 w0 = +1` for any chosen `w0 ∈ B` when `S 1 w0 = -1`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem b1_gauge_U22 (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (w0 : Fin 42) (hw0 : 22 ≤ w0.val) (hw0B : Q o1 w0 = 1) :
    ∃ S' : Fin 42 → Fin 42 → Int,
      S' o1 w0 = 1 ∧
      (∀ x y : Fin 42, x ≠ o1 → y ≠ o1 → S' x y = S x y) ∧
      (∀ x y : Fin 42, (S' x y = -1 ∨ S' x y = 0 ∨ S' x y = 1) ∧ S' x y = S' y x ∧
        (Q x y = 1 ↔ S' x y ≠ 0)) ∧
      (∀ v : Fin 7, 2 ≤ v.val →
        sumI (fun w : Fin 42 => if 22 ≤ w.val ∧ Q o1 w = 1 then g v w * S' o1 w else 0) = 0) ∧
      (∀ {m : Nat} (I : Fin m → Fin 42),
        (∀ a, I a = o0 ∨ I a = o1 ∨ 22 ≤ (I a).val) →
        ∀ (c : Int) (v : Fin m → Int), ∃ v' : Fin m → Int,
          quad (fun x y => (if x = y then 12 else 0) - G x y + c * S' x y) I v =
          quad (fun x y => (if x = y then 12 else 0) - G x y + c * S x y) I v') := by
  have hne0 : S o1 w0 ≠ 0 := (h.2.2.2.2.2.2.2.2.2.2 o1 w0).mp hw0B
  have hr := h.2.2.2.2.2.2.1 o1 w0
  rcases hr with hneg | hzero | hpos
  · let S' : Fin 42 → Fin 42 → Int := fun x y => sigB1 x * sigB1 y * S x y
    refine ⟨S', ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [S', sigB1]
      have hne1 : w0 ≠ o1 := fun e => by have : w0.val = 1 := congrArg Fin.val e; omega
      rw [if_pos rfl, if_neg hne1, hneg]; decide
    · intro x y hx hy
      dsimp only [S', sigB1]
      rw [if_neg hx, if_neg hy]; omega
    · intro x y
      have hsq : sigB1 x * sigB1 y = 1 ∨ sigB1 x * sigB1 y = -1 := by
        unfold sigB1; split <;> split <;> decide
      have hrx := h.2.2.2.2.2.2.1 x y
      have hsym := h.2.2.2.2.2.2.2.1 x y
      have hiff := h.2.2.2.2.2.2.2.2.2.2 x y
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [S']
        rcases hsq with hs | hs <;> rcases hrx with e | e | e <;> rw [hs, e] <;> decide
      · dsimp only [S']; rw [hsym]; ac_rfl
      · dsimp only [S']
        constructor
        · intro hq1 h0
          have hne := hiff.mp hq1
          rcases hsq with hs | hs <;> rw [hs] at h0 <;> omega
        · intro hne
          apply hiff.mpr; intro h0
          apply hne; rw [h0, Int.mul_zero]
    · intro v hv
      have hB := So_B_line h hK v hv
      have heq : sumI (fun w : Fin 42 => if 22 ≤ w.val ∧ Q o1 w = 1 then g v w * S' o1 w else 0) =
          sumI (fun w : Fin 42 => -(if 22 ≤ w.val ∧ Q o1 w = 1 then g v w * S o1 w else 0)) := by
        apply sumI_congr; intro w
        if hc : 22 ≤ w.val ∧ Q o1 w = 1 then
          rw [if_pos hc, if_pos hc]
          dsimp only [S', sigB1]
          have hne1 : w ≠ o1 := fun e => by have : w.val = 1 := congrArg Fin.val e; omega
          rw [if_pos rfl, if_neg hne1]
          have : (-1 : Int) * 1 * S o1 w = -S o1 w := by omega
          rw [this, Int.mul_neg]
        else
          rw [if_neg hc, if_neg hc]; decide
      rw [heq]
      have hneg_sum : ∀ (f : Fin 42 → Int), sumI (fun w => -f w) = -sumI f := by
        intro f
        have hadd : sumI (fun w => (0 : Int) - f w) = sumI (fun w => -f w) :=
          sumI_congr (fun w => Int.zero_sub (f w))
        rw [← hadd, Z2QuotientSpectrum.sumI_sub]
        have hz : sumI (fun _ : Fin 42 => (0 : Int)) = 0 := by decide +kernel
        rw [hz, Int.zero_sub]
      rw [hneg_sum, hB]; decide
    · intro m I hI c v
      exact ⟨fun a => sigB1 (I a) * v a, b1_gauge_quad I hI S c v⟩
  · exact absurd hzero hne0
  · refine ⟨S, hpos, fun _ _ _ _ => rfl, ?_, fun v hv => So_B_line h hK v hv, ?_⟩
    · intro x y
      exact ⟨h.2.2.2.2.2.2.1 x y, h.2.2.2.2.2.2.2.1 x y, h.2.2.2.2.2.2.2.2.2.2 x y⟩
    · intro m I _ c v
      exact ⟨v, rfl⟩

/-! ## 9. Gap 6 — Derivation of `(U)/(S)` pair bounds, diagonal counts, `Pt_v ≤ 2`, and line rows (`rq`/`rs`) from `QuotientSystem` -/

/-- Helper: `sumI` additivity over `Fin 42`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem sumI_add42 (f g : Fin 42 → Int) : sumI (fun w => f w + g w) = sumI f + sumI g := by
  have h := Z2QuotientSpectrum.sumI_sub f (fun w => -g w)
  have h1 : sumI (fun w => f w - -g w) = sumI (fun w => f w + g w) :=
    sumI_congr (fun w => by omega)
  have h2 : sumI (fun w => -g w) = -sumI g := by
    have hadd : sumI (fun w => (0 : Int) - g w) = sumI (fun w => -g w) :=
      sumI_congr (fun w => Int.zero_sub (g w))
    rw [← hadd, Z2QuotientSpectrum.sumI_sub]
    have hz : sumI (fun _ : Fin 42 => (0 : Int)) = 0 := by decide +kernel
    rw [hz, Int.zero_sub]
  rw [h1, h2] at h; omega

/-- Helper: `sumI` split by a Boolean predicate `inT : Fin 42 → Bool`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem sumI_split_bool (f : Fin 42 → Int) (inT : Fin 42 → Bool) :
    sumI f = sumI (fun w => if inT w then f w else 0) +
             sumI (fun w => if inT w then 0 else f w) := by
  rw [← sumI_add42]
  exact sumI_congr (fun w => by cases inT w <;> simp)

/-- Helper: `sumI` monotonicity. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem sumI_le42 (f g : Fin 42 → Int) (hle : ∀ w, f w ≤ g w) : sumI f ≤ sumI g := by
  have hnn : ∀ (l : List (Fin 42)), (l.map (fun w => g w - f w)).sum ≥ 0 := by
    intro l
    induction l with
    | nil => exact Int.le_refl 0
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha : g a - f a ≥ 0 := by have := hle a; omega
      omega
  have hs := Z2QuotientSpectrum.sumI_sub g f
  have h0 : sumI (fun w => g w - f w) ≥ 0 := hnn (List.finRange 42)
  omega

/-- Helper: `sumI` of even integers is even. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem sumI_even42 (f : Fin 42 → Int) (he : ∀ w, (2 : Int) ∣ f w) : (2 : Int) ∣ sumI f := by
  have h : ∀ (l : List (Fin 42)), (2 : Int) ∣ (l.map f).sum := by
    intro l
    induction l with
    | nil => exact ⟨0, rfl⟩
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      obtain ⟨k1, hk1⟩ := he a
      obtain ⟨k2, hk2⟩ := ih
      exact ⟨k1 + k2, by omega⟩
  exact h (List.finRange 42)

/-- Helper: casting `sumFin` to `Int` equals `sumI`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem natCast_sumFin42 (f : Fin 42 → Nat) :
    ((sumFin f : Nat) : Int) = sumI (fun w => (f w : Int)) := by
  have h : ∀ (l : List (Fin 42)), (((l.map f).sum : Nat) : Int) = (l.map (fun w => (f w : Int))).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]
  exact h (List.finRange 42)

/-- Pointwise `(Q, S)` coupling from `QuotientSystem`:
    `-Q ≤ S ≤ Q`, `2 ∣ (Q - S)`, and `Q² - S² = 4 * [Q = 2]`, `S² = [Q = 1]`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem QS_pointwise (h : QuotientSystem Q S) (x y : Fin 42) :
    -((Q x y : Int)) ≤ S x y ∧ S x y ≤ (Q x y : Int) ∧
    (2 : Int) ∣ ((Q x y : Int) - S x y) ∧
    (Q x y : Int) * (Q x y : Int) - S x y * S x y = (if Q x y = 2 then 4 else 0) ∧
    S x y * S x y = (if Q x y = 1 then 1 else 0) := by
  have hle := h.1 x y
  have hr := h.2.2.2.2.2.2.1 x y
  have hiff := h.2.2.2.2.2.2.2.2.2.2 x y
  have hq : Q x y = 0 ∨ Q x y = 1 ∨ Q x y = 2 := by omega
  rcases hq with e | e | e
  · have hs : S x y = 0 := S_eq_zero_of_Q_ne_one h x y (by omega)
    rw [e, hs]; exact ⟨by decide, by decide, ⟨0, by decide⟩, by decide, by decide⟩
  · have hne : S x y ≠ 0 := hiff.mp e
    rcases hr with hs | hs | hs
    · rw [e, hs]; exact ⟨by decide, by decide, ⟨1, by decide⟩, by decide, by decide⟩
    · exact absurd hs hne
    · rw [e, hs]; exact ⟨by decide, by decide, ⟨0, by decide⟩, by decide, by decide⟩
  · have hs : S x y = 0 := S_eq_zero_of_Q_ne_one h x y (by omega)
    rw [e, hs]; exact ⟨by decide, by decide, ⟨1, by decide⟩, by decide, by decide⟩

/-- Gap 6 (`(U)/(S)` pair bounds & parity for `engineB_farkas.py` and `engineB_exact_dfs.cpp`):
    for any partial subset `inT` and `a ≠ b`, the exterior residuals `dQ` and `dS` satisfy
    `dQ = Σ_{z ∉ T} Q a z * Q z b ≥ 0`, `dS = Σ_{z ∉ T} S a z * S z b`,
    `-dQ ≤ dS ≤ dQ`, and `2 ∣ (dQ - dS)`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem pair_bounds_US (h : QuotientSystem Q S) (inT : Fin 42 → Bool) (a b : Fin 42) (hab : a ≠ b) :
    let dQ : Int := 4 - (Mq a b : Int) - (Q a b : Int) -
      sumI (fun k => if inT k then (Q a k : Int) * (Q k b : Int) else 0)
    let dS : Int := -(G a b + S a b +
      sumI (fun k => if inT k then S a k * S k b else 0))
    dQ = sumI (fun z => if inT z then 0 else (Q a z : Int) * (Q z b : Int)) ∧
    dS = sumI (fun z => if inT z then 0 else S a z * S z b) ∧
    0 ≤ dQ ∧ -dQ ≤ dS ∧ dS ≤ dQ ∧ (2 : Int) ∣ (dQ - dS) := by
  intro dQ dS
  have hU := h.2.2.2.2.1 a b
  rw [if_neg hab] at hU
  have hUi : sumI (fun w => (Q a w : Int) * (Q w b : Int)) + (Q a b : Int) + (Mq a b : Int) = 4 := by
    have hc := natCast_sumFin42 (fun w => Q a w * Q w b)
    have hcast : ((sumFin (fun w => Q a w * Q w b) + Q a b + Mq a b : Nat) : Int) = (4 : Int) :=
      congrArg Nat.cast hU
    simp only [Int.natCast_add] at hcast
    rw [hc] at hcast
    have hmul : sumI (fun w => ((Q a w * Q w b : Nat) : Int)) =
        sumI (fun w => (Q a w : Int) * (Q w b : Int)) :=
      sumI_congr (fun w => Int.natCast_mul (Q a w) (Q w b))
    rw [hmul] at hcast
    exact hcast
  have hS := h.2.2.2.2.2.2.2.2.1 a b
  rw [if_neg hab] at hS
  have hspQ := sumI_split_bool (fun w => (Q a w : Int) * (Q w b : Int)) inT
  have hspS := sumI_split_bool (fun w => S a w * S w b) inT
  have hdQ : dQ = sumI (fun z => if inT z then 0 else (Q a z : Int) * (Q z b : Int)) := by
    dsimp only [dQ]; omega
  have hdS : dS = sumI (fun z => if inT z then 0 else S a z * S z b) := by
    dsimp only [dS]; omega
  have hpt : ∀ z : Fin 42,
      let q := (Q a z : Int) * (Q z b : Int)
      let s := S a z * S z b
      0 ≤ q ∧ -q ≤ s ∧ s ≤ q ∧ (2 : Int) ∣ (q - s) := by
    intro z
    have ⟨h1, h2, h3, _, _⟩ := QS_pointwise h a z
    have ⟨g1, g2, g3, _, _⟩ := QS_pointwise h z b
    have qa_le := h.1 a z
    have qb_le := h.1 z b
    have qa_c : Q a z = 0 ∨ Q a z = 1 ∨ Q a z = 2 := by omega
    have qb_c : Q z b = 0 ∨ Q z b = 1 ∨ Q z b = 2 := by omega
    have hr1 := h.2.2.2.2.2.2.1 a z
    have hr2 := h.2.2.2.2.2.2.1 z b
    have hbd : 0 ≤ (Q a z : Int) * (Q z b : Int) ∧
        -((Q a z : Int) * (Q z b : Int)) ≤ S a z * S z b ∧
        S a z * S z b ≤ (Q a z : Int) * (Q z b : Int) := by
      have hfin : ∀ (qa qb : Fin 3) (sa sb : Int),
          (sa = -1 ∨ sa = 0 ∨ sa = 1) → (sb = -1 ∨ sb = 0 ∨ sb = 1) →
          -(qa.val : Int) ≤ sa → sa ≤ (qa.val : Int) →
          -(qb.val : Int) ≤ sb → sb ≤ (qb.val : Int) →
          0 ≤ (qa.val : Int) * (qb.val : Int) ∧
          -((qa.val : Int) * (qb.val : Int)) ≤ sa * sb ∧
          sa * sb ≤ (qa.val : Int) * (qb.val : Int) := by
        intro qa qb sa sb hsa hsb h1' h2' g1' g2'
        rcases hsa with rfl | rfl | rfl <;> rcases hsb with rfl | rfl | rfl <;>
        revert h1' h2' g1' g2' qa qb <;> decide +kernel
      exact hfin ⟨Q a z, by omega⟩ ⟨Q z b, by omega⟩ (S a z) (S z b) hr1 hr2 h1 h2 g1 g2
    refine ⟨hbd.1, hbd.2.1, hbd.2.2, ?_⟩
    obtain ⟨k1, hk1⟩ := h3
    obtain ⟨k2, hk2⟩ := g3
    exact ⟨k1 * (Q z b : Int) + S a z * k2, by
      have e : (Q a z : Int) * (Q z b : Int) - S a z * S z b =
          ((Q a z : Int) - S a z) * (Q z b : Int) + S a z * ((Q z b : Int) - S z b) := by
        rw [Int.sub_mul, Int.mul_sub]; omega
      rw [e, hk1, hk2, Int.mul_assoc, Int.mul_left_comm (S a z) 2 k2, ← Int.mul_add]⟩
  have h0 : 0 ≤ dQ := by
    rw [hdQ]
    have hz : sumI (fun _ : Fin 42 => (0 : Int)) = 0 := by decide +kernel
    have hle := sumI_le42 (fun _ : Fin 42 => (0 : Int))
      (fun z => if inT z then 0 else (Q a z : Int) * (Q z b : Int)) (fun z => by
        cases inT z
        · simp; exact (hpt z).1
        · simp)
    omega
  have hlo : -dQ ≤ dS := by
    rw [hdQ, hdS]
    have hneg : -sumI (fun z => if inT z then 0 else (Q a z : Int) * (Q z b : Int)) =
        sumI (fun z => -(if inT z then 0 else (Q a z : Int) * (Q z b : Int))) := by
      have hadd : sumI (fun z => (0 : Int) - (if inT z then 0 else (Q a z : Int) * (Q z b : Int))) =
          sumI (fun z => -(if inT z then 0 else (Q a z : Int) * (Q z b : Int))) :=
        sumI_congr (fun z => Int.zero_sub _)
      rw [← hadd, Z2QuotientSpectrum.sumI_sub]
      have hz : sumI (fun _ : Fin 42 => (0 : Int)) = 0 := by decide +kernel
      rw [hz, Int.zero_sub]
    rw [hneg]
    exact sumI_le42 _ _ (fun z => by
      cases inT z
      · simp; exact (hpt z).2.1
      · simp)
  have hhi : dS ≤ dQ := by
    rw [hdQ, hdS]
    exact sumI_le42 _ _ (fun z => by
      cases inT z
      · simp; exact (hpt z).2.2.1
      · simp)
  have hev : (2 : Int) ∣ (dQ - dS) := by
    rw [hdQ, hdS, ← Z2QuotientSpectrum.sumI_sub]
    exact sumI_even42 _ (fun z => by
      cases inT z
      · simp; exact (hpt z).2.2.2
      · simp)
  exact ⟨hdQ, hdS, h0, hlo, hhi, hev⟩

/-- Gap 6 (diagonal `Q = 2` and `Q = 1` counts for `engineB_farkas.py`):
    for any partial subset `inT` and orbit `a : Fin 42`:
    `4 * Σ_{z ∉ T} [Q a z = 2] = GQ_aa - GS_aa` and `Σ_{z ∉ T} [Q a z = 1] = GS_aa`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem diag_counts_US (h : QuotientSystem Q S) (inT : Fin 42 → Bool) (a : Fin 42) :
    let GQ_aa : Int := 16 - (Mq a a : Int) -
      sumI (fun k => if inT k then (Q a k : Int) * (Q k a : Int) else 0)
    let GS_aa : Int := 12 - G a a -
      sumI (fun k => if inT k then S a k * S k a else 0)
    4 * sumI (fun z => if inT z then 0 else if Q a z = 2 then 1 else 0) = GQ_aa - GS_aa ∧
    sumI (fun z => if inT z then 0 else if Q a z = 1 then 1 else 0) = GS_aa := by
  intro GQ_aa GS_aa
  have hU := h.2.2.2.2.1 a a
  rw [if_pos rfl, h.2.1 a] at hU
  have hUi : sumI (fun w => (Q a w : Int) * (Q w a : Int)) + (Mq a a : Int) = 16 := by
    have hc := natCast_sumFin42 (fun w => Q a w * Q w a)
    have hcast : ((sumFin (fun w => Q a w * Q w a) + 0 + Mq a a : Nat) : Int) = (16 : Int) :=
      congrArg Nat.cast hU
    simp only [Int.natCast_add, Nat.add_zero] at hcast
    rw [hc] at hcast
    have hmul : sumI (fun w => ((Q a w * Q w a : Nat) : Int)) =
        sumI (fun w => (Q a w : Int) * (Q w a : Int)) :=
      sumI_congr (fun w => Int.natCast_mul (Q a w) (Q w a))
    rw [hmul] at hcast
    exact hcast
  have hS := h.2.2.2.2.2.2.2.2.1 a a
  have hSdiag : S a a = 0 := S_eq_zero_of_Q_ne_one h a a (by rw [h.2.1 a]; decide)
  rw [if_pos rfl, hSdiag] at hS
  have hspQ := sumI_split_bool (fun w => (Q a w : Int) * (Q w a : Int)) inT
  have hspS := sumI_split_bool (fun w => S a w * S w a) inT
  have hGQ : GQ_aa = sumI (fun z => if inT z then 0 else (Q a z : Int) * (Q z a : Int)) := by
    dsimp only [GQ_aa]; omega
  have hGS : GS_aa = sumI (fun z => if inT z then 0 else S a z * S z a) := by
    dsimp only [GS_aa]; omega
  constructor
  · rw [hGQ, hGS, ← Z2QuotientSpectrum.sumI_sub]
    have hmul4 : ∀ (l : List (Fin 42)) (f : Fin 42 → Int),
        4 * (l.map f).sum = (l.map (fun w => 4 * f w)).sum := by
      intro l f
      induction l with
      | nil => rfl
      | cons x t ih => simp only [List.map_cons, List.sum_cons, Int.mul_add, ih]
    rw [show 4 * sumI (fun z => if inT z then 0 else if Q a z = 2 then (1 : Int) else 0) =
        sumI (fun z => 4 * (if inT z then 0 else if Q a z = 2 then (1 : Int) else 0)) from
      hmul4 (List.finRange 42) _]
    apply sumI_congr; intro z
    cases inT z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h.2.2.1 z a, h.2.2.2.2.2.2.2.1 z a]
      have h4 := (QS_pointwise h a z).2.2.2.1
      if h2 : Q a z = 2 then rw [if_pos h2] at h4 ⊢; omega
      else rw [if_neg h2] at h4 ⊢; omega
    · simp
  · rw [hGS]
    apply sumI_congr; intro z
    cases inT z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h.2.2.2.2.2.2.2.1 z a]
      exact (QS_pointwise h a z).2.2.2.2.symm
    · simp

/-- `g v z` takes values in `{-1, 0, 1}` and `|g v z| = E v z`, `2 ∣ (E v z - g v z)`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem Eg_pointwise : ∀ (v : Fin 7) (z : Fin 42),
    ((E v z = 0 ∧ g v z = 0) ∨ (E v z = 1 ∧ (g v z = 1 ∨ g v z = -1))) := by
  decide +kernel

/-- Gap 6 (line rows `rq`/`rs`, parity, and `Pt_v ≤ 2` bounds for `engineB_farkas.py` and
    `engineB_exact_dfs.cpp`): for any `v : Fin 7`, `a : Fin 42`, and partial subset `inT`:
    - `Σ_{z ∉ T} E v z * Q a z = 4 - 2 E v a - Σ_{b ∈ T} E v b * Q a b` (`= r_q(v, a)`)
    - `Σ_{z ∉ T} g v z * S a z = - Σ_{b ∈ T} g v b * S a b` (`= r_s(v, a)`)
    - `2 ∣ (r_q(v, a) - r_s(v, a))`
    - `Σ_{b ∈ T} E v b * Q a b ≤ 4 - 2 E v a`
    - When `E v a = 1`, `Σ_{b ∈ T} (E v b * Q a b + g v a * g v b * S a b) ≤ 2`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem line_rows_and_pt_bound (h : QuotientSystem Q S) (inT : Fin 42 → Bool)
    (v : Fin 7) (a : Fin 42) :
    let rq : Int := 4 - 2 * (E v a : Int) -
      sumI (fun b => if inT b then (E v b : Int) * (Q a b : Int) else 0)
    let rs : Int := -sumI (fun b => if inT b then g v b * S a b else 0)
    rq = sumI (fun z => if inT z then 0 else (E v z : Int) * (Q a z : Int)) ∧
    rs = sumI (fun z => if inT z then 0 else g v z * S a z) ∧
    (2 : Int) ∣ (rq - rs) ∧
    sumI (fun b => if inT b then (E v b : Int) * (Q a b : Int) else 0) ≤ 4 - 2 * (E v a : Int) ∧
    (E v a = 1 →
      sumI (fun b => if inT b then (E v b : Int) * (Q a b : Int) + g v a * g v b * S a b else 0) ≤ 2) := by
  intro rq rs
  have hUe := h.2.2.2.2.2.1 a v
  have hUei : sumI (fun w => (E v w : Int) * (Q a w : Int)) + 2 * (E v a : Int) = 4 := by
    have hc := natCast_sumFin42 (fun w => E v w * Q a w)
    have hcast : ((sumFin (fun w => E v w * Q a w) + 2 * E v a : Nat) : Int) = (4 : Int) :=
      congrArg Nat.cast hUe
    simp only [Int.natCast_add, Int.natCast_mul] at hcast
    rw [hc] at hcast
    have hmul : sumI (fun w => ((E v w * Q a w : Nat) : Int)) =
        sumI (fun w => (E v w : Int) * (Q a w : Int)) :=
      sumI_congr (fun w => Int.natCast_mul (E v w) (Q a w))
    rw [hmul] at hcast
    exact hcast
  have hSo := h.2.2.2.2.2.2.2.2.2.1 a v
  have hspQ := sumI_split_bool (fun w => (E v w : Int) * (Q a w : Int)) inT
  have hspS := sumI_split_bool (fun w => g v w * S a w) inT
  have hrq : rq = sumI (fun z => if inT z then 0 else (E v z : Int) * (Q a z : Int)) := by
    dsimp only [rq]; omega
  have hrs : rs = sumI (fun z => if inT z then 0 else g v z * S a z) := by
    dsimp only [rs]; omega
  have hpt : ∀ z : Fin 42,
      0 ≤ (E v z : Int) * (Q a z : Int) ∧
      -((E v z : Int) * (Q a z : Int)) ≤ g v z * S a z ∧
      g v z * S a z ≤ (E v z : Int) * (Q a z : Int) ∧
      (2 : Int) ∣ ((E v z : Int) * (Q a z : Int) - g v z * S a z) := by
    intro z
    have ⟨q1, q2, q3, _, _⟩ := QS_pointwise h a z
    have hqa0 : (0 : Int) ≤ (Q a z : Int) := Int.natCast_nonneg _
    rcases Eg_pointwise v z with ⟨he, hg⟩ | ⟨he, hg | hg⟩
    · rw [he, hg]; simp
    · rw [he, hg]
      refine ⟨by omega, by omega, by omega, ?_⟩
      obtain ⟨k, hk⟩ := q3
      exact ⟨k, by omega⟩
    · rw [he, hg]
      refine ⟨by omega, by omega, by omega, ?_⟩
      obtain ⟨k, hk⟩ := q3
      exact ⟨k + S a z, by omega⟩
  refine ⟨hrq, hrs, ?_, ?_, ?_⟩
  · rw [hrq, hrs, ← Z2QuotientSpectrum.sumI_sub]
    exact sumI_even42 _ (fun z => by
      cases inT z
      · simp; exact (hpt z).2.2.2
      · simp)
  · have hnn : 0 ≤ rq := by
      rw [hrq]
      have hz : sumI (fun _ : Fin 42 => (0 : Int)) = 0 := by decide +kernel
      have hle := sumI_le42 (fun _ : Fin 42 => (0 : Int))
        (fun z => if inT z then 0 else (E v z : Int) * (Q a z : Int)) (fun z => by
          cases inT z
          · simp; exact (hpt z).1
          · simp)
      omega
    dsimp only [rq] at hnn; omega
  · intro hEva
    have hgva : g v a = 1 ∨ g v a = -1 := by
      rcases Eg_pointwise v a with ⟨he, _⟩ | ⟨_, hg⟩
      · omega
      · exact hg
    have htot : sumI (fun w => (E v w : Int) * (Q a w : Int) + g v a * g v w * S a w) = 2 := by
      rw [sumI_add42]
      have hmulg : sumI (fun w => g v a * g v w * S a w) =
          g v a * sumI (fun w => g v w * S a w) := by
        have h : ∀ (l : List (Fin 42)),
            (l.map (fun w => g v a * g v w * S a w)).sum =
            g v a * (l.map (fun w => g v w * S a w)).sum := by
          intro l
          induction l with
          | nil => simp
          | cons x t ih =>
            simp only [List.map_cons, List.sum_cons, Int.mul_add]
            rw [ih, Int.mul_assoc]
        exact h (List.finRange 42)
      rw [hmulg, hSo, Int.mul_zero, Int.add_zero]
      rw [hEva] at hUei; omega
    have hnn_term : ∀ w : Fin 42, 0 ≤ (E v w : Int) * (Q a w : Int) + g v a * g v w * S a w := by
      intro w
      have ⟨_, hlo, hhi, _⟩ := hpt w
      rcases hgva with h1 | hm1
      · rw [h1, Int.one_mul]; omega
      · rw [hm1]
        have : (-1 : Int) * g v w * S a w = -(g v w * S a w) := by
          rw [Int.mul_assoc, Int.neg_one_mul]
        rw [this]; omega
    have hle := sumI_le42
      (fun b => if inT b then (E v b : Int) * (Q a b : Int) + g v a * g v b * S a b else 0)
      (fun w => (E v w : Int) * (Q a w : Int) + g v a * g v w * S a w)
      (fun w => by
        cases inT w
        · simp; exact hnn_term w
        · simp)
    omega

/-! ## 10. Gap 2 — Exhaustiveness of the 9 Canonical `(A(10), η)` Cases (`cases9Data`) -/

/-- Index lookup in a 5-element list. -/
def idxOf5Aux : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | x :: xs, v, idx => if x == v then idx else idxOf5Aux xs v (idx + 1)

def invP5 (p_idx v : Nat) : Nat :=
  idxOf5Aux (perms5Tab.getD p_idx [0, 1, 2, 3, 4]) v 0

/-- Every entry of `perms5Tab` (`120` permutations) is a bijection of `{0..4}` with inverse `invP5`.
    PROVED (choice-free), axioms `[propext]`. -/
theorem perms5_bij : ∀ (p_idx : Fin 120) (u : Fin 5),
    (perms5Tab.getD p_idx.val [0, 1, 2, 3, 4]).getD u.val 0 < 5 ∧
    invP5 p_idx.val ((perms5Tab.getD p_idx.val [0, 1, 2, 3, 4]).getD u.val 0) = u.val ∧
    (perms5Tab.getD p_idx.val [0, 1, 2, 3, 4]).getD (invP5 p_idx.val u.val) 0 = u.val ∧
    invP5 p_idx.val u.val < 5 := by decide +kernel

/-- Element of `S_5 × 2^5 × 2^2 ⊂ W(B_7)` acting on `Fin 14`. -/
def piOf (p_idx f_mask f0 f1 : Nat) (a : Fin 14) : Fin 14 :=
  if a.val < 2 then
    ⟨(a.val + f0) % 2, by omega⟩
  else if a.val < 4 then
    ⟨2 + ((a.val - 2 + f1) % 2), by omega⟩
  else
    let u := a.val / 2 - 2
    let bit := a.val % 2
    let pu := (perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD u 0 % 5
    let fu := (f_mask / (1 <<< u)) % 2
    ⟨2 * (pu + 2) + ((bit + fu) % 2), by omega⟩

/-- Explicit inverse of `piOf p_idx f_mask f0 f1` on `Fin 14`. -/
def piOfInv (p_idx f_mask f0 f1 : Nat) (a : Fin 14) : Fin 14 :=
  if a.val < 2 then
    ⟨(a.val + f0) % 2, by omega⟩
  else if a.val < 4 then
    ⟨2 + ((a.val - 2 + f1) % 2), by omega⟩
  else
    let v := a.val / 2 - 2
    let bit := a.val % 2
    let u := invP5 p_idx v % 5
    let fu := (f_mask / (1 <<< u)) % 2
    ⟨2 * (u + 2) + ((bit + fu) % 2), by omega⟩

/-- `piOfInv` is a left inverse of `piOf`. PROVED (choice-free), axioms `[propext]`. -/
theorem piOf_left (p_idx f_mask f0 f1 : Nat) (hp : p_idx < 120) (a : Fin 14) :
    piOfInv p_idx f_mask f0 f1 (piOf p_idx f_mask f0 f1 a) = a := by
  have ha14 : a.val < 14 := a.isLt
  apply Fin.ext
  unfold piOf piOfInv
  if h2 : a.val < 2 then
    rw [if_pos h2]
    have hlt : (a.val + f0) % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [if_pos hlt]; dsimp only; omega
  else if h4 : a.val < 4 then
    rw [if_neg h2, if_pos h4]
    have hlt1 : ¬ (2 + (a.val - 2 + f1) % 2 < 2) := by omega
    have hlt2 : 2 + (a.val - 2 + f1) % 2 < 4 := by omega
    rw [if_neg hlt1, if_pos hlt2]; dsimp only; omega
  else
    rw [if_neg h2, if_neg h4]
    have hu : a.val / 2 - 2 < 5 := by omega
    have hpb := perms5_bij ⟨p_idx, hp⟩ ⟨a.val / 2 - 2, hu⟩
    have hpu_lt : (perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (a.val / 2 - 2) 0 < 5 := hpb.1
    let pu := (perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (a.val / 2 - 2) 0
    have hmod_pu : pu % 5 = pu := Nat.mod_eq_of_lt hpu_lt
    have hge4 : ¬ (2 * (pu % 5 + 2) + (a.val % 2 + f_mask / (1 <<< (a.val / 2 - 2)) % 2) % 2 < 2) := by omega
    have hge4' : ¬ (2 * (pu % 5 + 2) + (a.val % 2 + f_mask / (1 <<< (a.val / 2 - 2)) % 2) % 2 < 4) := by omega
    rw [if_neg hge4, if_neg hge4']
    have hdiv : (2 * (pu % 5 + 2) + (a.val % 2 + f_mask / (1 <<< (a.val / 2 - 2)) % 2) % 2) / 2 - 2 = pu := by
      rw [hmod_pu]; omega
    have hinv : invP5 p_idx pu % 5 = a.val / 2 - 2 := by
      rw [hpb.2.1]; exact Nat.mod_eq_of_lt hu
    dsimp only
    rw [hdiv, hinv]
    omega

/-- `piOfInv` is a right inverse of `piOf`. PROVED (choice-free), axioms `[propext]`. -/
theorem piOf_right (p_idx f_mask f0 f1 : Nat) (hp : p_idx < 120) (a : Fin 14) :
    piOf p_idx f_mask f0 f1 (piOfInv p_idx f_mask f0 f1 a) = a := by
  have ha14 : a.val < 14 := a.isLt
  apply Fin.ext
  unfold piOf piOfInv
  if h2 : a.val < 2 then
    rw [if_pos h2]
    have hlt : (a.val + f0) % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [if_pos hlt]; dsimp only; omega
  else if h4 : a.val < 4 then
    rw [if_neg h2, if_pos h4]
    have hlt1 : ¬ (2 + (a.val - 2 + f1) % 2 < 2) := by omega
    have hlt2 : 2 + (a.val - 2 + f1) % 2 < 4 := by omega
    rw [if_neg hlt1, if_pos hlt2]; dsimp only; omega
  else
    rw [if_neg h2, if_neg h4]
    have hv : a.val / 2 - 2 < 5 := by omega
    have hpb := perms5_bij ⟨p_idx, hp⟩ ⟨a.val / 2 - 2, hv⟩
    let u := invP5 p_idx (a.val / 2 - 2)
    have hu_lt : u < 5 := hpb.2.2.2
    have hmod_u : u % 5 = u := Nat.mod_eq_of_lt hu_lt
    have hge4 : ¬ (2 * (u % 5 + 2) + (a.val % 2 + f_mask / (1 <<< (u % 5)) % 2) % 2 < 2) := by omega
    have hge4' : ¬ (2 * (u % 5 + 2) + (a.val % 2 + f_mask / (1 <<< (u % 5)) % 2) % 2 < 4) := by omega
    rw [if_neg hge4, if_neg hge4']
    have hdiv : (2 * (u % 5 + 2) + (a.val % 2 + f_mask / (1 <<< (u % 5)) % 2) % 2) / 2 - 2 = u := by
      rw [hmod_u]; omega
    have hfwd : (perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD u 0 % 5 = a.val / 2 - 2 := by
      rw [hpb.2.2.1]; exact Nat.mod_eq_of_lt hv
    dsimp only
    rw [hdiv, hmod_u, hfwd]
    omega

/-- `piOf` commutes with `tw14` (i.e. lies in `W(B_7)`). PROVED (choice-free), axioms `[propext]`. -/
theorem piOf_tw (p_idx f_mask f0 f1 : Nat) (a : Fin 14) :
    piOf p_idx f_mask f0 f1 (tw14 a) = tw14 (piOf p_idx f_mask f0 f1 a) := by
  have ha14 : a.val < 14 := a.isLt
  have htw_val : ∀ x : Fin 14, (tw14 x).val = if x.val % 2 = 0 then x.val + 1 else x.val - 1 := by
    decide +kernel
  have hta : (a.val % 2 = 0 ∧ (tw14 a).val = a.val + 1) ∨ (a.val % 2 = 1 ∧ (tw14 a).val = a.val - 1) := by
    have h := htw_val a
    if hm : a.val % 2 = 0 then
      rw [if_pos hm] at h; exact Or.inl ⟨hm, h⟩
    else
      rw [if_neg hm] at h; exact Or.inr ⟨by omega, h⟩
  apply Fin.ext
  rw [htw_val]
  unfold piOf
  if h2 : a.val < 2 then
    have h2t : (tw14 a).val < 2 := by rcases hta with ⟨_, ht⟩ | ⟨_, ht⟩ <;> omega
    rw [if_pos h2t, if_pos h2]; dsimp only
    rcases hta with ⟨hm, ht⟩ | ⟨hm, ht⟩ <;> rw [ht] <;> split <;> omega
  else if h4 : a.val < 4 then
    have h2t : ¬ ((tw14 a).val < 2) := by rcases hta with ⟨_, ht⟩ | ⟨_, ht⟩ <;> omega
    have h4t : (tw14 a).val < 4 := by rcases hta with ⟨_, ht⟩ | ⟨_, ht⟩ <;> omega
    rw [if_neg h2t, if_pos h4t, if_neg h2, if_pos h4]; dsimp only
    rcases hta with ⟨hm, ht⟩ | ⟨hm, ht⟩ <;> rw [ht] <;> split <;> omega
  else
    have h2t : ¬ ((tw14 a).val < 2) := by rcases hta with ⟨_, ht⟩ | ⟨_, ht⟩ <;> omega
    have h4t : ¬ ((tw14 a).val < 4) := by rcases hta with ⟨_, ht⟩ | ⟨_, ht⟩ <;> omega
    rw [if_neg h2t, if_neg h4t, if_neg h2, if_neg h4]
    have hdiv : (tw14 a).val / 2 = a.val / 2 := by rcases hta with ⟨_, ht⟩ | ⟨_, ht⟩ <;> omega
    have hmod : (tw14 a).val % 2 = 1 - a.val % 2 := by rcases hta with ⟨_, ht⟩ | ⟨_, ht⟩ <;> omega
    dsimp only
    rw [hdiv, hmod]
    split <;> omega

/-- Kernel check (100 pairs): exact orbit index of any `D_{01}` pair `sortP x y`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem orb_pidx_D01 : ∀ x y : Fin 14, 4 ≤ x.val → 4 ≤ y.val → x.val / 2 ≠ y.val / 2 →
    (orb (pidx (sortP x.val y.val))).val =
      22 + 2 * pair5Base (x.val / 2 - 2) (y.val / 2 - 2) + ((x.val % 2 + y.val % 2) % 2) := by
  decide +kernel

/-- Kernel check (20 orbits): exact point coordinates of `rep (22 + i)`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem rep_D01_pts : ∀ i : Fin 20,
    (np1 (rep ⟨22 + i.val, by omega⟩)).val = 2 * (base5U (i.val / 2) + 2) ∧
    (np2 (rep ⟨22 + i.val, by omega⟩)).val = 2 * (base5V (i.val / 2) + 2) + i.val % 2 := by
  decide +kernel

/-- Exact `D_{01}` action bridge: `actOrb (piOf p f f0 f1) (22 + i) = 22 + fastActOrb p f i`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem actOrb_piOf_D01 (p_idx f_mask f0 f1 : Nat) (hp : p_idx < 120) (i : Fin 20) :
    (actOrb (piOf p_idx f_mask f0 f1) ⟨22 + i.val, by omega⟩).val =
      22 + fastActOrb p_idx f_mask i.val := by
  unfold actOrb rhoP
  have hpts := rep_D01_pts i
  let x := piOf p_idx f_mask f0 f1 (np1 (rep ⟨22 + i.val, by omega⟩))
  let y := piOf p_idx f_mask f0 f1 (np2 (rep ⟨22 + i.val, by omega⟩))
  have hbase_props : ∀ k : Fin 10, base5U k.val < 5 ∧ base5V k.val < 5 ∧ base5U k.val ≠ base5V k.val := by
    decide +kernel
  have hbp := hbase_props ⟨i.val / 2, by omega⟩
  have hu_lt : base5U (i.val / 2) < 5 := hbp.1
  have hv_lt : base5V (i.val / 2) < 5 := hbp.2.1
  have huv_ne : base5U (i.val / 2) ≠ base5V (i.val / 2) := hbp.2.2
  have hx_val : x.val = 2 * ((perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5U (i.val / 2)) 0 + 2) +
      (f_mask / (1 <<< base5U (i.val / 2))) % 2 := by
    dsimp only [x]; unfold piOf
    rw [if_neg (by omega), if_neg (by omega)]
    have hdiv : (np1 (rep ⟨22 + i.val, by omega⟩)).val / 2 - 2 = base5U (i.val / 2) := by omega
    have hmod : (np1 (rep ⟨22 + i.val, by omega⟩)).val % 2 = 0 := by omega
    have hlt := (perms5_bij ⟨p_idx, hp⟩ ⟨base5U (i.val / 2), hu_lt⟩).1
    dsimp only; rw [hdiv, hmod, Nat.mod_eq_of_lt hlt, Nat.zero_add, Nat.mod_mod]
  have hy_val : y.val = 2 * ((perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5V (i.val / 2)) 0 + 2) +
      ((i.val % 2 + (f_mask / (1 <<< base5V (i.val / 2))) % 2) % 2) := by
    dsimp only [y]; unfold piOf
    rw [if_neg (by omega), if_neg (by omega)]
    have hdiv : (np2 (rep ⟨22 + i.val, by omega⟩)).val / 2 - 2 = base5V (i.val / 2) := by omega
    have hmod : (np2 (rep ⟨22 + i.val, by omega⟩)).val % 2 = i.val % 2 := by omega
    have hlt := (perms5_bij ⟨p_idx, hp⟩ ⟨base5V (i.val / 2), hv_lt⟩).1
    dsimp only; rw [hdiv, hmod, Nat.mod_eq_of_lt hlt]
  have hpu_ne_pv : (perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5U (i.val / 2)) 0 ≠
      (perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5V (i.val / 2)) 0 := by
    intro eq
    have h1 := (perms5_bij ⟨p_idx, hp⟩ ⟨base5U (i.val / 2), hu_lt⟩).2.1
    have h2 := (perms5_bij ⟨p_idx, hp⟩ ⟨base5V (i.val / 2), hv_lt⟩).2.1
    rw [eq] at h1; exact huv_ne (h1.symm.trans h2)
  have hx4 : 4 ≤ x.val := by omega
  have hy4 : 4 ≤ y.val := by omega
  have hxy_ne : x.val / 2 ≠ y.val / 2 := by omega
  rw [orb_pidx_D01 x y hx4 hy4 hxy_ne]
  unfold fastActOrb
  have hdx : x.val / 2 - 2 = (perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5U (i.val / 2)) 0 := by omega
  have hdy : y.val / 2 - 2 = (perms5Tab.getD p_idx [0, 1, 2, 3, 4]).getD (base5V (i.val / 2)) 0 := by omega
  have hmx : x.val % 2 = (f_mask / (1 <<< base5U (i.val / 2))) % 2 := by omega
  have hmy : y.val % 2 = (i.val % 2 + (f_mask / (1 <<< base5V (i.val / 2))) % 2) % 2 := by omega
  dsimp only
  rw [hdx, hdy, hmx, hmy]; omega

/-- Action of `piOf` on `o0` and `o1`: fixes both if `f0 % 2 = f1 % 2`, swaps them if `f0 % 2 ≠ f1 % 2`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem actOrb_piOf_01 (p_idx f_mask f0 f1 : Nat) :
    (f0 % 2 = f1 % 2 → actOrb (piOf p_idx f_mask f0 f1) o0 = o0 ∧
                        actOrb (piOf p_idx f_mask f0 f1) o1 = o1) ∧
    (f0 % 2 ≠ f1 % 2 → actOrb (piOf p_idx f_mask f0 f1) o0 = o1 ∧
                        actOrb (piOf p_idx f_mask f0 f1) o1 = o0) := by
  have h0_pts : np1 (rep o0) = ⟨0, by decide⟩ ∧ np2 (rep o0) = ⟨2, by decide⟩ ∧
                np1 (rep o1) = ⟨0, by decide⟩ ∧ np2 (rep o1) = ⟨3, by decide⟩ := by decide +kernel
  have hpi0 : (piOf p_idx f_mask f0 f1 ⟨0, by decide⟩).val = f0 % 2 := by
    unfold piOf; simp
  have hpi2 : (piOf p_idx f_mask f0 f1 ⟨2, by decide⟩).val = 2 + f1 % 2 := by
    unfold piOf; simp
  have hpi3 : (piOf p_idx f_mask f0 f1 ⟨3, by decide⟩).val = 2 + (1 + f1) % 2 := by
    unfold piOf; simp
  have hcheck : ∀ a b : Nat, a < 2 → b < 2 →
      (a = b → orb (pidx (sortP a (2 + b))) = o0 ∧ orb (pidx (sortP a (2 + (1 + b) % 2))) = o1) ∧
      (a ≠ b → orb (pidx (sortP a (2 + b))) = o1 ∧ orb (pidx (sortP a (2 + (1 + b) % 2))) = o0) := by
    intro a b ha hb
    have ca : a = 0 ∨ a = 1 := by omega
    have cb : b = 0 ∨ b = 1 := by omega
    rcases ca with rfl | rfl <;> rcases cb with rfl | rfl <;> decide +kernel
  unfold actOrb rhoP
  rw [h0_pts.1, h0_pts.2.1, h0_pts.2.2.1, h0_pts.2.2.2, hpi0, hpi2, hpi3]
  have hmod1 : (1 + f1) % 2 = (1 + f1 % 2) % 2 := by omega
  rw [hmod1]
  exact hcheck (f0 % 2) (f1 % 2) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/-- Bitmask of a `D_{01}` subset `A : Fin 20 → Bool` over bases `k = (10 - rem) .. 9`. -/
def maskFrom (A : Fin 20 → Bool) : Nat → Nat → Nat
  | 0, acc => acc
  | rem + 1, acc =>
      let k := 9 - rem
      let b0 := if h : 2 * k < 20 then A ⟨2 * k, h⟩ else false
      let b1 := if h : 2 * k + 1 < 20 then A ⟨2 * k + 1, h⟩ else false
      let inc := (if b0 then 1 <<< (2 * k) else 0) + (if b1 then 1 <<< (2 * k + 1) else 0)
      maskFrom A rem (acc + inc)

def maskOf20 (A : Fin 20 → Bool) : Nat := maskFrom A 10 0

/-- Remaining degree of `A` on line `i ∈ {0..4}` over bases `(10 - rem) .. 9`. -/
def degFrom (A : Fin 20 → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, i =>
      let k := 9 - rem
      let u := base5U k
      let v := base5V k
      let b0 := if h : 2 * k < 20 then (if A ⟨2 * k, h⟩ then 1 else 0) else 0
      let b1 := if h : 2 * k + 1 < 20 then (if A ⟨2 * k + 1, h⟩ then 1 else 0) else 0
      let here := if u == i || v == i then b0 + b1 else 0
      here + degFrom A rem i

theorem remCap_step : ∀ (rem : Fin 10) (i : Fin 5),
    (if base5U (9 - rem.val) == i.val || base5V (9 - rem.val) == i.val then 2 else 0) +
      remCap (10 - rem.val) i.val = remCap (9 - rem.val) i.val := by decide +kernel

theorem degFrom_le_remCap (A : Fin 20 → Bool) : ∀ (rem : Nat) (_h : rem ≤ 10) (i : Fin 5),
    degFrom A rem i.val ≤ remCap (10 - rem) i.val
  | 0, _, i => by unfold degFrom remCap; exact Nat.le_refl 0
  | rem + 1, h, i => by
      have ih := degFrom_le_remCap A rem (by omega) i
      have hstep := remCap_step ⟨rem, by omega⟩ i
      unfold degFrom
      have hb0 : (if h0 : 2 * (9 - rem) < 20 then (if A ⟨2 * (9 - rem), h0⟩ then 1 else 0) else 0) ≤ 1 := by
        split <;> (try split) <;> omega
      have hb1 : (if h1 : 2 * (9 - rem) + 1 < 20 then (if A ⟨2 * (9 - rem) + 1, h1⟩ then 1 else 0) else 0) ≤ 1 := by
        split <;> (try split) <;> omega
      have hsub : 10 - (rem + 1) = 9 - rem := by omega
      rw [hsub]
      cases hc : (base5U (9 - rem) == i.val || base5V (9 - rem) == i.val)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hstep ⊢
        omega
      · simp only [hc, ↓reduceIte] at hstep ⊢
        omega

/-- Every `A : Fin 20 → Bool` whose partial degrees + remaining degrees equal `4` on all 5 lines
    produces a leaf in `walkA`. PROVED (choice-free), axioms `[propext]`. -/
theorem maskFrom_mem_walkA (A : Fin 20 → Bool) :
    ∀ (rem : Nat) (_h : rem ≤ 10) (d0 d1 d2 d3 d4 acc : Nat),
      d0 + degFrom A rem 0 = 4 → d1 + degFrom A rem 1 = 4 → d2 + degFrom A rem 2 = 4 →
      d3 + degFrom A rem 3 = 4 → d4 + degFrom A rem 4 = 4 →
      maskFrom A rem acc ∈ walkA rem d0 d1 d2 d3 d4 acc
  | 0, _, d0, d1, d2, d3, d4, acc, h0, h1, h2, h3, h4 => by
      unfold degFrom at h0 h1 h2 h3 h4
      unfold maskFrom walkA
      have : (d0 == 4 && d1 == 4 && d2 == 4 && d3 == 4 && d4 == 4) = true := by
        have e0 : d0 = 4 := by omega
        have e1 : d1 = 4 := by omega
        have e2 : d2 = 4 := by omega
        have e3 : d3 = 4 := by omega
        have e4 : d4 = 4 := by omega
        rw [e0, e1, e2, e3, e4]; decide
      rw [if_pos this]; exact List.Mem.head _
  | rem + 1, h, d0, d1, d2, d3, d4, acc, h0, h1, h2, h3, h4 => by
      have c0 := degFrom_le_remCap A (rem + 1) h ⟨0, by decide⟩
      have c1 := degFrom_le_remCap A (rem + 1) h ⟨1, by decide⟩
      have c2 := degFrom_le_remCap A (rem + 1) h ⟨2, by decide⟩
      have c3 := degFrom_le_remCap A (rem + 1) h ⟨3, by decide⟩
      have c4 := degFrom_le_remCap A (rem + 1) h ⟨4, by decide⟩
      dsimp only at c0 c1 c2 c3 c4
      have hsub : 10 - (rem + 1) = 9 - rem := by omega
      rw [hsub] at c0 c1 c2 c3 c4
      have hguard : (d0 > 4 || d1 > 4 || d2 > 4 || d3 > 4 || d4 > 4 ||
          d0 + remCap (9 - rem) 0 < 4 || d1 + remCap (9 - rem) 1 < 4 || d2 + remCap (9 - rem) 2 < 4 ||
          d3 + remCap (9 - rem) 3 < 4 || d4 + remCap (9 - rem) 4 < 4) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
      unfold walkA; rw [if_neg (by rw [hguard]; decide)]
      unfold maskFrom
      have hk0 : 2 * (9 - rem) < 20 := by omega
      have hk1 : 2 * (9 - rem) + 1 < 20 := by omega
      simp only [hk0, hk1, ↓reduceDIte]
      unfold degFrom at h0 h1 h2 h3 h4
      simp only [hk0, hk1, ↓reduceDIte] at h0 h1 h2 h3 h4
      cases hb0 : A ⟨2 * (9 - rem), hk0⟩ <;> cases hb1 : A ⟨2 * (9 - rem) + 1, hk1⟩
      · -- (false, false) -> r0
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h0 h1 h2 h3 h4 ⊢
        have hzero : ∀ b : Bool, (if b = true then 0 else 0) = 0 := fun b => by cases b <;> rfl
        rw [hzero] at h0 h1 h2 h3 h4
        have hr0 := maskFrom_mem_walkA A rem (by omega) d0 d1 d2 d3 d4 acc
          (by omega) (by omega) (by omega) (by omega) (by omega)
        exact List.mem_append_left _ (List.mem_append_left _ hr0)
      · -- (false, true) -> r1 right
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h0 h1 h2 h3 h4 ⊢
        unfold setAdd
        have hok : (d0 + (if base5U (9 - rem) == 0 || base5V (9 - rem) == 0 then 1 else 0) <= 4 &&
            d1 + (if base5U (9 - rem) == 1 || base5V (9 - rem) == 1 then 1 else 0) <= 4 &&
            d2 + (if base5U (9 - rem) == 2 || base5V (9 - rem) == 2 then 1 else 0) <= 4 &&
            d3 + (if base5U (9 - rem) == 3 || base5V (9 - rem) == 3 then 1 else 0) <= 4 &&
            d4 + (if base5U (9 - rem) == 4 || base5V (9 - rem) == 4 then 1 else 0) <= 4) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        dsimp only; rw [if_pos hok]
        have hr1 := maskFrom_mem_walkA A rem (by omega)
          (d0 + if base5U (9 - rem) == 0 || base5V (9 - rem) == 0 then 1 else 0)
          (d1 + if base5U (9 - rem) == 1 || base5V (9 - rem) == 1 then 1 else 0)
          (d2 + if base5U (9 - rem) == 2 || base5V (9 - rem) == 2 then 1 else 0)
          (d3 + if base5U (9 - rem) == 3 || base5V (9 - rem) == 3 then 1 else 0)
          (d4 + if base5U (9 - rem) == 4 || base5V (9 - rem) == 4 then 1 else 0)
          (acc + (1 <<< (2 * (9 - rem) + 1)))
          (by omega) (by omega) (by omega) (by omega) (by omega)
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hr1))
      · -- (true, false) -> r1 left
        simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h0 h1 h2 h3 h4 ⊢
        unfold setAdd
        have hok : (d0 + (if base5U (9 - rem) == 0 || base5V (9 - rem) == 0 then 1 else 0) <= 4 &&
            d1 + (if base5U (9 - rem) == 1 || base5V (9 - rem) == 1 then 1 else 0) <= 4 &&
            d2 + (if base5U (9 - rem) == 2 || base5V (9 - rem) == 2 then 1 else 0) <= 4 &&
            d3 + (if base5U (9 - rem) == 3 || base5V (9 - rem) == 3 then 1 else 0) <= 4 &&
            d4 + (if base5U (9 - rem) == 4 || base5V (9 - rem) == 4 then 1 else 0) <= 4) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        dsimp only; rw [if_pos hok]
        have hr1 := maskFrom_mem_walkA A rem (by omega)
          (d0 + if base5U (9 - rem) == 0 || base5V (9 - rem) == 0 then 1 else 0)
          (d1 + if base5U (9 - rem) == 1 || base5V (9 - rem) == 1 then 1 else 0)
          (d2 + if base5U (9 - rem) == 2 || base5V (9 - rem) == 2 then 1 else 0)
          (d3 + if base5U (9 - rem) == 3 || base5V (9 - rem) == 3 then 1 else 0)
          (d4 + if base5U (9 - rem) == 4 || base5V (9 - rem) == 4 then 1 else 0)
          (acc + (1 <<< (2 * (9 - rem))))
          (by omega) (by omega) (by omega) (by omega) (by omega)
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hr1))
      · -- (true, true) -> r2
        simp only [hb0, hb1, ↓reduceIte] at h0 h1 h2 h3 h4 ⊢
        have h11 : (1 : Nat) + 1 = 2 := rfl
        rw [h11] at h0 h1 h2 h3 h4
        unfold setAdd
        have hok : (d0 + (if base5U (9 - rem) == 0 || base5V (9 - rem) == 0 then 2 else 0) <= 4 &&
            d1 + (if base5U (9 - rem) == 1 || base5V (9 - rem) == 1 then 2 else 0) <= 4 &&
            d2 + (if base5U (9 - rem) == 2 || base5V (9 - rem) == 2 then 2 else 0) <= 4 &&
            d3 + (if base5U (9 - rem) == 3 || base5V (9 - rem) == 3 then 2 else 0) <= 4 &&
            d4 + (if base5U (9 - rem) == 4 || base5V (9 - rem) == 4 then 2 else 0) <= 4) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        dsimp only; rw [if_pos hok]
        have h3eq : (1 <<< (2 * (9 - rem))) + (1 <<< (2 * (9 - rem) + 1)) = 3 <<< (2 * (9 - rem)) := by
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ]
          omega
        rw [h3eq]
        have hr2 := maskFrom_mem_walkA A rem (by omega)
          (d0 + if base5U (9 - rem) == 0 || base5V (9 - rem) == 0 then 2 else 0)
          (d1 + if base5U (9 - rem) == 1 || base5V (9 - rem) == 1 then 2 else 0)
          (d2 + if base5U (9 - rem) == 2 || base5V (9 - rem) == 2 then 2 else 0)
          (d3 + if base5U (9 - rem) == 3 || base5V (9 - rem) == 3 then 2 else 0)
          (d4 + if base5U (9 - rem) == 4 || base5V (9 - rem) == 4 then 2 else 0)
          (acc + (3 <<< (2 * (9 - rem))))
          (by omega) (by omega) (by omega) (by omega) (by omega)
        exact List.mem_append_right _ hr2

/-- Soundness of `checkZip`: every member `m` of the first list has a valid witness `w` in the second.
    PROVED (choice-free), axioms `[propext]`. -/
theorem checkZip_sound : ∀ (ms ws : List Nat), checkZip ms ws = true →
    ∀ m ∈ ms, ∃ w, w % 16 < 9 ∧ w / 1024 < 120 ∧ imageMask w = m
  | [], [], _, _, hm => nomatch hm
  | m0 :: ms, w0 :: ws, h, m, hm => by
      unfold checkZip at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      cases hm with
      | head => exact ⟨w0, h.1.1.1, h.1.1.2, h.1.2⟩
      | tail _ htl => exact checkZip_sound ms ws h.2 m htl

/-- Choice-free list split helpers for `allValidA_witness`. -/
theorem mem_append_elim {α : Type} {x : α} : ∀ {l1 l2 : List α}, x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, h => Or.inr h
  | _ :: _, _, List.Mem.head _ => Or.inl (List.Mem.head _)
  | _ :: _, _, List.Mem.tail _ h =>
      match mem_append_elim h with
      | Or.inl h1 => Or.inl (List.Mem.tail _ h1)
      | Or.inr h2 => Or.inr h2

theorem take_add_cf {α : Type} : ∀ (l : List α) (a b : Nat),
    l.take (a + b) = l.take a ++ (l.drop a).take b
  | [], _, _ => by simp
  | _, 0, _ => by simp
  | x :: xs, a + 1, b => by
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (List.cons x) (take_add_cf xs a b)

theorem take_of_len_le_cf {α : Type} : ∀ (l : List α) (n : Nat), l.length ≤ n → l.take n = l
  | [], _, _ => by simp
  | _ :: _, 0, h => by simp at h
  | x :: xs, n + 1, h => by
      simp only [List.take_succ_cons]
      exact congrArg (List.cons x) (take_of_len_le_cf xs n (by simp at h; omega))

/-- Helper: every `m ∈ allValidA` lies in one of the 16 checked chunks.
    PROVED (choice-free), axioms `[propext]`. -/
theorem allValidA_witness (m : Nat) (hm : m ∈ allValidA) :
    ∃ w, w % 16 < 9 ∧ w / 1024 < 120 ∧ imageMask w = m := by
  have hlen : allValidA.length = 3436 := allValidA_length
  have ht : allValidA.take 3436 = allValidA := take_of_len_le_cf allValidA 3436 (by omega)
  rw [← ht] at hm
  have hstep : ∀ (a b : Nat), allValidA.take (a + b) = allValidA.take a ++ (allValidA.drop a).take b :=
    fun a b => take_add_cf allValidA a b
  rw [show (3436 : Nat) = 3225 + 211 by decide, hstep] at hm
  rcases mem_append_elim hm with hm | h15
  · rw [show (3225 : Nat) = 3010 + 215 by decide, hstep] at hm
    rcases mem_append_elim hm with hm | h14
    · rw [show (3010 : Nat) = 2795 + 215 by decide, hstep] at hm
      rcases mem_append_elim hm with hm | h13
      · rw [show (2795 : Nat) = 2580 + 215 by decide, hstep] at hm
        rcases mem_append_elim hm with hm | h12
        · rw [show (2580 : Nat) = 2365 + 215 by decide, hstep] at hm
          rcases mem_append_elim hm with hm | h11
          · rw [show (2365 : Nat) = 2150 + 215 by decide, hstep] at hm
            rcases mem_append_elim hm with hm | h10
            · rw [show (2150 : Nat) = 1935 + 215 by decide, hstep] at hm
              rcases mem_append_elim hm with hm | h9
              · rw [show (1935 : Nat) = 1720 + 215 by decide, hstep] at hm
                rcases mem_append_elim hm with hm | h8
                · rw [show (1720 : Nat) = 1505 + 215 by decide, hstep] at hm
                  rcases mem_append_elim hm with hm | h7
                  · rw [show (1505 : Nat) = 1290 + 215 by decide, hstep] at hm
                    rcases mem_append_elim hm with hm | h6
                    · rw [show (1290 : Nat) = 1075 + 215 by decide, hstep] at hm
                      rcases mem_append_elim hm with hm | h5
                      · rw [show (1075 : Nat) = 860 + 215 by decide, hstep] at hm
                        rcases mem_append_elim hm with hm | h4
                        · rw [show (860 : Nat) = 645 + 215 by decide, hstep] at hm
                          rcases mem_append_elim hm with hm | h3
                          · rw [show (645 : Nat) = 430 + 215 by decide, hstep] at hm
                            rcases mem_append_elim hm with hm | h2
                            · rw [show (430 : Nat) = 215 + 215 by decide, hstep] at hm
                              rcases mem_append_elim hm with h0 | h1
                              · exact checkZip_sound _ _ witnessA_ok_0 m h0
                              · exact checkZip_sound _ _ witnessA_ok_1 m h1
                            · exact checkZip_sound _ _ witnessA_ok_2 m h2
                          · exact checkZip_sound _ _ witnessA_ok_3 m h3
                        · exact checkZip_sound _ _ witnessA_ok_4 m h4
                      · exact checkZip_sound _ _ witnessA_ok_5 m h5
                    · exact checkZip_sound _ _ witnessA_ok_6 m h6
                  · exact checkZip_sound _ _ witnessA_ok_7 m h7
                · exact checkZip_sound _ _ witnessA_ok_8 m h8
              · exact checkZip_sound _ _ witnessA_ok_9 m h9
            · exact checkZip_sound _ _ witnessA_ok_10 m h10
          · exact checkZip_sound _ _ witnessA_ok_11 m h11
        · exact checkZip_sound _ _ witnessA_ok_12 m h12
      · exact checkZip_sound _ _ witnessA_ok_13 m h13
    · exact checkZip_sound _ _ witnessA_ok_14 m h14
  · exact checkZip_sound _ _ witnessA_ok_15 m h15

/-- Kernel check for the 50 `(So)`-valid sign vectors `η` on the 4 surviving `canA9` classes:
    for every `mask < 1024` satisfying `(So)` on `canA9[cid]`, `ws` contains a valid witness
    `w = c9_id + 16 * (flip01 + 2 * (f_mask + 32 * p_idx))` mapping `(canA9[cid], η(mask))`
    via `piOf p_idx f_mask flip01 flip01` to `cases9Data[c9_id]`. -/
def etaValOfMask (mask pos : Nat) : Int :=
  if (mask / (1 <<< pos)) % 2 == 1 then 1 else -1

def isSoValidMask (cid mask : Nat) : Bool :=
  let A := canA9.getD cid []
  let lines : List (Fin 7) :=
    [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]
  lines.all fun v =>
    let row := A.map fun o => if h : o < 42 then g v ⟨o, h⟩ else 0
    rowSumMask row mask == 0

def idxInList : List Nat → Nat → Nat → Nat
  | [], _, _ => 99
  | x :: xs, v, i => if x == v then i else idxInList xs v (i + 1)

def checkOneEtaWitness (cid mask w : Nat) : Bool :=
  let c9_id := w % 16
  let r1 := w / 16
  let flip01 := r1 % 2
  let r2 := r1 / 2
  let f_mask := r2 % 32
  let p_idx := r2 / 32
  let A := canA9.getD cid []
  let target := cases9Data.getD c9_id (99, [])
  (c9_id < 9) && (p_idx < 120) && (target.1 == cid) &&
  let π := piOf p_idx f_mask flip01 flip01
  let s0 := actSgn π o0
  (List.finRange 10).all fun pos =>
    let o := A.getD pos.val 0
    if h : o < 42 then
      let o_img := actOrb π ⟨o, h⟩
      let j := idxInList A o_img.val 0
      (j < 10) &&
      (s0 * actSgn π ⟨o, h⟩ * etaValOfMask mask j == target.2.getD pos.val 0)
    else false

def checkEtaAllLoop (cid : Nat) (ws : List (Nat × Nat)) : Nat → Bool
  | 0 => true
  | n + 1 =>
      let ok :=
        if isSoValidMask cid n then
          ws.any fun p => (p.1 == n) && checkOneEtaWitness cid n p.2
        else true
      ok && checkEtaAllLoop cid ws n

/-- Every `(So)`-valid `η ∈ {-1,+1}^10` on `canA9[2]`, `canA9[3]`, `canA9[5]`, `canA9[7]`
    reduces under `Stab(A) × {flip01}` to one of the 9 exact `(A, η)` cases of `cases9Data`.
    All 4 PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem eta_ok_2 : checkEtaAllLoop 2 witnessEta2 1024 = true := by decide +kernel
theorem eta_ok_3 : checkEtaAllLoop 3 witnessEta3 1024 = true := by decide +kernel
theorem eta_ok_5 : checkEtaAllLoop 5 witnessEta5 1024 = true := by decide +kernel
theorem eta_ok_7 : checkEtaAllLoop 7 witnessEta7 1024 = true := by decide +kernel

/-! ## 11. Hueco 2 Closure — Complete `U22` Gauge Theorem (`b1_gauge_U22_complete`) -/

/-- End-to-end soundness of the Stage 2 `s(b1, w0) = +1` gauge cut on `U22 = {o0, o1} ∪ D₀₁`:
    given ANY `QuotientSystem Q S` with `Q 0 1 = 2` and ANY `w0 ∈ B` (`22 ≤ w0`, `Q 1 w0 = 1`),
    there exists `S'` with `S' 1 w0 = 1` that agrees with `S` on `B_K ∪ A` (and on all of `D₀₁ × D₀₁`),
    satisfies range/symmetry/support, AND preserves EVERY constraint checked on `U22` by Engine A
    and Engine B Stage 2:
    1. `(U)/(S)` pair bounds & parity (`dQ ≥ 0, -dQ ≤ dS' ≤ dQ, 2 ∣ (dQ - dS')`) for all `a ≠ b ∈ U22`
       and all partial subsets `inT ⊆ U22`;
    2. `Pt_v ≤ 2` line bounds for all `v ∈ {2..6}`, `a ∈ U22` with `E v a = 1`, and `inT ⊆ U22`;
    3. `(So)` restricted to `B ∩ L_v` for all `v ∈ {2..6}`;
    4. `M_sS` and `M_rS` quadratic forms (PSD & rank) on every subset `I ⊆ U22`.
    (Neither Engine A nor Engine B Stage 2 inspects `(o1, R)` entries; Stage 1 tests both `sb1 ∈ {-1, +1}`.)
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem b1_gauge_U22_complete (h : QuotientSystem Q S) (hK : Q o0 o1 = 2)
    (w0 : Fin 42) (hw0 : 22 ≤ w0.val) (hw0B : Q o1 w0 = 1) :
    ∃ S' : Fin 42 → Fin 42 → Int,
      S' o1 w0 = 1 ∧
      (∀ x y : Fin 42, x ≠ o1 → y ≠ o1 → S' x y = S x y) ∧
      (∀ x y : Fin 42, (S' x y = -1 ∨ S' x y = 0 ∨ S' x y = 1) ∧ S' x y = S' y x ∧
        (Q x y = 1 ↔ S' x y ≠ 0)) ∧
      (∀ (inT : Fin 42 → Bool),
        (∀ k, inT k = true → k = o0 ∨ k = o1 ∨ 22 ≤ k.val) →
        ∀ a b : Fin 42, a ≠ b →
          (a = o0 ∨ a = o1 ∨ 22 ≤ a.val) → (b = o0 ∨ b = o1 ∨ 22 ≤ b.val) →
          let dQ : Int := 4 - (Mq a b : Int) - (Q a b : Int) -
            sumI (fun k => if inT k then (Q a k : Int) * (Q k b : Int) else 0)
          let dS' : Int := -(G a b + S' a b +
            sumI (fun k => if inT k then S' a k * S' k b else 0))
          0 ≤ dQ ∧ -dQ ≤ dS' ∧ dS' ≤ dQ ∧ (2 : Int) ∣ (dQ - dS')) ∧
      (∀ (inT : Fin 42 → Bool) (v : Fin 7) (a : Fin 42),
        2 ≤ v.val → E v a = 1 →
        sumI (fun b => if inT b then (E v b : Int) * (Q a b : Int) + g v a * g v b * S' a b else 0) ≤ 2) ∧
      (∀ v : Fin 7, 2 ≤ v.val →
        sumI (fun w : Fin 42 => if 22 ≤ w.val ∧ Q o1 w = 1 then g v w * S' o1 w else 0) = 0) ∧
      (∀ {m : Nat} (I : Fin m → Fin 42),
        (∀ a, I a = o0 ∨ I a = o1 ∨ 22 ≤ (I a).val) →
        ∀ (c : Int) (v : Fin m → Int), ∃ v' : Fin m → Int,
          quad (fun x y => (if x = y then 12 else 0) - G x y + c * S' x y) I v =
          quad (fun x y => (if x = y then 12 else 0) - G x y + c * S x y) I v') := by
  have hne0 : S o1 w0 ≠ 0 := (h.2.2.2.2.2.2.2.2.2.2 o1 w0).mp hw0B
  have hr := h.2.2.2.2.2.2.1 o1 w0
  rcases hr with hneg | hzero | hpos
  · let S' : Fin 42 → Fin 42 → Int := fun x y => sigB1 x * sigB1 y * S x y
    have hsq : ∀ x : Fin 42, sigB1 x * sigB1 x = 1 := fun x => by
      unfold sigB1; split <;> decide
    have hpm : ∀ x y : Fin 42, sigB1 x * sigB1 y = 1 ∨ sigB1 x * sigB1 y = -1 := fun x y => by
      unfold sigB1; split <;> split <;> decide
    refine ⟨S', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [S', sigB1]
      have hne1 : w0 ≠ o1 := fun e => by have : w0.val = 1 := congrArg Fin.val e; omega
      rw [if_pos rfl, if_neg hne1, hneg]; decide
    · intro x y hx hy
      dsimp only [S', sigB1]; rw [if_neg hx, if_neg hy]; omega
    · intro x y
      have hrx := h.2.2.2.2.2.2.1 x y
      have hsym := h.2.2.2.2.2.2.2.1 x y
      have hiff := h.2.2.2.2.2.2.2.2.2.2 x y
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [S']
        rcases hpm x y with hs | hs <;> rcases hrx with e | e | e <;> rw [hs, e] <;> decide
      · dsimp only [S']; rw [hsym]; ac_rfl
      · dsimp only [S']
        constructor
        · intro hq1 h0
          have hne := hiff.mp hq1
          rcases hpm x y with hs | hs <;> rw [hs] at h0 <;> omega
        · intro hne
          apply hiff.mpr; intro h0
          apply hne; rw [h0, Int.mul_zero]
    · intro inT _hT a b hab ha hb
      have hpb := pair_bounds_US h inT a b hab
      let dQ := 4 - (Mq a b : Int) - (Q a b : Int) -
        sumI (fun k => if inT k then (Q a k : Int) * (Q k b : Int) else 0)
      let dS := -(G a b + S a b + sumI (fun k => if inT k then S a k * S k b else 0))
      have hG : G a b = sigB1 a * sigB1 b * G a b := (b1_G_sig_inv a b ha hb).symm
      have hsumS : sumI (fun k => if inT k then S' a k * S' k b else 0) =
          sigB1 a * sigB1 b * sumI (fun k => if inT k then S a k * S k b else 0) := by
        have hmul : ∀ (l : List (Fin 42)) (c : Int) (f : Fin 42 → Int),
            (l.map (fun k => c * f k)).sum = c * (l.map f).sum := by
          intro l c f
          induction l with
          | nil => simp
          | cons x t ih => simp only [List.map_cons, List.sum_cons, Int.mul_add, ih]
        show (List.map (fun k => if inT k = true then S' a k * S' k b else 0) (List.finRange 42)).sum =
             sigB1 a * sigB1 b * (List.map (fun k => if inT k = true then S a k * S k b else 0) (List.finRange 42)).sum
        rw [← hmul (List.finRange 42)]
        apply sumI_congr; intro k
        cases inT k
        · simp
        · simp only [↓reduceIte]
          dsimp only [S']
          have hterm : sigB1 a * sigB1 k * S a k * (sigB1 k * sigB1 b * S k b) =
              (sigB1 a * sigB1 b) * (sigB1 k * sigB1 k) * (S a k * S k b) := by ac_rfl
          rw [hterm, hsq k, Int.mul_one]
      have hdS' : -(G a b + S' a b + sumI (fun k => if inT k then S' a k * S' k b else 0)) =
          sigB1 a * sigB1 b * dS := by
        dsimp only [S', dS]
        rw [hsumS]
        conv => lhs; rw [hG]
        rw [← Int.mul_add, ← Int.mul_add, Int.mul_neg]
      rw [hdS']
      obtain ⟨_, _, h0, hlo, hhi, hev⟩ := hpb
      rcases hpm a b with hs | hs
      · rw [hs, Int.one_mul]; exact ⟨h0, hlo, hhi, hev⟩
      · rw [hs, Int.neg_one_mul]
        refine ⟨h0, by omega, by omega, ?_⟩
        obtain ⟨k, hk⟩ := hev
        exact ⟨k + dS, by omega⟩
    · intro inT v a hv hEva
      have hl := lines26_on_01 v hv
      have ha_ne : a ≠ o1 := fun e => by rw [e, hl.2.1] at hEva; exact absurd hEva (by decide)
      have heq : sumI (fun b => if inT b then (E v b : Int) * (Q a b : Int) + g v a * g v b * S' a b else 0) =
          sumI (fun b => if inT b then (E v b : Int) * (Q a b : Int) + g v a * g v b * S a b else 0) := by
        apply sumI_congr; intro b
        cases inT b
        · simp
        · simp only [↓reduceIte]
          if hb1 : b = o1 then
            subst hb1; rw [hl.2.2.2]; simp
          else
            dsimp only [S', sigB1]; rw [if_neg ha_ne, if_neg hb1, Int.one_mul, Int.one_mul]
      rw [heq]
      exact (line_rows_and_pt_bound h inT v a).2.2.2.2 hEva
    · intro v hv
      have hB := So_B_line h hK v hv
      have heq : sumI (fun w : Fin 42 => if 22 ≤ w.val ∧ Q o1 w = 1 then g v w * S' o1 w else 0) =
          sumI (fun w : Fin 42 => -(if 22 ≤ w.val ∧ Q o1 w = 1 then g v w * S o1 w else 0)) := by
        apply sumI_congr; intro w
        if hc : 22 ≤ w.val ∧ Q o1 w = 1 then
          rw [if_pos hc, if_pos hc]
          dsimp only [S', sigB1]
          have hne1 : w ≠ o1 := fun e => by have : w.val = 1 := congrArg Fin.val e; omega
          rw [if_pos rfl, if_neg hne1]
          have : (-1 : Int) * 1 * S o1 w = -S o1 w := by omega
          rw [this, Int.mul_neg]
        else
          rw [if_neg hc, if_neg hc]; decide
      rw [heq]
      have hadd : sumI (fun w => (0 : Int) - (if 22 ≤ w.val ∧ Q o1 w = 1 then g v w * S o1 w else 0)) =
          sumI (fun w => -(if 22 ≤ w.val ∧ Q o1 w = 1 then g v w * S o1 w else 0)) :=
        sumI_congr (fun w => Int.zero_sub _)
      rw [← hadd, Z2QuotientSpectrum.sumI_sub]
      have hz : sumI (fun _ : Fin 42 => (0 : Int)) = 0 := by decide +kernel
      rw [hz, hB]; decide
    · intro m I hI c v
      exact ⟨fun a => sigB1 (I a) * v a, b1_gauge_quad I hI S c v⟩
  · exact absurd hzero hne0
  · refine ⟨S, hpos, fun _ _ _ _ => rfl, ?_, ?_, ?_, fun v hv => So_B_line h hK v hv, fun _ _ _ v => ⟨v, rfl⟩⟩
    · intro x y; exact ⟨h.2.2.2.2.2.2.1 x y, h.2.2.2.2.2.2.2.1 x y, h.2.2.2.2.2.2.2.2.2.2 x y⟩
    · intro inT _ a b hab _ _
      obtain ⟨_, _, h0, hlo, hhi, hev⟩ := pair_bounds_US h inT a b hab
      exact ⟨h0, hlo, hhi, hev⟩
    · intro inT v a _ hEva
      exact (line_rows_and_pt_bound h inT v a).2.2.2.2 hEva

#print axioms b1_gauge_U22_complete
#print axioms piToBase0_invol
#print axioms piToBase0_tw
#print axioms piToBase0_maps_01
#print axioms WLOG_K_edge_to_01
#print axioms stab_preserves_case
#print axioms So_B_line
#print axioms b1_gauge_U22
#print axioms sumI_add42
#print axioms sumI_split_bool
#print axioms sumI_le42
#print axioms sumI_even42
#print axioms natCast_sumFin42
#print axioms QS_pointwise
#print axioms pair_bounds_US
#print axioms diag_counts_US
#print axioms Eg_pointwise
#print axioms line_rows_and_pt_bound
#print axioms perms5_bij
#print axioms piOf_left
#print axioms piOf_right
#print axioms piOf_tw
#print axioms orb_pidx_D01
#print axioms rep_D01_pts
#print axioms actOrb_piOf_D01
#print axioms actOrb_piOf_01
#print axioms degFrom_le_remCap
#print axioms maskFrom_mem_walkA
#print axioms checkZip_sound
#print axioms allValidA_witness
#print axioms eta_ok_2
#print axioms eta_ok_3
#print axioms eta_ok_5
#print axioms eta_ok_7
#print axioms canA_so_0_dead
#print axioms canA_so_1_dead
#print axioms canA_so_2_live
#print axioms canA_so_3_live
#print axioms canA_so_4_dead
#print axioms canA_so_5_live
#print axioms canA_so_6_dead
#print axioms canA_so_7_live
#print axioms canA_so_8_dead
#print axioms b01_geom
#print axioms R_on_01
#print axioms D01_geom
#print axioms lines26_on_01
#print axioms D01_count
#print axioms sumFin_extract
#print axioms Q0_R_zero
#print axioms Q1_R_zero
#print axioms S_eq_zero_of_Q_ne_one
#print axioms Q01_R_zero
#print axioms Q0_Q1_prod_zero
#print axioms Q01_le_one_D01
#print axioms sum_Q0_D01
#print axioms sum_Q1_D01
#print axioms S1_D01
#print axioms AB_line_count
#print axioms no_internal_K_edge
#print axioms row_sum_A_Q
#print axioms row_sum_A_S
#print axioms cross_AB_QS
#print axioms cross_R_QS
#print axioms b1_G_sig_inv
#print axioms b1_gauge_quad

end Z2KNonEmptyReduction
end Matrix99
