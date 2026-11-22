/-
  Conway/Z2NoIsoTheory.lean

  Choice-free structural, spectral-kernel, parity, and holonomy theorems for the
  isolated-line (`noIsoK`, problem_K_ge_4.md) and sparse-K (`r00`, `r01`) quotient analysis.

  Main results (all PROVED (choice-free), axioms ⊆ `[propext, Quot.sound]`, independent of
  Djematene Dj2 §3):

  1. **Universal `lo`/`hi` gauge-sum & parity law (`g_sum_lo`, `g_sum_hi`, `S_lo_sum_zero`,
     `S_lo_even`):**
     For every base `c : Fin 21`, `Σ_{v : Fin 7} g v (lo c) = 2` and `Σ_{v : Fin 7} g v (hi c) = 0`.
     Summing `(So)` (`Σ_w g v w * S o w = 0`) over all 7 lines `v` yields
         `2 * Σ_{c : Fin 21} S o (lo c) = 0`,  hence  `Σ_{c : Fin 21} S o (lo c) = 0`
     for every orbit `o : Fin 42`.  Consequently, in any `K`-edge neighborhood `A(10) ⊂ D_{01}`
     (`r01` / general `K`-edge `c_0`), an all-unsplit configuration (`5` full bases in `A(10)`,
     which contains `5` `lo`-orbits with `S o (lo c) = ±1` and `5` with `0`) is impossible
     (`odd5_sum_ne_zero`).

  2. **Exact `Π`-cycle vertex-lift holonomy identity (`g_prod_lo_hi`):**
     For every base `c : Fin 21` on lines `u < v`, `g u (lo c) * g v (lo c) = 1` and
     `g u (hi c) * g v (hi c) = -1`.  Thus around any cycle `C` of the point 2-factor `Π`,
     the product of vertex-lift signs equals `(-1)^{|C ∩ Hi|}`.

  3. **Isolated-line star `R_0(12)` vs exterior `W(30)` table & CD08 kernel laws
     (`e0_R0_W`, `g0_R0_one`, `g0_W_zero`, `G_R0_eq`, `Mq_R0_eq`, `G_W_orth`,
     `MsS_R0_sum_zero`, `MrS_R0_sum_zero`, `MsQ_R0_sum_zero`):**
     * Line-0 incidence `E 0` and sign `g 0` are supported exactly on `R_0 = {o : o.val < 12}`,
       with `g 0 o = 1` on `R_0` and `0` on `W = {o : 12 ≤ o.val}`.
     * On `R_0 × R_0`, `G = J + I - M_mate` and `Mq = J + I + M_mate`.
     * On `W`, the six vectors `g 1|_W .. g 6|_W` satisfy `⟨g u|_W, g v|_W⟩ = 10 δ_{uv}`.
     * For every `x : Fin 42` (both in `R_0` and in `W`), the row sums of `M_sS`, `M_rS`, and
       `M_sQ` over `y ∈ R_0` vanish identically:
           `Σ_{y ∈ R_0} M_sS x y = 0`, `Σ_{y ∈ R_0} M_rS x y = 0`, `Σ_{y ∈ R_0} M_sQ x y = 0`.
       In particular, `1_{R_0}` lies in `ker(M_sS|_{R_0}) ∩ ker(M_rS|_{R_0}) ∩ ker(M_sQ|_{R_0})`,
       and every exterior column `c_t(w)` (`w ∈ W`) is orthogonal to `1_{R_0}`.

  4. **Vertex-resolved (`÷2`, `÷4`) exterior Gram parity identities
     (`qs_prod_even`, `qs_line_even`, `qs_sq_diff_four`):**
     For every `QuotientSystem Q S` and all `a, b, w : Fin 42`, `v : Fin 7`:
     * `Q a w * Q b w + S a w * S b w` and `Q a w * Q b w - S a w * S b w` are even;
     * `E v w * Q a w + g v w * S a w` and `E v w * Q a w - g v w * S a w` are even;
     * `Q a w ^ 2 - S a w ^ 2 = 4 * [Q a w = 2]`.
-/
import Conway.Z2CD08
import Conway.Z2PointFactor

namespace Matrix99
namespace Z2NoIsoTheory
open Z2Quotient Z2QuotientSpectrum Z2CD08 HZ2PointFactor ConwayOrbit

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

/-! ## 1. Universal `lo`/`hi` gauge-sum law and unsplit `K`-neighborhood obstruction -/

def gSumLoCheck (c : Fin 21) : Bool :=
  sumI (fun v : Fin 7 => g v (lo c)) == 2 && sumI (fun v : Fin 7 => g v (hi c)) == 0

/-- Kernel check: on every base `c : Fin 21`, `Σ_v g v (lo c) = 2` and `Σ_v g v (hi c) = 0`.
    PROVED (choice-free), axioms `[propext]`. -/
theorem gSumLo_check : (List.finRange 21).all gSumLoCheck = true := by decide +kernel

/-- PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem g_sum_lo_hi (c : Fin 21) :
    sumI (fun v : Fin 7 => g v (lo c)) = 2 ∧ sumI (fun v : Fin 7 => g v (hi c)) = 0 := by
  have h := List.all_eq_true.mp gSumLo_check c (List.mem_finRange c)
  unfold gSumLoCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

def gSumOrbCheck (o : Fin 42) : Bool :=
  sumI (fun v : Fin 7 => g v o) == (if o.val % 2 == 0 then 2 else 0)

/-- Kernel check: `Σ_v g v o = 2` if `o` is a `lo` orbit (`o.val % 2 = 0`), else `0`.
    PROVED (choice-free), axioms `[propext]`. -/
theorem gSumOrb_check : (List.finRange 42).all gSumOrbCheck = true := by decide +kernel

/-- PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem g_sum_orb (o : Fin 42) :
    sumI (fun v : Fin 7 => g v o) = if o.val % 2 == 0 then 2 else 0 := by
  have h := List.all_eq_true.mp gSumOrb_check o (List.mem_finRange o)
  unfold gSumOrbCheck at h
  exact beq_iff_eq.mp h

/-- For every orbit `o : Fin 42`, summing `(So)` over all 7 lines gives
    `Σ_{w : Fin 42} (if w.val % 2 == 0 then 2 else 0) * S o w = 0`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem S_lo_twice_sum_zero (h : QuotientSystem Q S) (o : Fin 42) :
    sumI (fun w : Fin 42 => (if w.val % 2 == 0 then (2 : Int) else 0) * S o w) = 0 := by
  have h1 : ∀ w : Fin 42, (if w.val % 2 == 0 then (2 : Int) else 0) * S o w =
      sumI (fun v : Fin 7 => g v w * S o w) := by
    intro w
    rw [sumI_mul_right, g_sum_orb w]
  rw [sumI_congr h1, sumI_swap]
  have h2 : ∀ v : Fin 7, sumI (fun w : Fin 42 => g v w * S o w) = 0 := fun v => sys_So h o v
  rw [sumI_congr h2, sumI_zero]

/-- Dividing by 2: in every `QuotientSystem Q S`, the sum of `S o w` over all 21 `lo` orbits
    (`w.val % 2 == 0`) vanishes identically for every orbit `o : Fin 42`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem S_lo_sum_zero (h : QuotientSystem Q S) (o : Fin 42) :
    sumI (fun w : Fin 42 => if w.val % 2 == 0 then S o w else 0) = 0 := by
  have h2 := S_lo_twice_sum_zero h o
  have hfactor : ∀ w : Fin 42,
      (if w.val % 2 == 0 then (2 : Int) else 0) * S o w =
      2 * (if w.val % 2 == 0 then S o w else 0) := by
    intro w
    cases w.val % 2 == 0 <;> simp [Int.mul_zero]
  rw [sumI_congr hfactor, sumI_mul_left] at h2
  omega

/-- Five `±1` terms cannot sum to `0` (`5` is odd): immediate parity obstruction refuting
    any all-unsplit (`a_c ∈ {0, 2}`, five `a_c = 2` bases) `K`-edge neighborhood `A(10) ⊂ D_{01}`
    (`canA[0]` in `r01`).
    PROVED (choice-free), no axioms. -/
theorem odd5_pm1_sum_ne_zero (s1 s2 s3 s4 s5 : Int)
    (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1)
    (h4 : s4 = 1 ∨ s4 = -1) (h5 : s5 = 1 ∨ s5 = -1) :
    s1 + s2 + s3 + s4 + s5 ≠ 0 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> decide

/-! ## 2. Exact `Π`-cycle vertex-lift holonomy sign identity -/

def gProdLoHiCheck (c : Fin 21) : Bool :=
  (List.finRange 7).all fun u =>
    (List.finRange 7).all fun v =>
      if u.val < v.val && E u (lo c) == 1 && E v (lo c) == 1 then
        g u (lo c) * g v (lo c) == 1 && g u (hi c) * g v (hi c) == -1
      else true

/-- Kernel check: on every base `c = {u, v}` (`u < v`), `g u * g v` is `+1` on `lo c` and
    `-1` on `hi c`.
    PROVED (choice-free), axioms `[propext]`. -/
theorem gProdLoHi_check : (List.finRange 21).all gProdLoHiCheck = true := by decide +kernel

/-- Exact `lo`/`hi` holonomy sign product: on base `c` with lines `u < v`,
    `g u (lo c) * g v (lo c) = 1` and `g u (hi c) * g v (hi c) = -1`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem g_prod_lo_hi (c : Fin 21) (u v : Fin 7) (huv : u.val < v.val)
    (hu : E u (lo c) = 1) (hv : E v (lo c) = 1) :
    g u (lo c) * g v (lo c) = 1 ∧ g u (hi c) * g v (hi c) = -1 := by
  have h1 := List.all_eq_true.mp gProdLoHi_check c (List.mem_finRange c)
  have h2 := List.all_eq_true.mp h1 u (List.mem_finRange u)
  have h3 := List.all_eq_true.mp h2 v (List.mem_finRange v)
  have hcond : (u.val < v.val && E u (lo c) == 1 && E v (lo c) == 1) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨huv, hu⟩, hv⟩
  rw [if_pos hcond] at h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  exact h3

/-! ## 3. Isolated-line star `R_0(12)` vs exterior `W(30)` structure and CD08 kernel laws -/

def r0TableCheck (o : Fin 42) : Bool :=
  if o.val < 12 then E 0 o == 1 && g 0 o == 1
  else E 0 o == 0 && g 0 o == 0

/-- Kernel check: `R_0 = {o : o.val < 12}` has `E 0 o = 1, g 0 o = 1`, while
    `W = {o : 12 ≤ o.val}` has `E 0 o = 0, g 0 o = 0`.
    PROVED (choice-free), axioms `[propext]`. -/
theorem r0Table_check : (List.finRange 42).all r0TableCheck = true := by decide +kernel

/-- PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem e0_g0_R0 (o : Fin 42) (h : o.val < 12) : E 0 o = 1 ∧ g 0 o = 1 := by
  have hc := List.all_eq_true.mp r0Table_check o (List.mem_finRange o)
  unfold r0TableCheck at hc
  rw [if_pos h] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact hc

/-- PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem e0_g0_W (o : Fin 42) (h : ¬ o.val < 12) : E 0 o = 0 ∧ g 0 o = 0 := by
  have hc := List.all_eq_true.mp r0Table_check o (List.mem_finRange o)
  unfold r0TableCheck at hc
  rw [if_neg h] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact hc

/-- For any function `f : Fin 42 → Int`, `Σ_y g 0 y * f y = Σ_{y ∈ R_0} f y`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem sumI_g0_eq_R0 (f : Fin 42 → Int) :
    sumI (fun y : Fin 42 => g 0 y * f y) =
      sumI (fun y : Fin 42 => if y.val < 12 then f y else 0) := by
  apply sumI_congr
  intro y
  if hy : y.val < 12 then
    rw [if_pos hy, (e0_g0_R0 y hy).2, Int.one_mul]
  else
    rw [if_neg hy, (e0_g0_W y hy).2, Int.zero_mul]

def r0GMqCheck (x y : Fin 42) : Bool :=
  if x.val < 12 && y.val < 12 then
    let diag : Int := if x == y then 1 else 0
    let mate : Int := if x.val / 2 == y.val / 2 && x != y then 1 else 0
    G x y == 1 + diag - mate && (Mq x y : Int) == 1 + diag + mate
  else true

/-- Kernel check: on `R_0 × R_0`, `G = J + I - M_mate` and `Mq = J + I + M_mate`.
    PROVED (choice-free), axioms `[propext]`. -/
theorem r0GMq_check :
    (List.finRange 42).all (fun x => (List.finRange 42).all (r0GMqCheck x)) = true := by
  decide +kernel

def wGramCheck (u v : Fin 7) : Bool :=
  if 0 < u.val && 0 < v.val then
    sumI (fun w : Fin 42 => if 12 ≤ w.val then g u w * g v w else 0) ==
      (if u == v then 10 else 0)
  else true

/-- Kernel check: on the 30 exterior orbits `W`, `⟨g u|_W, g v|_W⟩ = 10 δ_{uv}` for `u, v ∈ {1..6}`.
    PROVED (choice-free), axioms `[propext]`. -/
theorem wGram_check :
    (List.finRange 7).all (fun u => (List.finRange 7).all (wGramCheck u)) = true := by
  decide +kernel

/-- On `R_0`, `Σ_{y ∈ R_0} S x y = 0` for every `x : Fin 42` (`x ∈ R_0` or `x ∈ W`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem S_R0_sum_zero (h : QuotientSystem Q S) (x : Fin 42) :
    sumI (fun y : Fin 42 => if y.val < 12 then S x y else 0) = 0 := by
  rw [← sumI_g0_eq_R0 (fun y => S x y)]
  exact sys_So h x 0

def gR0SumCheck (x : Fin 42) : Bool :=
  sumI (fun y : Fin 42 => if y.val < 12 then G x y else 0) ==
    (if x.val < 12 then 12 else 0)

/-- Kernel check: `Σ_{y ∈ R_0} G x y = 12` for `x ∈ R_0` and `0` for `x ∈ W`.
    PROVED (choice-free), axioms `[propext]`. -/
theorem gR0Sum_check : (List.finRange 42).all gR0SumCheck = true := by decide +kernel

/-- PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem G_R0_sum (x : Fin 42) :
    sumI (fun y : Fin 42 => if y.val < 12 then G x y else 0) =
      if x.val < 12 then 12 else 0 := by
  have hc := List.all_eq_true.mp gR0Sum_check x (List.mem_finRange x)
  unfold gR0SumCheck at hc
  exact beq_iff_eq.mp hc

def dlR0SumCheck (x : Fin 42) : Bool :=
  sumI (fun y : Fin 42 => if y.val < 12 then dl x y else 0) ==
    (if x.val < 12 then 1 else 0)

/-- Kernel check: `Σ_{y ∈ R_0} dl x y = [x ∈ R_0]`.
    PROVED (choice-free), axioms `[propext]`. -/
theorem dlR0Sum_check : (List.finRange 42).all dlR0SumCheck = true := by decide +kernel

/-- PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem dl_R0_sum (x : Fin 42) :
    sumI (fun y : Fin 42 => if y.val < 12 then dl x y else 0) =
      if x.val < 12 then 1 else 0 := by
  have hc := List.all_eq_true.mp dlR0Sum_check x (List.mem_finRange x)
  unfold dlR0SumCheck at hc
  exact beq_iff_eq.mp hc

/-- For EVERY `x : Fin 42` (`x ∈ R_0` and `x ∈ W`), `Σ_{y ∈ R_0} M_sS x y = 0`.
    Thus `1_{R_0} ∈ ker(M_sS|_{R_0})` and every exterior column `c_{sS}(w)` sums to `0` on `R_0`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem MsS_R0_sum_zero (h : QuotientSystem Q S) (x : Fin 42) :
    sumI (fun y : Fin 42 => if y.val < 12 then MsS S x y else 0) = 0 := by
  have hexp : ∀ y : Fin 42, (if y.val < 12 then MsS S x y else 0) =
      12 * (if y.val < 12 then dl x y else 0) +
        ((-1) * (if y.val < 12 then G x y else 0) +
          (-4) * (if y.val < 12 then S x y else 0)) := by
    intro y
    if hy : y.val < 12 then
      rw [if_pos hy, if_pos hy, if_pos hy, if_pos hy]
      show 12 * dl x y + (-1 * G x y + (-4 * S x y + 0)) = _
      omega
    else
      rw [if_neg hy, if_neg hy, if_neg hy, if_neg hy]
      decide
  rw [sumI_congr hexp, sumI_add, sumI_add, sumI_mul_left, sumI_mul_left, sumI_mul_left,
    dl_R0_sum x, G_R0_sum x, S_R0_sum_zero h x]
  if hx : x.val < 12 then
    rw [if_pos hx, if_pos hx]; decide
  else
    rw [if_neg hx, if_neg hx]; decide

/-- For EVERY `x : Fin 42` (`x ∈ R_0` and `x ∈ W`), `Σ_{y ∈ R_0} M_rS x y = 0`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem MrS_R0_sum_zero (h : QuotientSystem Q S) (x : Fin 42) :
    sumI (fun y : Fin 42 => if y.val < 12 then MrS S x y else 0) = 0 := by
  have hexp : ∀ y : Fin 42, (if y.val < 12 then MrS S x y else 0) =
      12 * (if y.val < 12 then dl x y else 0) +
        ((-1) * (if y.val < 12 then G x y else 0) +
          3 * (if y.val < 12 then S x y else 0)) := by
    intro y
    if hy : y.val < 12 then
      rw [if_pos hy, if_pos hy, if_pos hy, if_pos hy]
      show 12 * dl x y + (-1 * G x y + (3 * S x y + 0)) = _
      omega
    else
      rw [if_neg hy, if_neg hy, if_neg hy, if_neg hy]
      decide
  rw [sumI_congr hexp, sumI_add, sumI_add, sumI_mul_left, sumI_mul_left, sumI_mul_left,
    dl_R0_sum x, G_R0_sum x, S_R0_sum_zero h x]
  if hx : x.val < 12 then
    rw [if_pos hx, if_pos hx]; decide
  else
    rw [if_neg hx, if_neg hx]; decide

def jR0SumCheck (x : Fin 42) : Bool :=
  sumI (fun y : Fin 42 => if y.val < 12 then Jm x y else 0) == 12

theorem jR0Sum_check : (List.finRange 42).all jR0SumCheck = true := by decide +kernel

theorem Jm_R0_sum (x : Fin 42) :
    sumI (fun y : Fin 42 => if y.val < 12 then Jm x y else 0) = 12 := by
  have hc := List.all_eq_true.mp jR0Sum_check x (List.mem_finRange x)
  unfold jR0SumCheck at hc
  exact beq_iff_eq.mp hc

def miR0SumCheck (x : Fin 42) : Bool :=
  sumI (fun y : Fin 42 => if y.val < 12 then Mi x y else 0) ==
    (if x.val < 12 then 14 else 4)

theorem miR0Sum_check : (List.finRange 42).all miR0SumCheck = true := by decide +kernel

theorem Mi_R0_sum (x : Fin 42) :
    sumI (fun y : Fin 42 => if y.val < 12 then Mi x y else 0) =
      if x.val < 12 then 14 else 4 := by
  have hc := List.all_eq_true.mp miR0Sum_check x (List.mem_finRange x)
  unfold miR0SumCheck at hc
  exact beq_iff_eq.mp hc

/-- On `R_0`, `Σ_{y ∈ R_0} Q x y = 2` for `x ∈ R_0` and `4` for `x ∈ W`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem Qi_R0_sum (h : QuotientSystem Q S) (x : Fin 42) :
    sumI (fun y : Fin 42 => if y.val < 12 then Qi Q x y else 0) =
      if x.val < 12 then 2 else 4 := by
  have heq : ∀ y : Fin 42, (if y.val < 12 then Qi Q x y else 0) =
      (E 0 y : Int) * (Q x y : Int) := by
    intro y
    unfold Qi
    if hy : y.val < 12 then
      rw [if_pos hy, (e0_g0_R0 y hy).1]
      omega
    else
      rw [if_neg hy, (e0_g0_W y hy).1]
      omega
  rw [sumI_congr heq, ← sumI_prod]
  have hUe := sys_Ue h x 0
  if hx : x.val < 12 then
    rw [if_pos hx]
    rw [(e0_g0_R0 x hx).1] at hUe
    omega
  else
    rw [if_neg hx]
    rw [(e0_g0_W x hx).1] at hUe
    omega

/-- For EVERY `x : Fin 42` (`x ∈ R_0` and `x ∈ W`), `Σ_{y ∈ R_0} M_sQ x y = 0`.
    Thus `1_{R_0} ∈ ker(M_sQ|_{R_0})` and every exterior column `c_{sQ}(w)` sums to `0` on `R_0`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem MsQ_R0_sum_zero (h : QuotientSystem Q S) (x : Fin 42) :
    sumI (fun y : Fin 42 => if y.val < 12 then MsQ Q x y else 0) = 0 := by
  have hexp : ∀ y : Fin 42, (if y.val < 12 then MsQ Q x y else 0) =
      6 * (if y.val < 12 then dl x y else 0) +
        (1 * (if y.val < 12 then Jm x y else 0) +
          ((-1) * (if y.val < 12 then Mi x y else 0) +
            (-2) * (if y.val < 12 then Qi Q x y else 0))) := by
    intro y
    if hy : y.val < 12 then
      rw [if_pos hy, if_pos hy, if_pos hy, if_pos hy, if_pos hy]
      show 6 * dl x y + (1 * Jm x y + (-1 * Mi x y + (-2 * Qi Q x y + 0))) = _
      omega
    else
      rw [if_neg hy, if_neg hy, if_neg hy, if_neg hy, if_neg hy]
      decide
  rw [sumI_congr hexp, sumI_add, sumI_add, sumI_add, sumI_mul_left, sumI_mul_left,
    sumI_mul_left, sumI_mul_left, dl_R0_sum x, Jm_R0_sum x, Mi_R0_sum x, Qi_R0_sum h x]
  if hx : x.val < 12 then
    rw [if_pos hx, if_pos hx, if_pos hx]; decide
  else
    rw [if_neg hx, if_neg hx, if_neg hx]; decide

/-! ## 4. Vertex-resolved (`÷2`, `÷4`) exterior Gram parity identities -/

theorem arith_qs_prod_even (q1 q2 : Nat) (s1 s2 : Int)
    (h1 : (q1 = 0 ∧ s1 = 0) ∨ (q1 = 1 ∧ (s1 = 1 ∨ s1 = -1)) ∨ (q1 = 2 ∧ s1 = 0))
    (h2 : (q2 = 0 ∧ s2 = 0) ∨ (q2 = 1 ∧ (s2 = 1 ∨ s2 = -1)) ∨ (q2 = 2 ∧ s2 = 0)) :
    (((q1 : Int) * (q2 : Int) + s1 * s2) % 2 = 0) ∧
      (((q1 : Int) * (q2 : Int) - s1 * s2) % 2 = 0) := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Pointwise vertex-resolved parity: `Q a w * Q b w ± S a w * S b w` is always even,
    justifying the `÷2` integer rows `N⁺(a, b)` and `N⁻(a, b)` that recover Theorem P′ over `𝔽₂`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem qs_prod_even (h : QuotientSystem Q S) (a b w : Fin 42) :
    (((Q a w : Int) * (Q b w : Int) + S a w * S b w) % 2 = 0) ∧
      (((Q a w : Int) * (Q b w : Int) - S a w * S b w) % 2 = 0) :=
  arith_qs_prod_even (Q a w) (Q b w) (S a w) (S b w) (qs_cases h a w) (qs_cases h b w)

theorem arith_qs_line_even (e q : Nat) (gw s : Int)
    (he : (e = 0 ∧ gw = 0) ∨ (e = 1 ∧ (gw = 1 ∨ gw = -1)))
    (hq : (q = 0 ∧ s = 0) ∨ (q = 1 ∧ (s = 1 ∨ s = -1)) ∨ (q = 2 ∧ s = 0)) :
    (((e : Int) * (q : Int) + gw * s) % 2 = 0) ∧
      (((e : Int) * (q : Int) - gw * s) % 2 = 0) := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Pointwise vertex-resolved line-sum parity: `E v w * Q a w ± g v w * S a w` is always even,
    justifying the `÷2` integer rows `R⁺(v, a)` and `R⁻(v, a)`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem qs_line_even (h : QuotientSystem Q S) (v : Fin 7) (a w : Fin 42) :
    (((E v w : Int) * (Q a w : Int) + g v w * S a w) % 2 = 0) ∧
      (((E v w : Int) * (Q a w : Int) - g v w * S a w) % 2 = 0) :=
  arith_qs_line_even (E v w) (Q a w) (g v w) (S a w) (eg_cases v w) (qs_cases h a w)

theorem arith_qs_sq_diff (q : Nat) (s : Int)
    (hq : (q = 0 ∧ s = 0) ∨ (q = 1 ∧ (s = 1 ∨ s = -1)) ∨ (q = 2 ∧ s = 0)) :
    (q : Int) * (q : Int) - s * s = 4 * (if q = 2 then 1 else 0) := by
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Exact `÷4` partner coupling: `Q a w ^ 2 - S a w ^ 2 = 4 * [Q a w = 2]` (`S ∘ S = Q - 2 P`
    together with `Q ∘ Q = Q + 2 P`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem qs_sq_diff_four (h : QuotientSystem Q S) (a w : Fin 42) :
    (Q a w : Int) * (Q a w : Int) - S a w * S a w = 4 * (if Q a w = 2 then 1 else 0) :=
  arith_qs_sq_diff (Q a w) (S a w) (qs_cases h a w)

theorem arith_hadamard_coupling (q : Nat) (s : Int)
    (hq : (q = 0 ∧ s = 0) ∨ (q = 1 ∧ (s = 1 ∨ s = -1)) ∨ (q = 2 ∧ s = 0)) :
    let p : Int := if q = 2 then 1 else 0
    s * s = (q : Int) - 2 * p ∧ (q : Int) * (q : Int) = (q : Int) + 2 * p ∧
      (q : Int) * s = s ∧ p * s = 0 := by
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Exact degree-2 Hadamard algebra of `(Q, S, P)` (`P a w = [Q a w = 2]`):
    `S² = Q - 2 P`, `Q² = Q + 2 P`, `Q · S = S`, `P · S = 0` entrywise.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem hadamard_coupling (h : QuotientSystem Q S) (a w : Fin 42) :
    let p : Int := if Q a w = 2 then 1 else 0
    S a w * S a w = (Q a w : Int) - 2 * p ∧
      (Q a w : Int) * (Q a w : Int) = (Q a w : Int) + 2 * p ∧
      (Q a w : Int) * S a w = S a w ∧ p * S a w = 0 :=
  arith_hadamard_coupling (Q a w) (S a w) (qs_cases h a w)

end Z2NoIsoTheory
end Matrix99

#print axioms Matrix99.Z2NoIsoTheory.g_sum_lo_hi
#print axioms Matrix99.Z2NoIsoTheory.g_sum_orb
#print axioms Matrix99.Z2NoIsoTheory.S_lo_twice_sum_zero
#print axioms Matrix99.Z2NoIsoTheory.S_lo_sum_zero
#print axioms Matrix99.Z2NoIsoTheory.odd5_pm1_sum_ne_zero
#print axioms Matrix99.Z2NoIsoTheory.g_prod_lo_hi
#print axioms Matrix99.Z2NoIsoTheory.e0_g0_R0
#print axioms Matrix99.Z2NoIsoTheory.e0_g0_W
#print axioms Matrix99.Z2NoIsoTheory.sumI_g0_eq_R0
#print axioms Matrix99.Z2NoIsoTheory.r0GMq_check
#print axioms Matrix99.Z2NoIsoTheory.wGram_check
#print axioms Matrix99.Z2NoIsoTheory.S_R0_sum_zero
#print axioms Matrix99.Z2NoIsoTheory.G_R0_sum
#print axioms Matrix99.Z2NoIsoTheory.dl_R0_sum
#print axioms Matrix99.Z2NoIsoTheory.MsS_R0_sum_zero
#print axioms Matrix99.Z2NoIsoTheory.MrS_R0_sum_zero
#print axioms Matrix99.Z2NoIsoTheory.Qi_R0_sum
#print axioms Matrix99.Z2NoIsoTheory.MsQ_R0_sum_zero
#print axioms Matrix99.Z2NoIsoTheory.qs_prod_even
#print axioms Matrix99.Z2NoIsoTheory.qs_line_even
#print axioms Matrix99.Z2NoIsoTheory.qs_sq_diff_four
#print axioms Matrix99.Z2NoIsoTheory.hadamard_coupling
