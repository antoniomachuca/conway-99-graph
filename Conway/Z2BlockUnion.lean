/-
  Conway/Z2BlockUnion.lean

  Block-union parity (docs/hz2_paths/23_kempty_vertex.md §3): no flip84-invariant Conway
  residual has, at any matching edge i, a union of blocks T of three edges.

  * Edge 0, T₀ = {1, 2, 3} (`no_union_edge0`).  The parity count of Theorem P
    (Conway/Z2NoTwinEdge.lean, Conway/Z2Q0Deg3.lean) with k(v) = |N(v) ∩ {{0, z} : z ∈ P_T₀}|.
    - `kk_on`: for y meeting edge 0, k(y) = [ot 0 y ∈ T₀] (y has one neighbour {0, z}, and z lies
      in P_T₀ iff the other point of y does, by closure).  This replaces the twin facts of
      `Z2Q0Deg3.twinT_of_KT`.
    - `step4B`: k(v) + k(tv) + e_T(v) = 3 for v ∈ W.  This is `Z2BlockLaw.blockLaw` at T₀, the
      only k = 14 input.
    - `sum_kkB` (= 60), `sum_kk2B` (= 84), `sum_kmB` (= 24) by double counting (λ = 1, μ = 2
      through `sq_eq` and `inc`, both k-general), then S = 27 + 12 + 24 = 63 is odd while every
      orbit term is even (`par_data`).
  * `noBlockUnion3`: every edge i and every three edges s1, s2, s3 ≠ i, by relabelling
    (`swapE i`, then `pperm (ep0 …)`, `Z2BlockLaw.blockClosed_pull`).
  * Corollaries, through BL2 (`Z2BlockLaw.bl2`): `noKDeg3'` (Theorem P′ again);
    `kdeg2_single`, `kdeg2_pair` (K-degree 2 at i: the four other edges form one block,
    pattern (1, 1, 4)); `kdeg1_single`, `kdeg1_pair`, `kdeg1_quad` (K-degree 1: pattern (1, 5));
    `kdeg0_single` (K-degree 0: no singleton block, so (6), (4, 2) or (2, 2, 2)).  Triples inside
    the remaining edges are excluded by `noBlockUnion3` itself.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line at
  the end of the file is a subset of [propext, Quot.sound]; the docstrings record the printed
  sets.  This restricts the block patterns at every anchor.  It does not exclude the patterns
  that remain, it refutes no CNF, and it does not prove hZ2.
-/
import Conway.Z2BlockLaw

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_le sumFin_eq_zero_of
  sumFin_mul_sum)

namespace Z2BlockUnion
open Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge Z2Q0Deg3 Z2BlockLaw

/-- The edge set {s1, s2, s3}. -/
def Tset (s1 s2 s3 : Fin 7) (e : Fin 7) : Bool := decide (e = s1 ∨ e = s2 ∨ e = s3)

/-- T₀ = {1, 2, 3}. -/
def T0 : Fin 7 → Bool := Tset 1 2 3

/-! ## Kernel checks at edge 0 -/

/-- PROVED (choice-free), axioms [propext]. -/
theorem T0_0 : T0 0 = false := by decide

/-- PROVED (choice-free), axioms [propext]. -/
theorem card_T0 : cardT T0 = 3 := by decide

/-- {0, z} with z ∈ P_T₀ are the six far vertices of `tA`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tA_T0 : ∀ j : Fin 84, tA j = pin 0 j * tb T0 (ot 0 j) := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tA_on : ∀ j : Fin 84, j.val < 6 → onI 0 j = 1 ∧ tb T0 (ot 0 j) = 1 := by decide +kernel

/-- {2·0, P_T₀} ∪ {2·0+1, P_T₀} = the six vertices of `tA` and their flip84 images.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem gfar_T0 : ∀ y : Fin 84, onI 0 y * tb T0 (ot 0 y) = tA y + tA (flip84 y) := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tcv_T0 : ∀ v : Fin 84, inW v = 1 → tcv T0 v = eT v := by decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem sum_tA : sumFin tA = 6 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sP0 : sumFin (fun k => pin 0 k * tb T0 (ot 0 k)) = 6 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sP1 : sumFin (fun k => pin 1 k * tb T0 (ot 0 k)) = 6 := by decide +kernel

/-- Σ_{j, j' ∈ tA} K(j, j') = 6 · 12 + 30.
    PROVED (choice-free), axioms [propext]. -/
theorem sK : sumFin (fun j : Fin 84 => sumFin (fun j' : Fin 84 =>
    if j.val < 6 then (if j'.val < 6 then kEntry (nePair j) (nePair j') else 0) else 0)) = 102 := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sPa : ∀ a : Fin 14, (a.val = 2 ∨ a.val = 4 ∨ a.val = 6) →
    sumFin (fun k => pin 0 k * (tb T0 (ot 0 k) * pin a.val k)) = 1 ∧
      sumFin (fun k => pin 1 k * (tb T0 (ot 0 k) * pin a.val k)) = 1 ∧
      sumFin (fun j => tA j * (pin a.val j + pin (tw14 a).val j)) = 2 := by decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem tb_sq (T : Fin 7 → Bool) (e : Fin 7) : tb T e * tb T e = tb T e := by
  unfold tb
  cases T e <;> rfl

/-! ## Edge 0, T₀ = {1, 2, 3} -/

section edge0
variable {X : Matrix 84 84}

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pin0_on {v : Fin 84} (h : pin 0 v = 1) : onI 0 v = 1 := by
  have := part_data v
  rw [onI0]
  omega

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pin1_on {v : Fin 84} (h : pin 1 v = 1) : onI 0 v = 1 := by
  have := part_data v
  rw [onI0]
  omega

/-- For y meeting edge 0, k(y) = [ot 0 y ∈ T₀] (closure of T₀).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kk_on (hC : FlipConway X) (hB : BlockClosed X 0 T0) {k : Fin 84} (hk : onI 0 k = 1) :
    kk X k = tb T0 (ot 0 k) := by
  unfold kk
  have e : ∀ j, tA j * X k j = pin 0 j * X k j * tb T0 (ot 0 k) := by
    intro j
    rw [tA_T0 j]
    have hp := part_data j
    rcases LineLaw.le_one_cases (show pin 0 j ≤ 1 by omega) with a | a
    · simp only [a, Nat.zero_mul]
    · rcases LineLaw.le_one_cases (X_le_one hC.1 k j) with b | b
      · rw [b, Nat.mul_zero, Nat.mul_zero, Nat.zero_mul]
      · have h := hB k j hk (pin0_on a) b
        rw [a, b]
        unfold tb
        rw [h]
        simp only [Nat.one_mul, Nat.mul_one]
  have h : sumFin (fun j => pin 0 j * X k j) + pin 0 k + pin 1 k = 2 := inc hC.1 0 k
  rw [onI0] at hk
  have hs : sumFin (fun j => pin 0 j * X k j) = 1 := by omega
  rw [sumFin_congr e, sumFin_mul_right, hs, Nat.one_mul]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem on_kk2 (hC : FlipConway X) (hB : BlockClosed X 0 T0) {p : Nat} {v : Fin 84}
    (hp : p ≤ 1) (hon : p = 1 → onI 0 v = 1) :
    p * (kk X v * kk X v) = p * tb T0 (ot 0 v) := by
  rcases LineLaw.le_one_cases hp with h | h
  · rw [h, Nat.zero_mul, Nat.zero_mul]
  · rw [h, kk_on hC hB (hon h), tb_sq]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem on_kkm (hC : FlipConway X) (hB : BlockClosed X 0 T0) {p : Nat} {v : Fin 84}
    (hp : p ≤ 1) (hon : p = 1 → onI 0 v = 1) (f : Nat) :
    p * (kk X v * f) = p * (tb T0 (ot 0 v) * f) := by
  rcases LineLaw.le_one_cases hp with h | h
  · rw [h, Nat.zero_mul, Nat.zero_mul]
  · rw [kk_on hC hB (hon h)]

/-- Step 4 at T₀ (the block law, k = 14): k(v) + k(tv) + e_T(v) = 3 for v ∈ W.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem step4B (hC : FlipConway X) (hB : BlockClosed X 0 T0) {v : Fin 84} (hv : inW v = 1) :
    kk X v + kk X (flip84 v) + eT v = 3 := by
  have hv0 : onI 0 v = 0 := by
    have := part_data v
    rw [onI0]
    omega
  have h := blockLaw hC.1 T0_0 hB v hv0
  rw [tcv_T0 v hv, card_T0] at h
  have e : sumFin (fun y => onI 0 y * tb T0 (ot 0 y) * X v y) = kk X v + kk X (flip84 v) := by
    rw [kk_flip hC v]
    unfold kk
    rw [← sumFin_add]
    exact sumFin_congr (fun y => by rw [gfar_T0 y, Nat.add_mul])
  rw [e] at h
  omega

/-- {0, z} has 10 far neighbours in W (k-general).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem wnb10B (hC : FlipConway X) {j : Fin 84} (hj : pin 0 j = 1) :
    sumFin (fun v => inW v * X v j) = 10 := by
  have hp := part_data j
  have h12 := row12 hC.1 j
  rw [split3] at h12
  have h0 : sumFin (fun z => pin 0 z * X j z) + pin 0 j + pin 1 j = 2 := inc hC.1 0 j
  have h1 : sumFin (fun z => pin 1 z * X j z) + pin 1 j + pin 0 j = 2 := inc hC.1 1 j
  have e : sumFin (fun v => inW v * X v j) = sumFin (fun z => inW z * X j z) :=
    sumFin_congr (fun v => by rw [X_symm hC.1 v j])
  rw [e]
  omega

/-- Σ_{v ∈ W} k(v) = 60.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kkB (hC : FlipConway X) : sumFin (fun v => inW v * kk X v) = 60 := by
  have e1 : ∀ v, inW v * kk X v = sumFin (fun j => tA j * (inW v * X v j)) := by
    intro v
    unfold kk
    rw [← sumFin_mul_left]
    exact sumFin_congr (fun j => Nat.mul_left_comm _ _ _)
  rw [sumFin_congr e1, sumFin_swap]
  have e2 : ∀ j : Fin 84, sumFin (fun v => tA j * (inW v * X v j)) =
      if j.val < 6 then 10 else 0 := by
    intro j
    rw [sumFin_mul_left, tA_mul]
    if hj : j.val < 6 then
      rw [if_pos hj, if_pos hj]
      exact wnb10B hC (tA_pin j hj)
    else
      rw [if_neg hj, if_neg hj]
  rw [sumFin_congr e2]
  exact sum60_data

/-- Σ_j tA(j) k(j) = 6.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_tA_kk (hC : FlipConway X) (hB : BlockClosed X 0 T0) :
    sumFin (fun j => tA j * kk X j) = 6 := by
  have e : ∀ j, tA j * kk X j = tA j := by
    intro j
    rw [tA_mul]
    if hj : j.val < 6 then
      obtain ⟨hon, htb⟩ := tA_on j hj
      rw [if_pos hj, kk_on hC hB hon, htb]
      unfold tA
      rw [if_pos hj]
    else
      rw [if_neg hj]
      unfold tA
      rw [if_neg hj]
  rw [sumFin_congr e]
  exact sum_tA

/-- Σ_v k(v)² = 102 - 6 = 96 over all 84 far vertices (λ = 1, μ = 2 through `sq_eq`).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kk2_all (hC : FlipConway X) (hB : BlockClosed X 0 T0) :
    sumFin (fun v => kk X v * kk X v) = 96 := by
  have e1 : ∀ v, kk X v * kk X v =
      sumFin (fun j => sumFin (fun j' => tA j * tA j' * (X j v * X v j'))) := by
    intro v
    unfold kk
    rw [← sumFin_mul_sum]
    apply sumFin_congr
    intro j
    apply sumFin_congr
    intro j'
    rw [X_symm hC.1 v j]
    exact Nat.mul_mul_mul_comm _ _ _ _
  rw [sumFin_congr e1, sumFin_swap]
  have e2 : ∀ j : Fin 84,
      sumFin (fun v => sumFin (fun j' => tA j * tA j' * (X j v * X v j'))) =
        sumFin (fun j' => tA j * tA j' * sumFin (fun v => X j v * X v j')) := by
    intro j
    rw [sumFin_swap]
    exact sumFin_congr (fun j' => sumFin_mul_left _ _)
  rw [sumFin_congr e2]
  have e3 : ∀ j j' : Fin 84,
      tA j * tA j' * sumFin (fun v => X j v * X v j') + tA j * (tA j' * X j j') =
        if j.val < 6 then (if j'.val < 6 then kEntry (nePair j) (nePair j') else 0) else 0 := by
    intro j j'
    rw [← Nat.mul_assoc, ← Nat.mul_add, sq_eq hC.1 j j', K_val_eq, Nat.mul_assoc, tA_mul,
      tA_mul]
  have e4 : ∀ j : Fin 84,
      sumFin (fun j' => tA j * tA j' * sumFin (fun v => X j v * X v j')) + tA j * kk X j =
        sumFin (fun j' : Fin 84 =>
          if j.val < 6 then (if j'.val < 6 then kEntry (nePair j) (nePair j') else 0) else 0) := by
    intro j
    unfold kk
    rw [← sumFin_mul_left, ← sumFin_add]
    exact sumFin_congr (fun j' => e3 j j')
  have e5 := sumFin_congr e4
  rw [sumFin_add, sK, sum_tA_kk hC hB] at e5
  omega

/-- Σ_{v ∈ W} k(v)² = 96 - 6 - 6 = 84.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kk2B (hC : FlipConway X) (hB : BlockClosed X 0 T0) :
    sumFin (fun v => inW v * (kk X v * kk X v)) = 84 := by
  have h := sum_kk2_all hC hB
  rw [split3] at h
  have e0 : sumFin (fun v => pin 0 v * (kk X v * kk X v)) = 6 := by
    rw [← sP0]
    exact sumFin_congr (fun v => on_kk2 hC hB (p := pin 0 v) (v := v)
      (by have := part_data v; omega) pin0_on)
  have e1 : sumFin (fun v => pin 1 v * (kk X v * kk X v)) = 6 := by
    rw [← sP1]
    exact sumFin_congr (fun v => on_kk2 hC hB (p := pin 1 v) (v := v)
      (by have := part_data v; omega) pin1_on)
  omega

/-- Σ_{v ∈ W} k(v) [a ∈ v] = 8 for a = 2, 4, 6.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kmaB (hC : FlipConway X) (hB : BlockClosed X 0 T0) (a : Fin 14)
    (ha : a.val = 2 ∨ a.val = 4 ∨ a.val = 6) :
    sumFin (fun v => inW v * (kk X v * pin a.val v)) = 8 := by
  obtain ⟨s0, s1, s2⟩ := sPa a ha
  have htot : sumFin (fun v => kk X v * pin a.val v) = 10 := by
    have e1 : ∀ v, kk X v * pin a.val v = sumFin (fun j => tA j * (pin a.val v * X j v)) := by
      intro v
      unfold kk
      rw [← sumFin_mul_right]
      exact sumFin_congr (fun j => by rw [X_symm hC.1 v j, Nat.mul_assoc, Nat.mul_comm (X j v)])
    rw [sumFin_congr e1, sumFin_swap]
    have e2 : ∀ j : Fin 84, sumFin (fun v => tA j * (pin a.val v * X j v)) +
        tA j * (pin a.val j + pin (tw14 a).val j) = tA j * 2 := by
      intro j
      rw [sumFin_mul_left, ← Nat.mul_add, ← Nat.add_assoc, inc hC.1 a j]
    have e3 := sumFin_congr e2
    rw [sumFin_add, s2, sumFin_mul_right, sum_tA] at e3
    omega
  rw [split3] at htot
  have e0 : sumFin (fun v => pin 0 v * (kk X v * pin a.val v)) = 1 := by
    refine Eq.trans (sumFin_congr (fun v => on_kkm hC hB (p := pin 0 v) (v := v)
      (by have := part_data v; omega) pin0_on (pin a.val v))) ?_
    exact s0
  have e1 : sumFin (fun v => pin 1 v * (kk X v * pin a.val v)) = 1 := by
    refine Eq.trans (sumFin_congr (fun v => on_kkm hC hB (p := pin 1 v) (v := v)
      (by have := part_data v; omega) pin1_on (pin a.val v))) ?_
    exact s1
  omega

/-- Σ_{v ∈ W} k(v) m(v) = 24.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kmB (hC : FlipConway X) (hB : BlockClosed X 0 T0) :
    sumFin (fun v => inW v * (kk X v * mm v)) = 24 := by
  have e : ∀ v, inW v * (kk X v * mm v) = inW v * (kk X v * pin 2 v) +
      inW v * (kk X v * pin 4 v) + inW v * (kk X v * pin 6 v) := by
    intro v
    unfold mm
    simp only [Nat.mul_add]
  have h2 : sumFin (fun v => inW v * (kk X v * pin 2 v)) = 8 := sum_kmaB hC hB 2 (by decide)
  have h4 : sumFin (fun v => inW v * (kk X v * pin 4 v)) = 8 := sum_kmaB hC hB 4 (by decide)
  have h6 : sumFin (fun v => inW v * (kk X v * pin 6 v)) = 8 := sum_kmaB hC hB 6 (by decide)
  rw [sumFin_congr e, sumFin_add, sumFin_add, h2, h4, h6]

/-- Σ_{v ∈ W} [k(v) = 2] = (84 - 60) / 2 = 12.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_pairsB (hC : FlipConway X) (hB : BlockClosed X 0 T0) :
    sumFin (fun v => inW v * (if kk X v = 2 then 1 else 0)) = 12 := by
  have e : ∀ v, inW v * (kk X v * kk X v) =
      inW v * kk X v + 2 * (inW v * (if kk X v = 2 then 1 else 0)) := by
    intro v
    rcases inW01 v with h | h
    · simp only [h, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
    · rw [h, Nat.one_mul, Nat.one_mul, Nat.one_mul]
      exact sq_of_le_two _ (kk_le hC h)
  have h1 := sum_kk2B hC hB
  rw [sumFin_congr e, sumFin_add, sum_kkB hC, sumFin_mul_left] at h1
  omega

/-- Every orbit term is even (Step 7 with the block law).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fo_evenB (hC : FlipConway X) (hB : BlockClosed X 0 T0) (o : Fin 42) :
    fo X o % 2 = 0 := by
  unfold fo
  rcases inW01 (rep o) with h | h
  · simp only [h, Nat.zero_mul, Nat.zero_mod]
  · rw [h, Nat.one_mul]
    have hw' : inW (flip84 (rep o)) = 1 := by rw [inW_flip]; exact h
    have a := kk_le hC h
    have b := kk_le hC hw'
    have s := step4B hC hB h
    exact par_data (rep o) h ⟨kk X (rep o), by omega⟩ ⟨kk X (flip84 (rep o)), by omega⟩ s

/-- S = 27 + 12 + 24 = 63.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fo_sumB (hC : FlipConway X) (hB : BlockClosed X 0 T0) :
    sumFin (fun o => fo X o) = 63 := by
  have e1 : ∀ o, fo X o = inW (rep o) * ne3 (rep o) +
      (inW (rep o) * gv (kk X (rep o)) (mm (rep o)) +
        inW (flip84 (rep o)) * gv (kk X (flip84 (rep o))) (mm (flip84 (rep o)))) := by
    intro o
    unfold fo
    rw [inW_flip, Nat.mul_add, Nat.mul_add, Nat.add_assoc]
  have e2 : sumFin (fun o : Fin 42 => inW (rep o) * gv (kk X (rep o)) (mm (rep o)) +
      inW (flip84 (rep o)) * gv (kk X (flip84 (rep o))) (mm (flip84 (rep o)))) =
      sumFin (fun v => inW v * gv (kk X v) (mm v)) :=
    (sum84_orbits (fun v => inW v * gv (kk X v) (mm v))).symm
  have e3 : ∀ v, inW v * gv (kk X v) (mm v) =
      inW v * (if kk X v = 2 then 1 else 0) + inW v * (kk X v * mm v) := by
    intro v
    unfold gv
    rw [Nat.mul_add]
  have h1 : sumFin (fun o => fo X o) = sumFin (fun o => inW (rep o) * ne3 (rep o)) +
      sumFin (fun v => inW v * gv (kk X v) (mm v)) := by
    rw [sumFin_congr e1, sumFin_add, e2]
  have h2 : sumFin (fun v => inW v * gv (kk X v) (mm v)) =
      sumFin (fun v => inW v * (if kk X v = 2 then 1 else 0)) +
        sumFin (fun v => inW v * (kk X v * mm v)) := by
    rw [sumFin_congr e3, sumFin_add]
  have a1 := sum27
  have a2 := sum_pairsB hC hB
  have a3 := sum_kmB hC hB
  rw [h1, h2]
  omega

/-- Block-union parity at edge 0: T₀ = {1, 2, 3} is not a union of blocks.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem no_union_edge0 (hC : FlipConway X) (hB : BlockClosed X 0 T0) : False := by
  have hS := fo_sumB hC hB
  have hE : sumFin (fun o => fo X o) = 2 * sumFin (fun o => fo X o / 2) := by
    rw [← sumFin_mul_left]
    exact sumFin_congr (fun o => by have := fo_evenB hC hB o; omega)
  omega

end edge0

/-! ## Every anchor, by relabelling -/

/-- PROVED (choice-free), axioms [propext]. -/
theorem ep0_zero : ∀ a b c : Fin 7, a ≠ 0 → b ≠ 0 → c ≠ 0 → ep0 a b c 0 = 0 := by decide +kernel

/-- The composite relabelling sends {s1, s2, s3} (edges ≠ i) to T₀ and edge i to edge 0.
    PROVED (choice-free), axioms [propext]. -/
theorem tset_data : ∀ i s1 s2 s3 : Fin 7, s1 ≠ i → s2 ≠ i → s3 ≠ i → s1 ≠ s2 → s1 ≠ s3 →
    s2 ≠ s3 → ∀ e : Fin 7,
      Tset s1 s2 s3 (etr 0 i (ep0 (etr 0 i s1) (etr 0 i s2) (etr 0 i s3) e)) = T0 e := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pperm_p (σ : Fin 7 → Fin 7) (e : Fin 7) :
    pperm σ (p0 e) = p0 (σ e) ∧ pperm σ (p1 e) = p1 (σ e) := by
  have hh0 : half (p0 e) = e := Fin.ext (by show 2 * e.val / 2 = e.val; omega)
  have hh1 : half (p1 e) = e := Fin.ext (by show (2 * e.val + 1) / 2 = e.val; omega)
  constructor
  · apply Fin.ext
    show 2 * (σ (half (p0 e))).val + (2 * e.val) % 2 = 2 * (σ e).val
    rw [hh0]
    omega
  · apply Fin.ext
    show 2 * (σ (half (p1 e))).val + (2 * e.val + 1) % 2 = 2 * (σ e).val + 1
    rw [hh1]
    omega

/-- PROVED (choice-free), axioms [propext]. -/
theorem etr_ne0 {i s : Fin 7} (hs : s ≠ i) : etr 0 i s ≠ 0 :=
  fun e => hs (etr_inj 0 i _ _ (e.trans (etr_snd 0 i).symm))

/-- Block-union parity: at no matching edge i is a set of three other edges a union of blocks.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noBlockUnion3 : ¬ ∃ (X : Matrix 84 84) (i s1 s2 s3 : Fin 7), FlipConway X ∧
    s1 ≠ i ∧ s2 ≠ i ∧ s3 ≠ i ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 ∧
    BlockClosed X i (Tset s1 s2 s3) := by
  rintro ⟨X, i, s1, s2, s3, hC, h1, h2, h3, n12, n13, n23, hB⟩
  -- stage 1: edge i becomes edge 0
  have hY := relabel (swapE i) (swap_inj i) (fun b => ⟨swapE i b, swap_invol i b⟩) (swap_tw i) X
    hC.1 hC.2
  have hB0 : BlockClosed X (etr 0 i 0) (Tset s1 s2 s3) := by rw [etr_fst]; exact hB
  have hY0 := blockClosed_pull (swapE i) (swap_inj i) (swap_tw i) (etr 0 i) (etr 0 i)
    (etr_invol 0 i) (swap_p i) hB0
  -- stage 2: the three edges become 1, 2, 3
  have hinj2 : ∀ a b, pperm (ep0 (etr 0 i s1) (etr 0 i s2) (etr 0 i s3)) a
      = pperm (ep0 (etr 0 i s1) (etr 0 i s2) (etr 0 i s3)) b → a = b := by
    intro a b h
    rw [← pperm_left _ _ (ei0_ep0 _ _ _) a, h, pperm_left _ _ (ei0_ep0 _ _ _) b]
  have hsurj2 : ∀ b, ∃ a, pperm (ep0 (etr 0 i s1) (etr 0 i s2) (etr 0 i s3)) a = b :=
    fun b => ⟨_, pperm_left _ _ (ep0_ei0 _ _ _) b⟩
  have htw2 := pperm_tw (ep0 (etr 0 i s1) (etr 0 i s2) (etr 0 i s3))
  have hZ := relabel _ hinj2 hsurj2 htw2 _ hY.1 hY.2
  have hY0' : BlockClosed (pullX X (rhoP (swapE i)))
      (ep0 (etr 0 i s1) (etr 0 i s2) (etr 0 i s3) 0) (fun e => Tset s1 s2 s3 (etr 0 i e)) := by
    rw [ep0_zero _ _ _ (etr_ne0 h1) (etr_ne0 h2) (etr_ne0 h3)]
    exact hY0
  have hZ0 := blockClosed_pull _ hinj2 htw2 (ep0 (etr 0 i s1) (etr 0 i s2) (etr 0 i s3))
    (ei0 (etr 0 i s1) (etr 0 i s2) (etr 0 i s3)) (ep0_ei0 _ _ _)
    (pperm_p (ep0 (etr 0 i s1) (etr 0 i s2) (etr 0 i s3))) hY0'
  exact no_union_edge0 hZ
    (blockClosed_congr (fun e => tset_data i s1 s2 s3 h1 h2 h3 n12 n13 n23 e) hZ0)

/-! ## Corollaries through BL2 -/

section cor
variable {X : Matrix 84 84}

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem blockClosed_or {i : Fin 7} {T1 T2 : Fin 7 → Bool} (h1 : BlockClosed X i T1)
    (h2 : BlockClosed X i T2) : BlockClosed X i (fun e => T1 e || T2 e) := by
  intro y z hy hz hyz
  show (T1 (ot i y) || T2 (ot i y)) = (T1 (ot i z) || T2 (ot i z))
  rw [h1 y z hy hz hyz, h2 y z hy hz hyz]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem blockClosed_not {i : Fin 7} {T : Fin 7 → Bool} (h : BlockClosed X i T) :
    BlockClosed X i (fun e => !T e) := by
  intro y z hy hz hyz
  show (!T (ot i y)) = (!T (ot i z))
  rw [h y z hy hz hyz]

/-- Only the values off edge i matter.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem blockClosed_congr' {i : Fin 7} {T T' : Fin 7 → Bool} (h : ∀ e, e ≠ i → T e = T' e)
    (hB : BlockClosed X i T) : BlockClosed X i T' := by
  intro y z hy hz hyz
  rw [← h _ (ot_data i y hy).1, ← h _ (ot_data i z hz).1]
  exact hB y z hy hz hyz

/-- PROVED (choice-free), no axioms. -/
theorem tset_or3 : ∀ s1 s2 s3 e : Fin 7,
    ((single s1 e || single s2 e) || single s3 e) = Tset s1 s2 s3 e := by decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem tset_or2 : ∀ s s' a e : Fin 7, (Tset s s' s' e || single a e) = Tset s s' a e := by
  decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem quad_data : ∀ i s1 s e : Fin 7, s ≠ i → s ≠ s1 → s1 ≠ i → e ≠ i →
    (!((decide (e ≠ i) && decide (e ≠ s1) && decide (e ≠ s)) || single s1 e)) = single s e := by
  decide +kernel

/-- The singleton block of a kind-2 pair through edge i.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem block_of_K2 (hC : FlipConway X) {i s : Fin 7} (hs : s ≠ i) (hk : K2 X (bidx i s)) :
    BlockClosed X i (single s) := (bl2 hC hs).mpr hk

/-- Three singleton blocks form a union of blocks of size 3.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem no_three_singles (hC : FlipConway X) {i s1 s2 s3 : Fin 7} (h1 : s1 ≠ i) (h2 : s2 ≠ i)
    (h3 : s3 ≠ i) (n12 : s1 ≠ s2) (n13 : s1 ≠ s3) (n23 : s2 ≠ s3)
    (b1 : BlockClosed X i (single s1)) (b2 : BlockClosed X i (single s2))
    (b3 : BlockClosed X i (single s3)) : False :=
  noBlockUnion3 ⟨X, i, s1, s2, s3, hC, h1, h2, h3, n12, n13, n23,
    blockClosed_congr (fun e => tset_or3 s1 s2 s3 e) (blockClosed_or (blockClosed_or b1 b2) b3)⟩

/-- Theorem P′ (`Z2Q0Deg3.noKDeg3`) as a corollary of block-union parity and BL2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noKDeg3' :
    ¬ ∃ (X : Matrix 84 84) (i : Fin 7) (c1 c2 c3 : Fin 21), FlipConway X ∧
      inB i c1 = true ∧ inB i c2 = true ∧ inB i c3 = true ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧
      K2 X c1 ∧ K2 X c2 ∧ K2 X c3 := by
  rintro ⟨X, i, c1, c2, c3, hC, h1, h2, h3, n12, n13, n23, k1, k2, k3⟩
  obtain ⟨_, _, b1, o1⟩ := swap_data i c1 h1
  obtain ⟨_, _, b2, o2⟩ := swap_data i c2 h2
  obtain ⟨_, _, b3, o3⟩ := swap_data i c3 h3
  exact no_three_singles hC o1 o2 o3
    (fun e => n12 (by rw [← b1, ← b2, e]))
    (fun e => n13 (by rw [← b1, ← b3, e]))
    (fun e => n23 (by rw [← b2, ← b3, e]))
    (block_of_K2 hC o1 (by rw [b1]; exact k1))
    (block_of_K2 hC o2 (by rw [b2]; exact k2))
    (block_of_K2 hC o3 (by rw [b3]; exact k3))

/-- K-degree 2 at edge i (kind-2 pairs {i, s1}, {i, s2}): no other edge is a singleton block.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kdeg2_single (hC : FlipConway X) {i s1 s2 s : Fin 7} (h1 : s1 ≠ i) (h2 : s2 ≠ i)
    (n12 : s1 ≠ s2) (k1 : K2 X (bidx i s1)) (k2 : K2 X (bidx i s2)) (hs : s ≠ i)
    (hs1 : s ≠ s1) (hs2 : s ≠ s2) : ¬ BlockClosed X i (single s) := fun hB =>
  no_three_singles hC hs h1 h2 hs1 hs2 n12 hB (block_of_K2 hC h1 k1) (block_of_K2 hC h2 k2)

/-- K-degree 2 at edge i: no two other edges form a union of blocks.  With `kdeg2_single` and
    `noBlockUnion3`, the four edges off {i, s1, s2} form one block: pattern (1, 1, 4).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kdeg2_pair (hC : FlipConway X) {i s1 s s' : Fin 7} (h1 : s1 ≠ i)
    (k1 : K2 X (bidx i s1)) (hs : s ≠ i) (hs' : s' ≠ i) (hss : s ≠ s') (hs1 : s ≠ s1)
    (hs1' : s' ≠ s1) : ¬ BlockClosed X i (Tset s s' s') := fun hB =>
  noBlockUnion3 ⟨X, i, s, s', s1, hC, hs, hs', h1, hss, hs1, hs1',
    blockClosed_congr (fun e => tset_or2 s s' s1 e)
      (blockClosed_or hB (block_of_K2 hC h1 k1))⟩

/-- K-degree 1 at edge i (only {i, s1} kind 2): no other edge is a singleton block.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kdeg1_single (hC : FlipConway X) {i s1 s : Fin 7}
    (hn : ∀ t : Fin 7, t ≠ i → t ≠ s1 → ¬ K2 X (bidx i t)) (hs : s ≠ i) (hs1 : s ≠ s1) :
    ¬ BlockClosed X i (single s) := fun hB => hn s hs hs1 ((bl2 hC hs).mp hB)

/-- K-degree 1 at edge i: no two other edges form a union of blocks.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kdeg1_pair (hC : FlipConway X) {i s1 s s' : Fin 7} (h1 : s1 ≠ i)
    (k1 : K2 X (bidx i s1)) (hs : s ≠ i) (hs' : s' ≠ i) (hss : s ≠ s') (hs1 : s ≠ s1)
    (hs1' : s' ≠ s1) : ¬ BlockClosed X i (Tset s s' s') :=
  kdeg2_pair hC h1 k1 hs hs' hss hs1 hs1'

/-- K-degree 1 at edge i: no four of the five other edges form a union of blocks (else the
    fifth is a singleton block).  With `kdeg1_single`, `kdeg1_pair` and `noBlockUnion3`, the
    five edges off {i, s1} form one block: pattern (1, 5).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kdeg1_quad (hC : FlipConway X) {i s1 s : Fin 7} (h1 : s1 ≠ i)
    (k1 : K2 X (bidx i s1)) (hn : ∀ t : Fin 7, t ≠ i → t ≠ s1 → ¬ K2 X (bidx i t))
    (hs : s ≠ i) (hs1 : s ≠ s1) :
    ¬ BlockClosed X i (fun e => decide (e ≠ i) && decide (e ≠ s1) && decide (e ≠ s)) :=
  fun hB => kdeg1_single hC hn hs hs1
    (blockClosed_congr' (fun e he => quad_data i s1 s e hs hs1 h1 he)
      (blockClosed_not (blockClosed_or hB (block_of_K2 hC h1 k1))))

/-- K-degree 0 at edge i: no singleton block.  With `noBlockUnion3` the block pattern is (6),
    (4, 2) or (2, 2, 2).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kdeg0_single (hC : FlipConway X) {i s : Fin 7}
    (hn : ∀ t : Fin 7, t ≠ i → ¬ K2 X (bidx i t)) (hs : s ≠ i) :
    ¬ BlockClosed X i (single s) := fun hB => hn s hs ((bl2 hC hs).mp hB)

end cor

end Z2BlockUnion
end Matrix99

#print axioms Matrix99.Z2BlockUnion.T0_0
#print axioms Matrix99.Z2BlockUnion.card_T0
#print axioms Matrix99.Z2BlockUnion.tA_T0
#print axioms Matrix99.Z2BlockUnion.tA_on
#print axioms Matrix99.Z2BlockUnion.gfar_T0
#print axioms Matrix99.Z2BlockUnion.tcv_T0
#print axioms Matrix99.Z2BlockUnion.sum_tA
#print axioms Matrix99.Z2BlockUnion.sP0
#print axioms Matrix99.Z2BlockUnion.sP1
#print axioms Matrix99.Z2BlockUnion.sK
#print axioms Matrix99.Z2BlockUnion.sPa
#print axioms Matrix99.Z2BlockUnion.tb_sq
#print axioms Matrix99.Z2BlockUnion.pin0_on
#print axioms Matrix99.Z2BlockUnion.pin1_on
#print axioms Matrix99.Z2BlockUnion.kk_on
#print axioms Matrix99.Z2BlockUnion.on_kk2
#print axioms Matrix99.Z2BlockUnion.on_kkm
#print axioms Matrix99.Z2BlockUnion.step4B
#print axioms Matrix99.Z2BlockUnion.wnb10B
#print axioms Matrix99.Z2BlockUnion.sum_kkB
#print axioms Matrix99.Z2BlockUnion.sum_tA_kk
#print axioms Matrix99.Z2BlockUnion.sum_kk2_all
#print axioms Matrix99.Z2BlockUnion.sum_kk2B
#print axioms Matrix99.Z2BlockUnion.sum_kmaB
#print axioms Matrix99.Z2BlockUnion.sum_kmB
#print axioms Matrix99.Z2BlockUnion.sum_pairsB
#print axioms Matrix99.Z2BlockUnion.fo_evenB
#print axioms Matrix99.Z2BlockUnion.fo_sumB
#print axioms Matrix99.Z2BlockUnion.no_union_edge0
#print axioms Matrix99.Z2BlockUnion.ep0_zero
#print axioms Matrix99.Z2BlockUnion.tset_data
#print axioms Matrix99.Z2BlockUnion.pperm_p
#print axioms Matrix99.Z2BlockUnion.etr_ne0
#print axioms Matrix99.Z2BlockUnion.noBlockUnion3
#print axioms Matrix99.Z2BlockUnion.blockClosed_or
#print axioms Matrix99.Z2BlockUnion.blockClosed_not
#print axioms Matrix99.Z2BlockUnion.blockClosed_congr'
#print axioms Matrix99.Z2BlockUnion.tset_or3
#print axioms Matrix99.Z2BlockUnion.tset_or2
#print axioms Matrix99.Z2BlockUnion.quad_data
#print axioms Matrix99.Z2BlockUnion.block_of_K2
#print axioms Matrix99.Z2BlockUnion.no_three_singles
#print axioms Matrix99.Z2BlockUnion.noKDeg3'
#print axioms Matrix99.Z2BlockUnion.kdeg2_single
#print axioms Matrix99.Z2BlockUnion.kdeg2_pair
#print axioms Matrix99.Z2BlockUnion.kdeg1_single
#print axioms Matrix99.Z2BlockUnion.kdeg1_pair
#print axioms Matrix99.Z2BlockUnion.kdeg1_quad
#print axioms Matrix99.Z2BlockUnion.kdeg0_single
