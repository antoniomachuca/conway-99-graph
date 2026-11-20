/-
  Conway/Z2Q0Deg3.lean

  Theorem P′ of docs/hz2_paths/14_q0_kind2_saturation.md (k = 14): no flip84-invariant Conway
  residual has a matching edge with three kind-2 edge-pairs through it.  Theorem P
  (Conway/Z2NoTwinEdge.lean) is the case of six.

  * `sB_oneK` (S1, uses k = 14): if the edge-pair c is kind 2, every orbit o over an edge-pair
    disjoint from c has exactly one neighbour orbit over c.  The two orbits over c put their
    row mass 12 - 2 = 10 on the 20 orbits disjoint from c (`row_disj`, F1 = `sB_meetg`), and
    each of those orbits takes at most 1 (F2 = `sB_le1g`): 2 · 10 = 20 = 2 · C(5, 2).  Unlike
    `Z2TwoTwin.sB_oneG`, no other edge-pair is assumed kind 2.
  * `KT X`: the edge-pairs {0,1}, {0,2}, {0,3} (indices 0, 1, 2) are kind 2.  `twinT`: then
    {0, z} ~ {0, z'} and {0, z} ~ {1, z} for z ∈ 2..7 (the points of T = {1, 2, 3}).
  * `c2T`, `c3T`: Steps 2 and 3 of Theorem P for far vertices {0, z}, z ∈ 2..7, from `twinT`
    only.  `sum_pairsT` (= 12) and `sum_kmT` (= 24) follow as in Conway/Z2NoTwinEdge.lean.
  * `step4T`: k(v) + k(tv) + e_T(v) = 3 for v ∈ W, from `sB_oneK` and `sB_zero_K2` at the three
    edge-pairs of `KT` (the only k = 14 input).
  * `fo_evenT`, `fo_sumT`, `no_kdeg3_edge0`: the parity count of Theorem P (S = 63 and every
    orbit term even) under `KT`.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line at
  the end of the file is a subset of [propext, Quot.sound]; the docstrings record the printed
  sets.  This excludes residuals whose kind-2 graph K has a vertex of degree ≥ 3.  It does not
  exclude case q0 (K of maximum degree ≤ 2 remains), it refutes no CNF, and it does not prove
  hZ2.
-/
import Conway.Z2NoTwinEdge

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_split sumFin_le
  sumFin_eq_zero_of sumFin_mul_sum)

namespace Z2Q0Deg3
open Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge

/-! ## Kernel checks -/

/-- Each edge-pair is disjoint from exactly ten edge-pairs (C(5, 2) = 10).
    PROVED (choice-free), axioms [propext]. -/
theorem disj20 : ∀ c : Fin 21,
    sumFin (fun d : Fin 21 => if meetB d c = true then 0 else 2) = 20 := by decide +kernel

/-- The far vertices {0, z}, z ∈ 2..7, lie over the edge-pairs 0, 1, 2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tA_bs : ∀ j : Fin 84, j.val < 6 → (bs (orb j)).val < 3 := by decide +kernel

/-- twinPair keeps the six far vertices {0, z}, z ∈ 2..7.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tA_tw : ∀ j : Fin 84, j.val < 6 → (twinPair j).val < 6 := by decide +kernel

/-- The edge-pairs 0, 1, 2 pass through edge 0.
    PROVED (choice-free), axioms [propext]. -/
theorem c3_in0 : ∀ c : Fin 21, c.val < 3 → inB 0 c = true := by decide +kernel

/-! ## S1: a single kind-2 edge-pair (k = 14) -/

section s1
variable {X : Matrix 84 84}

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_swap (hC : FlipConway X) (c d : Fin 21) :
    sB X (lo d) c + sB X (hi d) c = sB X (lo c) d + sB X (hi c) d := by
  unfold sB
  rw [Q_symm hC.1 hC.2 (lo d) (lo c), Q_symm hC.1 hC.2 (lo d) (hi c),
    Q_symm hC.1 hC.2 (hi d) (lo c), Q_symm hC.1 hC.2 (hi d) (hi c)]
  omega

/-- A kind-2 orbit x puts its row mass 12 - 2 = 10 on the edge-pairs disjoint from e(x).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem row_disj (hC : FlipConway X) {x : Fin 42} (hm : Q X x (mt x) = 2) :
    sumFin (fun d : Fin 21 => if meetB d (bs x) = true then 0 else sB X x d) = 10 := by
  have hrow : sumFin (fun d : Fin 21 => sB X x d) = 12 := by
    have h := Q_row hC.1 x
    rw [sum42] at h
    exact h
  have e : ∀ d : Fin 21, (if meetB d (bs x) = true then sB X x d else 0) =
      if d = bs x then 2 else 0 := by
    intro d
    if hd : d = bs x then
      rw [if_pos hd, hd, if_pos (meet_self (bs x))]
      exact sB_owng hC hm
    else
      rw [if_neg hd]
      cases hb : meetB d (bs x)
      · rfl
      · rw [if_pos rfl]
        exact sB_meetg hC hm hd hb
  have hm2 : sumFin (fun d : Fin 21 => if meetB d (bs x) = true then sB X x d else 0) = 2 := by
    rw [sumFin_congr e]
    exact sumFin_eq_single (bs x) (fun _ => 2)
  have hs := sumFin_split (fun d : Fin 21 => sB X x d) (fun d => meetB d (bs x) = true)
  have e2 : sumFin (fun d : Fin 21 => if ¬ meetB d (bs x) = true then sB X x d else 0) =
      sumFin (fun d : Fin 21 => if meetB d (bs x) = true then 0 else sB X x d) := by
    apply sumFin_congr
    intro d
    cases meetB d (bs x) <;> rfl
  omega

/-- S1 (uses k = 14): over a kind-2 edge-pair c, every orbit over an edge-pair disjoint from c
    has exactly one neighbour orbit.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_oneK (hC : FlipConway X) {c : Fin 21} (hk : K2 X c) {o : Fin 42}
    (hd : meetB c (bs o) = false) : sB X o c = 1 := by
  have hlo : Q X (lo c) (mt (lo c)) = 2 := by rw [mt_lo]; exact hk
  have hhi : Q X (hi c) (mt (hi c)) = 2 := by
    rw [mt_hi, Q_symm hC.1 hC.2]
    exact hk
  have r1 := row_disj hC hlo
  have r2 := row_disj hC hhi
  rw [bs_lo] at r1
  rw [bs_hi] at r2
  -- g d = mass of the two orbits over d on c, for d disjoint from c
  have hg : sumFin (fun d : Fin 21 =>
      if meetB d c = true then 0 else sB X (lo d) c + sB X (hi d) c) = 20 := by
    have e : ∀ d : Fin 21, (if meetB d c = true then 0 else sB X (lo d) c + sB X (hi d) c) =
        (if meetB d c = true then 0 else sB X (lo c) d) +
          (if meetB d c = true then 0 else sB X (hi c) d) := by
      intro d
      cases meetB d c
      · rw [if_neg ff, if_neg ff, if_neg ff]
        exact sB_swap hC c d
      · rfl
    rw [sumFin_congr e, sumFin_add, r1, r2]
  have hle : ∀ d : Fin 21, (if meetB d c = true then 0 else sB X (lo d) c + sB X (hi d) c) ≤
      (if meetB d c = true then 0 else 2) := by
    intro d
    cases hb : meetB d c
    · rw [if_neg ff, if_neg ff]
      have hdc : d ≠ c := ne_of_meet_false hb
      have a1 := sB_le1g hC hk (o := lo d) (by rw [bs_lo]; exact fun h => hdc h.symm)
      have a2 := sB_le1g hC hk (o := hi d) (by rw [bs_hi]; exact fun h => hdc h.symm)
      omega
    · exact Nat.le_refl _
  have hsq := squeeze hle (by rw [hg, disj20 c]; exact Nat.le_refl _) (bs o)
  have hbo : meetB (bs o) c = false := by rw [meet_symm]; exact hd
  rw [hbo, if_neg ff, if_neg ff] at hsq
  have hne : c ≠ bs o := ne_of_meet_false hd
  have a1 := sB_le1g hC hk (o := lo (bs o)) (by rw [bs_lo]; exact hne)
  have a2 := sB_le1g hC hk (o := hi (bs o)) (by rw [bs_hi]; exact hne)
  rcases lo_or_hi o with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]; omega
  · rw [h1]; omega

end s1

/-! ## Three kind-2 edge-pairs through edge 0 -/

section vertex
variable {X : Matrix 84 84}

/-- The edge-pairs {0,1}, {0,2}, {0,3} (indices 0, 1, 2) are kind 2. -/
def KT (X : Matrix 84 84) : Prop := ∀ c : Fin 21, c.val < 3 → K2 X c

/-- The twin property of edge 0 restricted to T: {0, z} ~ {0, z'} and {0, z} ~ {1, z} for the
    six far vertices {0, z}, z ∈ 2..7. -/
def TwinT (X : Matrix 84 84) : Prop := ∀ j : Fin 84, j.val < 6 → PairAt X j (twinPair j)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twinT_of_KT (hC : FlipConway X) (hK : KT X) : TwinT X := by
  intro j hj6
  have hj : pin 0 j = 1 := tA_pin j hj6
  obtain ⟨_, hcase⟩ := k2_data j hj
  have hk : Q X (lo (bs (orb j))) (hi (bs (orb j))) = 2 := hK _ (tA_bs j hj6)
  unfold Q at hk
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

/-- The only far neighbour of j = {0, z}, z ∈ 2..7, through the point 0 is {0, z'}.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem nb0T (hC : FlipConway X) (hT : TwinT X) {j : Fin 84} (hj6 : j.val < 6) (k : Fin 84) :
    pin 0 k * X j k = if k = twinPair j then 1 else 0 := by
  have hj : pin 0 j = 1 := tA_pin j hj6
  have h : sumFin (fun z => pin 0 z * X j z) + pin 0 j + pin 1 j = 2 := inc hC.1 0 j
  have d := tw_data j hj
  rw [hj, d.1] at h
  have hs : sumFin (fun z => pin 0 z * X j z) = 1 := by omega
  exact single_of_sum (f := fun z => pin 0 z * X j z) hs
    (show pin 0 (twinPair j) * X j (twinPair j) = 1 by rw [d.2.1, (hT j hj6).1]) k

/-- The only far neighbour of j = {0, z}, z ∈ 2..7, through the point 1 is {1, z}.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem nb1T (hC : FlipConway X) (hT : TwinT X) {j : Fin 84} (hj6 : j.val < 6) (k : Fin 84) :
    pin 1 k * X j k = if k = flip84 (twinPair j) then 1 else 0 := by
  have hj : pin 0 j = 1 := tA_pin j hj6
  have h : sumFin (fun z => pin 1 z * X j z) + pin 1 j + pin 0 j = 2 := inc hC.1 1 j
  have d := tw_data j hj
  rw [hj, d.1] at h
  have hs : sumFin (fun z => pin 1 z * X j z) = 1 := by omega
  exact single_of_sum (f := fun z => pin 1 z * X j z) hs
    (show pin 1 (flip84 (twinPair j)) * X j (flip84 (twinPair j)) = 1 by
      rw [d.2.2.2.2, (hT j hj6).2]) k

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_nb0T (hC : FlipConway X) (hT : TwinT X) {j : Fin 84} (hj6 : j.val < 6)
    (g : Fin 84 → Nat) : sumFin (fun k => pin 0 k * (X j k * g k)) = g (twinPair j) := by
  have e : ∀ k, pin 0 k * (X j k * g k) = (if k = twinPair j then 1 else 0) * g k := by
    intro k
    rw [← Nat.mul_assoc, nb0T hC hT hj6 k]
  rw [sumFin_congr e]
  exact sum_ind _ g

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_nb1T (hC : FlipConway X) (hT : TwinT X) {j : Fin 84} (hj6 : j.val < 6)
    (g : Fin 84 → Nat) : sumFin (fun k => pin 1 k * (X j k * g k)) = g (flip84 (twinPair j)) := by
  have e : ∀ k, pin 1 k * (X j k * g k) = (if k = flip84 (twinPair j) then 1 else 0) * g k := by
    intro k
    rw [← Nat.mul_assoc, nb1T hC hT hj6 k]
  rw [sumFin_congr e]
  exact sum_ind _ g

/-- Step 2 on T (λ = 1, μ = 2): common neighbours in W of two far vertices {0, z}, z ∈ 2..7.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem c2T (hC : FlipConway X) (hT : TwinT X) {j1 j2 : Fin 84} (h1 : j1.val < 6)
    (h2 : j2.val < 6) :
    sumFin (fun k => inW k * (X j1 k * X k j2)) + 2 * (if j1 = j2 then 1 else 0) +
      (if j2 = twinPair j1 then 1 else 0) = kEntry (nePair j1) (nePair j2) := by
  have p1 : pin 0 j1 = 1 := tA_pin j1 h1
  have p2 : pin 0 j2 = 1 := tA_pin j2 h2
  have hq := sq_eq hC.1 j1 j2
  rw [K_val_eq, split3, sum_nb0T hC hT h1 _, sum_nb1T hC hT h1 _] at hq
  have d1 := tw_data j1 p1
  have d2 := tw_data j2 p2
  have b0 : X (twinPair j1) j2 = if j1 = j2 then 1 else 0 := by
    have e := nb0T hC hT (tA_tw j1 h1) j2
    rw [p2, Nat.one_mul, d1.2.2.1] at e
    rw [e, ite_symm]
  have b1 : X (flip84 (twinPair j1)) j2 = if j1 = j2 then 1 else 0 := by
    have e := nb1T hC hT h2 (flip84 (twinPair j1))
    rw [d1.2.2.2.2, Nat.one_mul] at e
    rw [X_symm hC.1, e]
    apply ite_iff
    constructor
    · intro h
      have h' := congrArg twinPair (congrArg flip84 h)
      rw [flip84_invol, flip84_invol, d1.2.2.1, d2.2.2.1] at h'
      exact h'
    · intro h
      rw [h]
  have b2 : X j1 j2 = if j2 = twinPair j1 then 1 else 0 := by
    have e := nb0T hC hT h1 j2
    rwa [p2, Nat.one_mul] at e
  rw [b0, b1, b2] at hq
  omega

/-- Step 3 on T (fact 3.2): for j = {0, z}, z ∈ 2..7, and a point a, the W-neighbours of j
    through a.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem c3T (hC : FlipConway X) (hT : TwinT X) {j : Fin 84} (hj6 : j.val < 6) (a : Fin 14) :
    sumFin (fun k => inW k * (pin a.val k * X k j)) + pin a.val (twinPair j) +
      pin a.val (flip84 (twinPair j)) + pin a.val j + pin (twin14 a.val) j = 2 := by
  have h := inc hC.1 a j
  rw [split3] at h
  have e0 : sumFin (fun k => pin 0 k * (pin a.val k * X j k)) = pin a.val (twinPair j) := by
    have e : ∀ k, pin 0 k * (pin a.val k * X j k) = pin 0 k * (X j k * pin a.val k) :=
      fun k => by rw [Nat.mul_comm (pin a.val k)]
    rw [sumFin_congr e]
    exact sum_nb0T hC hT hj6 (fun k => pin a.val k)
  have e1 : sumFin (fun k => pin 1 k * (pin a.val k * X j k)) =
      pin a.val (flip84 (twinPair j)) := by
    have e : ∀ k, pin 1 k * (pin a.val k * X j k) = pin 1 k * (X j k * pin a.val k) :=
      fun k => by rw [Nat.mul_comm (pin a.val k)]
    rw [sumFin_congr e]
    exact sum_nb1T hC hT hj6 (fun k => pin a.val k)
  have ew : sumFin (fun k => inW k * (pin a.val k * X j k)) =
      sumFin (fun k => inW k * (pin a.val k * X k j)) :=
    sumFin_congr (fun k => by rw [X_symm hC.1 j k])
  rw [e0, e1, ew] at h
  have ht : pin (tw14 a).val j = pin (twin14 a.val) j := rfl
  omega

/-- S1 and F1 at an edge-pair of `KT` (k = 14 enters here).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_valT (hC : FlipConway X) (hK : KT X) {v : Fin 84} (hv : inW v = 1) {c : Fin 21}
    (hc3 : c.val < 3) :
    sB X (orb v) c = if meetB c (bs (orb v)) = true then 0 else 1 := by
  have hw := w_data v hv
  have hc : inB 0 c = true := c3_in0 c hc3
  have hne : c ≠ bs (orb v) := fun e => by
    rw [e, hw] at hc
    exact Bool.noConfusion hc
  cases hm : meetB c (bs (orb v))
  · rw [if_neg ff]
    exact sB_oneK hC (hK c hc3) hm
  · rw [if_pos rfl]
    exact sB_zero_K2 hC (hK c hc3) hne (by rw [meet_symm]; exact hm)

/-- Step 4 on T: k(v) + k(tv) + e_T(v) = 3 for v ∈ W.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem step4T (hC : FlipConway X) (hK : KT X) {v : Fin 84} (hv : inW v = 1) :
    kk X v + kk X (flip84 v) + eT v = 3 := by
  have hs : kk X v + kk X (flip84 v) = sB X (orb v) 0 + sB X (orb v) 1 + sB X (orb v) 2 := by
    rw [kk_flip hC v, sB_orb hC v, sB_orb hC v, sB_orb hC v]
    unfold kk
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr
    intro k
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, w3_data k]
  have s0 := sB_valT hC hK hv (c := 0) (by decide)
  have s1 := sB_valT hC hK hv (c := 1) (by decide)
  have s2 := sB_valT hC hK hv (c := 2) (by decide)
  have b0 := b01 (meetB 0 (bs (orb v)))
  have b1 := b01 (meetB 1 (bs (orb v)))
  have b2 := b01 (meetB 2 (bs (orb v)))
  unfold eT
  omega

end vertex

/-! ## Step 6 on T: the counts -/

section count
variable {X : Matrix 84 84}

/-- {0, z}, z ∈ 2..7, has 10 far neighbours in W.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem wnb10T (hC : FlipConway X) (hT : TwinT X) {j : Fin 84} (hj : j.val < 6) :
    sumFin (fun v => inW v * X v j) = 10 := by
  have h := c2T hC hT hj hj
  have hd := d10_data j hj
  unfold D2 at hd
  have e : sumFin (fun k => inW k * (X j k * X k j)) = sumFin (fun v => inW v * X v j) :=
    sumFin_congr (fun k => by rw [X_symm hC.1 j k, mul_self_le_one (X_le_one hC.1 k j)])
  omega

/-- Σ_{v ∈ W} k(v) = 60.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kkT (hC : FlipConway X) (hT : TwinT X) :
    sumFin (fun v => inW v * kk X v) = 60 := by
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
      exact wnb10T hC hT hj
    else
      rw [if_neg hj, if_neg hj]
  rw [sumFin_congr e2]
  exact sum60_data

/-- Σ_{v ∈ W} k(v)² = 84 (Step 2 on T through `c2T`).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kk2T (hC : FlipConway X) (hT : TwinT X) :
    sumFin (fun v => inW v * (kk X v * kk X v)) = 84 := by
  have e1 : ∀ v, inW v * (kk X v * kk X v) =
      sumFin (fun j => sumFin (fun j' => tA j * tA j' * (inW v * (X j v * X v j')))) := by
    intro v
    unfold kk
    rw [← sumFin_mul_sum, ← sumFin_mul_left]
    apply sumFin_congr
    intro j
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro j'
    rw [X_symm hC.1 v j]
    exact rearr _ _ _ _ _
  rw [sumFin_congr e1, sumFin_swap]
  have e2 : ∀ j : Fin 84,
      sumFin (fun v => sumFin (fun j' => tA j * tA j' * (inW v * (X j v * X v j')))) =
        sumFin (fun j' : Fin 84 =>
          if j.val < 6 then (if j'.val < 6 then D2 j j' else 0) else 0) := by
    intro j
    rw [sumFin_swap]
    apply sumFin_congr
    intro j'
    rw [sumFin_mul_left, Nat.mul_assoc, tA_mul, tA_mul]
    if hj : j.val < 6 then
      if hj' : j'.val < 6 then
        simp only [if_pos hj, if_pos hj']
        have h := c2T hC hT hj hj'
        unfold D2
        omega
      else
        simp only [if_pos hj, if_neg hj']
    else
      simp only [if_neg hj]
  rw [sumFin_congr e2]
  exact sum84_data

/-- Σ_{v ∈ W} k(v) [a ∈ v] = 8 for a = 2, 4, 6 (Step 3 on T through `c3T`).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kmaT (hC : FlipConway X) (hT : TwinT X) (a : Fin 14)
    (ha : a.val = 2 ∨ a.val = 4 ∨ a.val = 6) :
    sumFin (fun v => inW v * (kk X v * pin a.val v)) = 8 := by
  have e1 : ∀ v, inW v * (kk X v * pin a.val v) =
      sumFin (fun j => tA j * (inW v * (pin a.val v * X v j))) := by
    intro v
    unfold kk
    rw [← sumFin_mul_right, ← sumFin_mul_left]
    exact sumFin_congr (fun j => rearr2 _ _ _ _)
  rw [sumFin_congr e1, sumFin_swap]
  have e2 : ∀ j : Fin 84, sumFin (fun v => tA j * (inW v * (pin a.val v * X v j))) =
      if j.val < 6 then C3 j a.val else 0 := by
    intro j
    rw [sumFin_mul_left, tA_mul]
    if hj : j.val < 6 then
      rw [if_pos hj, if_pos hj]
      have h := c3T hC hT hj a
      have hs := sub_data j hj a
      unfold C3
      omega
    else
      rw [if_neg hj, if_neg hj]
  rw [sumFin_congr e2]
  exact sum8_data a ha

/-- Σ_{v ∈ W} k(v) m(v) = 24.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kmT (hC : FlipConway X) (hT : TwinT X) :
    sumFin (fun v => inW v * (kk X v * mm v)) = 24 := by
  have e : ∀ v, inW v * (kk X v * mm v) = inW v * (kk X v * pin 2 v) +
      inW v * (kk X v * pin 4 v) + inW v * (kk X v * pin 6 v) := by
    intro v
    unfold mm
    simp only [Nat.mul_add]
  have h2 : sumFin (fun v => inW v * (kk X v * pin 2 v)) = 8 := sum_kmaT hC hT 2 (by decide)
  have h4 : sumFin (fun v => inW v * (kk X v * pin 4 v)) = 8 := sum_kmaT hC hT 4 (by decide)
  have h6 : sumFin (fun v => inW v * (kk X v * pin 6 v)) = 8 := sum_kmaT hC hT 6 (by decide)
  rw [sumFin_congr e, sumFin_add, sumFin_add, h2, h4, h6]

/-- Σ_{v ∈ W} [k(v) = 2] = 12.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_pairsT (hC : FlipConway X) (hT : TwinT X) :
    sumFin (fun v => inW v * (if kk X v = 2 then 1 else 0)) = 12 := by
  have e : ∀ v, inW v * (kk X v * kk X v) =
      inW v * kk X v + 2 * (inW v * (if kk X v = 2 then 1 else 0)) := by
    intro v
    rcases inW01 v with h | h
    · simp only [h, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
    · rw [h, Nat.one_mul, Nat.one_mul, Nat.one_mul]
      exact sq_of_le_two _ (kk_le hC h)
  have h1 := sum_kk2T hC hT
  rw [sumFin_congr e, sumFin_add, sum_kkT hC hT, sumFin_mul_left] at h1
  omega

end count

/-! ## Step 7 and the contradiction -/

section final
variable {X : Matrix 84 84}

/-- Step 7 under `KT`: every orbit term is even.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fo_evenT (hC : FlipConway X) (hK : KT X) (o : Fin 42) : fo X o % 2 = 0 := by
  unfold fo
  rcases inW01 (rep o) with h | h
  · simp only [h, Nat.zero_mul, Nat.zero_mod]
  · rw [h, Nat.one_mul]
    have hw' : inW (flip84 (rep o)) = 1 := by rw [inW_flip]; exact h
    have a := kk_le hC h
    have b := kk_le hC hw'
    have s := step4T hC hK h
    exact par_data (rep o) h ⟨kk X (rep o), by omega⟩ ⟨kk X (flip84 (rep o)), by omega⟩ s

/-- Steps 5 and 6 under `KT`: S = 27 + 12 + 24 = 63.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fo_sumT (hC : FlipConway X) (hK : KT X) : sumFin (fun o => fo X o) = 63 := by
  have hT := twinT_of_KT hC hK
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
  have a2 := sum_pairsT hC hT
  have a3 := sum_kmT hC hT
  rw [h1, h2]
  omega

/-- Theorem P′ at edge 0: three kind-2 edge-pairs {0,1}, {0,2}, {0,3} are impossible.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem no_kdeg3_edge0 (hC : FlipConway X) (hK : KT X) : False := by
  have hS := fo_sumT hC hK
  have hE : sumFin (fun o => fo X o) = 2 * sumFin (fun o => fo X o / 2) := by
    rw [← sumFin_mul_left]
    exact sumFin_congr (fun o => by have := fo_evenT hC hK o; omega)
  omega

end final

/-- Theorem P′ (edge 0, T = {1, 2, 3}): no flip84-invariant Conway residual has the edge-pairs
    {0,1}, {0,2}, {0,3} all of kind 2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noKDeg3Edge0 : ¬ ∃ X : Matrix 84 84, FlipConway X ∧ KT X :=
  fun ⟨_, hC, hK⟩ => no_kdeg3_edge0 hC hK

/-! ## Every edge and every three edge-pairs through it, by relabelling

Two relabellings: `swapE i` (Conway/Z2NoTwinEdge.lean) moves edge i to edge 0, then a
permutation of the edges 1..6, built from three edge transpositions, moves the three other edges
to 1, 2, 3.  Only the images of the six orbits over {0,1}, {0,2}, {0,3} are kernel checks. -/

/-- The edge transposition x ↔ y. -/
def etr (x y e : Fin 7) : Fin 7 := if e = x then y else if e = y then x else e

/-- The edge of a point. -/
def half (a : Fin 14) : Fin 7 := ⟨a.val / 2, by omega⟩

/-- The point permutation 2 e + b ↦ 2 π(e) + b of an edge map π. -/
def pperm (π : Fin 7 → Fin 7) (a : Fin 14) : Fin 14 :=
  ⟨2 * (π (half a)).val + a.val % 2, by
    have := (π (half a)).isLt
    omega⟩

/-- The edge-pair {i, s}. -/
def bidx (i s : Fin 7) : Fin 21 :=
  ((List.finRange 21).find? (fun c => inB i c && inB s c)).getD 0

/-- The edge of c other than i. -/
def oth (i : Fin 7) (c : Fin 21) : Fin 7 := if e1 c = i then e2 c else e1 c

/-- The edge-pair through edge 0 that `swapE i` sends to c ∋ i. -/
def swb (i : Fin 7) (c : Fin 21) : Fin 21 := bidx 0 (etr 0 i (oth i c))

/-- The selected edge for the edge-pair c ∈ {0, 1, 2} = {0,1}, {0,2}, {0,3}. -/
def sel (c : Fin 21) (s1 s2 s3 : Fin 7) : Fin 7 :=
  if c.val = 0 then s1 else if c.val = 1 then s2 else s3

/-- Edges 1, 2, 3 ↦ s1, s2, s3 with edge 0 fixed: etr 1 s1 ∘ etr 2 u2 ∘ etr 3 u3. -/
def u2 (s1 s2 : Fin 7) : Fin 7 := etr 1 s1 s2
def u3 (s1 s2 s3 : Fin 7) : Fin 7 := etr 2 (u2 s1 s2) (etr 1 s1 s3)
def ep0 (s1 s2 s3 : Fin 7) (e : Fin 7) : Fin 7 :=
  etr 1 s1 (etr 2 (u2 s1 s2) (etr 3 (u3 s1 s2 s3) e))
def ei0 (s1 s2 s3 : Fin 7) (e : Fin 7) : Fin 7 :=
  etr 3 (u3 s1 s2 s3) (etr 2 (u2 s1 s2) (etr 1 s1 e))

/-- PROVED (choice-free), no axioms. -/
theorem etr_invol : ∀ x y e : Fin 7, etr x y (etr x y e) = e := by decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem etr_snd : ∀ x y : Fin 7, etr x y y = x := by decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem etr_inj (x y a b : Fin 7) (h : etr x y a = etr x y b) : a = b := by
  rw [← etr_invol x y a, h, etr_invol]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem half_pperm (π : Fin 7 → Fin 7) (a : Fin 14) : half (pperm π a) = π (half a) :=
  Fin.ext (by show (2 * (π (half a)).val + a.val % 2) / 2 = (π (half a)).val; omega)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pperm_left (π π' : Fin 7 → Fin 7) (h : ∀ e, π (π' e) = e) (a : Fin 14) :
    pperm π (pperm π' a) = a := by
  apply Fin.ext
  show 2 * (π (half (pperm π' a))).val + (pperm π' a).val % 2 = a.val
  rw [half_pperm, h]
  show 2 * (a.val / 2) + (2 * (π' (half a)).val + a.val % 2) % 2 = a.val
  omega

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pperm_tw (π : Fin 7 → Fin 7) (a : Fin 14) : pperm π (tw14 a) = tw14 (pperm π a) := by
  have hh : half (tw14 a) = half a := Fin.ext (by
    show (2 * (a.val / 2) + (1 - a.val % 2)) / 2 = a.val / 2
    omega)
  apply Fin.ext
  show 2 * (π (half (tw14 a))).val + (2 * (a.val / 2) + (1 - a.val % 2)) % 2 =
    2 * ((2 * (π (half a)).val + a.val % 2) / 2) + (1 - (2 * (π (half a)).val + a.val % 2) % 2)
  rw [hh]
  omega

/-- PROVED (choice-free), axioms [propext]. -/
theorem ep0_ei0 (s1 s2 s3 e : Fin 7) : ep0 s1 s2 s3 (ei0 s1 s2 s3 e) = e := by
  unfold ep0 ei0
  rw [etr_invol, etr_invol, etr_invol]

/-- PROVED (choice-free), axioms [propext]. -/
theorem ei0_ep0 (s1 s2 s3 e : Fin 7) : ei0 s1 s2 s3 (ep0 s1 s2 s3 e) = e := by
  unfold ep0 ei0
  rw [etr_invol, etr_invol, etr_invol]

/-- Stage 1: `swapE i` sends the two orbits over swb i c to mates over c, for c ∋ i.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem swap_data : ∀ i : Fin 7, ∀ c : Fin 21, inB i c = true →
    bs (orb (rhoP (swapE i) (rep (lo (swb i c))))) = c ∧
      orb (rhoP (swapE i) (rep (hi (swb i c)))) =
        mt (orb (rhoP (swapE i) (rep (lo (swb i c))))) ∧
      bidx i (oth i c) = c ∧ oth i c ≠ i := by
  decide +kernel

/-- Stage 2: the edge map ep0 s1 s2 s3 sends the two orbits over {0, c+1} (c < 3) to mates
    over {0, s_{c+1}}.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pull0_data : ∀ s1 s2 s3 : Fin 7,
    (s1 ≠ 0 ∧ s2 ≠ 0 ∧ s3 ≠ 0 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3) → ∀ c : Fin 21, c.val < 3 →
    bs (orb (rhoP (pperm (ep0 s1 s2 s3)) (rep (lo c)))) = bidx 0 (sel c s1 s2 s3) ∧
      orb (rhoP (pperm (ep0 s1 s2 s3)) (rep (hi c))) =
        mt (orb (rhoP (pperm (ep0 s1 s2 s3)) (rep (lo c)))) := by
  decide +kernel

/-- Kind 2 pulls back along a relabelling that maps the two orbits over c to mates over c'.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem K2_pull {X : Matrix 84 84} (hC : FlipConway X) (π : Fin 14 → Fin 14)
    (hinj : ∀ a b, π a = π b → a = b) (htw : ∀ a, π (tw14 a) = tw14 (π a)) {c c' : Fin 21}
    (hb : bs (orb (rhoP π (rep (lo c)))) = c')
    (hm : orb (rhoP π (rep (hi c))) = mt (orb (rhoP π (rep (lo c))))) (hk : K2 X c') :
    K2 (pullX X (rhoP π)) c := by
  show X (rhoP π (rep (lo c))) (rhoP π (rep (hi c))) +
    X (rhoP π (rep (lo c))) (rhoP π (flip84 (rep (hi c)))) = 2
  rw [rho_flip π hinj htw, Q_pair hC, hm]
  exact kind2_of hC (by rw [hb]; exact hk)

/-- Theorem P′: no flip84-invariant Conway residual has three distinct kind-2 edge-pairs
    through one matching edge (the kind-2 graph K has maximum degree ≤ 2).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noKDeg3 :
    ¬ ∃ (X : Matrix 84 84) (i : Fin 7) (c1 c2 c3 : Fin 21), FlipConway X ∧
      inB i c1 = true ∧ inB i c2 = true ∧ inB i c3 = true ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧
      K2 X c1 ∧ K2 X c2 ∧ K2 X c3 := by
  rintro ⟨X, i, c1, c2, c3, hC, h1, h2, h3, n12, n13, n23, k1, k2, k3⟩
  obtain ⟨a1, m1, b1, o1⟩ := swap_data i c1 h1
  obtain ⟨a2, m2, b2, o2⟩ := swap_data i c2 h2
  obtain ⟨a3, m3, b3, o3⟩ := swap_data i c3 h3
  -- stage 1: edge i becomes edge 0
  have hY1 : FlipConway (pullX X (rhoP (swapE i))) :=
    relabel (swapE i) (swap_inj i) (fun b => ⟨swapE i b, swap_invol i b⟩) (swap_tw i) X hC.1
      hC.2
  have q1 := K2_pull hC (swapE i) (swap_inj i) (swap_tw i) a1 m1 k1
  have q2 := K2_pull hC (swapE i) (swap_inj i) (swap_tw i) a2 m2 k2
  have q3 := K2_pull hC (swapE i) (swap_inj i) (swap_tw i) a3 m3 k3
  -- stage 2: the three other edges become 1, 2, 3
  have z1 : etr 0 i (oth i c1) ≠ 0 := fun e => o1 (etr_inj 0 i _ _ (e.trans (etr_snd 0 i).symm))
  have z2 : etr 0 i (oth i c2) ≠ 0 := fun e => o2 (etr_inj 0 i _ _ (e.trans (etr_snd 0 i).symm))
  have z3 : etr 0 i (oth i c3) ≠ 0 := fun e => o3 (etr_inj 0 i _ _ (e.trans (etr_snd 0 i).symm))
  have d12 : etr 0 i (oth i c1) ≠ etr 0 i (oth i c2) := fun e =>
    n12 (by rw [← b1, ← b2, etr_inj 0 i _ _ e])
  have d13 : etr 0 i (oth i c1) ≠ etr 0 i (oth i c3) := fun e =>
    n13 (by rw [← b1, ← b3, etr_inj 0 i _ _ e])
  have d23 : etr 0 i (oth i c2) ≠ etr 0 i (oth i c3) := fun e =>
    n23 (by rw [← b2, ← b3, etr_inj 0 i _ _ e])
  have hd := And.intro z1 (And.intro z2 (And.intro z3 (And.intro d12 (And.intro d13 d23))))
  have hinj2 : ∀ a b, pperm (ep0 (etr 0 i (oth i c1)) (etr 0 i (oth i c2)) (etr 0 i (oth i c3))) a
      = pperm (ep0 (etr 0 i (oth i c1)) (etr 0 i (oth i c2)) (etr 0 i (oth i c3))) b → a = b := by
    intro a b h
    rw [← pperm_left _ _ (ei0_ep0 _ _ _) a, h, pperm_left _ _ (ei0_ep0 _ _ _) b]
  have hsurj2 : ∀ b, ∃ a,
      pperm (ep0 (etr 0 i (oth i c1)) (etr 0 i (oth i c2)) (etr 0 i (oth i c3))) a = b :=
    fun b => ⟨_, pperm_left _ _ (ep0_ei0 _ _ _) b⟩
  have htw2 := pperm_tw (ep0 (etr 0 i (oth i c1)) (etr 0 i (oth i c2)) (etr 0 i (oth i c3)))
  have hY2 := relabel _ hinj2 hsurj2 htw2 _ hY1.1 hY1.2
  apply no_kdeg3_edge0 hY2
  intro c hc
  obtain ⟨hb, hm⟩ := pull0_data _ _ _ hd c hc
  apply K2_pull hY1 _ hinj2 htw2 hb hm
  unfold sel
  if e0 : c.val = 0 then
    rw [if_pos e0]; exact q1
  else if e1' : c.val = 1 then
    rw [if_neg e0, if_pos e1']; exact q2
  else
    rw [if_neg e0, if_neg e1']; exact q3

/-- hZ2 holds iff no flip84-invariant Conway residual has every matching edge with at most two
    kind-2 edge-pairs through it.  A reduction of `noInvolution_iff_q0`, not a proof of hZ2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_iff_kdeg2 :
    (¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)) ↔
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧
      ∀ (i : Fin 7) (c1 c2 c3 : Fin 21), inB i c1 = true → inB i c2 = true →
        inB i c3 = true → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 → ¬ (K2 X c1 ∧ K2 X c2 ∧ K2 X c3) := by
  rw [noInvolution_iff_noFlipResidual]
  constructor
  · intro h ⟨X, hC, _⟩
    exact h ⟨X, hC⟩
  · intro h ⟨X, hX, hinv⟩
    exact h ⟨X, ⟨hX, hinv⟩, fun i c1 c2 c3 h1 h2 h3 n12 n13 n23 hk =>
      noKDeg3 ⟨X, i, c1, c2, c3, ⟨hX, hinv⟩, h1, h2, h3, n12, n13, n23, hk.1, hk.2.1, hk.2.2⟩⟩

end Z2Q0Deg3
end Matrix99

#print axioms Matrix99.Z2Q0Deg3.disj20
#print axioms Matrix99.Z2Q0Deg3.tA_bs
#print axioms Matrix99.Z2Q0Deg3.tA_tw
#print axioms Matrix99.Z2Q0Deg3.c3_in0
#print axioms Matrix99.Z2Q0Deg3.sB_swap
#print axioms Matrix99.Z2Q0Deg3.row_disj
#print axioms Matrix99.Z2Q0Deg3.sB_oneK
#print axioms Matrix99.Z2Q0Deg3.twinT_of_KT
#print axioms Matrix99.Z2Q0Deg3.nb0T
#print axioms Matrix99.Z2Q0Deg3.nb1T
#print axioms Matrix99.Z2Q0Deg3.sum_nb0T
#print axioms Matrix99.Z2Q0Deg3.sum_nb1T
#print axioms Matrix99.Z2Q0Deg3.c2T
#print axioms Matrix99.Z2Q0Deg3.c3T
#print axioms Matrix99.Z2Q0Deg3.sB_valT
#print axioms Matrix99.Z2Q0Deg3.step4T
#print axioms Matrix99.Z2Q0Deg3.wnb10T
#print axioms Matrix99.Z2Q0Deg3.sum_kkT
#print axioms Matrix99.Z2Q0Deg3.sum_kk2T
#print axioms Matrix99.Z2Q0Deg3.sum_kmaT
#print axioms Matrix99.Z2Q0Deg3.sum_kmT
#print axioms Matrix99.Z2Q0Deg3.sum_pairsT
#print axioms Matrix99.Z2Q0Deg3.fo_evenT
#print axioms Matrix99.Z2Q0Deg3.fo_sumT
#print axioms Matrix99.Z2Q0Deg3.no_kdeg3_edge0
#print axioms Matrix99.Z2Q0Deg3.noKDeg3Edge0
#print axioms Matrix99.Z2Q0Deg3.etr_invol
#print axioms Matrix99.Z2Q0Deg3.etr_snd
#print axioms Matrix99.Z2Q0Deg3.etr_inj
#print axioms Matrix99.Z2Q0Deg3.half_pperm
#print axioms Matrix99.Z2Q0Deg3.pperm_left
#print axioms Matrix99.Z2Q0Deg3.pperm_tw
#print axioms Matrix99.Z2Q0Deg3.ep0_ei0
#print axioms Matrix99.Z2Q0Deg3.ei0_ep0
#print axioms Matrix99.Z2Q0Deg3.swap_data
#print axioms Matrix99.Z2Q0Deg3.pull0_data
#print axioms Matrix99.Z2Q0Deg3.K2_pull
#print axioms Matrix99.Z2Q0Deg3.noKDeg3
#print axioms Matrix99.Z2Q0Deg3.noInvolution_iff_kdeg2
