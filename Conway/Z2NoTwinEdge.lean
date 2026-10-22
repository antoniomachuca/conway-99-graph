/-
  Conway/Z2NoTwinEdge.lean

  Theorem P of docs/hz2_paths/11_sparse_cubes.md §1 (k = 14): no flip84-invariant Conway
  residual has a twin matching edge.  Edge i is quotient-twin when its six edge-pairs are all of
  kind 2 (`∀ c, inB i c = true → K2 X c`, K2 of Conway/Z2TwoTwin.lean).  For edge 0 this is
  equivalent to the vertex form `Twin0` ({0, u} ~ {0, u'} and {0, u} ~ {1, u} for every point u
  of edges 1..6; `twin0_iff_K2`).  Formalization notes: docs/hz2_paths/12_theoremP_lean.md.

  Notation: the points of edge 0 are p = 0 and p' = 1; W is the set of the 60 far vertices that
  avoid edge 0 (indices 24..83); Φ(v) = {z : {0, z} ~ v}; T is the triangle of edges {1, 2, 3}
  (points 2..7).

  * `twin0_of_K2`, `K2_of_twin0`: quotient form ⟺ vertex form at edge 0.
  * `nb0`, `nb1` (fact 3.2 and `Twin0`): the only far neighbours of {0, x} through 0 and 1 are
    {0, x'} and {1, x}.
  * `c2` (Step 2; λ = 1, μ = 2 through `sq_eq`): for far vertices j1, j2 through 0, the number
    of common neighbours in W is kEntry - 2 [j1 = j2] - [j2 = {0, x1'}].
  * `c3` (Step 3; fact 3.2): for j = {0, x} and a point a, the number of neighbours of j in W
    through a is 2 - [a ∈ {0, x'}] - [a ∈ {1, x}] - [a ∈ j] - [a' ∈ j].
  * `kk X v` = k(v) = |base Φ(v) ∩ T| = #{z ∈ 2..7 : {0, z} ~ v}.  `kk_le` (|Φ(v)| = 2,
    Step 1).  `step4` (Step 4, the only use of k = 14, through `Z2TwoTwin.sB_oneG` and
    `Z2TwoTwin.sB_zero_K2`): k(v) + k(tv) + e_T(v) = 3 for v ∈ W.
  * Step 6: `sum_pairs` (Σ_{v ∈ W} [k(v) = 2] = 12, from `sum_kk2` = 84 and `sum_kk` = 60),
    `sum_km` (Σ_{v ∈ W} k(v) m(v) = 24), `sum27` (27 orbits of W outside E3).  `fo_sum`: S = 63.
  * Step 7: `fo_even`, every orbit term f(o) is even (`par_data`: kernel check over the 60
    vertices of W and the values of (k(v), k(tv)) that `kk_le` and `step4` allow).
  * `no_twin_edge0`, `noTwinEdge0`, `noTwin0`: Theorem P for edge 0.  `noTwinEdge`: for every
    edge, by the relabelling `swapE i` (edges 0 and i exchanged) and `Z2Block.relabel`.
    `noTwin'`, `noTwoTwin'` re-derive `Z2NoTwin.noTwin` and `Z2TwoTwin.noTwoTwin`.
  * `noInvolution_iff_q0`: hZ2 iff no flip84-invariant Conway residual has all seven edges
    non-twin (case q0).

  Status: every theorem below is PROVED (choice-free); its docstring records the exact axiom
  set printed by the `#print axioms` lines at the end of the file.  Theorem P excludes a
  residual whose quotient graph K of kind-2 edge-pairs has a vertex of degree 6 (cases q1, q2 of
  docs/hz2_paths/10_twin_count.md).  It does not exclude residuals without a twin edge
  (case q0), it does not refute any even-quotient CNF (`kc_*.cnf`), and it does not prove hZ2.
-/
import Conway.Z2TwoTwin

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_le sumFin_eq_zero_of
  sumFin_mul_sum)

namespace Z2NoTwinEdge
open Z2Block Z2Quotient Z2NoTwin Z2TwoTwin

/-! ## Data on the 84 far vertices -/

/-- `pin a y` = 1 iff the point a lies in the far vertex y. -/
def pin (a : Nat) (y : Fin 84) : Nat := ind a (nePair y)

/-- W: the far vertices avoiding edge 0 (indices 24..83). -/
def inW (y : Fin 84) : Nat := if 24 ≤ y.val then 1 else 0

/-- The six far vertices {0, z}, z ∈ 2..7 (indices 0..5). -/
def tA (y : Fin 84) : Nat := if y.val < 6 then 1 else 0

/-- m(v): the number of even points 2, 4, 6 of T in v. -/
def mm (v : Fin 84) : Nat := pin 2 v + pin 4 v + pin 6 v

/-- e_T(v) = |base(v) ∩ T|, read off the edge-pairs {0,1}, {0,2}, {0,3}. -/
def eT (v : Fin 84) : Nat :=
  (if meetB 0 (bs (orb v)) = true then 1 else 0) + (if meetB 1 (bs (orb v)) = true then 1 else 0) +
    (if meetB 2 (bs (orb v)) = true then 1 else 0)

/-- [o ∉ E3] for the orbit of v; E3 = the orbits 12, 14, 22 of {2,4}, {2,6}, {4,6}. -/
def ne3 (v : Fin 84) : Nat :=
  if (orb v).val = 12 ∨ (orb v).val = 14 ∨ (orb v).val = 22 then 0 else 1

/-- The contribution [k = 2] + k m of one vertex. -/
def gv (k m : Nat) : Nat := (if k = 2 then 1 else 0) + k * m

/-- Common W-neighbours of {0, x} and {0, x2} (value forced by `c2`). -/
def D2 (j j' : Fin 84) : Nat :=
  kEntry (nePair j) (nePair j') - 2 * (if j = j' then 1 else 0) - (if j' = twinPair j then 1 else 0)

/-- W-neighbours of {0, x} through the point a (value forced by `c3`). -/
def C3 (j : Fin 84) (a : Nat) : Nat :=
  2 - pin a (twinPair j) - pin a (flip84 (twinPair j)) - pin a j - pin (twin14 a) j

/-! ## Kernel checks -/

/-- Every far vertex contains 0, contains 1, or lies in W, and only one of these.
    PROVED (choice-free), axioms [propext]. -/
theorem part_data : ∀ k : Fin 84, pin 0 k + pin 1 k + inW k = 1 := by decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem inW_flip : ∀ k : Fin 84, inW (flip84 k) = inW k := by decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem tA_le : ∀ k : Fin 84, tA k ≤ pin 0 k := by decide +kernel

/-- For j = {0, x}: twinPair j = {0, x'}, flip84 (twinPair j) = {1, x}.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tw_data : ∀ j : Fin 84, pin 0 j = 1 →
    pin 1 j = 0 ∧ pin 0 (twinPair j) = 1 ∧ twinPair (twinPair j) = j ∧ twinPair j ≠ j ∧
      pin 1 (flip84 (twinPair j)) = 1 := by decide +kernel

/-- Each far vertex through 0 is a representative over an edge-pair through edge 0, and the
    other representative is its twin pair.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem k2_data : ∀ j : Fin 84, pin 0 j = 1 → inB 0 (bs (orb j)) = true ∧
    ((rep (lo (bs (orb j))) = j ∧ rep (hi (bs (orb j))) = twinPair j) ∨
      (rep (hi (bs (orb j))) = j ∧ rep (lo (bs (orb j))) = twinPair j)) := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem w_data : ∀ v : Fin 84, inW v = 1 → inB 0 (bs (orb v)) = false := by decide +kernel

/-- The far vertices {0, z}, {1, z}, z ∈ 2..7, are the 12 vertices over {0,1}, {0,2}, {0,3}.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem w3_data : ∀ k : Fin 84, tA k + tA (flip84 k) =
    ((if orb k = lo 0 then 1 else 0) + (if orb k = hi 0 then 1 else 0)) +
      ((if orb k = lo 1 then 1 else 0) + (if orb k = hi 1 then 1 else 0)) +
      ((if orb k = lo 2 then 1 else 0) + (if orb k = hi 2 then 1 else 0)) := by decide +kernel

/-- Step 7 as a finite check: for v ∈ W and admissible a = k(v), b = k(tv), the orbit term
    [o ∉ E3] + [a = 2] + a m(v) + [b = 2] + b m(tv) is even.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem par_data : ∀ v : Fin 84, inW v = 1 → ∀ a b : Fin 3, a.val + b.val + eT v = 3 →
    (ne3 v + gv a.val (mm v) + gv b.val (mm (flip84 v))) % 2 = 0 := by decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem sum27 : sumFin (fun o : Fin 42 => inW (rep o) * ne3 (rep o)) = 27 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum84_data :
    sumFin (fun j : Fin 84 => sumFin (fun j' : Fin 84 =>
      if j.val < 6 then (if j'.val < 6 then D2 j j' else 0) else 0)) = 84 := by decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem sum60_data : sumFin (fun j : Fin 84 => if j.val < 6 then 10 else 0) = 60 := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem d10_data : ∀ j : Fin 84, j.val < 6 → D2 j j = 10 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum8_data : ∀ a : Fin 14, (a.val = 2 ∨ a.val = 4 ∨ a.val = 6) →
    sumFin (fun j : Fin 84 => if j.val < 6 then C3 j a.val else 0) = 8 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sub_data : ∀ j : Fin 84, j.val < 6 → ∀ a : Fin 14,
    pin a.val (twinPair j) + pin a.val (flip84 (twinPair j)) + pin a.val j +
      pin (twin14 a.val) j ≤ 2 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem k2rep_data : ∀ c : Fin 21, inB 0 c = true →
    pin 0 (rep (lo c)) = 1 ∧ twinPair (rep (lo c)) = rep (hi c) := by decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem tA_pin : ∀ j : Fin 84, j.val < 6 → pin 0 j = 1 := by decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem inW01 : ∀ v : Fin 84, inW v = 0 ∨ inW v = 1 := by decide +kernel

/-! ## Sum helpers -/

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem single_of_sum {n : Nat} {f : Fin n → Nat} (hs : sumFin f = 1) {k0 : Fin n}
    (h0 : f k0 = 1) (k : Fin n) : f k = if k = k0 then 1 else 0 := by
  if h : k = k0 then
    rw [if_pos h, h, h0]
  else
    rw [if_neg h]
    have := two_le_sum f k k0 h
    omega

/-- PROVED (choice-free), no axioms. -/
theorem ind_mul (P : Prop) [Decidable P] (n : Nat) :
    (if P then 1 else 0) * n = if P then n else 0 := by
  if h : P then rw [if_pos h, if_pos h, Nat.one_mul] else rw [if_neg h, if_neg h, Nat.zero_mul]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_ind (a : Fin 84) (g : Fin 84 → Nat) :
    sumFin (fun k => (if k = a then 1 else 0) * g k) = g a :=
  (sumFin_congr (fun k => ind_mul (k = a) (g k))).trans (sumFin_eq_single a g)

/-- PROVED (choice-free), no axioms. -/
theorem ite_symm (a b : Fin 84) : (if a = b then 1 else 0) = (if b = a then 1 else 0) :=
  ite_iff ⟨fun e => e.symm, fun e => e.symm⟩ 1 0

/-- PROVED (choice-free), no axioms. -/
theorem tA_mul (j : Fin 84) (n : Nat) : tA j * n = if j.val < 6 then n else 0 := by
  unfold tA
  if h : j.val < 6 then rw [if_pos h, if_pos h, Nat.one_mul]
  else rw [if_neg h, if_neg h, Nat.zero_mul]

/-- PROVED (choice-free), no axioms. -/
theorem b01 (b : Bool) : (if b = true then 0 else 1) + (if b = true then 1 else 0) = 1 := by
  cases b <;> rfl

/-- Every far vertex contains 0, contains 1, or lies in W.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem split3 (f : Fin 84 → Nat) :
    sumFin f = sumFin (fun k => pin 0 k * f k) + sumFin (fun k => pin 1 k * f k) +
      sumFin (fun k => inW k * f k) := by
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_congr
  intro k
  rw [← Nat.add_mul, ← Nat.add_mul, part_data k, Nat.one_mul]

/-! ## Vertex-level twin facts at edge 0 -/

section vertex
variable {X : Matrix 84 84}

/-- Edge 0 is twin at the vertex level: every far vertex y = {0, u} is adjacent to {0, u'} and
    to {1, u}. -/
def Twin0 (X : Matrix 84 84) : Prop := ∀ j : Fin 84, pin 0 j = 1 → PairAt X j (twinPair j)

/-- The quotient form (all edge-pairs through edge 0 of kind 2) gives the vertex form.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twin0_of_K2 (hC : FlipConway X) (hK : ∀ c, inB 0 c = true → K2 X c) : Twin0 X := by
  intro j hj
  obtain ⟨hin, hcase⟩ := k2_data j hj
  have hk : Q X (lo (bs (orb j))) (hi (bs (orb j))) = 2 := hK _ hin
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

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem K2_of_twin0 (hT : Twin0 X) (c : Fin 21) (hc : inB 0 c = true) : K2 X c := by
  obtain ⟨h1, h2⟩ := k2rep_data c hc
  have p := hT (rep (lo c)) h1
  rw [h2] at p
  have p1 := p.1
  have p2 := p.2
  show X (rep (lo c)) (rep (hi c)) + X (rep (lo c)) (flip84 (rep (hi c))) = 2
  omega

/-- The vertex form and the quotient form of "edge 0 is twin" agree.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twin0_iff_K2 (hC : FlipConway X) : Twin0 X ↔ ∀ c, inB 0 c = true → K2 X c :=
  ⟨fun hT => K2_of_twin0 hT, twin0_of_K2 hC⟩

/-- Fact 3.2 (`incidence`) with the point indicator `pin`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem inc (hX : ConwayAdj (block_A X)) (b : Fin 14) (y : Fin 84) :
    sumFin (fun z => pin b.val z * X y z) + pin b.val y + pin (tw14 b).val y = 2 := by
  have h := incidence hX b y
  have e : sumFin (fun z => B_val b z * X y z) = sumFin (fun z => pin b.val z * X y z) :=
    sumFin_congr (fun z => congrArg (· * X y z) (B_val_eq b z))
  rw [e, B_val_eq, B_val_eq] at h
  exact h

/-- The only far neighbour of j = {0, x} through the point 0 is {0, x'}.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem nb0 (hC : FlipConway X) (hT : Twin0 X) {j : Fin 84} (hj : pin 0 j = 1) (k : Fin 84) :
    pin 0 k * X j k = if k = twinPair j then 1 else 0 := by
  have h : sumFin (fun z => pin 0 z * X j z) + pin 0 j + pin 1 j = 2 := inc hC.1 0 j
  have d := tw_data j hj
  rw [hj, d.1] at h
  have hs : sumFin (fun z => pin 0 z * X j z) = 1 := by omega
  exact single_of_sum (f := fun z => pin 0 z * X j z) hs
    (show pin 0 (twinPair j) * X j (twinPair j) = 1 by rw [d.2.1, (hT j hj).1]) k

/-- The only far neighbour of j = {0, x} through the point 1 is {1, x}.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem nb1 (hC : FlipConway X) (hT : Twin0 X) {j : Fin 84} (hj : pin 0 j = 1) (k : Fin 84) :
    pin 1 k * X j k = if k = flip84 (twinPair j) then 1 else 0 := by
  have h : sumFin (fun z => pin 1 z * X j z) + pin 1 j + pin 0 j = 2 := inc hC.1 1 j
  have d := tw_data j hj
  rw [hj, d.1] at h
  have hs : sumFin (fun z => pin 1 z * X j z) = 1 := by omega
  exact single_of_sum (f := fun z => pin 1 z * X j z) hs
    (show pin 1 (flip84 (twinPair j)) * X j (flip84 (twinPair j)) = 1 by
      rw [d.2.2.2.2, (hT j hj).2]) k

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_nb0 (hC : FlipConway X) (hT : Twin0 X) {j : Fin 84} (hj : pin 0 j = 1)
    (g : Fin 84 → Nat) : sumFin (fun k => pin 0 k * (X j k * g k)) = g (twinPair j) := by
  have e : ∀ k, pin 0 k * (X j k * g k) = (if k = twinPair j then 1 else 0) * g k := by
    intro k
    rw [← Nat.mul_assoc, nb0 hC hT hj k]
  rw [sumFin_congr e]
  exact sum_ind _ g

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_nb1 (hC : FlipConway X) (hT : Twin0 X) {j : Fin 84} (hj : pin 0 j = 1)
    (g : Fin 84 → Nat) : sumFin (fun k => pin 1 k * (X j k * g k)) = g (flip84 (twinPair j)) := by
  have e : ∀ k, pin 1 k * (X j k * g k) = (if k = flip84 (twinPair j) then 1 else 0) * g k := by
    intro k
    rw [← Nat.mul_assoc, nb1 hC hT hj k]
  rw [sumFin_congr e]
  exact sum_ind _ g

/-- Step 2 (λ = 1, μ = 2): common neighbours in W of two far vertices through 0.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem c2 (hC : FlipConway X) (hT : Twin0 X) {j1 j2 : Fin 84} (h1 : pin 0 j1 = 1)
    (h2 : pin 0 j2 = 1) :
    sumFin (fun k => inW k * (X j1 k * X k j2)) + 2 * (if j1 = j2 then 1 else 0) +
      (if j2 = twinPair j1 then 1 else 0) = kEntry (nePair j1) (nePair j2) := by
  have hq := sq_eq hC.1 j1 j2
  rw [K_val_eq, split3, sum_nb0 hC hT h1 _, sum_nb1 hC hT h1 _] at hq
  have d1 := tw_data j1 h1
  have d2 := tw_data j2 h2
  have b0 : X (twinPair j1) j2 = if j1 = j2 then 1 else 0 := by
    have e := nb0 hC hT d1.2.1 j2
    rw [h2, Nat.one_mul, d1.2.2.1] at e
    rw [e, ite_symm]
  have b1 : X (flip84 (twinPair j1)) j2 = if j1 = j2 then 1 else 0 := by
    have e := nb1 hC hT h2 (flip84 (twinPair j1))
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
    have e := nb0 hC hT h1 j2
    rwa [h2, Nat.one_mul] at e
  rw [b0, b1, b2] at hq
  omega

/-- Step 3 (fact 3.2): for j = {0, x} and a point a, the W-neighbours of j through a.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem c3 (hC : FlipConway X) (hT : Twin0 X) {j : Fin 84} (hj : pin 0 j = 1) (a : Fin 14) :
    sumFin (fun k => inW k * (pin a.val k * X k j)) + pin a.val (twinPair j) +
      pin a.val (flip84 (twinPair j)) + pin a.val j + pin (twin14 a.val) j = 2 := by
  have h := inc hC.1 a j
  rw [split3] at h
  have e0 : sumFin (fun k => pin 0 k * (pin a.val k * X j k)) = pin a.val (twinPair j) := by
    have e : ∀ k, pin 0 k * (pin a.val k * X j k) = pin 0 k * (X j k * pin a.val k) :=
      fun k => by rw [Nat.mul_comm (pin a.val k)]
    rw [sumFin_congr e]
    exact sum_nb0 hC hT hj (fun k => pin a.val k)
  have e1 : sumFin (fun k => pin 1 k * (pin a.val k * X j k)) =
      pin a.val (flip84 (twinPair j)) := by
    have e : ∀ k, pin 1 k * (pin a.val k * X j k) = pin 1 k * (X j k * pin a.val k) :=
      fun k => by rw [Nat.mul_comm (pin a.val k)]
    rw [sumFin_congr e]
    exact sum_nb1 hC hT hj (fun k => pin a.val k)
  have ew : sumFin (fun k => inW k * (pin a.val k * X j k)) =
      sumFin (fun k => inW k * (pin a.val k * X k j)) :=
    sumFin_congr (fun k => by rw [X_symm hC.1 j k])
  rw [e0, e1, ew] at h
  have ht : pin (tw14 a).val j = pin (twin14 a.val) j := rfl
  omega

/-! ## k(v) = |base Φ(v) ∩ T| and Step 4 -/

/-- k(v): the number of z ∈ 2..7 with {0, z} ~ v. -/
def kk (X : Matrix 84 84) (v : Fin 84) : Nat := sumFin (fun j => tA j * X v j)

/-- |Φ(v)| = 2 (Step 1), so k(v) ≤ 2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kk_le (hC : FlipConway X) {v : Fin 84} (hv : inW v = 1) : kk X v ≤ 2 := by
  have h : sumFin (fun z => pin 0 z * X v z) + pin 0 v + pin 1 v = 2 := inc hC.1 0 v
  have hp := part_data v
  have hle : kk X v ≤ sumFin (fun z => pin 0 z * X v z) :=
    sumFin_le (fun z => Nat.mul_le_mul_right _ (tA_le z))
  omega

/-- k(tv) counts Ψ(v) ∩ T (Step 1: Ψ(v) = tΦ(tv)).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kk_flip (hC : FlipConway X) (v : Fin 84) :
    kk X (flip84 v) = sumFin (fun k => tA (flip84 k) * X v k) := by
  unfold kk
  have e : ∀ k, tA k * X (flip84 v) k = tA (flip84 (flip84 k)) * X v (flip84 k) := by
    intro k
    rw [flip84_invol, ← hC.2 v (flip84 k), flip84_invol]
  exact (sumFin_congr e).trans (sumFin_comp_eq flip84
    (fun a b h => by rw [← flip84_invol a, h, flip84_invol])
    (fun y => ⟨flip84 y, flip84_invol y⟩) (fun k => tA (flip84 k) * X v k))

/-- Q read from any vertex of the orbit.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Q_orb' (hC : FlipConway X) (v : Fin 84) (o' : Fin 42) :
    Q X (orb v) o' = X v (rep o') + X v (flip84 (rep o')) := by
  unfold Q
  rcases rep_orb v with h | h
  · rw [h]
  · have e2 : X (flip84 v) (rep o') = X v (flip84 (rep o')) := by
      rw [← hC.2 v (flip84 (rep o')), flip84_invol]
    rw [h, e2, hC.2 v (rep o'), Nat.add_comm]

/-- Q as a weighted sum over the far vertices.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Q_orb (hC : FlipConway X) (v : Fin 84) (o' : Fin 42) :
    Q X (orb v) o' = sumFin (fun k => (if orb k = o' then 1 else 0) * X v k) := by
  rw [sum84_orbits]
  have e : ∀ o : Fin 42, (if orb (rep o) = o' then 1 else 0) * X v (rep o) +
      (if orb (flip84 (rep o)) = o' then 1 else 0) * X v (flip84 (rep o)) =
      if o = o' then X v (rep o) + X v (flip84 (rep o)) else 0 := by
    intro o
    rw [Z2Quotient.orb_flip, orb_rep]
    if h : o = o' then rw [if_pos h, if_pos h, Nat.one_mul, Nat.one_mul]
    else rw [if_neg h, if_neg h, Nat.zero_mul, Nat.zero_mul]
  have hs : sumFin (fun o => if o = o' then X v (rep o) + X v (flip84 (rep o)) else 0) =
      X v (rep o') + X v (flip84 (rep o')) :=
    sumFin_eq_single o' (fun o => X v (rep o) + X v (flip84 (rep o)))
  rw [sumFin_congr e, hs]
  exact Q_orb' hC v o'

/-- The two entries of u towards the orbit of w.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Q_pair (hC : FlipConway X) (u w : Fin 84) :
    X u w + X u (flip84 w) = Q X (orb u) (orb w) := by
  rw [Q_orb' hC u (orb w)]
  rcases rep_orb w with h | h
  · rw [h]
  · rw [h, flip84_invol, Nat.add_comm]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_orb (hC : FlipConway X) (v : Fin 84) (c : Fin 21) :
    sB X (orb v) c = sumFin (fun k =>
      ((if orb k = lo c then 1 else 0) + (if orb k = hi c then 1 else 0)) * X v k) := by
  unfold sB
  rw [Q_orb hC v, Q_orb hC v, ← sumFin_add]
  exact sumFin_congr (fun k => (Nat.add_mul _ _ _).symm)

/-- `sB_oneG` and `sB_zero_K2` at an edge-pair c through edge 0 (k = 14 enters here).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sB_val (hC : FlipConway X) (hK : ∀ c, inB 0 c = true → K2 X c) {v : Fin 84}
    (hv : inW v = 1) {c : Fin 21} (hc : inB 0 c = true) (he : e1 c = 0) :
    sB X (orb v) c = if meetB c (bs (orb v)) = true then 0 else 1 := by
  have hw := w_data v hv
  have hne : c ≠ bs (orb v) := fun e => by
    rw [e, hw] at hc
    exact Bool.noConfusion hc
  cases hm : meetB c (bs (orb v))
  · rw [if_neg ff]
    exact sB_oneG hC (by rw [he]; exact hK) hm
  · rw [if_pos rfl]
    exact sB_zero_K2 hC (hK c hc) hne (by rw [meet_symm]; exact hm)

/-- Step 4: k(v) + k(tv) + e_T(v) = 3 for v ∈ W.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem step4 (hC : FlipConway X) (hK : ∀ c, inB 0 c = true → K2 X c) {v : Fin 84}
    (hv : inW v = 1) : kk X v + kk X (flip84 v) + eT v = 3 := by
  have hs : kk X v + kk X (flip84 v) = sB X (orb v) 0 + sB X (orb v) 1 + sB X (orb v) 2 := by
    rw [kk_flip hC v, sB_orb hC v, sB_orb hC v, sB_orb hC v]
    unfold kk
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr
    intro k
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, w3_data k]
  have s0 := sB_val hC hK hv (c := 0) (by decide) (by decide)
  have s1 := sB_val hC hK hv (c := 1) (by decide) (by decide)
  have s2 := sB_val hC hK hv (c := 2) (by decide) (by decide)
  have b0 := b01 (meetB 0 (bs (orb v)))
  have b1 := b01 (meetB 1 (bs (orb v)))
  have b2 := b01 (meetB 2 (bs (orb v)))
  unfold eT
  omega

end vertex

/-! ## Step 6: the counts -/

section count
variable {X : Matrix 84 84}

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem rearr (a b c d e : Nat) : a * (b * c * (d * e)) = b * d * (a * (c * e)) := by ac_rfl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem rearr2 (a b c d : Nat) : a * (b * c * d) = b * (a * (d * c)) := by ac_rfl

/-- {0, x} has 10 far neighbours in W.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem wnb10 (hC : FlipConway X) (hT : Twin0 X) {j : Fin 84} (hj : j.val < 6) :
    sumFin (fun v => inW v * X v j) = 10 := by
  have h0 := tA_pin j hj
  have h := c2 hC hT h0 h0
  have hd := d10_data j hj
  unfold D2 at hd
  have e : sumFin (fun k => inW k * (X j k * X k j)) = sumFin (fun v => inW v * X v j) :=
    sumFin_congr (fun k => by rw [X_symm hC.1 j k, mul_self_le_one (X_le_one hC.1 k j)])
  omega

/-- Σ_{v ∈ W} k(v) = 60.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kk (hC : FlipConway X) (hT : Twin0 X) : sumFin (fun v => inW v * kk X v) = 60 := by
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
      exact wnb10 hC hT hj
    else
      rw [if_neg hj, if_neg hj]
  rw [sumFin_congr e2]
  exact sum60_data

/-- Σ_{v ∈ W} k(v)² = 84 (Step 2 through `c2`).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kk2 (hC : FlipConway X) (hT : Twin0 X) :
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
        have h := c2 hC hT (tA_pin j hj) (tA_pin j' hj')
        unfold D2
        omega
      else
        simp only [if_pos hj, if_neg hj']
    else
      simp only [if_neg hj]
  rw [sumFin_congr e2]
  exact sum84_data

/-- Σ_{v ∈ W} k(v) [a ∈ v] = 8 for a = 2, 4, 6 (Step 3 through `c3`).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kma (hC : FlipConway X) (hT : Twin0 X) (a : Fin 14)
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
      have h := c3 hC hT (tA_pin j hj) a
      have hs := sub_data j hj a
      unfold C3
      omega
    else
      rw [if_neg hj, if_neg hj]
  rw [sumFin_congr e2]
  exact sum8_data a ha

/-- Step 6, second count: Σ_{v ∈ W} k(v) m(v) = 24.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_km (hC : FlipConway X) (hT : Twin0 X) :
    sumFin (fun v => inW v * (kk X v * mm v)) = 24 := by
  have e : ∀ v, inW v * (kk X v * mm v) = inW v * (kk X v * pin 2 v) +
      inW v * (kk X v * pin 4 v) + inW v * (kk X v * pin 6 v) := by
    intro v
    unfold mm
    simp only [Nat.mul_add]
  have h2 : sumFin (fun v => inW v * (kk X v * pin 2 v)) = 8 := sum_kma hC hT 2 (by decide)
  have h4 : sumFin (fun v => inW v * (kk X v * pin 4 v)) = 8 := sum_kma hC hT 4 (by decide)
  have h6 : sumFin (fun v => inW v * (kk X v * pin 6 v)) = 8 := sum_kma hC hT 6 (by decide)
  rw [sumFin_congr e, sumFin_add, sumFin_add, h2, h4, h6]

/-- Step 6, first count: Σ_{v ∈ W} [k(v) = 2] = 12.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_pairs (hC : FlipConway X) (hT : Twin0 X) :
    sumFin (fun v => inW v * (if kk X v = 2 then 1 else 0)) = 12 := by
  have e : ∀ v, inW v * (kk X v * kk X v) =
      inW v * kk X v + 2 * (inW v * (if kk X v = 2 then 1 else 0)) := by
    intro v
    rcases inW01 v with h | h
    · simp only [h, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
    · rw [h, Nat.one_mul, Nat.one_mul, Nat.one_mul]
      exact sq_of_le_two _ (kk_le hC h)
  have h1 := sum_kk2 hC hT
  rw [sumFin_congr e, sumFin_add, sum_kk hC hT, sumFin_mul_left] at h1
  omega

end count

/-! ## Step 7 and the contradiction -/

section final
variable {X : Matrix 84 84}

/-- The orbit term f(o) = [o ∉ E3] + Σ_{u ∈ o} ([k(u) = 2] + k(u) m(u)) on the orbits of W. -/
def fo (X : Matrix 84 84) (o : Fin 42) : Nat :=
  inW (rep o) * (ne3 (rep o) + gv (kk X (rep o)) (mm (rep o)) +
    gv (kk X (flip84 (rep o))) (mm (flip84 (rep o))))

/-- Step 7: every orbit term is even.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fo_even (hC : FlipConway X) (hK : ∀ c, inB 0 c = true → K2 X c) (o : Fin 42) :
    fo X o % 2 = 0 := by
  unfold fo
  rcases inW01 (rep o) with h | h
  · simp only [h, Nat.zero_mul, Nat.zero_mod]
  · rw [h, Nat.one_mul]
    have hw' : inW (flip84 (rep o)) = 1 := by rw [inW_flip]; exact h
    have a := kk_le hC h
    have b := kk_le hC hw'
    have s := step4 hC hK h
    exact par_data (rep o) h ⟨kk X (rep o), by omega⟩ ⟨kk X (flip84 (rep o)), by omega⟩ s

/-- Steps 5 and 6: S = 27 + 12 + 24 = 63.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fo_sum (hC : FlipConway X) (hK : ∀ c, inB 0 c = true → K2 X c) :
    sumFin (fun o => fo X o) = 63 := by
  have hT := twin0_of_K2 hC hK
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
  have a2 := sum_pairs hC hT
  have a3 := sum_km hC hT
  rw [h1, h2]
  omega

/-- Theorem P for edge 0: S is odd and even.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem no_twin_edge0 (hC : FlipConway X) (hK : ∀ c, inB 0 c = true → K2 X c) : False := by
  have hS := fo_sum hC hK
  have hE : sumFin (fun o => fo X o) = 2 * sumFin (fun o => fo X o / 2) := by
    rw [← sumFin_mul_left]
    exact sumFin_congr (fun o => by have := fo_even hC hK o; omega)
  omega

end final

/-- Theorem P (edge 0): no flip84-invariant Conway residual has every edge-pair through edge 0
    of kind 2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noTwinEdge0 :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ ∀ c : Fin 21, inB 0 c = true → K2 X c :=
  fun ⟨_, hC, hK⟩ => no_twin_edge0 hC hK

/-- Theorem P (edge 0), vertex form: no residual has {0, u} ~ {0, u'} and {0, u} ~ {1, u}
    for every point u of edges 1..6.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noTwin0 : ¬ ∃ X : Matrix 84 84, FlipConway X ∧ Twin0 X :=
  fun ⟨_, hC, hT⟩ => no_twin_edge0 hC (K2_of_twin0 hT)

/-- `Z2NoTwin.noTwin` again, as a corollary.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noTwin' : ¬ ∃ X : Matrix 84 84, FlipConway X ∧ Twin X :=
  fun ⟨_, hC, hT⟩ => no_twin_edge0 hC (fun c _ => by
    have h := Q_mate hT (lo c)
    rw [mt_lo] at h
    exact h)

/-- `Z2TwoTwin.noTwoTwin` again, as a corollary.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noTwoTwin' : ¬ ∃ X : Matrix 84 84, FlipConway X ∧ TwoTwin X :=
  fun ⟨_, hC, hT⟩ => no_twin_edge0 hC (fun c hc => hT c (by rw [hc, Bool.true_or]))

/-! ## Every edge, by relabelling -/

/-- The matching-preserving point permutation swapping the edges 0 and i. -/
def swapE (i : Fin 7) (a : Fin 14) : Fin 14 :=
  if a.val / 2 = 0 then ⟨2 * i.val + a.val % 2, by have := i.isLt; omega⟩
  else if a.val / 2 = i.val then ⟨a.val % 2, by omega⟩
  else a

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem swap_invol : ∀ i : Fin 7, ∀ a : Fin 14, swapE i (swapE i a) = a := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem swap_tw : ∀ i : Fin 7, ∀ a : Fin 14, swapE i (tw14 a) = tw14 (swapE i a) := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem swap_inj (i : Fin 7) (a b : Fin 14) (h : swapE i a = swapE i b) : a = b := by
  rw [← swap_invol i a, h, swap_invol]

/-- The images of the two orbits over an edge-pair through edge 0 are mates over an edge-pair
    through edge i.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem edge_data : ∀ i : Fin 7, ∀ c : Fin 21, inB 0 c = true →
    inB i (bs (orb (rhoP (swapE i) (rep (lo c))))) = true ∧
      orb (rhoP (swapE i) (rep (hi c))) = mt (orb (rhoP (swapE i) (rep (lo c)))) := by
  decide +kernel

/-- If edge i is quotient-twin in X, edge 0 is quotient-twin in the relabelled residual.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem K2_relabel {X : Matrix 84 84} (hC : FlipConway X) (i : Fin 7)
    (hK : ∀ c, inB i c = true → K2 X c) (c : Fin 21) (hc : inB 0 c = true) :
    K2 (pullX X (rhoP (swapE i))) c := by
  obtain ⟨h1, h2⟩ := edge_data i c hc
  show X (rhoP (swapE i) (rep (lo c))) (rhoP (swapE i) (rep (hi c))) +
    X (rhoP (swapE i) (rep (lo c))) (rhoP (swapE i) (flip84 (rep (hi c)))) = 2
  rw [rho_flip (swapE i) (swap_inj i) (swap_tw i), Q_pair hC, h2]
  exact kind2_of hC (hK _ h1)

/-- Theorem P: no flip84-invariant Conway residual has a matching edge whose six edge-pairs are
    all of kind 2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noTwinEdge :
    ¬ ∃ (X : Matrix 84 84) (i : Fin 7), FlipConway X ∧ ∀ c : Fin 21, inB i c = true → K2 X c :=
  fun ⟨X, i, hC, hK⟩ => no_twin_edge0
    (relabel (swapE i) (swap_inj i) (fun b => ⟨swapE i b, swap_invol i b⟩) (swap_tw i) X hC.1
      hC.2)
    (K2_relabel hC i hK)

/-- hZ2 (the body of `GrandClassification.NoInvolutionOneFixed`) holds iff no flip84-invariant
    Conway residual has all seven matching edges non-twin (case q0 of
    docs/hz2_paths/10_twin_count.md).  This is a reduction, not a proof of hZ2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_iff_q0 :
    (¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)) ↔
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧
      ∀ i : Fin 7, ¬ ∀ c : Fin 21, inB i c = true → K2 X c := by
  rw [noInvolution_iff_noFlipResidual]
  constructor
  · intro h ⟨X, hC, _⟩
    exact h ⟨X, hC⟩
  · intro h ⟨X, hX, hinv⟩
    exact h ⟨X, ⟨hX, hinv⟩, fun i hK => noTwinEdge ⟨X, i, ⟨hX, hinv⟩, hK⟩⟩

end Z2NoTwinEdge
end Matrix99

#print axioms Matrix99.Z2NoTwinEdge.part_data
#print axioms Matrix99.Z2NoTwinEdge.inW_flip
#print axioms Matrix99.Z2NoTwinEdge.tA_le
#print axioms Matrix99.Z2NoTwinEdge.tw_data
#print axioms Matrix99.Z2NoTwinEdge.k2_data
#print axioms Matrix99.Z2NoTwinEdge.w_data
#print axioms Matrix99.Z2NoTwinEdge.w3_data
#print axioms Matrix99.Z2NoTwinEdge.par_data
#print axioms Matrix99.Z2NoTwinEdge.sum27
#print axioms Matrix99.Z2NoTwinEdge.sum84_data
#print axioms Matrix99.Z2NoTwinEdge.sum60_data
#print axioms Matrix99.Z2NoTwinEdge.d10_data
#print axioms Matrix99.Z2NoTwinEdge.sum8_data
#print axioms Matrix99.Z2NoTwinEdge.sub_data
#print axioms Matrix99.Z2NoTwinEdge.k2rep_data
#print axioms Matrix99.Z2NoTwinEdge.tA_pin
#print axioms Matrix99.Z2NoTwinEdge.inW01
#print axioms Matrix99.Z2NoTwinEdge.single_of_sum
#print axioms Matrix99.Z2NoTwinEdge.ind_mul
#print axioms Matrix99.Z2NoTwinEdge.sum_ind
#print axioms Matrix99.Z2NoTwinEdge.ite_symm
#print axioms Matrix99.Z2NoTwinEdge.tA_mul
#print axioms Matrix99.Z2NoTwinEdge.b01
#print axioms Matrix99.Z2NoTwinEdge.split3
#print axioms Matrix99.Z2NoTwinEdge.twin0_of_K2
#print axioms Matrix99.Z2NoTwinEdge.K2_of_twin0
#print axioms Matrix99.Z2NoTwinEdge.twin0_iff_K2
#print axioms Matrix99.Z2NoTwinEdge.inc
#print axioms Matrix99.Z2NoTwinEdge.nb0
#print axioms Matrix99.Z2NoTwinEdge.nb1
#print axioms Matrix99.Z2NoTwinEdge.sum_nb0
#print axioms Matrix99.Z2NoTwinEdge.sum_nb1
#print axioms Matrix99.Z2NoTwinEdge.c2
#print axioms Matrix99.Z2NoTwinEdge.c3
#print axioms Matrix99.Z2NoTwinEdge.kk_le
#print axioms Matrix99.Z2NoTwinEdge.kk_flip
#print axioms Matrix99.Z2NoTwinEdge.Q_orb'
#print axioms Matrix99.Z2NoTwinEdge.Q_orb
#print axioms Matrix99.Z2NoTwinEdge.Q_pair
#print axioms Matrix99.Z2NoTwinEdge.sB_orb
#print axioms Matrix99.Z2NoTwinEdge.sB_val
#print axioms Matrix99.Z2NoTwinEdge.step4
#print axioms Matrix99.Z2NoTwinEdge.rearr
#print axioms Matrix99.Z2NoTwinEdge.rearr2
#print axioms Matrix99.Z2NoTwinEdge.wnb10
#print axioms Matrix99.Z2NoTwinEdge.sum_kk
#print axioms Matrix99.Z2NoTwinEdge.sum_kk2
#print axioms Matrix99.Z2NoTwinEdge.sum_kma
#print axioms Matrix99.Z2NoTwinEdge.sum_km
#print axioms Matrix99.Z2NoTwinEdge.sum_pairs
#print axioms Matrix99.Z2NoTwinEdge.fo_even
#print axioms Matrix99.Z2NoTwinEdge.fo_sum
#print axioms Matrix99.Z2NoTwinEdge.no_twin_edge0
#print axioms Matrix99.Z2NoTwinEdge.noTwinEdge0
#print axioms Matrix99.Z2NoTwinEdge.noTwin0
#print axioms Matrix99.Z2NoTwinEdge.noTwin'
#print axioms Matrix99.Z2NoTwinEdge.noTwoTwin'
#print axioms Matrix99.Z2NoTwinEdge.swap_invol
#print axioms Matrix99.Z2NoTwinEdge.swap_tw
#print axioms Matrix99.Z2NoTwinEdge.swap_inj
#print axioms Matrix99.Z2NoTwinEdge.edge_data
#print axioms Matrix99.Z2NoTwinEdge.K2_relabel
#print axioms Matrix99.Z2NoTwinEdge.noTwinEdge
#print axioms Matrix99.Z2NoTwinEdge.noInvolution_iff_q0
