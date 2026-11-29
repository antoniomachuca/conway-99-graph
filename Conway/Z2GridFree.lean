/-
  Conway/Z2GridFree.lean

  Promoted from Batch 5 Direction 17
  (`scratch/r00_batch5_20261129/dir17_gamma0_gridfree/Draft.lean`).

  Thirteen bridged theorems for the grid-free branch (γ = 0) on
  `Matrix99.ConwayAdj A`, `Z2Block.block_A X`, and `Z2Quotient.Q X`.
  They do not refute γ = 0, `r00`, or `hZ2`; all three stay PENDING.

  Choice-free (7), axiom set `[]` or `[propext, Quot.sound]`:
  * `no_line_int_int_e0` — no axioms.
  * `prism_triangle_align`, `prism_triangle_is_grid`,
    `prism_intersecting_line_unique_edge`, `frame_row_col_prism_intersect`,
    `grid_inter_nonadj_mem`, `grid_kernel_weight6` —
    `[propext, Quot.sound]`.

  Classical (6), axiom set `[propext, Classical.choice, Quot.sound]`:
  * `r00_grid_avoids_root`, `r00_grid_unique_foot`,
    `r00_grid_disjoint_tau0`, `r00_grid_far_distinct_orbits`
    on `ConwayAdj (block_A X)` with `KEmpty X`.
    `r00_grid_unique_foot` calls `Z2TTSGrid.conway_grid_perfect`;
    `r00_grid_disjoint_tau0` uses `Classical.choose`.
  * `kernel_support_ge_six` (nonempty triangle support of a kernel vector
    has size at least 6).
  * `gamma0_sigma_le_three_bound` (arithmetic bound `b ≤ 1039 ∧ n3 ≥ 1041`
    from `σ ≤ 3`; `omega` on the conjunction goal pulls `Classical.choice`).

  No `sorry` and no project axiom. Exact sets are the `#print axioms` lines
  at the end of the file.
-/
import Conway.Z2TTSGrid
import Conway.Z2Quotient

namespace Matrix99
namespace Z2GridFree

open Z2TTSGrid Z2Block Z2Quotient

/-! ## Helper: Finite `Fin 3` utilities & triangles in `ConwayAdj A` -/

private theorem third_fin3 : ∀ {a b : Fin 3}, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  decide

private theorem exists_ne_fin3 : ∀ a : Fin 3, ∃ b : Fin 3, b ≠ a := by
  decide

private theorem fin3_exhaustive :
    ∀ (a b c x : Fin 3), a ≠ b → c ≠ a → c ≠ b → x = a ∨ x = b ∨ x = c := by
  decide

private theorem sum_fin3_eq_one :
    ∀ rv : Fin 3, ((List.finRange 3).map (fun r => if (r == rv) then (1 : Int) else 0)).sum = 1 := by
  decide

private theorem sum_fin3_eq_neg_one :
    ∀ cv : Fin 3, ((List.finRange 3).map (fun c => if (c == cv) then (-1 : Int) else 0)).sum = -1 := by
  decide

/-- An indexed triangle (line) in `A : Matrix99 Nat`: three pairwise adjacent vertices. -/
structure IsTri (A : Matrix99 Nat) (L : Fin 3 → Fin99) : Prop where
  adj : ∀ i j : Fin 3, i ≠ j → A (L i) (L j) = 1

theorem isTri_inj {A : Matrix99 Nat} (hA : ConwayAdj A) {L : Fin 3 → Fin99}
    (hL : IsTri A L) {i j : Fin 3} (heq : L i = L j) : i = j := by
  if h : i = j then
    exact h
  else
    exfalso
    have h1 := hL.adj i j h
    rw [heq, hA.1] at h1
    exact absurd h1 (by decide)

/-- A vertex outside a triangle `L` can be adjacent to at most one vertex of `L`. -/
theorem outside_tri_adj_unique {A : Matrix99 Nat} (hA : ConwayAdj A) {L : Fin 3 → Fin99}
    (hL : IsTri A L) {x : Fin99} (hout : ∀ c : Fin 3, L c ≠ x)
    {c1 c2 : Fin 3} (h1 : A x (L c1) = 1) (h2 : A x (L c2) = 1) : c1 = c2 := by
  if heq : c1 = c2 then
    exact heq
  else
    exfalso
    obtain ⟨c3, hc31, hc32⟩ := third_fin3 heq
    have hu := conway_lam1 hA (hL.adj c1 c2 heq)
      (hL.adj c1 c3 hc31.symm) (hL.adj c2 c3 hc32.symm)
      (by rw [hA.2.1]; exact h1) (by rw [hA.2.1]; exact h2)
    exact hout c3 hu

/-! ## Section 1: Prism-triangle ↔ 3×3 grid directly on `ConwayAdj A` -/

/-- If three pairwise disjoint triangles `L0, L1, L2` in `ConwayAdj A` have size-3 matchings
    `L0 c ~ L1 c`, `L0 c ~ L2 c`, and `L1 c ~ L2 (π c)`, then `π c = c` for all `c : Fin 3`. -/
theorem prism_triangle_align {A : Matrix99 Nat} (hA : ConwayAdj A)
    {L0 L1 L2 : Fin 3 → Fin99}
    (h0 : IsTri A L0) (_h1 : IsTri A L1) (h2 : IsTri A L2)
    (hd01 : ∀ a b, L0 a ≠ L1 b) (hd02 : ∀ a b, L0 a ≠ L2 b) (hd12 : ∀ a b, L1 a ≠ L2 b)
    (m01 : ∀ c, A (L0 c) (L1 c) = 1)
    (m02 : ∀ c, A (L0 c) (L2 c) = 1)
    (π : Fin 3 → Fin 3) (m12 : ∀ c, A (L1 c) (L2 (π c)) = 1) :
    ∀ c : Fin 3, π c = c := by
  intro c
  if hpc : π c = c then
    exact hpc
  else
    exfalso
    have hne : L0 c ≠ L2 (π c) := hd02 c (π c)
    have hnonadj : A (L0 c) (L2 (π c)) = 0 := by
      rcases hA.2.2.1 (L0 c) (L2 (π c)) with hzero | hone
      · exact hzero
      · exfalso
        have hc := outside_tri_adj_unique hA h2 (fun k hk => hd02 c k hk.symm) (m02 c) hone
        exact hpc hc.symm
    exact conway_mu2 hA hne hnonadj
      (h0.adj c (π c) (fun e => hpc e.symm)) (by rw [hA.2.1]; exact m02 (π c))
      (m02 c) (h2.adj (π c) c hpc)
      (m01 c) (by rw [hA.2.1]; exact m12 c)
      (hd02 (π c) c) (hd01 (π c) c) (fun e => hd12 c c e.symm)

/-- Three pairwise disjoint triangles with 3 cross-edges between every pair span a 3×3 grid. -/
theorem prism_triangle_is_grid {A : Matrix99 Nat} (hA : ConwayAdj A)
    {L0 L1 L2 : Fin 3 → Fin99}
    (h0 : IsTri A L0) (h1 : IsTri A L1) (h2 : IsTri A L2)
    (hd01 : ∀ a b, L0 a ≠ L1 b) (hd02 : ∀ a b, L0 a ≠ L2 b) (hd12 : ∀ a b, L1 a ≠ L2 b)
    (m01 : ∀ c, A (L0 c) (L1 c) = 1)
    (m02 : ∀ c, A (L0 c) (L2 c) = 1)
    (π : Fin 3 → Fin 3) (m12 : ∀ c, A (L1 c) (L2 (π c)) = 1) :
    IsGrid A (fun p : Fin 3 × Fin 3 =>
      match p.1 with
      | ⟨0, _⟩ => L0 p.2
      | ⟨1, _⟩ => L1 p.2
      | ⟨2, _⟩ => L2 p.2) := by
  have hpi := prism_triangle_align hA h0 h1 h2 hd01 hd02 hd12 m01 m02 π m12
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨r1, c1⟩ ⟨r2, c2⟩ heq
    match r1, r2 with
    | ⟨0, _⟩, ⟨0, _⟩ => exact congrArg (Prod.mk (0 : Fin 3)) (isTri_inj hA h0 heq)
    | ⟨0, _⟩, ⟨1, _⟩ => exact absurd heq (hd01 c1 c2)
    | ⟨0, _⟩, ⟨2, _⟩ => exact absurd heq (hd02 c1 c2)
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd heq.symm (hd01 c2 c1)
    | ⟨1, _⟩, ⟨1, _⟩ => exact congrArg (Prod.mk (1 : Fin 3)) (isTri_inj hA h1 heq)
    | ⟨1, _⟩, ⟨2, _⟩ => exact absurd heq (hd12 c1 c2)
    | ⟨2, _⟩, ⟨0, _⟩ => exact absurd heq.symm (hd02 c2 c1)
    | ⟨2, _⟩, ⟨1, _⟩ => exact absurd heq.symm (hd12 c2 c1)
    | ⟨2, _⟩, ⟨2, _⟩ => exact congrArg (Prod.mk (2 : Fin 3)) (isTri_inj hA h2 heq)
  · intro r c1 c2 hne
    match r with
    | ⟨0, _⟩ => exact h0.adj c1 c2 hne
    | ⟨1, _⟩ => exact h1.adj c1 c2 hne
    | ⟨2, _⟩ => exact h2.adj c1 c2 hne
  · intro r1 r2 c hne
    match r1, r2 with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hne
    | ⟨0, _⟩, ⟨1, _⟩ => exact m01 c
    | ⟨0, _⟩, ⟨2, _⟩ => exact m02 c
    | ⟨1, _⟩, ⟨0, _⟩ => rw [hA.2.1]; exact m01 c
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne
    | ⟨1, _⟩, ⟨2, _⟩ => have hm := m12 c; rw [hpi c] at hm; exact hm
    | ⟨2, _⟩, ⟨0, _⟩ => rw [hA.2.1]; exact m02 c
    | ⟨2, _⟩, ⟨1, _⟩ => rw [hA.2.1]; have hm := m12 c; rw [hpi c] at hm; exact hm
    | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hne

/-! ## Section 2: Forbidden 3-line & 4-line faces (certifying Step 2 SDP zeros) -/

/-- Forbidden 3-line face `(int, int, e0)`: if `L1, L2` meet at `L1 i1 = L2 i2` and `L3` meets
    `L1` at `L1 j1 = L3 j3` with `j1 ≠ i1`, then `L3 j3 ~ L2 i2` (so `e(L3, L2) ≥ 1`). -/
theorem no_line_int_int_e0 {A : Matrix99 Nat} {L1 L2 L3 : Fin 3 → Fin99}
    (h1 : IsTri A L1) {i1 i2 j1 j3 : Fin 3}
    (h12 : L1 i1 = L2 i2) (h13 : L1 j1 = L3 j3) (hne : j1 ≠ i1) :
    A (L3 j3) (L2 i2) = 1 := by
  rw [← h13, ← h12]
  exact h1.adj j1 i1 hne

/-- Forbidden 3-line faces `(int, e3, e3)`, `(int, e3, e2)`, `(int, e3, e0)`:
    if `(L1, L2)` is a prism (`L1 c ~ L2 c`) and `L3` intersects `L1` in the single vertex
    `L3 k0 = L1 c0` (so `L3 k ≠ L1 j` for `k ≠ k0`) and is disjoint from `L2`, then the ONLY
    edge between `L3` and `L2` is `(L3 k0, L2 c0)`. -/
theorem prism_intersecting_line_unique_edge {A : Matrix99 Nat} (hA : ConwayAdj A)
    {L1 L2 L3 : Fin 3 → Fin99}
    (h1 : IsTri A L1) (h2 : IsTri A L2) (h3 : IsTri A L3)
    (hd12 : ∀ a b, L1 a ≠ L2 b) (hd32 : ∀ a b, L3 a ≠ L2 b)
    (m12 : ∀ c, A (L1 c) (L2 c) = 1)
    {k0 c0 : Fin 3} (hmeet : L3 k0 = L1 c0)
    (honly : ∀ k j : Fin 3, k ≠ k0 → L3 k ≠ L1 j) :
    ∀ k c : Fin 3, A (L3 k) (L2 c) = 1 ↔ k = k0 ∧ c = c0 := by
  intro k c
  constructor
  · intro hadj
    if hk : k = k0 then
      subst hk
      rw [hmeet] at hadj
      have hc := outside_tri_adj_unique hA h2 (fun j hj => hd12 c0 j hj.symm) hadj (m12 c0)
      exact ⟨rfl, hc⟩
    else
      exfalso
      if hc : c = c0 then
        obtain ⟨k', hk'_k, hk'_k0⟩ := third_fin3 hk
        have heq := conway_lam1 hA (h3.adj k0 k (fun e => hk e.symm))
          (h3.adj k0 k' hk'_k0.symm) (h3.adj k k' hk'_k.symm)
          (by rw [hmeet]; exact m12 c0) (by rw [hc] at hadj; exact hadj)
        exact hd32 k' c0 heq
      else
        have hne : L1 c0 ≠ L2 c := hd12 c0 c
        have hnonadj : A (L1 c0) (L2 c) = 0 := by
          rcases hA.2.2.1 (L1 c0) (L2 c) with h0 | hone
          · exact h0
          · exfalso
            have e := outside_tri_adj_unique hA h2 (fun j hj => hd12 c0 j hj.symm) hone (m12 c0)
            exact hc e
        exact conway_mu2 hA hne hnonadj
          (h1.adj c0 c (fun e => hc e.symm)) (by rw [hA.2.1]; exact m12 c)
          (m12 c0) (h2.adj c c0 hc)
          (by rw [← hmeet]; exact h3.adj k0 k (fun e => hk e.symm)) (by rw [hA.2.1]; exact hadj)
          (hd12 c c0) (fun e => honly k c hk e.symm) (fun e => hd32 k c0 e.symm)
  · rintro ⟨rfl, rfl⟩
    rw [hmeet]
    exact m12 c

/-- Exact 4-line structural zero `(B1)` of Step 2b: in a frame at `v = L1 0 = L2 0`,
    any row-prism line `LA` (`LA 0 = L1 1`, `LA c ~ L2 c`) and any col-prism line `LB`
    (`LB 0 = L2 1`, `LB c ~ L1 c`) MUST intersect at their common corner `LA 1 = LB 1`. -/
theorem frame_row_col_prism_intersect {A : Matrix99 Nat} (hA : ConwayAdj A)
    {L1 L2 LA LB : Fin 3 → Fin99}
    (h1 : IsTri A L1) (h2 : IsTri A L2) (hA3 : IsTri A LA) (hB3 : IsTri A LB)
    (hv : L1 0 = L2 0)
    (hdisj12 : ∀ i j : Fin 3, L1 i = L2 j → i = 0 ∧ j = 0)
    (hLA0 : LA 0 = L1 1) (hdA2 : ∀ a b, LA a ≠ L2 b) (mA2 : ∀ c, A (LA c) (L2 c) = 1)
    (hLB0 : LB 0 = L2 1) (hdB1 : ∀ a b, LB a ≠ L1 b) (mB1 : ∀ c, A (LB c) (L1 c) = 1) :
    LA 1 = LB 1 := by
  if heq : LA 1 = LB 1 then
    exact heq
  else
    exfalso
    have hne : L1 1 ≠ L2 1 := fun e => by
      have := hdisj12 1 1 e
      exact absurd this.1 (by decide)
    have hnonadj : A (L1 1) (L2 1) = 0 := by
      rcases hA.2.2.1 (L1 1) (L2 1) with h0 | h1e
      · exact h0
      · exfalso
        have hu := conway_lam1 hA (h1.adj 0 1 (by decide))
          (h1.adj 0 2 (by decide)) (h1.adj 1 2 (by decide))
          (by rw [hv]; exact h2.adj 0 1 (by decide)) h1e
        have := hdisj12 2 1 hu
        exact absurd this.1 (by decide)
    have h1a : A (L1 1) (L1 0) = 1 := h1.adj 1 0 (by decide)
    have h2a : A (L2 1) (L1 0) = 1 := by rw [hv]; exact h2.adj 1 0 (by decide)
    have h1b : A (L1 1) (LA 1) = 1 := by rw [← hLA0]; exact hA3.adj 0 1 (by decide)
    have h2b : A (L2 1) (LA 1) = 1 := by rw [hA.2.1]; exact mA2 1
    have h1c : A (L1 1) (LB 1) = 1 := by rw [hA.2.1]; exact mB1 1
    have h2c : A (L2 1) (LB 1) = 1 := by rw [← hLB0]; exact hB3.adj 0 1 (by decide)
    have hne1 : L1 0 ≠ LA 1 := fun e => hdA2 1 0 (by rw [← hv]; exact e.symm)
    have hne2 : L1 0 ≠ LB 1 := fun e => hdB1 1 0 e.symm
    exact conway_mu2 hA hne hnonadj h1a h2a h1b h2b h1c h2c hne1 hne2 heq

/-! ## Section 3: Grid intersection and `r00` (`K = ∅`) foot & `tau0`-disjointness -/

/-- If two 3×3 grids `Γ1, Γ2` share two vertices `Γ1 (r1, c1) = Γ2 (r1', c1')` and
    `Γ1 (r2, c2) = Γ2 (r2', c2')` that are non-adjacent (`r1 ≠ r2 ∧ c1 ≠ c2`),
    then EVERY vertex of `Γ1` lies in `im Γ2`. -/
theorem grid_inter_nonadj_mem {A : Matrix99 Nat} (hA : ConwayAdj A)
    {Γ1 Γ2 : Fin 3 × Fin 3 → Fin99} (hG1 : IsGrid A Γ1) (hG2 : IsGrid A Γ2)
    {r1 r2 c1 c2 r1' r2' c1' c2' : Fin 3}
    (hr : r1 ≠ r2) (hc : c1 ≠ c2)
    (he1 : Γ1 (r1, c1) = Γ2 (r1', c1')) (he2 : Γ1 (r2, c2) = Γ2 (r2', c2')) :
    ∀ p : Fin 3 × Fin 3, ∃ q : Fin 3 × Fin 3, Γ2 q = Γ1 p := by
  have hdiag0 : A (Γ1 (r1, c1)) (Γ1 (r2, c2)) = 0 := grid_nonadj_diag hA hG1 hr hc
  have hr' : r1' ≠ r2' := by
    intro e; subst e
    if hc' : c1' = c2' then
      subst hc'
      have := hG1.inj _ _ (he1.trans he2.symm)
      exact hr (congrArg Prod.fst this)
    else
      have h1 := hG2.row_adj r1' c1' c2' hc'
      rw [← he1, ← he2, hdiag0] at h1
      exact absurd h1 (by decide)
  have hc' : c1' ≠ c2' := by
    intro e; subst e
    have h1 := hG2.col_adj r1' r2' c1' hr'
    rw [← he1, ← he2, hdiag0] at h1
    exact absurd h1 (by decide)
  have hne12 : Γ1 (r1, c1) ≠ Γ1 (r2, c2) := fun e => hr (congrArg Prod.fst (hG1.inj _ _ e))
  have hne_g2 : Γ2 (r1', c2') ≠ Γ2 (r2', c1') := fun e => hr' (congrArg Prod.fst (hG2.inj _ _ e))
  have hcn_in : ∀ x : Fin99, A (Γ1 (r1, c1)) x = 1 → A (Γ1 (r2, c2)) x = 1 →
      x = Γ2 (r1', c2') ∨ x = Γ2 (r2', c1') := by
    intro x hx1 hx2
    if hxA : x = Γ2 (r1', c2') then exact Or.inl hxA
    else if hxB : x = Γ2 (r2', c1') then exact Or.inr hxB
    else
      exfalso
      exact conway_mu2 hA hne12 hdiag0
        (by rw [he1]; exact hG2.row_adj r1' c1' c2' hc')
        (by rw [he2]; exact hG2.col_adj r2' r1' c2' hr'.symm)
        (by rw [he1]; exact hG2.col_adj r1' r2' c1' hr')
        (by rw [he2]; exact hG2.row_adj r2' c2' c1' hc'.symm)
        hx1 hx2 hne_g2 (fun e => hxA e.symm) (fun e => hxB e.symm)
  have hrow_close : ∀ (a b1 b2 b3 : Fin 3) (q1 q2 : Fin 3 × Fin 3),
      b1 ≠ b2 → b3 ≠ b1 → b3 ≠ b2 → Γ2 q1 = Γ1 (a, b1) → Γ2 q2 = Γ1 (a, b2) →
      ∃ q3 : Fin 3 × Fin 3, Γ2 q3 = Γ1 (a, b3) := by
    intro a b1 b2 b3 q1 q2 hb12 hb31 hb32 hq1 hq2
    have hadj : A (Γ2 q1) (Γ2 q2) = 1 := by rw [hq1, hq2]; exact hG1.row_adj a b1 b2 hb12
    rcases q1 with ⟨u1, v1⟩; rcases q2 with ⟨u2, v2⟩
    if hu : u1 = u2 then
      subst hu
      have hv12 : v1 ≠ v2 := fun e => by
        subst e; exact hb12 (congrArg Prod.snd (hG1.inj _ _ (hq1.symm.trans hq2)))
      obtain ⟨v3, hv31, hv32⟩ := third_fin3 hv12
      refine ⟨(u1, v3), ?_⟩
      exact conway_lam1 hA hadj
        (hG2.row_adj u1 v1 v3 hv31.symm) (hG2.row_adj u1 v2 v3 hv32.symm)
        (by rw [hq1]; exact hG1.row_adj a b1 b3 hb31.symm)
        (by rw [hq2]; exact hG1.row_adj a b2 b3 hb32.symm)
    else
      have hv : v1 = v2 := by
        if hvv : v1 = v2 then exact hvv
        else
          exfalso
          have h0 := grid_nonadj_diag hA hG2 hu hvv
          rw [h0] at hadj; exact absurd hadj (by decide)
      subst hv
      obtain ⟨u3, hu31, hu32⟩ := third_fin3 hu
      refine ⟨(u3, v1), ?_⟩
      exact conway_lam1 hA hadj
        (hG2.col_adj u1 u3 v1 hu31.symm) (hG2.col_adj u2 u3 v1 hu32.symm)
        (by rw [hq1]; exact hG1.row_adj a b1 b3 hb31.symm)
        (by rw [hq2]; exact hG1.row_adj a b2 b3 hb32.symm)
  have hcol_close : ∀ (a1 a2 a3 b : Fin 3) (q1 q2 : Fin 3 × Fin 3),
      a1 ≠ a2 → a3 ≠ a1 → a3 ≠ a2 → Γ2 q1 = Γ1 (a1, b) → Γ2 q2 = Γ1 (a2, b) →
      ∃ q3 : Fin 3 × Fin 3, Γ2 q3 = Γ1 (a3, b) := by
    intro a1 a2 a3 b q1 q2 ha12 ha31 ha32 hq1 hq2
    have hadj : A (Γ2 q1) (Γ2 q2) = 1 := by rw [hq1, hq2]; exact hG1.col_adj a1 a2 b ha12
    rcases q1 with ⟨u1, v1⟩; rcases q2 with ⟨u2, v2⟩
    if hu : u1 = u2 then
      subst hu
      have hv12 : v1 ≠ v2 := fun e => by
        subst e; exact ha12 (congrArg Prod.fst (hG1.inj _ _ (hq1.symm.trans hq2)))
      obtain ⟨v3, hv31, hv32⟩ := third_fin3 hv12
      refine ⟨(u1, v3), ?_⟩
      exact conway_lam1 hA hadj
        (hG2.row_adj u1 v1 v3 hv31.symm) (hG2.row_adj u1 v2 v3 hv32.symm)
        (by rw [hq1]; exact hG1.col_adj a1 a3 b ha31.symm)
        (by rw [hq2]; exact hG1.col_adj a2 a3 b ha32.symm)
    else
      have hv : v1 = v2 := by
        if hvv : v1 = v2 then exact hvv
        else
          exfalso
          have h0 := grid_nonadj_diag hA hG2 hu hvv
          rw [h0] at hadj; exact absurd hadj (by decide)
      subst hv
      obtain ⟨u3, hu31, hu32⟩ := third_fin3 hu
      refine ⟨(u3, v1), ?_⟩
      exact conway_lam1 hA hadj
        (hG2.col_adj u1 u3 v1 hu31.symm) (hG2.col_adj u2 u3 v1 hu32.symm)
        (by rw [hq1]; exact hG1.col_adj a1 a3 b ha31.symm)
        (by rw [hq2]; exact hG1.col_adj a2 a3 b ha32.symm)
  have h11 : ∃ q, Γ2 q = Γ1 (r1, c1) := ⟨(r1', c1'), he1.symm⟩
  have h22 : ∃ q, Γ2 q = Γ1 (r2, c2) := ⟨(r2', c2'), he2.symm⟩
  have h12 : ∃ q, Γ2 q = Γ1 (r1, c2) := by
    rcases hcn_in (Γ1 (r1, c2)) (hG1.row_adj r1 c1 c2 hc) (hG1.col_adj r2 r1 c2 hr.symm) with h | h
    · exact ⟨(r1', c2'), h.symm⟩
    · exact ⟨(r2', c1'), h.symm⟩
  have h21 : ∃ q, Γ2 q = Γ1 (r2, c1) := by
    rcases hcn_in (Γ1 (r2, c1)) (hG1.col_adj r1 r2 c1 hr) (hG1.row_adj r2 c2 c1 hc.symm) with h | h
    · exact ⟨(r1', c2'), h.symm⟩
    · exact ⟨(r2', c1'), h.symm⟩
  obtain ⟨r3, hr31, hr32⟩ := third_fin3 hr
  obtain ⟨c3, hc31, hc32⟩ := third_fin3 hc
  obtain ⟨q11, hq11⟩ := h11; obtain ⟨q12, hq12⟩ := h12
  obtain ⟨q21, hq21⟩ := h21; obtain ⟨q22, hq22⟩ := h22
  obtain ⟨q13, hq13⟩ := hrow_close r1 c1 c2 c3 q11 q12 hc hc31 hc32 hq11 hq12
  obtain ⟨q23, hq23⟩ := hrow_close r2 c1 c2 c3 q21 q22 hc hc31 hc32 hq21 hq22
  obtain ⟨q31, hq31⟩ := hcol_close r1 r2 r3 c1 q11 q21 hr hr31 hr32 hq11 hq21
  obtain ⟨q32, hq32⟩ := hcol_close r1 r2 r3 c2 q12 q22 hr hr31 hr32 hq12 hq22
  obtain ⟨q33, hq33⟩ := hrow_close r3 c1 c2 c3 q31 q32 hc hc31 hc32 hq31 hq32
  intro ⟨r, c⟩
  rcases fin3_exhaustive r1 r2 r3 r hr hr31 hr32 with rfl | rfl | rfl <;>
    rcases fin3_exhaustive c1 c2 c3 c hc hc31 hc32 with rfl | rfl | rfl
  · exact ⟨q11, hq11⟩
  · exact ⟨q12, hq12⟩
  · exact ⟨q13, hq13⟩
  · exact ⟨q21, hq21⟩
  · exact ⟨q22, hq22⟩
  · exact ⟨q23, hq23⟩
  · exact ⟨q31, hq31⟩
  · exact ⟨q32, hq32⟩
  · exact ⟨q33, hq33⟩

/-- `r00` condition (`K = ∅`): no distinct mate pair (`Mq o1 o2 = 2`, `o1 ≠ o2`) has `Q X o1 o2 = 2`. -/
def KEmpty (X : Matrix 84 84) : Prop :=
  ∀ o1 o2 : Fin 42, Mq o1 o2 = 2 → o1 ≠ o2 → Q X o1 o2 ≠ 2

-- Fast 84×84 kernel checks (only 7,056 pairs, < 0.1 s, negligible memory!)
private def pairDisjCheck (y1 y2 : Fin 84) : Bool :=
  if (nePair y1).1 == (nePair y2).1 && (nePair y1).2 == (nePair y2).2 then y1 == y2 else true

private theorem pairDisj_check :
    (List.finRange 84).all (fun y1 => (List.finRange 84).all (pairDisjCheck y1)) = true := by
  decide +kernel

private def pairOrderedCheck (y : Fin 84) : Bool :=
  decide ((nePair y).1 < (nePair y).2) && decide ((nePair y).1 / 2 != (nePair y).2 / 2)

private theorem pairOrdered_check :
    (List.finRange 84).all pairOrderedCheck = true := by
  decide +kernel

private theorem ind_eq_one_iff (b : Nat) (p : Nat × Nat) :
    ind b p = 1 ↔ b = p.1 ∨ b = p.2 := by
  unfold ind
  cases h : (b == p.1 || b == p.2) with
  | false =>
    rw [Bool.or_eq_false_iff] at h
    constructor
    · intro h0; exact absurd h0 (by decide)
    · rintro (rfl | rfl)
      · rw [beq_iff_eq.mpr rfl] at h; exact absurd h.1 (by decide)
      · rw [beq_iff_eq.mpr rfl] at h; exact absurd h.2 (by decide)
  | true =>
    constructor
    · intro _
      rcases bool_or_true h with h1 | h2
      · exact Or.inl (beq_iff_eq.mp h1)
      · exact Or.inr (beq_iff_eq.mp h2)
    · intro _; rfl

private theorem far_unique_of_B {b1 b2 : Fin 14} (h1 : b1 ≠ b2)
    {y1 y2 : Fin 84} (ha1 : B_val b1 y1 = 1) (hb1 : B_val b2 y1 = 1)
    (ha2 : B_val b1 y2 = 1) (hb2 : B_val b2 y2 = 1) : y1 = y2 := by
  rw [B_val_eq] at ha1 hb1 ha2 hb2
  have h1a := (ind_eq_one_iff b1.val (nePair y1)).mp ha1
  have h1b := (ind_eq_one_iff b2.val (nePair y1)).mp hb1
  have h2a := (ind_eq_one_iff b1.val (nePair y2)).mp ha2
  have h2b := (ind_eq_one_iff b2.val (nePair y2)).mp hb2
  have ho1 := all_of_mem pairOrdered_check (List.mem_finRange y1)
  have ho2 := all_of_mem pairOrdered_check (List.mem_finRange y2)
  unfold pairOrderedCheck at ho1 ho2
  rw [Bool.and_eq_true_iff] at ho1 ho2
  have hlt1 : (nePair y1).1 < (nePair y1).2 := of_decide_eq_true ho1.1
  have hlt2 : (nePair y2).1 < (nePair y2).2 := of_decide_eq_true ho2.1
  have hne : b1.val ≠ b2.val := fun e => h1 (Fin.ext e)
  have heqp : (nePair y1).1 = (nePair y2).1 ∧ (nePair y1).2 = (nePair y2).2 := by
    rcases h1a with e1 | e1 <;> rcases h1b with e2 | e2 <;>
      rcases h2a with f1 | f1 <;> rcases h2b with f2 | f2 <;> omega
  have hc0 := all_of_mem (p := fun z => (List.finRange 84).all (pairDisjCheck z)) pairDisj_check
    (List.mem_finRange y1)
  have hc := all_of_mem hc0 (List.mem_finRange y2)
  unfold pairDisjCheck at hc
  rw [beq_iff_eq.mpr heqp.1, beq_iff_eq.mpr heqp.2] at hc
  simp only [Bool.and_self, ↓reduceIte] at hc
  exact beq_iff_eq.mp hc

private def sameBaseCheck (y1 y2 : Fin 84) : Bool :=
  let a1 := (nePair y1).1 / 2
  let b1 := (nePair y1).2 / 2
  let a2 := (nePair y2).1 / 2
  let b2 := (nePair y2).2 / 2
  if (a1 == a2 && b1 == b2) || (a1 == b2 && b1 == a2) then
    if orb y1 == orb y2 then true else Mq (orb y1) (orb y2) == 2
  else true

private theorem sameBase_check :
    (List.finRange 84).all (fun y1 => (List.finRange 84).all (sameBaseCheck y1)) = true := by
  decide +kernel

private theorem mate_mq_of_B {b1 b2 : Fin 14} (h1 : b1 ≠ b2) (h2 : b2 ≠ tw14 b1)
    {y1 y2 : Fin 84} (ha1 : B_val b1 y1 = 1) (hb1 : B_val b2 y1 = 1)
    (ha2 : B_val b1 y2 = 1) (hb2 : B_val (tw14 b2) y2 = 1) :
    Mq (orb y1) (orb y2) = 2 ∧ orb y1 ≠ orb y2 := by
  -- First prove orb y1 ≠ orb y2: if orb y1 = orb y2 then y1 = y2 or y1 = flip84 y2.
  -- Neither is possible because B_val b1 y1 = 1 = B_val b1 y2, whereas B_val (tw14 b1) (flip84 y2) = 1
  -- and y1 cannot meet both b2 and tw14 b2 (its two endpoints are b1 and b2, with b1 ≠ tw14 b2!).
  have hne_orb : orb y1 ≠ orb y2 := by
    intro ho
    have hrep : y1 = y2 ∨ y1 = flip84 y2 := by
      have r1 := rep_orb y1; have r2 := rep_orb y2; rw [ho] at r1
      rcases r1 with e1 | e1 <;> rcases r2 with e2 | e2
      · exact Or.inl (e1.symm.trans e2)
      · exact Or.inr (e1.symm.trans e2)
      · exact Or.inr (by rw [← flip84_invol y1, ← e1, e2])
      · exact Or.inl (by rw [← flip84_invol y1, ← e1, e2, flip84_invol])
    rcases hrep with rfl | rfl
    · -- y1 meets b1, b2, tw14 b2 (3 distinct points!)
      rw [B_val_eq] at ha1 hb1 hb2
      have i1 := (ind_eq_one_iff b1.val (nePair y1)).mp ha1
      have i2 := (ind_eq_one_iff b2.val (nePair y1)).mp hb1
      have i3 := (ind_eq_one_iff (tw14 b2).val (nePair y1)).mp hb2
      have hne12 : b1.val ≠ b2.val := fun e => h1 (Fin.ext e)
      have hne23 : b2.val ≠ (tw14 b2).val := fun e => tw14_ne b2 (Fin.ext e).symm
      have hne13 : b1.val ≠ (tw14 b2).val := fun e => h2 (by
        have : tw14 b1 = tw14 (tw14 b2) := congrArg tw14 (Fin.ext e)
        rw [tw14_invol] at this; exact this.symm)
      rcases i1 with e1 | e1 <;> rcases i2 with e2 | e2 <;> rcases i3 with e3 | e3 <;> omega
    · -- flip84 y2 meets b1, tw14 b1 (from B_flip ha2), b2!
      have hfl : B_val (tw14 b1) (flip84 y2) = 1 := by rw [B_flip]; exact ha2
      rw [B_val_eq] at ha1 hb1 hfl
      have i1 := (ind_eq_one_iff b1.val (nePair (flip84 y2))).mp ha1
      have i2 := (ind_eq_one_iff b2.val (nePair (flip84 y2))).mp hb1
      have i3 := (ind_eq_one_iff (tw14 b1).val (nePair (flip84 y2))).mp hfl
      have hne12 : b1.val ≠ b2.val := fun e => h1 (Fin.ext e)
      have hne13 : b1.val ≠ (tw14 b1).val := fun e => tw14_ne b1 (Fin.ext e).symm
      have hne23 : b2.val ≠ (tw14 b1).val := fun e => h2 (Fin.ext e)
      rcases i1 with e1 | e1 <;> rcases i2 with e2 | e2 <;> rcases i3 with e3 | e3 <;> omega
  -- Now read sameBase_check on (y1, y2)
  have htw_div : (tw14 b2).val / 2 = b2.val / 2 := by
    show twin14 b2.val / 2 = b2.val / 2
    unfold twin14; omega
  rw [B_val_eq] at ha1 hb1 ha2 hb2
  have i1a := (ind_eq_one_iff b1.val (nePair y1)).mp ha1
  have i1b := (ind_eq_one_iff b2.val (nePair y1)).mp hb1
  have i2a := (ind_eq_one_iff b1.val (nePair y2)).mp ha2
  have i2b := (ind_eq_one_iff (tw14 b2).val (nePair y2)).mp hb2
  have hne12 : b1.val ≠ b2.val := fun e => h1 (Fin.ext e)
  have hne13 : b1.val ≠ (tw14 b2).val := fun e => h2 (by
    have : tw14 b1 = tw14 (tw14 b2) := congrArg tw14 (Fin.ext e)
    rw [tw14_invol] at this; exact this.symm)
  have hsb : ((nePair y1).1 / 2 = (nePair y2).1 / 2 ∧ (nePair y1).2 / 2 = (nePair y2).2 / 2) ∨
             ((nePair y1).1 / 2 = (nePair y2).2 / 2 ∧ (nePair y1).2 / 2 = (nePair y2).1 / 2) := by
    rcases i1a with e1 | e1 <;> rcases i1b with e2 | e2 <;>
      rcases i2a with f1 | f1 <;> rcases i2b with f2 | f2 <;> omega
  have hc0 := all_of_mem (p := fun z => (List.finRange 84).all (sameBaseCheck z)) sameBase_check
    (List.mem_finRange y1)
  have hc := all_of_mem hc0 (List.mem_finRange y2)
  unfold sameBaseCheck at hc
  have hcond : (((nePair y1).1 / 2 == (nePair y2).1 / 2 && (nePair y1).2 / 2 == (nePair y2).2 / 2) ||
      ((nePair y1).1 / 2 == (nePair y2).2 / 2 && (nePair y1).2 / 2 == (nePair y2).1 / 2)) = true := by
    rcases hsb with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
    · rw [beq_iff_eq.mpr hA', beq_iff_eq.mpr hB']; rfl
    · rw [beq_iff_eq.mpr hA', beq_iff_eq.mpr hB']; simp
  have horb_f : (orb y1 == orb y2) = false := by
    cases hb : (orb y1 == orb y2) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp hb) hne_orb
  dsimp only at hc
  rw [hcond, if_pos rfl, horb_f, if_neg (by decide)] at hc
  exact ⟨beq_iff_eq.mp hc, hne_orb⟩

/-- In `r00` (`K = ∅`), NO 3×3 grid contains the anchor `rootV`. -/
theorem r00_grid_avoids_root {X : Matrix 84 84}
    (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z)
    (hK : KEmpty X) {Γ : Fin 3 × Fin 3 → Fin99} (hG : IsGrid (block_A X) Γ) :
    ∀ p : Fin 3 × Fin 3, Γ p ≠ rootV := by
  intro ⟨r0, c0⟩ hroot
  obtain ⟨r1, hr10⟩ := exists_ne_fin3 r0
  obtain ⟨r2, hr20, hr21⟩ := third_fin3 hr10.symm
  obtain ⟨c1, hc10⟩ := exists_ne_fin3 c0
  obtain ⟨c2, hc20, hc21⟩ := third_fin3 hc10.symm
  have adj_root_nbr : ∀ x : Fin99, block_A X rootV x = 1 → ∃ b : Fin 14, x = nbrV b := by
    intro x hx
    rcases fin99_cases x with rfl | ⟨b, rfl⟩ | ⟨y, rfl⟩
    · rw [hX.1] at hx; exact absurd hx (by decide)
    · exact ⟨b, rfl⟩
    · rw [eval_rf] at hx; exact absurd hx (by decide)
  obtain ⟨b1, hb1⟩ := adj_root_nbr _ (by rw [← hroot]; exact hG.col_adj r0 r1 c0 hr10.symm)
  obtain ⟨b1', hb1'⟩ := adj_root_nbr _ (by rw [← hroot]; exact hG.col_adj r0 r2 c0 hr20.symm)
  obtain ⟨b2, hb2⟩ := adj_root_nbr _ (by rw [← hroot]; exact hG.row_adj r0 c0 c1 hc10.symm)
  obtain ⟨b2', hb2'⟩ := adj_root_nbr _ (by rw [← hroot]; exact hG.row_adj r0 c0 c2 hc20.symm)
  have htw1 : b1' = tw14 b1 := by
    have h1 := hG.col_adj r1 r2 c0 hr21.symm
    rw [hb1, hb1', eval_nn, M_eq_twin] at h1
    if e : b1' = tw14 b1 then exact e else rw [if_neg e] at h1; exact absurd h1 (by decide)
  have htw2 : b2' = tw14 b2 := by
    have h1 := hG.row_adj r0 c1 c2 hc21.symm
    rw [hb2, hb2', eval_nn, M_eq_twin] at h1
    if e : b2' = tw14 b2 then exact e else rw [if_neg e] at h1; exact absurd h1 (by decide)
  subst htw1; subst htw2
  have hb12_ne : b1 ≠ b2 := fun e => by
    have := hG.inj (r1, c0) (r0, c1) (by rw [hb1, hb2, e])
    exact hr10 (congrArg Prod.fst this)
  have hb2_tw1 : b2 ≠ tw14 b1 := fun e => by
    have := hG.inj (r2, c0) (r0, c1) (by rw [hb1', hb2, e])
    exact hr20 (congrArg Prod.fst this)
  have nonadj_root_far : ∀ p : Fin 3 × Fin 3, p.1 ≠ r0 → p.2 ≠ c0 → ∃ y : Fin 84, Γ p = farV y := by
    intro ⟨r, c⟩ hr hc
    have h0 : block_A X rootV (Γ (r, c)) = 0 := by
      rw [← hroot]; exact grid_nonadj_diag hX hG hr.symm hc.symm
    rcases fin99_cases (Γ (r, c)) with he | ⟨b, he⟩ | ⟨y, he⟩
    · exfalso; have := hG.inj (r, c) (r0, c0) (he.trans hroot.symm); exact hr (congrArg Prod.fst this)
    · exfalso; rw [he, eval_rn] at h0; exact absurd h0 (by decide)
    · exact ⟨y, he⟩
  obtain ⟨y11, hy11⟩ := nonadj_root_far (r1, c1) hr10 hc10
  obtain ⟨y12, hy12⟩ := nonadj_root_far (r1, c2) hr10 hc20
  obtain ⟨y21, hy21⟩ := nonadj_root_far (r2, c1) hr20 hc10
  have B11_1 : B_val b1 y11 = 1 := by
    have h := hG.row_adj r1 c0 c1 hc10.symm; rw [hb1, hy11, eval_nf] at h; exact h
  have B11_2 : B_val b2 y11 = 1 := by
    have h := hG.col_adj r0 r1 c1 hr10.symm; rw [hb2, hy11, eval_nf] at h; exact h
  have B12_1 : B_val b1 y12 = 1 := by
    have h := hG.row_adj r1 c0 c2 hc20.symm; rw [hb1, hy12, eval_nf] at h; exact h
  have B12_2 : B_val (tw14 b2) y12 = 1 := by
    have h := hG.col_adj r0 r1 c2 hr10.symm; rw [hb2', hy12, eval_nf] at h; exact h
  have B21_1 : B_val (tw14 b1) y21 = 1 := by
    have h := hG.row_adj r2 c0 c1 hc10.symm; rw [hb1', hy21, eval_nf] at h; exact h
  have B21_2 : B_val b2 y21 = 1 := by
    have h := hG.col_adj r0 r2 c1 hr20.symm; rw [hb2, hy21, eval_nf] at h; exact h
  have htw1_ne_b2 : tw14 b1 ≠ b2 := fun e => hb2_tw1 e.symm
  have hflip12_1 : B_val (tw14 b1) (flip84 y12) = 1 := by rw [B_flip]; exact B12_1
  have hflip12_2 : B_val b2 (flip84 y12) = 1 := by
    have := B_flip (tw14 b2) y12; rw [tw14_invol] at this; rw [this]; exact B12_2
  have hy21_eq : y21 = flip84 y12 :=
    far_unique_of_B htw1_ne_b2 B21_1 B21_2 hflip12_1 hflip12_2
  have hX1 : X y11 y12 = 1 := by
    have h := hG.row_adj r1 c1 c2 hc21.symm; rw [hy11, hy12, eval_ff] at h; exact h
  have hX2 : X y11 (flip84 y12) = 1 := by
    have h := hG.col_adj r1 r2 c1 hr21.symm; rw [hy11, hy21, hy21_eq, eval_ff] at h; exact h
  have hQ2 : Q X (orb y11) (orb y12) = 2 := by
    unfold Q
    rcases rep_orb y11 with h1 | h1 <;> rcases rep_orb y12 with h2 | h2
    · rw [h1, h2, hX1, hX2]
    · rw [h1, h2, flip84_invol, hX2, hX1]
    · rw [h1, h2]
      have e1 : X (flip84 y11) y12 = X y11 (flip84 y12) := by
        rw [← hinv y11 (flip84 y12), flip84_invol]
      have e2 : X (flip84 y11) (flip84 y12) = X y11 y12 := hinv y11 y12
      rw [e1, e2, hX2, hX1]
    · rw [h1, h2, flip84_invol]
      have e1 : X (flip84 y11) (flip84 y12) = X y11 y12 := hinv y11 y12
      have e2 : X (flip84 y11) y12 = X y11 (flip84 y12) := by
        rw [← hinv y11 (flip84 y12), flip84_invol]
      rw [e1, e2, hX1, hX2]
  obtain ⟨hmq, hne_o⟩ := mate_mq_of_B hb12_ne hb2_tw1 B11_1 B11_2 B12_1 B12_2
  exact hK (orb y11) (orb y12) hmq hne_o hQ2

/-- In `r00` (`K = ∅`), EVERY 3×3 grid `Γ` has `gridDeg = 1` at `rootV`, hence meets `N(rootV)`
    in a UNIQUE foot `p0` (using `Z2TTSGrid.conway_grid_perfect`). -/
theorem r00_grid_unique_foot {X : Matrix 84 84}
    (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z)
    (hK : KEmpty X) {Γ : Fin 3 × Fin 3 → Fin99} (hG : IsGrid (block_A X) Γ) :
    gridDeg (block_A X) Γ rootV = 1 ∧
      ∃ p0 : Fin 3 × Fin 3, block_A X rootV (Γ p0) = 1 ∧
        ∀ p : Fin 3 × Fin 3, block_A X rootV (Γ p) = 1 → p = p0 := by
  have hout := r00_grid_avoids_root hX hinv hK hG
  have hdeg := conway_grid_perfect hX hG hout
  have hex : ∃ p0 ∈ gridCoords, block_A X rootV (Γ p0) = 1 := by
    have hpos : (gridCoords.map (fun p => block_A X rootV (Γ p))).sum = 1 := hdeg
    have hbin : ∀ p ∈ gridCoords, block_A X rootV (Γ p) = 0 ∨ block_A X rootV (Γ p) = 1 :=
      fun p _ => hX.2.2.1 rootV (Γ p)
    generalize gridCoords = l at hpos hbin
    induction l with
    | nil => simp at hpos
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons] at hpos
      rcases hbin a (List.mem_cons_self ..) with h0 | h1
      · rw [h0, Nat.zero_add] at hpos
        obtain ⟨p0, hm, hp⟩ := ih hpos (fun x hx => hbin x (List.mem_cons_of_mem _ hx))
        exact ⟨p0, List.mem_cons_of_mem _ hm, hp⟩
      · exact ⟨a, List.mem_cons_self .., h1⟩
  obtain ⟨p0, _, hp0⟩ := hex
  refine ⟨hdeg, p0, hp0, fun p hp => grid_outside_adj_unique hX hG hout hp hp0⟩

private def to9 (a : Fin 3 × Fin 3) : Fin 9 := ⟨3 * a.1.val + a.2.val, by omega⟩
private def of9 (i : Fin 9) : Fin 3 × Fin 3 := (⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩)
private theorem of9_to9 : ∀ (r c : Fin 3), of9 (to9 (r, c)) = (r, c) := by decide
private theorem to9_of9 : ∀ i : Fin 9, to9 (of9 i) = i := by decide

private theorem no_fpf_invol_fin9 (f : Fin 9 → Fin 9)
    (hinv : ∀ x, f (f x) = x) (hfpf : ∀ x, f x ≠ x) : False := by
  let ltCount : List (Fin 9) → Nat := fun l => (l.map (fun x => if x.val < (f x).val then 1 else 0)).sum
  let gtCount : List (Fin 9) → Nat := fun l => (l.map (fun x => if (f x).val < x.val then 1 else 0)).sum
  have hsum : ltCount (List.finRange 9) + gtCount (List.finRange 9) = 9 := by
    have hpt : ∀ x : Fin 9, (if x.val < (f x).val then 1 else 0) + (if (f x).val < x.val then 1 else 0) = 1 := by
      intro x
      have hne : x.val ≠ (f x).val := fun e => hfpf x (Fin.ext e).symm
      if hlt : x.val < (f x).val then
        have hng : ¬ (f x).val < x.val := by omega
        rw [if_pos hlt, if_neg hng]
      else
        have hgt : (f x).val < x.val := by omega
        rw [if_neg hlt, if_pos hgt]
    have hadd : ∀ l : List (Fin 9), ltCount l + gtCount l = (l.map (fun x =>
        (if x.val < (f x).val then 1 else 0) + (if (f x).val < x.val then 1 else 0))).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [ltCount, gtCount, List.map_cons, List.sum_cons] at ih ⊢
        omega
    rw [hadd]
    have hcongr : (List.finRange 9).map (fun x =>
        (if x.val < (f x).val then 1 else 0) + (if (f x).val < x.val then 1 else 0)) =
        (List.finRange 9).map (fun _ => 1) := List.map_congr_left (fun x _ => hpt x)
    rw [hcongr]
    decide
  have heq : gtCount (List.finRange 9) = ltCount (List.finRange 9) := by
    have h1 : ∀ y : Fin 9, (if (f y).val < y.val then 1 else 0) =
        ((List.finRange 9).map (fun x => if x == f y && x.val < (f x).val then 1 else 0)).sum := by
      intro y
      have hmem : f y ∈ List.finRange 9 := List.mem_finRange (f y)
      have hnd : (List.finRange 9).Nodup := List.nodup_finRange 9
      generalize List.finRange 9 = l at hmem hnd
      induction l with
      | nil => cases hmem
      | cons z zs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [List.nodup_cons] at hnd
        cases hmem with
        | head =>
          have hz0 : ∀ w ∈ zs, (if w == f y && w.val < (f w).val then 1 else 0) = 0 := by
            intro w hw
            cases hb : (w == f y) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp hb ▸ hw) hnd.1
          have hzs : (zs.map (fun w => if w == f y && w.val < (f w).val then 1 else 0)).sum = 0 := by
            clear ih hnd
            induction zs with
            | nil => rfl
            | cons a as iha =>
              simp only [List.map_cons, List.sum_cons, hz0 a (List.mem_cons_self ..),
                iha (fun w hw => hz0 w (List.mem_cons_of_mem _ hw))]
          rw [hzs, Nat.add_zero, beq_iff_eq.mpr rfl, Bool.true_and, hinv y]
          cases hlt : decide ((f y).val < y.val) <;> simp_all
        | tail _ hm =>
          have hne : (z == f y) = false := by
            cases hb : (z == f y) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp hb ▸ hm) hnd.1
          simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih hm hnd.2
    have h2 : ∀ x : Fin 9, (if x.val < (f x).val then 1 else 0) =
        ((List.finRange 9).map (fun y => if x == f y && x.val < (f x).val then 1 else 0)).sum := by
      intro x
      have hmem : f x ∈ List.finRange 9 := List.mem_finRange (f x)
      have hnd : (List.finRange 9).Nodup := List.nodup_finRange 9
      generalize List.finRange 9 = l at hmem hnd
      induction l with
      | nil => cases hmem
      | cons z zs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [List.nodup_cons] at hnd
        cases hmem with
        | head =>
          have hz0 : ∀ w ∈ zs, (if x == f w && x.val < (f x).val then 1 else 0) = 0 := by
            intro w hw
            cases hb : (x == f w) with
            | false => rfl
            | true =>
              have ew : f x = w := by rw [beq_iff_eq.mp hb, hinv w]
              exact absurd (ew ▸ hw) hnd.1
          have hzs : (zs.map (fun w => if x == f w && x.val < (f x).val then 1 else 0)).sum = 0 := by
            clear ih hnd
            induction zs with
            | nil => rfl
            | cons a as iha =>
              simp only [List.map_cons, List.sum_cons, hz0 a (List.mem_cons_self ..),
                iha (fun w hw => hz0 w (List.mem_cons_of_mem _ hw))]
          rw [hzs, Nat.add_zero, hinv x, beq_iff_eq.mpr rfl, Bool.true_and]
          cases hlt : decide (x.val < (f x).val) <;> simp_all
        | tail _ hm =>
          have hne : (x == f z) = false := by
            cases hb : (x == f z) with
            | false => rfl
            | true =>
              have ez : f x = z := by rw [beq_iff_eq.mp hb, hinv z]
              exact absurd (ez ▸ hm) hnd.1
          simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih hm hnd.2
    have hswap : ∀ (l1 l2 : List (Fin 9)) (g : Fin 9 → Fin 9 → Nat),
        (l1.map (fun a => (l2.map (fun b => g a b)).sum)).sum =
        (l2.map (fun b => (l1.map (fun a => g a b)).sum)).sum := by
      intro l1 l2 g
      induction l1 with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        induction l2 with
        | nil => rfl
        | cons _ ys ih => rw [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hadd : ∀ l : List (Fin 9),
            (l.map (fun b => g a b + (as.map (fun x => g x b)).sum)).sum =
            (l.map (fun b => g a b)).sum + (l.map (fun b => (as.map (fun x => g x b)).sum)).sum := by
          intro l; induction l with
          | nil => rfl
          | cons y ys ihy =>
            change (g a y + (as.map (fun x => g x y)).sum) +
              (ys.map (fun b => g a b + (as.map (fun x => g x b)).sum)).sum =
              (g a y + (ys.map (fun b => g a b)).sum) +
              ((as.map (fun x => g x y)).sum + (ys.map (fun b => (as.map (fun x => g x b)).sum)).sum)
            rw [ihy]; omega
        rw [← hadd l2]
    dsimp [gtCount, ltCount]
    rw [List.map_congr_left (fun y _ => h1 y), hswap, ← List.map_congr_left (fun x _ => h2 x)]
  omega

/-- In `r00` (`K = ∅`), every 3×3 grid `Γ` is completely disjoint from its `tau0`-image `tau0 ∘ Γ`.
    Hence grids in `r00` come in disjoint `t`-pairs (`#grids = 2γ`). -/
theorem r00_grid_disjoint_tau0 {X : Matrix 84 84}
    (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z)
    (hK : KEmpty X) {Γ : Fin 3 × Fin 3 → Fin99} (hG : IsGrid (block_A X) Γ) :
    ∀ p q : Fin 3 × Fin 3, tau0 (Γ p) ≠ Γ q := by
  rintro ⟨pr, pc⟩ ⟨qr, qc⟩ hpq
  have hout := r00_grid_avoids_root hX hinv hK hG
  have hpne : (pr, pc) ≠ (qr, qc) := fun e => by
    rw [e] at hpq
    exact hout (qr, qc) (tau0_fixed (Γ (qr, qc)) hpq)
  rcases hX.2.2.1 (Γ (pr, pc)) (Γ (qr, qc)) with h0 | h1
  · have hGt : IsGrid (block_A X) (fun r => tau0 (Γ r)) := by
      refine ⟨fun a b e => hG.inj a b (by rw [← tau0_invol (Γ a), e, tau0_invol]),
        fun r c1 c2 h => by rw [tau0_aut X hinv]; exact hG.row_adj r c1 c2 h,
        fun r1 r2 c h => by rw [tau0_aut X hinv]; exact hG.col_adj r1 r2 c h⟩
    have hpr : pr ≠ qr := fun e => by
      subst e
      have hc : pc ≠ qc := fun e2 => hpne (congrArg (Prod.mk pr) e2)
      have h1' := hG.row_adj pr pc qc hc
      rw [h0] at h1'; exact absurd h1' (by decide)
    have hpc : pc ≠ qc := fun e => by
      subst e
      have h1' := hG.col_adj pr qr pc hpr
      rw [h0] at h1'; exact absurd h1' (by decide)
    have hqp : tau0 (Γ (qr, qc)) = Γ (pr, pc) := by rw [← hpq, tau0_invol]
    have hmem : ∀ a : Fin 3 × Fin 3, ∃ b : Fin 3 × Fin 3, Γ b = tau0 (Γ a) :=
      grid_inter_nonadj_mem hX hGt hG hpr hpc hpq hqp
    let f : Fin 9 → Fin 9 := fun i => to9 (Classical.choose (hmem (of9 i)))
    have hf_spec : ∀ i, Γ (of9 (f i)) = tau0 (Γ (of9 i)) := by
      intro i; dsimp [f]
      have hspec := Classical.choose_spec (hmem (of9 i))
      have hpair := of9_to9 (Classical.choose (hmem (of9 i))).1 (Classical.choose (hmem (of9 i))).2
      rw [hpair]; exact hspec
    have hf_inv : ∀ i, f (f i) = i := by
      intro i
      have e : Γ (of9 (f (f i))) = Γ (of9 i) := by
        rw [hf_spec (f i), hf_spec i, tau0_invol]
      have e2 := hG.inj _ _ e
      rw [← to9_of9 (f (f i)), e2, to9_of9 i]
    have hf_fpf : ∀ i, f i ≠ i := by
      intro i he
      have e := hf_spec i
      rw [he] at e
      exact hout (of9 i) (tau0_fixed _ e.symm)
    exact no_fpf_invol_fin9 f hf_inv hf_fpf
  · have hadj_p : block_A X (Γ (pr, pc)) rootV = 1 := by
      have htau : ∀ i, tau0 (tau0 i) = i := tau0_invol
      have h2 : tau0^[2] = id := funext htau
      have hiff := Z2Block.adj_t_iff hX (tau0_aut X hinv) h2 tau0_root tau0_fixed (Γ (pr, pc)) (hout (pr, pc))
      exact hiff.mp (by rw [hpq]; exact h1)
    have hadj_q : block_A X rootV (Γ (qr, qc)) = 1 := by
      rw [← hpq, ← tau0_root, tau0_aut X hinv, hX.2.1]; exact hadj_p
    have hadj_p' : block_A X rootV (Γ (pr, pc)) = 1 := by rw [hX.2.1]; exact hadj_p
    exact hpne (grid_outside_adj_unique hX hG hout hadj_p' hadj_q)

/-- Corollary: in `r00`, all far vertices of a 3×3 grid `Γ` lie in pairwise distinct `flip84`-orbits. -/
theorem r00_grid_far_distinct_orbits {X : Matrix 84 84}
    (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z)
    (hK : KEmpty X) {Γ : Fin 3 × Fin 3 → Fin99} (hG : IsGrid (block_A X) Γ)
    {p q : Fin 3 × Fin 3} {y z : Fin 84}
    (hp : Γ p = farV y) (hq : Γ q = farV z) (hne : p ≠ q) :
    orb y ≠ orb z := by
  intro ho
  have hrep : y = z ∨ y = flip84 z := by
    have h1 := rep_orb y
    have h2 := rep_orb z
    rw [ho] at h1
    rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
    · exact Or.inl (e1.symm.trans e2)
    · exact Or.inr (e1.symm.trans e2)
    · exact Or.inr (by rw [← flip84_invol y, ← e1, e2])
    · exact Or.inl (by rw [← flip84_invol y, ← e1, e2, flip84_invol])
  rcases hrep with rfl | rfl
  · exact hne (hG.inj p q (hp.trans hq.symm))
  · exact r00_grid_disjoint_tau0 hX hinv hK hG q p (by rw [hq, tau0_far, hp])

/-! ## Section 4: Incidence kernel `ker(N)` minimum weight ≥ 6 and weight-6 grid vector -/

/-- Membership of a vertex `v` in an indexed triangle `T : Fin 3 → Fin99`. -/
def inTri (T : Fin 3 → Fin99) (v : Fin99) : Prop := ∃ i : Fin 3, T i = v

/-- Two triangles have the same vertex set (unordered triangle equality). -/
def sameTri (T1 T2 : Fin 3 → Fin99) : Prop := ∀ v : Fin99, inTri T1 v ↔ inTri T2 v

theorem tri_inter_le_one {A : Matrix99 Nat} (hA : ConwayAdj A)
    {T1 T2 : Fin 3 → Fin99} (h1 : IsTri A T1) (h2 : IsTri A T2)
    (hdiff : ¬ sameTri T1 T2)
    {u v : Fin99} (hu1 : inTri T1 u) (hu2 : inTri T2 u)
    (hv1 : inTri T1 v) (hv2 : inTri T2 v) : u = v := by
  if huv : u = v then
    exact huv
  else
    exfalso
    obtain ⟨i1, rfl⟩ := hu1; obtain ⟨j1, rfl⟩ := hv1
    obtain ⟨i2, hi2⟩ := hu2; obtain ⟨j2, hj2⟩ := hv2
    have hij1 : i1 ≠ j1 := fun e => huv (congrArg T1 e)
    have hij2 : i2 ≠ j2 := fun e => huv (by rw [← hi2, ← hj2, e])
    obtain ⟨k1, hk1i, hk1j⟩ := third_fin3 hij1
    obtain ⟨k2, hk2i, hk2j⟩ := third_fin3 hij2
    have hthird : T1 k1 = T2 k2 := by
      exact conway_lam1 hA (h1.adj i1 j1 hij1)
        (h1.adj i1 k1 hk1i.symm) (h1.adj j1 k1 hk1j.symm)
        (by rw [← hi2]; exact h2.adj i2 k2 hk2i.symm)
        (by rw [← hj2]; exact h2.adj j2 k2 hk2j.symm)
    apply hdiff
    intro x
    constructor
    · rintro ⟨a, rfl⟩
      rcases fin3_exhaustive i1 j1 k1 a hij1 hk1i hk1j with rfl | rfl | rfl
      · exact ⟨i2, hi2⟩
      · exact ⟨j2, hj2⟩
      · exact ⟨k2, hthird.symm⟩
    · rintro ⟨a, rfl⟩
      rcases fin3_exhaustive i2 j2 k2 a hij2 hk2i hk2j with rfl | rfl | rfl
      · exact ⟨i1, hi2.symm⟩
      · exact ⟨j1, hj2.symm⟩
      · exact ⟨k1, hthird⟩

/-- Every 3×3 grid `Γ` yields a weight-6 nonzero integer kernel vector in `ker(N)`:
    the 6 triangles (3 rows with weight `+1`, 3 columns with weight `-1`) are pairwise
    distinct as triangles and sum to `0` at every vertex `v : Fin99`. -/
theorem grid_kernel_weight6 {A : Matrix99 Nat} (_hA : ConwayAdj A)
    {Γ : Fin 3 × Fin 3 → Fin99} (hG : IsGrid A Γ) :
    let rows : Fin 3 → (Fin 3 → Fin99) := fun r c => Γ (r, c)
    let cols : Fin 3 → (Fin 3 → Fin99) := fun c r => Γ (r, c)
    (∀ r, IsTri A (rows r)) ∧ (∀ c, IsTri A (cols c)) ∧
    (∀ r1 r2, r1 ≠ r2 → ¬ sameTri (rows r1) (rows r2)) ∧
    (∀ c1 c2, c1 ≠ c2 → ¬ sameTri (cols c1) (cols c2)) ∧
    (∀ r c, ¬ sameTri (rows r) (cols c)) ∧
    (∀ v : Fin99,
      ((List.finRange 3).map (fun r => if inGridBool Γ v && (List.finRange 3).any (fun c => Γ (r, c) == v) then (1 : Int) else 0)).sum +
      ((List.finRange 3).map (fun c => if inGridBool Γ v && (List.finRange 3).any (fun r => Γ (r, c) == v) then (-1 : Int) else 0)).sum = 0) := by
  dsimp only
  refine ⟨fun r => ⟨fun c1 c2 h => hG.row_adj r c1 c2 h⟩,
          fun c => ⟨fun r1 r2 h => hG.col_adj r1 r2 c h⟩,
          ?_, ?_, ?_, ?_⟩
  · intro r1 r2 hne hs
    obtain ⟨c, hc⟩ := (hs (Γ (r1, 0))).mp ⟨0, rfl⟩
    exact hne (congrArg Prod.fst (hG.inj _ _ hc.symm))
  · intro c1 c2 hne hs
    obtain ⟨r, hr⟩ := (hs (Γ (0, c1))).mp ⟨0, rfl⟩
    exact hne (congrArg Prod.snd (hG.inj _ _ hr.symm))
  · intro r c hs
    obtain ⟨c', hc'⟩ := exists_ne_fin3 c
    obtain ⟨r', hr'⟩ := (hs (Γ (r, c'))).mp ⟨c', rfl⟩
    exact hc' (congrArg Prod.snd (hG.inj _ _ hr'.symm))
  · intro v
    cases hb : inGridBool Γ v with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      decide
    | true =>
      obtain ⟨⟨rv, cv⟩, hv⟩ := (inGridBool_eq_true_iff Γ v).mp hb
      have hrow_hit : ∀ r : Fin 3, ((List.finRange 3).any (fun c => Γ (r, c) == v)) = (r == rv) := by
        intro r
        cases hr : (r == rv) with
        | true =>
          have er := beq_iff_eq.mp hr; subst er
          rw [List.any_eq_true]
          exact ⟨cv, List.mem_finRange cv, beq_iff_eq.mpr hv⟩
        | false =>
          cases ha : (List.finRange 3).any (fun c => Γ (r, c) == v) with
          | false => rfl
          | true =>
            obtain ⟨c, _, hc⟩ := List.any_eq_true.mp ha
            have := hG.inj (r, c) (rv, cv) ((beq_iff_eq.mp hc).trans hv.symm)
            have : r = rv := congrArg Prod.fst this
            rw [beq_iff_eq.mpr this] at hr; exact absurd hr (by decide)
      have hcol_hit : ∀ c : Fin 3, ((List.finRange 3).any (fun r => Γ (r, c) == v)) = (c == cv) := by
        intro c
        cases hc : (c == cv) with
        | true =>
          have ec := beq_iff_eq.mp hc; subst ec
          rw [List.any_eq_true]
          exact ⟨rv, List.mem_finRange rv, beq_iff_eq.mpr hv⟩
        | false =>
          cases ha : (List.finRange 3).any (fun r => Γ (r, c) == v) with
          | false => rfl
          | true =>
            obtain ⟨r, _, hrc⟩ := List.any_eq_true.mp ha
            have := hG.inj (r, c) (rv, cv) ((beq_iff_eq.mp hrc).trans hv.symm)
            have : c = cv := congrArg Prod.snd this
            rw [beq_iff_eq.mpr this] at hc; exact absurd hc (by decide)
      have e1 : (List.finRange 3).map (fun r => if true && (List.finRange 3).any (fun c => Γ (r, c) == v) then (1 : Int) else 0) =
          (List.finRange 3).map (fun r => if (r == rv) then (1 : Int) else 0) :=
        List.map_congr_left (fun r _ => by rw [Bool.true_and, hrow_hit r])
      have e2 : (List.finRange 3).map (fun c => if true && (List.finRange 3).any (fun r => Γ (r, c) == v) then (-1 : Int) else 0) =
          (List.finRange 3).map (fun c => if (c == cv) then (-1 : Int) else 0) :=
        List.map_congr_left (fun c _ => by rw [Bool.true_and, hcol_hit c])
      rw [e1, e2, sum_fin3_eq_one rv, sum_fin3_eq_neg_one cv]
      decide

private theorem eq_of_sameTri_mem {S : List (Fin 3 → Fin99)}
    (hPair : S.Pairwise (fun T1 T2 => ¬ sameTri T1 T2))
    {X Y : Fin 3 → Fin99} (hXm : X ∈ S) (hYm : Y ∈ S) (hst : sameTri X Y) : X = Y := by
  induction S with
  | nil => cases hXm
  | cons a as ih =>
    rw [List.pairwise_cons] at hPair
    cases hXm with
    | head =>
      cases hYm with
      | head => rfl
      | tail _ hy => exact absurd hst (hPair.1 Y hy)
    | tail _ hx =>
      cases hYm with
      | head => exact absurd (fun v => (hst v).symm) (hPair.1 X hx)
      | tail _ hy => exact ih hPair.2 hx hy

/-- Every nonempty pairwise-distinct triangle support `S` of a vector in `ker(N)`
    (no vertex is covered by only a single triangle in `S`) has `S.length ≥ 6`. -/
theorem kernel_support_ge_six {A : Matrix99 Nat} (hA : ConwayAdj A)
    (S : List (Fin 3 → Fin99))
    (hTri : ∀ T ∈ S, IsTri A T)
    (hPair : S.Pairwise (fun T1 T2 => ¬ sameTri T1 T2))
    (hNonEmpty : S ≠ [])
    (hKer : ∀ T ∈ S, ∀ v : Fin99, inTri T v → ∃ T' ∈ S, ¬ sameTri T T' ∧ inTri T' v) :
    6 ≤ S.length := by
  have hneq_of_not_same : ∀ {T1 T2 : Fin 3 → Fin99}, ¬ sameTri T1 T2 → T1 ≠ T2 :=
    fun h e => h (by subst e; intro v; exact Iff.rfl)
  obtain ⟨T0, hT0_mem⟩ : ∃ T0, T0 ∈ S := by
    cases S with
    | nil => exact absurd rfl hNonEmpty
    | cons a _ => exact ⟨a, List.mem_cons_self ..⟩
  have hT0 : IsTri A T0 := hTri T0 hT0_mem
  have hexS : ∀ i : Fin 3, ∃ Si ∈ S, ¬ sameTri T0 Si ∧ inTri Si (T0 i) :=
    fun i => hKer T0 hT0_mem (T0 i) ⟨i, rfl⟩
  obtain ⟨S0, hS0m, hS0d, hS0v⟩ := hexS 0
  obtain ⟨S1, hS1m, hS1d, hS1v⟩ := hexS 1
  obtain ⟨S2, hS2m, hS2d, hS2v⟩ := hexS 2
  have hS0 : IsTri A S0 := hTri S0 hS0m
  have hS1 : IsTri A S1 := hTri S1 hS1m
  have hS2 : IsTri A S2 := hTri S2 hS2m
  have hdisj : ∀ {i j : Fin 3} {Si Sj : Fin 3 → Fin99},
      i ≠ j → IsTri A Si → IsTri A Sj →
      ¬ sameTri T0 Si → ¬ sameTri T0 Sj →
      inTri Si (T0 i) → inTri Sj (T0 j) →
      ∀ u : Fin99, inTri Si u → inTri Sj u → False := by
    intro i j Si Sj hij hSi hSj hdSi hdSj hvi hvj u hui huj
    have hui_ne : u ≠ T0 i := fun e => by
      subst e
      have := tri_inter_le_one hA hT0 hSj hdSj ⟨i, rfl⟩ huj ⟨j, rfl⟩ hvj
      exact hij (isTri_inj hA hT0 this)
    have huj_ne : u ≠ T0 j := fun e => by
      subst e
      have := tri_inter_le_one hA hT0 hSi hdSi ⟨j, rfl⟩ hui ⟨i, rfl⟩ hvi
      exact hij.symm (isTri_inj hA hT0 this)
    obtain ⟨k, hki, hkj⟩ := third_fin3 hij
    obtain ⟨ai, hai⟩ := hvi; obtain ⟨au, hau⟩ := hui
    obtain ⟨bj, hbj⟩ := hvj; obtain ⟨bu, hbu⟩ := huj
    have hadj_i : A (T0 i) u = 1 := by
      rw [← hai, ← hau]; exact hSi.adj ai au (fun e => hui_ne (by rw [← hau, ← hai, e]))
    have hadj_j : A (T0 j) u = 1 := by
      rw [← hbj, ← hbu]; exact hSj.adj bj bu (fun e => huj_ne (by rw [← hbu, ← hbj, e]))
    have hu_eq : u = T0 k :=
      conway_lam1 hA (hT0.adj i j hij) hadj_i hadj_j (hT0.adj i k hki.symm) (hT0.adj j k hkj.symm)
    subst hu_eq
    have := tri_inter_le_one hA hT0 hSi hdSi ⟨k, rfl⟩ ⟨au, hau⟩ ⟨i, rfl⟩ ⟨ai, hai⟩
    exact hki (isTri_inj hA hT0 this)
  have h01 : ¬ sameTri S0 S1 := fun hs =>
    hdisj (by decide : (0 : Fin 3) ≠ 1) hS0 hS1 hS0d hS1d hS0v hS1v (T0 0) hS0v ((hs _).mp hS0v)
  have h02 : ¬ sameTri S0 S2 := fun hs =>
    hdisj (by decide : (0 : Fin 3) ≠ 2) hS0 hS2 hS0d hS2d hS0v hS2v (T0 0) hS0v ((hs _).mp hS0v)
  have h12 : ¬ sameTri S1 S2 := fun hs =>
    hdisj (by decide : (1 : Fin 3) ≠ 2) hS1 hS2 hS1d hS2d hS1v hS2v (T0 1) hS1v ((hs _).mp hS1v)
  have htwo : ∀ (Si : Fin 3 → Fin99) (v : Fin99), IsTri A Si → inTri Si v →
      ∃ a b : Fin99, inTri Si a ∧ inTri Si b ∧ a ≠ b ∧ a ≠ v ∧ b ≠ v := by
    intro Si v hSi ⟨i0, hi0⟩
    obtain ⟨i1, hi1⟩ := exists_ne_fin3 i0
    obtain ⟨i2, hi20, hi21⟩ := third_fin3 hi1.symm
    exact ⟨Si i1, Si i2, ⟨i1, rfl⟩, ⟨i2, rfl⟩,
      fun e => hi21 (isTri_inj hA hSi e).symm,
      fun e => hi1 (isTri_inj hA hSi (e.trans hi0.symm)),
      fun e => hi20 (isTri_inj hA hSi (e.trans hi0.symm))⟩
  obtain ⟨u0, v0, hu0, hv0, huv0, hu0t, hv0t⟩ := htwo S0 (T0 0) hS0 hS0v
  have hnotT0 : ∀ {x : Fin99}, inTri S0 x → x ≠ T0 0 → ¬ inTri T0 x := by
    intro x hx hne hxT0
    exact hne (tri_inter_le_one hA hT0 hS0 hS0d hxT0 hx ⟨0, rfl⟩ hS0v)
  have hno_other0 : ∀ {x : Fin99}, inTri S0 x →
      ∀ {Sj : Fin 3 → Fin99}, ¬ sameTri S0 Sj → (Sj = S0 ∨ Sj = S1 ∨ Sj = S2) → ¬ inTri Sj x := by
    intro x hx Sj hns hSj hxin
    rcases hSj with rfl | rfl | rfl
    · exact hns (fun v => Iff.rfl)
    · exact hdisj (by decide : (0 : Fin 3) ≠ 1) hS0 hS1 hS0d hS1d hS0v hS1v x hx hxin
    · exact hdisj (by decide : (0 : Fin 3) ≠ 2) hS0 hS2 hS0d hS2d hS0v hS2v x hx hxin
  obtain ⟨R1, hR1m, hR1d, hR1_u0⟩ := hKer S0 hS0m u0 hu0
  have hR1_T0 : R1 ≠ T0 := fun e => hnotT0 hu0 hu0t (e ▸ hR1_u0)
  have hR1_0 : R1 ≠ S0 := hneq_of_not_same (fun hs => hR1d (fun v => (hs v).symm))
  have hR1_1 : R1 ≠ S1 := fun e => hno_other0 hu0 hR1d (Or.inr (Or.inl e)) hR1_u0
  have hR1_2 : R1 ≠ S2 := fun e => hno_other0 hu0 hR1d (Or.inr (Or.inr e)) hR1_u0
  have hR1_not_v0 : ¬ inTri R1 v0 := by
    intro hR1v0
    have hsame : sameTri R1 S0 := by
      if hs : sameTri R1 S0 then exact hs
      else
        exfalso
        exact huv0 (tri_inter_le_one hA (hTri R1 hR1m) hS0 hs hR1_u0 hu0 hR1v0 hv0)
    exact hR1_0 (eq_of_sameTri_mem hPair hR1m hS0m hsame)
  obtain ⟨R2, hR2m, hR2d, hR2_v0⟩ := hKer S0 hS0m v0 hv0
  have hR2_T0 : R2 ≠ T0 := fun e => hnotT0 hv0 hv0t (e ▸ hR2_v0)
  have hR2_0 : R2 ≠ S0 := hneq_of_not_same (fun hs => hR2d (fun v => (hs v).symm))
  have hR2_1 : R2 ≠ S1 := fun e => hno_other0 hv0 hR2d (Or.inr (Or.inl e)) hR2_v0
  have hR2_2 : R2 ≠ S2 := fun e => hno_other0 hv0 hR2d (Or.inr (Or.inr e)) hR2_v0
  have hR12 : R1 ≠ R2 := fun e => hR1_not_v0 (e ▸ hR2_v0)
  have hlen_ge : ∀ {α : Type} [DecidableEq α] (l : List α) (a1 a2 a3 a4 a5 a6 : α),
      a1 ∈ l → a2 ∈ l → a3 ∈ l → a4 ∈ l → a5 ∈ l → a6 ∈ l →
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a1 ≠ a5 → a1 ≠ a6 →
      a2 ≠ a3 → a2 ≠ a4 → a2 ≠ a5 → a2 ≠ a6 →
      a3 ≠ a4 → a3 ≠ a5 → a3 ≠ a6 →
      a4 ≠ a5 → a4 ≠ a6 → a5 ≠ a6 → 6 ≤ l.length := by
    intro α _ l a1 a2 a3 a4 a5 a6 m1 m2 m3 m4 m5 m6
      n12 n13 n14 n15 n16 n23 n24 n25 n26 n34 n35 n36 n45 n46 n56
    have hsub : [a1, a2, a3, a4, a5, a6].Nodup := by
      simp [List.nodup_cons, n12, n13, n14, n15, n16, n23, n24, n25, n26, n34, n35, n36, n45, n46, n56]
    have herase : ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
      intro xs
      induction xs with
      | nil => intro ys _ _; exact Nat.zero_le _
      | cons x xs ih =>
        intro ys hnd hsub'
        rw [List.nodup_cons] at hnd
        have hx : x ∈ ys := hsub' x (List.mem_cons_self ..)
        have hsub2 : ∀ z ∈ xs, z ∈ ys.erase x := by
          intro z hz
          have hzx : z ≠ x := fun e => hnd.1 (e ▸ hz)
          exact (List.mem_erase_of_ne hzx).mpr (hsub' z (List.mem_cons_of_mem _ hz))
        have hle := ih (ys.erase x) hnd.2 hsub2
        have hl := List.length_erase_of_mem hx
        have hpos : 0 < ys.length := List.length_pos_of_mem hx
        simp only [List.length_cons]
        omega
    exact herase [a1, a2, a3, a4, a5, a6] l hsub (by
      intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  classical
  exact hlen_ge S T0 S0 S1 S2 R1 R2 hT0_mem hS0m hS1m hS2m hR1m hR2m
    (hneq_of_not_same hS0d) (hneq_of_not_same hS1d) (hneq_of_not_same hS2d) hR1_T0.symm hR2_T0.symm
    (hneq_of_not_same h01) (hneq_of_not_same h02) hR1_0.symm hR2_0.symm
    (hneq_of_not_same h12) hR1_1.symm hR2_1.symm
    hR1_2.symm hR2_2.symm hR12

/-! ## Section 5: Honest γ = 0 frame-closure bound (σ ≤ 3) -/

/-- Under `γ = 0`, every frame has `σ ≤ 3` (note: `σ = 1` occurs on `Gamma3`/`Gamma4`, and `σ = 3`
    is not locally obstructed at `m = 7`, so `σ ≤ 2` is FALSE; the sharp frame bound is `σ ≤ 3`).
    Combined with `3*b + n3 = 4158` and `6*b = Σ σ ≤ 3 * 2079`, this yields `b ≤ 1039 ∧ n3 ≥ 1041`. -/
theorem gamma0_sigma_le_three_bound {b n3 : Nat}
    (hreimb : 3 * b + n3 = 4158) (hsigma : 6 * b ≤ 3 * 2079) :
    b ≤ 1039 ∧ 1041 ≤ n3 := by
  omega

end Z2GridFree
end Matrix99

#print axioms Matrix99.Z2GridFree.prism_triangle_align
#print axioms Matrix99.Z2GridFree.prism_triangle_is_grid
#print axioms Matrix99.Z2GridFree.no_line_int_int_e0
#print axioms Matrix99.Z2GridFree.prism_intersecting_line_unique_edge
#print axioms Matrix99.Z2GridFree.frame_row_col_prism_intersect
#print axioms Matrix99.Z2GridFree.grid_inter_nonadj_mem
#print axioms Matrix99.Z2GridFree.r00_grid_avoids_root
#print axioms Matrix99.Z2GridFree.r00_grid_unique_foot
#print axioms Matrix99.Z2GridFree.r00_grid_disjoint_tau0
#print axioms Matrix99.Z2GridFree.r00_grid_far_distinct_orbits
#print axioms Matrix99.Z2GridFree.grid_kernel_weight6
#print axioms Matrix99.Z2GridFree.kernel_support_ge_six
#print axioms Matrix99.Z2GridFree.gamma0_sigma_le_three_bound
