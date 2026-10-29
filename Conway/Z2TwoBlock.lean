/-
  Conway/Z2TwoBlock.lean

  Lemma 2B and BP of docs/hz2_paths/25_block_patterns.md §4.2.

  Star maps at an anchor point p (a neighbour of the root a, p' = its twin), written as
  relations on the residual X:
  * `MuR X p x y` (μ_p(x) = y): the far vertices {p, x} and {p, y} are adjacent;
  * `NuR X p x y` (ν̃_p(x) = y): {p, x} is adjacent to {p', y'}.

  * `common3` (k-general): two distinct vertices of a Conway graph have at most two common
    neighbours (λ = 1, μ = 2).
  * `twoB_core` (k-general): two distinct far vertices P, Q through one point have no two
    distinct common far neighbours.
  * `lemma2B` (k-general, needs only flip84-invariance): at no anchor p and no points x, y off the
    edge of p do the four relations μ_p(x) = y, μ_p(x') = y', ν̃_p(x) = y', ν̃_p(x') = y hold
    together.  {p, x} and {p', x} would have the three common neighbours x, {p, y}, {p', y}.
    This is the local form of Lemma 2B: it needs no 2-block.  On a twin-free 2-block {s, s'} at p,
    μ_p and ν̃_p are each the straight or the crossed matching E_s ↔ E_s'; if they differ, one
    of `lemma2B`, `lemma2B'` applies, so μ_p = ν̃_p there.
  * `bp_gen` (k = 14 through `Z2BlockLaw.blockLaw`): if T is a union of blocks at edge i and v
    avoids edge i with |v ∩ P_T| = |T|, then v has no neighbour {2i or 2i+1, z} with z ∈ P_T.
  * `bp` (BP, k = 14): if {s, s'} is a union of blocks at edge i (a 2-block or two singleton
    blocks) and v has one point on edge s and one on edge s', then v has no neighbour
    {q, z} with q on edge i and z on edge s or s'.
  * `bp_star`: the star-map reading, for x on edge s, y on edge s', q on edge i:
    μ_x(q) ≠ y, and {x, y} is not adjacent to {x', q}, i.e. ν̃_x(y) ∉ E_i.  So at anchor x the
    edges i and s' are not linked.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line at
  the end of the file is a subset of [propext, Quot.sound]; the docstrings record the printed
  sets.  Nothing here excludes a block pattern, refutes a residual or proves hZ2.
-/
import Conway.Z2BlockLaw

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_split sumFin_le
  sumFin_eq_zero_of sumFin_elem_le)

namespace Z2TwoBlock
open Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge Z2Q0Deg3 Z2BlockLaw

/-! ## Far vertices from points, star relations -/

/-- The far vertex {u, v} (u, v on different edges). -/
def fv (u v : Fin 14) : Fin 84 := pidx (sortP u.val v.val)

/-- μ_p(x) = y: {p, x} ~ {p, y}. -/
def MuR (X : Matrix 84 84) (p x y : Fin 14) : Prop := X (fv p x) (fv p y) = 1

/-- ν̃_p(x) = y: {p, x} ~ {p', y'}. -/
def NuR (X : Matrix 84 84) (p x y : Fin 14) : Prop := X (fv p x) (fv (tw14 p) (tw14 y)) = 1

/-- The edge set {s, s'}. -/
def pairT (s s' : Fin 7) (e : Fin 7) : Bool := decide (e = s) || decide (e = s')

/-! ## Kernel checks -/

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tw_tw : ∀ b : Fin 14, tw14 (tw14 b) = b := by decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem fv_symm : ∀ u v : Fin 14, fv u v = fv v u := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fv_pts : ∀ u v : Fin 14, half u ≠ half v →
    pin u.val (fv u v) = 1 ∧ pin v.val (fv u v) = 1 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fv_tw_ne : ∀ u v : Fin 14, half u ≠ half v → fv u v ≠ fv (tw14 u) v := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fv_flip : ∀ u v : Fin 14, half u ≠ half v →
    flip84 (fv u v) = fv (tw14 u) (tw14 v) := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fv_edges : ∀ u v : Fin 14, half u ≠ half v →
    (ea (fv u v) = half u ∧ eb (fv u v) = half v) ∨
      (ea (fv u v) = half v ∧ eb (fv u v) = half u) := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fv_on : ∀ u v : Fin 14, half u ≠ half v →
    onI (half u) (fv u v) = 1 ∧ ot (half u) (fv u v) = half v := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem onI_zero : ∀ (i : Fin 7) (v : Fin 84), ea v ≠ i → eb v ≠ i → onI i v = 0 := by
  decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem pairT_card : ∀ s s' : Fin 7, s ≠ s' → cardT (pairT s s') = 2 := by decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem pairT_out : ∀ i s s' : Fin 7, s ≠ i → s' ≠ i → pairT s s' i = false := by
  decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem pairT_in : ∀ s s' : Fin 7, pairT s s' s = true ∧ pairT s s' s' = true := by
  decide +kernel

/-! ## Common neighbours -/

/-- Three distinct terms of a sum.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem triple_le {n : Nat} (f : Fin n → Nat) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : f a + f b + f c ≤ sumFin f := by
  have hs := sumFin_split f (fun j => j = a)
  have h1 : sumFin (fun j => if j = a then f j else 0) = f a := sumFin_eq_single a f
  have h2 := LineLaw.pair_le (fun j => if ¬ j = a then f j else 0) b c hbc
  rw [if_pos (fun e => hab e.symm), if_pos (fun e => hac e.symm)] at h2
  omega

/-- Two distinct vertices of a Conway graph have at most two common neighbours (k-general).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem common3 {A : Matrix99 Nat} (hA : ConwayAdj A) {x y u v w : Fin 99} (hxy : x ≠ y)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu1 : A x u = 1) (hu2 : A u y = 1) (hv1 : A x v = 1) (hv2 : A v y = 1)
    (hw1 : A x w = 1) (hw2 : A w y = 1) : False := by
  have hs := LineLaw.sq hA x y
  rw [LineLaw.ind_ne (fun e => hxy e.symm)] at hs
  have hle := triple_le (fun k => A x k * A k y) u v w huv huw hvw
  rw [hu1, hu2, hv1, hv2, hw1, hw2] at hle
  omega

/-! ## Lemma 2B -/

section twoB
variable {X : Matrix 84 84}

/-- Two distinct far vertices P, Q through one point b have no two distinct common far
    neighbours U, W (k-general: the point b would be a third common neighbour).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twoB_core (hX : ConwayAdj (block_A X)) {P Q U W : Fin 84} {b : Fin 14}
    (hP : pin b.val P = 1) (hQ : pin b.val Q = 1) (hPQ : P ≠ Q) (hUW : U ≠ W)
    (h1 : X P U = 1) (h2 : X Q U = 1) (h3 : X P W = 1) (h4 : X Q W = 1) : False := by
  refine common3 hX (x := farV P) (y := farV Q) (u := nbrV b) (v := farV U) (w := farV W)
    (fun e => hPQ (farV_inj e)) (nbrV_ne_farV b U) (nbrV_ne_farV b W)
    (fun e => hUW (farV_inj e)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [eval_fn, B_val_eq]; exact hP
  · rw [eval_nf, B_val_eq]; exact hQ
  · rw [eval_ff]; exact h1
  · rw [eval_ff, X_symm hX]; exact h2
  · rw [eval_ff]; exact h3
  · rw [eval_ff, X_symm hX]; exact h4

/-- Lemma 2B, local form (k-general).  At an anchor p, for points x, y off the edge of p, the
    relations μ_p(x) = y, μ_p(x') = y', ν̃_p(x) = y', ν̃_p(x') = y do not hold together: μ_p
    straight and ν̃_p crossed on the edge pair of x and y is impossible.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem lemma2B (hC : FlipConway X) {p x y : Fin 14} (hx : half x ≠ half p)
    (hy : half y ≠ half p)
    (h1 : MuR X p x y) (h2 : MuR X p (tw14 x) (tw14 y))
    (h3 : NuR X p x (tw14 y)) (h4 : NuR X p (tw14 x) y) : False := by
  have hpx : half p ≠ half x := fun e => hx e.symm
  have hpy : half p ≠ half y := fun e => hy e.symm
  have hpx' : half p ≠ half (tw14 x) := by rw [half_tw]; exact hpx
  have hpy' : half p ≠ half (tw14 y) := by rw [half_tw]; exact hpy
  have hp'y' : half (tw14 p) ≠ half (tw14 y) := by rw [half_tw, half_tw]; exact hpy
  -- P = {p, x}, Q = {p', x} = flip {p, x'}, U = {p, y}, W = {p', y} = flip {p, y'}.
  have eQ : flip84 (fv p (tw14 x)) = fv (tw14 p) x := by rw [fv_flip p (tw14 x) hpx', tw_tw]
  have eW : flip84 (fv p (tw14 y)) = fv (tw14 p) y := by rw [fv_flip p (tw14 y) hpy', tw_tw]
  have eU : flip84 (fv (tw14 p) (tw14 y)) = fv p y := by
    rw [fv_flip (tw14 p) (tw14 y) hp'y', tw_tw, tw_tw]
  have hQ : pin x.val (fv (tw14 p) x) = 1 := by
    have := (fv_pts (tw14 p) x (by rw [half_tw]; exact hpx)).2
    exact this
  refine twoB_core hC.1 (P := fv p x) (Q := fv (tw14 p) x) (U := fv p y)
    (W := fv (tw14 p) y) (b := x) (fv_pts p x hpx).2 hQ (fv_tw_ne p x hpx)
    (fv_tw_ne p y hpy) h1 ?_ ?_ ?_
  · -- {p', x} ~ {p, y}: the flip image of ν̃_p(x') = y.
    have := h4
    unfold NuR at this
    rw [← hC.2, eQ, eU] at this
    exact this
  · -- {p, x} ~ {p', y}: ν̃_p(x) = y'.
    have := h3
    unfold NuR at this
    rw [tw_tw] at this
    exact this
  · -- {p', x} ~ {p', y}: the flip image of μ_p(x') = y'.
    have := h2
    unfold MuR at this
    rw [← hC.2, eQ, eW] at this
    exact this

/-- Lemma 2B, the other orientation: μ_p crossed and ν̃_p straight is impossible.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem lemma2B' (hC : FlipConway X) {p x y : Fin 14} (hx : half x ≠ half p)
    (hy : half y ≠ half p)
    (h1 : MuR X p x (tw14 y)) (h2 : MuR X p (tw14 x) y)
    (h3 : NuR X p x y) (h4 : NuR X p (tw14 x) (tw14 y)) : False := by
  refine lemma2B hC (y := tw14 y) hx (by rw [half_tw]; exact hy) h1 ?_ ?_ h4
  · rw [tw_tw]; exact h2
  · rw [tw_tw]; exact h3

end twoB

/-! ## BP -/

section bp
variable {X : Matrix 84 84}

/-- If T is a union of blocks at edge i and v avoids edge i with |v ∩ P_T| = |T|, then v has no
    neighbour {2i or 2i+1, z} with z ∈ P_T (k = 14, through `blockLaw`).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bp_gen (hX : ConwayAdj (block_A X)) {i : Fin 7} {T : Fin 7 → Bool}
    (hTi : T i = false) (hB : BlockClosed X i T) {v : Fin 84} (hv : onI i v = 0)
    (hfull : tcv T v = cardT T) {y : Fin 84} (hy : onI i y = 1) (hTy : T (ot i y) = true) :
    X v y = 0 := by
  have hL := blockLaw hX hTi hB v hv
  have h0 : sumFin (fun y => onI i y * tb T (ot i y) * X v y) = 0 := by omega
  have h := sumFin_eq_zero_of h0 y
  have ht : tb T (ot i y) = 1 := by unfold tb; rw [if_pos hTy]
  rw [hy, ht] at h
  omega

/-- BP (k = 14).  If {s, s'} is a union of blocks at edge i and v has its points on edges s and
    s', then v has no neighbour meeting edge i whose other point lies on edge s or s'.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bp (hX : ConwayAdj (block_A X)) {i s s' : Fin 7} (hsi : s ≠ i) (hs'i : s' ≠ i)
    (hss : s ≠ s') (hB : BlockClosed X i (pairT s s')) {v : Fin 84}
    (hva : pairT s s' (ea v) = true) (hvb : pairT s s' (eb v) = true) {y : Fin 84}
    (hy : onI i y = 1) (hTy : pairT s s' (ot i y) = true) : X v y = 0 := by
  have hTi := pairT_out i s s' hsi hs'i
  have hai : ea v ≠ i := fun e => by rw [e, hTi] at hva; exact absurd hva (by decide)
  have hbi : eb v ≠ i := fun e => by rw [e, hTi] at hvb; exact absurd hvb (by decide)
  have hfull : tcv (pairT s s') v = cardT (pairT s s') := by
    unfold tcv tb
    rw [if_pos hva, if_pos hvb, pairT_card s s' hss]
  exact bp_gen hX hTi hB (onI_zero i v hai hbi) hfull hy hTy

/-- BP, star-map reading.  For x on edge s, y on edge s' and q on edge i, with {s, s'} a union
    of blocks at edge i: μ_x(q) ≠ y, and {x, y} is not adjacent to {x', q} (ν̃_x(y) ∉ E_i).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bp_star (hX : ConwayAdj (block_A X)) {i s s' : Fin 7} (hsi : s ≠ i) (hs'i : s' ≠ i)
    (hss : s ≠ s') (hB : BlockClosed X i (pairT s s')) {x y q : Fin 14} (hx : half x = s)
    (hy : half y = s') (hq : half q = i) :
    X (fv x q) (fv x y) = 0 ∧ X (fv x y) (fv (tw14 x) q) = 0 := by
  have hxy : half x ≠ half y := by rw [hx, hy]; exact hss
  have hvT : pairT s s' (ea (fv x y)) = true ∧ pairT s s' (eb (fv x y)) = true := by
    rcases fv_edges x y hxy with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, hx, hy]; exact pairT_in s s'
    · rw [ha, hb, hx, hy]; exact ⟨(pairT_in s s').2, (pairT_in s s').1⟩
  have hqx : half q ≠ half x := by rw [hq, hx]; exact fun e => hsi e.symm
  have hqx' : half q ≠ half (tw14 x) := by rw [half_tw]; exact hqx
  have hs : pairT s s' s = true := (pairT_in s s').1
  have o1 := fv_on q x hqx
  have o2 := fv_on q (tw14 x) hqx'
  rw [hq] at o1 o2
  rw [half_tw, hx] at o2
  rw [hx] at o1
  refine ⟨?_, ?_⟩
  · rw [X_symm hX, fv_symm x q]
    exact bp hX hsi hs'i hss hB hvT.1 hvT.2 o1.1 (by rw [o1.2]; exact hs)
  · rw [fv_symm (tw14 x) q]
    exact bp hX hsi hs'i hss hB hvT.1 hvT.2 o2.1 (by rw [o2.2]; exact hs)

end bp

/-! ## Axiom audit -/

#print axioms tw_tw
#print axioms fv_symm
#print axioms fv_pts
#print axioms fv_tw_ne
#print axioms fv_flip
#print axioms fv_edges
#print axioms fv_on
#print axioms onI_zero
#print axioms pairT_card
#print axioms pairT_out
#print axioms pairT_in
#print axioms triple_le
#print axioms common3
#print axioms twoB_core
#print axioms lemma2B
#print axioms lemma2B'
#print axioms bp_gen
#print axioms bp
#print axioms bp_star

end Z2TwoBlock
end Matrix99
