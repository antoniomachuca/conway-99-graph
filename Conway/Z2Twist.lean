/-
  Conway/Z2Twist.lean

  The twisted-edge exclusion, found while reading the LP certificates of the integer step of
  prompt 31b (docs/hz2_paths/37_even_block.md §7).

  * `no_twist` (k-general, needs only flip84-invariance): at an anchor p, for a point x off the
    edge of p, the relations ν̃_p(x) = μ_p(x') and ν̃_p(x') = μ_p(x) do not hold together, i.e.
    ν̃_p ≠ μ_p ∘ τ on the edge of x.  {p, x} and {p', x} would have the three common neighbours
    x, {p, μ_p x} and {p', ν̃_p(x)'}.  `Z2TwoBlock.lemma2B` is the case μ_p(x') = μ_p(x)' (μ_p
    maps the edge of x onto an edge); here μ_p(x) and μ_p(x') are arbitrary.  The proof is the
    proof of `lemma2B` with the fourth vertex {p', ν̃_p(x)'} in place of {p', μ_p(x)}.

  Status: all three theorems PROVED (choice-free), axioms [propext, Quot.sound], as printed by
  `lake build Conway.Z2Twist` and `lake env lean Conway/Z2Twist.lean` (2026-10-30).  The lemma
  removes 19 of the 318 classes of (5,1) stars of note 37 §7.3.  It excludes no block pattern,
  refutes no residual and does not prove hZ2.
-/
import Conway.Z2TwoBlock

namespace Matrix99
open ConwayOrbit

namespace Z2Twist
open Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge Z2Q0Deg3 Z2BlockLaw Z2TwoBlock

/-- A far vertex through p is not a far vertex through p'.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fv_ne_tw : ∀ p y w : Fin 14, half y ≠ half p → half w ≠ half p →
    fv p y ≠ fv (tw14 p) w := by
  decide +kernel

/-- The twisted-edge exclusion (k-general).  For x off the edge of p and any y, z off that edge,
    μ_p(x) = y, μ_p(x') = z, ν̃_p(x) = z, ν̃_p(x') = y do not hold together.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem no_twist {X : Matrix 84 84} (hC : FlipConway X) {p x y z : Fin 14}
    (hx : half x ≠ half p) (hy : half y ≠ half p) (hz : half z ≠ half p)
    (h1 : MuR X p x y) (h2 : MuR X p (tw14 x) z)
    (h3 : NuR X p x z) (h4 : NuR X p (tw14 x) y) : False := by
  have hpx : half p ≠ half x := fun e => hx e.symm
  have hpy : half p ≠ half y := fun e => hy e.symm
  have hpz : half p ≠ half z := fun e => hz e.symm
  have hpx' : half p ≠ half (tw14 x) := by rw [half_tw]; exact hpx
  have hp'y' : half (tw14 p) ≠ half (tw14 y) := by rw [half_tw, half_tw]; exact hpy
  -- P = {p, x}, Q = {p', x} = flip {p, x'}, U = {p, y}, W = {p', z'} = flip {p, z}.
  have eQ : flip84 (fv p (tw14 x)) = fv (tw14 p) x := by rw [fv_flip p (tw14 x) hpx', tw_tw]
  have eU : flip84 (fv (tw14 p) (tw14 y)) = fv p y := by
    rw [fv_flip (tw14 p) (tw14 y) hp'y', tw_tw, tw_tw]
  have eW : flip84 (fv p z) = fv (tw14 p) (tw14 z) := fv_flip p z hpz
  have hQ : pin x.val (fv (tw14 p) x) = 1 :=
    (fv_pts (tw14 p) x (by rw [half_tw]; exact hpx)).2
  have hUW : fv p y ≠ fv (tw14 p) (tw14 z) :=
    fv_ne_tw p y (tw14 z) hy (by rw [half_tw]; exact hz)
  refine twoB_core hC.1 (P := fv p x) (Q := fv (tw14 p) x) (U := fv p y)
    (W := fv (tw14 p) (tw14 z)) (b := x) (fv_pts p x hpx).2 hQ (fv_tw_ne p x hpx) hUW h1 ?_ h3 ?_
  · -- {p', x} ~ {p, y}: the flip image of ν̃_p(x') = y.
    have := h4
    unfold NuR at this
    rw [← hC.2, eQ, eU] at this
    exact this
  · -- {p', x} ~ {p', z'}: the flip image of μ_p(x') = z.
    have := h2
    unfold MuR at this
    rw [← hC.2, eQ, eW] at this
    exact this

/-- `lemma2B` is the case z = y' of `no_twist`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem lemma2B_of_no_twist {X : Matrix 84 84} (hC : FlipConway X) {p x y : Fin 14}
    (hx : half x ≠ half p) (hy : half y ≠ half p)
    (h1 : MuR X p x y) (h2 : MuR X p (tw14 x) (tw14 y))
    (h3 : NuR X p x (tw14 y)) (h4 : NuR X p (tw14 x) y) : False :=
  no_twist hC hx hy (by rw [half_tw]; exact hy) h1 h2 h3 h4

end Z2Twist
end Matrix99

#print axioms Matrix99.Z2Twist.fv_ne_tw
#print axioms Matrix99.Z2Twist.no_twist
#print axioms Matrix99.Z2Twist.lemma2B_of_no_twist
