/-
  Conway/Z2Partner.lean

  The partner pairing of a `flip84`-invariant Conway residual (facts 3.1 and 3.3 of
  docs/hZ2_block_analysis.md).  Let X : Matrix 84 84 with `ConwayAdj (block_A X)` and
  X (flip84 y) (flip84 z) = X y z.  Then `tau0` is an involutory automorphism of
  `block_A X` with the unique fixed vertex `rootV`, and:

  * `X_self_flip`: X y (flip84 y) = 0 (no far vertex is adjacent to its image);
  * `partner`: the two common neighbours of farV y and farV (flip84 y) are far vertices
    farV z, farV (flip84 z) forming one `flip84`-orbit, and there is no other.

  So the 42 `flip84`-orbits of the residual are paired: each orbit O has a partner orbit
  O* with every vertex of O adjacent to both vertices of O*.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.Z2Block

namespace Matrix99
open ConwayOrbit

namespace Z2Block

/-- No neighbour index lies in both the pair y and the pair flip84 y. -/
def disjCheck (y : Fin 84) : Bool :=
  (List.range 14).all fun b => !(ind b (nePair y) == 1 && ind b (nePair (flip84 y)) == 1)

theorem disj_check : (List.finRange 84).all disjCheck = true := by decide +kernel

theorem B_disj (b : Fin 14) (y : Fin 84) (h1 : B_val b y = 1) (h2 : B_val b (flip84 y) = 1) :
    False := by
  have h : disjCheck y = true := all_of_mem disj_check (List.mem_finRange y)
  unfold disjCheck at h
  have hb : (!(ind b.val (nePair y) == 1 && ind b.val (nePair (flip84 y)) == 1)) = true :=
    all_of_mem (p := fun c => !(ind c (nePair y) == 1 && ind c (nePair (flip84 y)) == 1)) h
      (List.mem_range.mpr b.isLt)
  rw [B_val_eq] at h1 h2
  rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2] at hb
  exact absurd hb (by decide)

section partner
variable {X : Matrix 84 84}

theorem tau0_iter : tau0^[2] = id := funext tau0_invol

/-- No far vertex is adjacent to its `flip84` image. -/
theorem X_self_flip (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (y : Fin 84) : X y (flip84 y) = 0 := by
  have hiff := adj_t_iff hX (tau0_aut X hinv) tau0_iter tau0_root tau0_fixed (farV y)
    (Ne.symm (rootV_ne_farV y))
  rw [tau0_far, eval_ff, eval_fr] at hiff
  rcases hX.2.2.1 (farV y) (farV (flip84 y)) with h0 | h1
  · rw [eval_ff] at h0; exact h0
  · rw [eval_ff] at h1; exact absurd (hiff.mp h1) (by decide)

/-- The partner orbit: the common neighbours of farV y and farV (flip84 y) are exactly
    farV z and farV (flip84 z) for some z. -/
theorem partner (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (y : Fin 84) :
    ∃ z : Fin 84, z ≠ flip84 z ∧ X y z = 1 ∧ X z (flip84 y) = 1 ∧ X y (flip84 z) = 1 ∧
      X (flip84 z) (flip84 y) = 1 ∧
      ∀ w : Fin 99, block_A X (farV y) w = 1 → block_A X w (farV (flip84 y)) = 1 →
        w = farV z ∨ w = farV (flip84 z) := by
  have hiso := tau0_aut X hinv
  have hne : farV y ≠ farV (flip84 y) := fun e => flip84_ne y (farV_inj e).symm
  have h0 : block_A X (farV y) (farV (flip84 y)) = 0 := by
    rw [eval_ff]; exact X_self_flip hX hinv y
  have hsum := PrimeOrbits.common_sum_nonadj hX hne h0
  obtain ⟨w, hw⟩ := NoOrder5.exists_pos
    (f := fun w => block_A X (farV y) w * block_A X w (farV (flip84 y))) (by omega)
  obtain ⟨hw1, hw2⟩ := Order3Fixed.prod_one hX hw
  rcases fin99_cases w with hr | ⟨b, hb⟩ | ⟨z, hz⟩
  · exfalso
    rw [hr, eval_fr] at hw1
    exact absurd hw1 (by decide)
  · exfalso
    rw [hb, eval_fn] at hw1
    rw [hb, eval_nf] at hw2
    exact B_disj b y hw1 hw2
  · subst hz
    have hz1 : block_A X (farV y) (farV (flip84 z)) = 1 := by
      have e := hiso (farV (flip84 y)) (farV z)
      rw [tau0_far, tau0_far, flip84_invol] at e
      rw [e, hX.2.1]; exact hw2
    have hz2 : block_A X (farV (flip84 z)) (farV (flip84 y)) = 1 := by
      have e := hiso (farV z) (farV y)
      rw [tau0_far, tau0_far] at e
      rw [e, hX.2.1]; exact hw1
    have hzz : farV z ≠ farV (flip84 z) := fun e => flip84_ne z (farV_inj e).symm
    refine ⟨z, fun e => flip84_ne z e.symm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_ff] at hw1; exact hw1
    · rw [eval_ff] at hw2; exact hw2
    · rw [eval_ff] at hz1; exact hz1
    · rw [eval_ff] at hz2; exact hz2
    · intro w' h1 h2
      if e1 : w' = farV z then exact Or.inl e1
      else if e2 : w' = farV (flip84 z) then exact Or.inr e2
      else
        exfalso
        exact Order3Fixed.no_three_common hX hne hzz (Ne.symm e1) (Ne.symm e2) hw1 hw2 hz1 hz2
          h1 h2

end partner

#print axioms X_self_flip
#print axioms partner

end Z2Block
end Matrix99
