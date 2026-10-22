/-
  ConwayLattice/GrandClassificationDisc.lean

  `Conway/GrandClassification.lean` without the hypotheses hT6 and hT27.

  `Matrix99.conway_no_z3_fpf` (ConwayLattice/Bridge.lean, the discriminant obstruction)
  excludes every fixed-point-free automorphism of order 3, so the t = 6 branch `NoZ3FpfT6`
  is a theorem, and the classification needs only hZ2, hP11 and hF3.

  `Matrix99.conway_no_z3_fixed3` (ConwayLattice/Fixed3Bridge.lean, the weighted discriminant
  obstruction) excludes every automorphism of order 3 with three fixed points, so hF3 is not
  needed either: `conway_aut_trivial_of_hZ2_hP11` depends on hZ2 and hP11 only.

  Status: PROVED (classical) for `noZ3FpfT6_holds`; the classifications remain conditional
  on the hypotheses they name (see the `#print axioms` lines).
-/
import Conway.GrandClassification
import ConwayLattice.Bridge
import ConwayLattice.Fixed3Bridge

namespace Matrix99

/-- The t = 6 branch (18 automorphism edges).  PROVED (classical). -/
theorem noZ3FpfT6_holds : NoZ3FpfT6 :=
  fun ⟨A, hA, g, hg, _⟩ => conway_no_z3_fpf ⟨A, hA, g, hg⟩

/-- Every automorphism of a Conway adjacency matrix is the identity, given hZ2, hP11 and hF3.
    hT6 and hT27 are no longer hypotheses.  Conditional (classical). -/
theorem conway_aut_trivial_of_hypotheses_disc
    (hZ2 : NoInvolutionOneFixed)
    (hP11 : Z11CnfUnsat)
    (hF3 : Z3Fixed3CnfUnsat)
    (A : Matrix99 Nat) (hA : ConwayAdj A) (g : Fin 99 → Fin 99)
    (hbij : Function.CBijective g) (hiso : ∀ i j, A (g i) (g j) = A i j) :
    g = id := by
  have h_cauchy := conway_cauchy_prime_reduction A hA (conway_literature_bounds hA hP11)
  have h_fpf := conway_no_z3_fpf
  have h_f3 := no_z3_fixed3_of_cnf_unsat hF3
  have h_eq : ∀ i, g i = i := fun i =>
    if hne : g i = i then hne
    else False.elim (by
      obtain ⟨h, hb, hi', hn, hcases⟩ := h_cauchy g hbij hiso ⟨i, hne⟩
      rcases hcases with ⟨h2, hfix1⟩ | h7 | ⟨h3, h3cases⟩
      · exact hZ2 ⟨A, hA, h, hb, h2, hfix1, hi'⟩
      · exact conway_no_z7_automorphism_kernel ⟨A, hA, h, hb, h7, hn, hi'⟩
      · rcases h3cases with hfpf | hfix3
        · exact h_fpf ⟨A, hA, h, ⟨hb, h3, hfpf, hi'⟩⟩
        · exact h_f3 ⟨A, hA, h, hb, h3, hfix3, hi'⟩)
  exact funext h_eq

/-- Every automorphism of a Conway adjacency matrix is the identity, given hZ2 and hP11.
    hF3, hT6 and hT27 are no longer hypotheses.  Conditional (classical). -/
theorem conway_aut_trivial_of_hZ2_hP11
    (hZ2 : NoInvolutionOneFixed)
    (hP11 : Z11CnfUnsat)
    (A : Matrix99 Nat) (hA : ConwayAdj A) (g : Fin 99 → Fin 99)
    (hbij : Function.CBijective g) (hiso : ∀ i j, A (g i) (g j) = A i j) :
    g = id := by
  have h_cauchy := conway_cauchy_prime_reduction A hA (conway_literature_bounds hA hP11)
  have h_fpf := conway_no_z3_fpf
  have h_f3 := conway_no_z3_fixed3
  have h_eq : ∀ i, g i = i := fun i =>
    if hne : g i = i then hne
    else False.elim (by
      obtain ⟨h, hb, hi', hn, hcases⟩ := h_cauchy g hbij hiso ⟨i, hne⟩
      rcases hcases with ⟨h2, hfix1⟩ | h7 | ⟨h3, h3cases⟩
      · exact hZ2 ⟨A, hA, h, hb, h2, hfix1, hi'⟩
      · exact conway_no_z7_automorphism_kernel ⟨A, hA, h, hb, h7, hn, hi'⟩
      · rcases h3cases with hfpf | hfix3
        · exact h_fpf ⟨A, hA, h, ⟨hb, h3, hfpf, hi'⟩⟩
        · exact h_f3 ⟨A, hA, h, hb, h3, hfix3, hi'⟩)
  exact funext h_eq

end Matrix99

#print axioms Matrix99.conway_no_z3_fixed3
#print axioms Matrix99.conway_aut_trivial_of_hZ2_hP11
#print axioms Matrix99.conway_no_z3_fpf
#print axioms Matrix99.noZ3FpfT6_holds
#print axioms Matrix99.conway_aut_trivial_of_hypotheses_disc
