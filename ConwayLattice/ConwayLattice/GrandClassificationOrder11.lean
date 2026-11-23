/-
  `conway_aut_trivial_of_hZ2_hP11` without hP11.

  A row-0-sorted order-11 orbit matrix would be returned by `Z11Kernel.search`
  (`search_hits`). That search is empty (`empty_0`). `conway_no_order11_fpf_of_no_sorted`
  turns the resulting absence of a sorted matrix into the graph-level statement, so the
  classification needs only hZ2.

  `no_rowZeroSorted` and `conway_literature_bounds_kernel` are PROVED (choice-free).
  `conway_aut_trivial_of_hZ2` is PROVED (classical): it uses `conway_no_z3_fpf` and
  `conway_no_z3_fixed3`. Axiom sets are the `#print axioms` lines.
-/
import Conway.GrandClassification
import Conway.Z11KernelHit
import Conway.Z11Kernel.E0
import ConwayLattice.Bridge
import ConwayLattice.Fixed3Bridge

namespace Matrix99

/-- No row-0-sorted order-11 orbit matrix. PROVED (choice-free). -/
theorem no_rowZeroSorted (M : Z11OrbitMatrix) (hs : Z11OrbitMatrix.RowZeroSorted M) : False :=
  Z11Kernel.search_hits M hs Z11Kernel.empty_0

/-- The literature bounds, with the order-11 clause coming from the kernel search.
    PROVED (choice-free). -/
theorem conway_literature_bounds_kernel {A : Matrix99 Nat} (hA : ConwayAdj A) :
    ConwayLiteratureBounds A where
  prime_order := fun g p hp hbij hiso hord hnt => by
    rcases PrimeOrbits.prime_order_cases hA hbij hiso hp hord hnt with h2 | h3 | h5 | h7 | h11
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
    · subst h5
      exact (NoOrder5.conway_no_order5 hA g hbij hiso hord hnt).elim
    · exact Or.inr (Or.inr h7)
    · subst h11
      exact (conway_no_order11_fpf_of_no_sorted (fun M hs => no_rowZeroSorted M hs)
        hA g hbij hiso hord (PrimeOrbits.order11_fpf hA hiso hord hnt)).elim
  involution_fixed := fun h hb hi h2 hnt =>
    InvolutionFixed.conway_involution_fixed hA h hb hi h2 hnt
  order3_fixed := fun h hb hi h3 hnt =>
    Order3Fixed.conway_order3_fixed hA h hb hi h3 hnt

/-- Every automorphism of a Conway adjacency matrix is the identity, given hZ2.
    hP11 is not a hypothesis. PROVED (classical). -/
theorem conway_aut_trivial_of_hZ2
    (hZ2 : NoInvolutionOneFixed)
    (A : Matrix99 Nat) (hA : ConwayAdj A) (g : Fin 99 → Fin 99)
    (hbij : Function.CBijective g) (hiso : ∀ i j, A (g i) (g j) = A i j) :
    g = id := by
  have h_cauchy := conway_cauchy_prime_reduction A hA (conway_literature_bounds_kernel hA)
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

#print axioms Matrix99.no_rowZeroSorted
#print axioms Matrix99.conway_literature_bounds_kernel
#print axioms Matrix99.conway_aut_trivial_of_hZ2
