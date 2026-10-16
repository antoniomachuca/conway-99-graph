/-
  Conway's 99-Graph Problem: Conditional Automorphism Classification

  Every open input is an explicit, precisely stated, named hypothesis of the
  main theorem `conway_aut_trivial_of_hypotheses`.

  Status table (Strict Four-State Taxonomy, AGENTS.md):
  - `conway_aut_trivial_of_hypotheses`: COMPILED (conditional reduction; its
    conclusion follows inside the kernel from the five hypotheses below).
    Axioms: [propext, Quot.sound].
  - `conway_z3_fpf_trace_dichotomy_holds` (formerly hypothesis hDich):
    PROVED (choice-free, [propext, Quot.sound]) in Conway/Z3FpfTraceDichotomy.lean
    via T ≡ 6 (mod 7) (square-zero trace over F_7, Conway/SquareZeroTrace.lean)
    and T ≡ 0 (mod 3) (triangle-tuple orbit count).
  - `conway_no_z7_deduction`, `conway_no_order_14_deduction`: PROVED
    (unconditional kernel results via Z7FinalClosure / Z2Classification).
  - Lemmas `conway_no_order_14_analytical_trace_deduction`,
    `conway_no_frob21_orbit_row4_deduction`, `conway_divisible_by_7_excluded`,
    `conway_parity_rigidity_deduction`, `conway_no_order_4_group_deduction`,
    `conway_no_dihedral_group_deduction`: arithmetic/propositional steps only;
    their graph-level premises (Cesarz–Woldar / Crnković–Maksimović) are NOT
    derived in Lean.

  Hypotheses of the main theorem:
  - hLit  (`ConwayLiteratureBoundsNarrow A`): literature input, PENDING.
          Only involution_fixed remains (Makhnev–Minakova 2004 Thm 1).
          The former prime_order clause (p ∈ {2,3,7}) is derived in Lean from
          `PrimeOrbits.prime_order_cases` (p ∈ {2,3,5,7,11}),
          `NoOrder5.conway_no_order5`, `PrimeOrbits.order11_fpf` and hP11;
          order3_fixed by `Order3Fixed.conway_order3_fixed`.  All PROVED
          (choice-free).  Source audit: docs/hLit_source_audit.md.
  - hP11  (`Z11CnfUnsat`): the Lean-exported order-11 orbit-matrix CNF
          `cnfZ11` (lake exe z11cnf) is unsatisfiable.  Lean side PROVED
          (choice-free): Conway/Z11OrbitMatrix.lean, Conway/Z11Relabel.lean,
          Conway/Z11CNF.lean (`no_order11_fpf_of_cnf`).  Refutation PENDING
          (runs started 2026-10-16 on omarchy, ~/conway_kit/z11_lean_20261016).
          Replaces the Behbahani–Lam 2011 computer-search input for p = 11.
  - hZ2   (`NoInvolutionOneFixed`): open in the reviewed literature.  PENDING.
  - hF3   (`Z3Fixed3CnfUnsat`): the two Lean-exported fixed-3 orbit-matrix
          CNFs `cnfFixed3 4`, `cnfFixed3 18` are unsatisfiable.  Lean side
          PROVED (choice-free): Conway/Z3Fixed3Trace.lean (tr B ∈ {4, 18}) and
          Conway/Z3Fixed3CNF.lean (soundness).  Refutations PENDING (runs
          started 2026-10-16 on omarchy).  The older Python-encoder DRAT
          certificates under proofs/z3_fixed3/ are INVALID.
  - hT6   (`Z3FpfT6CnfUnsat`): the six Lean-exported t = 6 CNFs are
          unsatisfiable.  The Lean side (normal form, exhaustive split n ≤ 5,
          CNF soundness) is PROVED (choice-free); the refutations are
          PENDING (solver runs started 2026-10-16).  Formerly `NoZ3FpfT6`.
          An earlier Python-encoder campaign left no verifiable certificate.
  - hT27  (`Z3FpfT27CnfUnsat`): exactly the six Lean-exported CNFs
          (cnfB 6/7/8/9/11, cnfS10) refuted by CaDiCaL + drat-trim
          (proofs/z3_fpf_t27/, all `s UNSATISFIABLE` / `s VERIFIED`).
          PROVED at CNF scope only — the DRAT proofs are not replayed in the
          kernel; the Lean-side bridge `conway_no_z3_fpf_t27_of_cnf` is PROVED.
-/
import Conway.Matrix
import Conway.Z7FinalClosure
import Conway.Z2Classification
import Conway.CesarzWoldarTheorems
import Conway.ParityRigidity
import Conway.CauchyReduction
import Conway.Z3FpfNonExistence
import Conway.Z3Fixed3NonExistence
import Conway.Z3FpfCNFT27
import Conway.Z3FpfTraceDichotomy
import Conway.Z3FpfCNFT6
import Conway.Z3Fixed3CNF
import Conway.PrimeOrbits
import Conway.NoOrder5
import Conway.Order3Fixed
import Conway.Z11CNF

namespace Matrix99

open ConwayOrbit

/-- Number of automorphism edges `x → g x` of a Z3-fpf candidate;
    definitionally equal to the edge-count form used in
    `Z3FpfGroupRing.CnfT27.conway_no_z3_fpf_t27_of_cnf`. -/
def autEdgeCount (A : Matrix99 Nat) (g : Fin 99 → Fin 99) : Nat :=
  sumFin (fun x : Fin 99 => if A x (g x) = 1 then (1 : Nat) else 0)

/-- H_Z2: open in the reviewed literature. -/
def NoInvolutionOneFixed : Prop := ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧
  ∃ t : Fin 99 → Fin 99,
    Function.Bijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
    (∀ i j, A (t i) (t j) = A i j)

/-- Trace dichotomy statement: T ∈ {6,27} triangle orbits, i.e. 18 or 81
    automorphism edges.  Proved below (`conway_z3_fpf_trace_dichotomy_holds`). -/
def Z3FpfTraceDichotomy : Prop := ∀ (A : Matrix99 Nat) (g : Fin 99 → Fin 99),
  ConwayAdj A → IsZ3FpfAutomorphism A g →
  autEdgeCount A g = 18 ∨ autEdgeCount A g = 81

/-- The trace dichotomy holds for every Conway adjacency matrix.
    Status: PROVED (choice-free, [propext, Quot.sound]). -/
theorem conway_z3_fpf_trace_dichotomy_holds : Z3FpfTraceDichotomy :=
  fun A g hA hg => conway_z3_fpf_trace_dichotomy A g hA hg

/-- Statement of the t = 6 branch (6 triangle orbits, 18 automorphism edges). -/
def NoZ3FpfT6 : Prop := ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧
  ∃ g : Fin 99 → Fin 99, IsZ3FpfAutomorphism A g ∧ autEdgeCount A g = 18

/-- Narrowed literature input (hLit).  Orders other than 2, 3, 5, 7, 11 are
    excluded in Lean (`PrimeOrbits.prime_order_cases`), order 5 by
    `NoOrder5.conway_no_order5`, order 7 by `conway_no_z7_automorphism_kernel`,
    order 11 by `PrimeOrbits.order11_fpf` + `no_order11_fpf_of_cnf` (given
    hP11); order-3 automorphisms have 0 or 3 fixed points
    (`Order3Fixed.conway_order3_fixed`).  Only involution_fixed remains. -/
structure ConwayLiteratureBoundsNarrow (A : Matrix99 Nat) : Prop where
  involution_fixed : ∀ (h : Fin 99 → Fin 99), Function.Bijective h → (∀ i j, A (h i) (h j) = A i j) →
    h^[2] = id → (∃ i, h i ≠ i) → HasExactlyOneFixedPoint h

/-- H_p11: the Lean-exported order-11 orbit-matrix CNF is unsatisfiable.
    External; PENDING until certified. -/
def Z11CnfUnsat : Prop := ¬ ConwayCNF.Satisfiable Z11OrbitMatrix.Cnf.cnfZ11.2

/-- The narrowed input (plus hP11) implies the original `ConwayLiteratureBounds`.
    Status: PROVED (choice-free) as an implication. -/
theorem literatureBounds_of_narrow {A : Matrix99 Nat} (hA : ConwayAdj A)
    (hP11 : Z11CnfUnsat) (hN : ConwayLiteratureBoundsNarrow A) : ConwayLiteratureBounds A where
  prime_order := fun g p hp hbij hiso hord hnt => by
    rcases PrimeOrbits.prime_order_cases hA hbij hiso hp hord hnt with h2 | h3 | h5 | h7 | h11
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
    · subst h5
      exact (NoOrder5.conway_no_order5 hA g hbij hiso hord hnt).elim
    · exact Or.inr (Or.inr h7)
    · subst h11
      exact (no_order11_fpf_of_cnf hP11 hA g hbij hiso hord (PrimeOrbits.order11_fpf hA hiso hord hnt)).elim
  involution_fixed := hN.involution_fixed
  order3_fixed := fun h hb hi h3 hnt => Order3Fixed.conway_order3_fixed hA h hb hi h3 hnt

/-- H_f3: the two Lean-exported fixed-3 orbit-matrix CNFs (`lake exe
    z3fixed3cnf`) are unsatisfiable.  External; PENDING until certified. -/
def Z3Fixed3CnfUnsat : Prop :=
  ¬ ConwayCNF.Satisfiable (Z3Fixed3OrbitMatrix.Cnf.cnfFixed3 4).2 ∧
  ¬ ConwayCNF.Satisfiable (Z3Fixed3OrbitMatrix.Cnf.cnfFixed3 18).2

/-- No fixed-3 orbit matrix, given the two CNF refutations.
    Status: PROVED (choice-free) as an implication. -/
theorem no_fixed3_orbit_matrix_of_cnf_unsat (h : Z3Fixed3CnfUnsat) :
    ¬ HasZ3Fixed3OrbitMatrix :=
  Z3Fixed3OrbitMatrix.Cnf.no_fixed3_orbit_matrix_of_cnf h.1 h.2

/-- H_t6: exactly the six Lean-exported t = 6 CNFs (`lake exe z3t6cnf`) are
    unsatisfiable.  External; PENDING until certified (runs started
    2026-10-16 on omarchy, ~/conway_kit/t6_lean_20261016). -/
def Z3FpfT6CnfUnsat : Prop :=
  ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6.cnfT6 0).2 ∧
  ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6.cnfT6 1).2 ∧
  ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6.cnfT6 2).2 ∧
  ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6.cnfT6 3).2 ∧
  ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6.cnfT6 4).2 ∧
  ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6.cnfT6 5).2

/-- The t = 6 branch follows from the six CNF refutations.
    Status: PROVED (choice-free) as an implication; bridge
    `conway_no_z3_fpf_t6_of_cnf` in Conway/Z3FpfCNFT6.lean. -/
theorem no_z3_fpf_t6_of_cnf_unsat (h : Z3FpfT6CnfUnsat) : NoZ3FpfT6 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact Z3FpfGroupRing.CnfT6.conway_no_z3_fpf_t6_of_cnf h0 h1 h2 h3 h4 h5

/-- H_t27: exactly the six Lean-exported CNFs refuted by CaDiCaL + drat-trim
    (external; see proofs/z3_fpf_t27/). -/
def Z3FpfT27CnfUnsat : Prop :=
  ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT27.cnfB 6).2 ∧
  ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT27.cnfB 7).2 ∧
  ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT27.cnfB 8).2 ∧
  ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT27.cnfB 9).2 ∧
  ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT27.cnfB 11).2 ∧
  ¬ ConwayCNF.Satisfiable Z3FpfGroupRing.CnfT27.cnfS10.2

/--
  Conditional exclusion of fixed-point-free order-3 automorphisms:
  the PROVED trace dichotomy forces autEdgeCount ∈ {18, 81}; the t = 6 branch is
  excluded by hT6; the t = 27 branch reduces, through the PROVED Lean→CNF
  bridge `conway_no_z3_fpf_t27_of_cnf`, to the unsatisfiability of the six
  exported CNFs asserted by hT27.
  Status: COMPILED (conditional on hT6, hT27).  Axioms: [propext, Quot.sound].
-/
theorem conway_no_z3_fpf_of_hypotheses
    (hT6 : Z3FpfT6CnfUnsat) (hT27 : Z3FpfT27CnfUnsat) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧
      ∃ g : Fin 99 → Fin 99, IsZ3FpfAutomorphism A g := by
  rintro ⟨A, hA, g, hg⟩
  rcases conway_z3_fpf_trace_dichotomy_holds A g hA hg with h18 | h81
  · exact no_z3_fpf_t6_of_cnf_unsat hT6 ⟨A, hA, g, hg, h18⟩
  · obtain ⟨h6, h7, h8, h9, h11, h10⟩ := hT27
    have h81' :
        sumFin (fun x : Fin 99 => if A x (g x) = 1 then (1 : Nat) else 0) = 81 :=
      h81
    exact Z3FpfGroupRing.CnfT27.conway_no_z3_fpf_t27_of_cnf h6 h7 h8 h9 h11 h10
      ⟨A, hA, g, hg, h81'⟩

/--
  Unconditional kernel exclusion of order-7 automorphisms, restated at a
  single matrix.  Status: PROVED (via `conway_no_z7_automorphism_kernel`).
-/
theorem conway_no_z7_deduction (A : Matrix99 Nat) (hA : ConwayAdj A)
    (g : Fin 99 → Fin 99)
    (hbij : Function.Bijective g)
    (hiso : ∀ i j, A (g i) (g j) = A i j)
    (hord : g^[7] = id)
    (hnt : ∃ i, g i ≠ i) : False := by
  have hex : ∃ (A' : Matrix99 Nat), ConwayAdj A' ∧
    ∃ (s : Fin 99 → Fin 99),
      (Function.Bijective s) ∧
      (s^[7] = id) ∧
      (∃ i, s i ≠ i) ∧
      (∀ i j, A' (s i) (s j) = A' i j) :=
    ⟨A, hA, g, hbij, hord, hnt, hiso⟩
  exact conway_no_z7_automorphism_kernel hex

/--
  Unconditional kernel exclusion of order-14 automorphisms (g^[14] = id with
  g^[2] ≠ id and g^[7] ≠ id), restated at a single matrix.
  Status: PROVED (via `conway_no_order_14_automorphism`).
-/
theorem conway_no_order_14_deduction (A : Matrix99 Nat) (hA : ConwayAdj A)
    (g : Fin 99 → Fin 99)
    (hbij : Function.Bijective g)
    (hiso : ∀ i j, A (g i) (g j) = A i j)
    (hord : g^[14] = id)
    (h2_nt : ∃ i, g^[2] i ≠ i)
    (h7_nt : ∃ i, g^[7] i ≠ i) : False := by
  have hex : ∃ (A' : Matrix99 Nat), ConwayAdj A' ∧
    ∃ (s : Fin 99 → Fin 99),
      (Function.Bijective s) ∧
      (s^[14] = id) ∧
      (∃ i, s^[2] i ≠ i) ∧
      (∃ i, s^[7] i ≠ i) ∧
      (∀ i j, A' (s i) (s j) = A' i j) :=
    ⟨A, hA, g, hbij, hord, h2_nt, h7_nt, hiso⟩
  exact conway_no_order_14_automorphism hex

/--
  Arithmetic step only (Cesarz & Woldar 2025, Thm 3.11): the trace equation
  14 + 3a - 4(14 - a) = 20 has no integer solution.  The derivation of this
  equation from a putative order-14 automorphism is NOT formalized in Lean;
  this lemma excludes nothing by itself.
-/
theorem conway_no_order_14_analytical_trace_deduction (a : Int)
    (h_trace : 14 + 3 * a - 4 * (14 - a) = 20) : False :=
  cesarz_woldar_thm_3_11_trace_int a h_trace

/--
  Arithmetic step only (Cesarz & Woldar 2025, Prop 4.14): the row-4 valency
  equation 14 = 4 + 2a + 2c + 2d + 2f is impossible by parity.  The derivation
  of `Frob21OrbitRow4` from a Frob(21) action on the graph is NOT formalized
  in Lean; this lemma excludes nothing by itself.
-/
theorem conway_no_frob21_orbit_row4_deduction (a b c d e f : Nat)
    (h_row : Frob21OrbitRow4 a b c d e f) : False :=
  cesarz_woldar_prop_4_14_orbit_partition_impossible a b c d e f h_row

/--
  Propositional step only: given the Cesarz–Woldar alternative "Z_7 or
  Frob(21)", the parity refutation of Frob(21), and a refutation of Z_7,
  derive False.  None of the three premises is derived from the graph in Lean.
-/
theorem conway_divisible_by_7_excluded
    (is_z7 : Prop) (is_frob21 : Prop)
    (h_candidates : is_z7 ∨ is_frob21)
    (h_frob_partition : is_frob21 → ∃ a b c d e f : Nat, Frob21OrbitRow4 a b c d e f)
    (h_no_z7 : is_z7 → False) : False := by
  have hz7 : is_z7 := cesarz_woldar_divisible_by_7_reduces_to_z7 is_z7 is_frob21 h_candidates h_frob_partition
  exact h_no_z7 hz7

/--
  Arithmetic step only (Cesarz & Woldar 2025, Cor 3.13; Crnković–Maksimović
  2020): under the abstract bounds `ConwayAutGroupBounds`, an even group order
  must equal 2.  The bounds themselves are not derived from the graph in Lean.
-/
theorem conway_parity_rigidity_deduction (order_G : Nat)
    (h_bounds : ConwayAutGroupBounds order_G)
    (h_even : 2 ∣ order_G) : order_G = 2 :=
  conway_parity_rigidity order_G h_bounds h_even

/--
  Arithmetic step only: under `ConwayAutGroupBounds`, no order-4 subgroup
  divides the group order.  The bounds are not derived from the graph in Lean.
-/
theorem conway_no_order_4_group_deduction (order_G : Nat)
    (h_bounds : ConwayAutGroupBounds order_G)
    (h_even : 2 ∣ order_G) (h_sub4 : 4 ∣ order_G) : False :=
  conway_parity_rigidity_no_order_4 order_G h_bounds h_even h_sub4

/--
  Arithmetic step only: under `ConwayAutGroupBounds`, no dihedral group
  D_{2k} (k ≥ 2) embeds.  The bounds are not derived from the graph in Lean.
-/
theorem conway_no_dihedral_group_deduction (order_G : Nat)
    (h_bounds : ConwayAutGroupBounds order_G)
    (h_even : 2 ∣ order_G) (k : Nat) (hk : 2 ≤ k)
    (h_sub : (2 * k) ∣ order_G) : False :=
  conway_parity_rigidity_no_dihedral order_G h_bounds h_even k hk h_sub

/--
  Conditional Automorphism Classification (COMPILED — conditional reduction):
  every automorphism of a matrix A satisfying `ConwayAdj A` is the identity,
  conditional on the five named hypotheses documented in the module header:
  literature spectrum/fixed-point bounds (hLit), no 1-fixed-point involution
  (hZ2), the two fixed-3 orbit-matrix CNF refutations (hF3), the open t = 6 branch (hT6),
  and the six externally refuted t = 27 CNFs (hT27).  The fpf trace
  dichotomy is proved (`conway_z3_fpf_trace_dichotomy_holds`).  Order 7 is refuted unconditionally in the kernel
  (`conway_no_z7_automorphism_kernel`).
-/
theorem conway_aut_trivial_of_hypotheses
    (hLit : ∀ (A : Matrix99 Nat), ConwayAdj A → ConwayLiteratureBoundsNarrow A)
    (hZ2 : NoInvolutionOneFixed)
    (hP11 : Z11CnfUnsat)
    (hF3 : Z3Fixed3CnfUnsat)
    (hT6 : Z3FpfT6CnfUnsat) (hT27 : Z3FpfT27CnfUnsat)
    (A : Matrix99 Nat) (hA : ConwayAdj A) (g : Fin 99 → Fin 99)
    (hbij : Function.Bijective g) (hiso : ∀ i j, A (g i) (g j) = A i j) :
    g = id := by
  have h_cauchy := conway_cauchy_prime_reduction A hA (literatureBounds_of_narrow hA hP11 (hLit A hA))
  have h_fpf := conway_no_z3_fpf_of_hypotheses hT6 hT27
  have h_f3 := conway_no_z3_fixed3_automorphism_of_orbit_matrix_nonexistence
    (no_fixed3_orbit_matrix_of_cnf_unsat hF3)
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

#print axioms conway_z3_fpf_trace_dichotomy_holds
#print axioms literatureBounds_of_narrow
#print axioms no_order11_fpf_of_cnf
#print axioms no_fixed3_orbit_matrix_of_cnf_unsat
#print axioms no_z3_fpf_t6_of_cnf_unsat
#print axioms conway_no_z3_fpf_of_hypotheses
#print axioms conway_no_z7_deduction
#print axioms conway_no_order_14_deduction
#print axioms conway_no_order_14_analytical_trace_deduction
#print axioms conway_no_frob21_orbit_row4_deduction
#print axioms conway_divisible_by_7_excluded
#print axioms conway_parity_rigidity_deduction
#print axioms conway_no_order_4_group_deduction
#print axioms conway_no_dihedral_group_deduction
#print axioms conway_aut_trivial_of_hypotheses

end Matrix99
