/-
  Conway's 99-Graph Problem: Conditional Automorphism Classification

  Every open input is an explicit, precisely stated, named hypothesis of the
  main theorem `conway_aut_trivial_of_hypotheses`.

  Status table (Strict Four-State Taxonomy, AGENTS.md):
  - `conway_aut_trivial_of_hypotheses`: COMPILED (conditional reduction; its
    conclusion follows inside the kernel from the five hypotheses below:
    hZ2, hP11, hF3, hT6, hT27).  hLit (literature bounds) was removed on
    2026-10-17: every clause is now a Lean theorem (`conway_literature_bounds`).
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
  - (former hLit) `ConwayLiteratureBounds A` is now the theorem
          `conway_literature_bounds` (given hP11), PROVED (choice-free):
          prime_order from `PrimeOrbits.prime_order_cases`,
          `NoOrder5.conway_no_order5`, `PrimeOrbits.order11_fpf` and hP11;
          involution_fixed by `InvolutionFixed.conway_involution_fixed`;
          order3_fixed by `Order3Fixed.conway_order3_fixed`.
          Source audit: docs/hLit_source_audit.md.
  - hP11  (`Z11CnfUnsat`): the Lean-exported order-11 orbit-matrix CNF
          `cnfZ11` (lake exe z11cnf) is unsatisfiable.  Lean side PROVED
          (choice-free): Conway/Z11OrbitMatrix.lean, Conway/Z11Relabel.lean,
          Conway/Z11CNF.lean (`no_order11_fpf_of_cnf`).  Refutation PROVED at
          CNF scope: CaDiCaL and Kissat `s UNSATISFIABLE`, both DRAT proofs
          `s VERIFIED` by drat-trim (proofs/z11_order11/).
          Replaces the Behbahani–Lam 2011 computer-search input for p = 11.
  - hZ2   (`NoInvolutionOneFixed`): open in the reviewed literature.  PENDING.
          Six elementary second-level graph configurations are excluded in
          Conway/Z2PartnerStructure.lean by partner reciprocity and uniqueness,
          PROVED (choice-free), axioms [propext, Quot.sound].
          Conway/Z2NoTwin.lean: `Z2NoTwin.noTwin` (no flip-invariant Conway
          residual is twin) and `Z2NoTwin.noInvolution_iff_case10` (hZ2 iff
          cases 1 and 0 admit no residual) are PROVED (choice-free), axioms
          [propext, Quot.sound].  Case 2 is not needed for hZ2.
          `noInvolutionOneFixed_of_cnf12` (`Z2Block.noInvolution_of_cnf12`,
          Conway/Z2TwinBridge.lean) requires refutations of only the 12
          Lean-exported CNFs of `Z2Block.remainingSubcases10`: the 16 case-1 and
          case-0 subcases minus the 4 partner-reuse exclusions c1_s0, c1_s2,
          c0_s0, c0_s44.  PROVED (choice-free) as an implication, axioms
          [propext, Quot.sound]; the 12 refutations are PENDING.
          Earlier routes, also PROVED (choice-free) as implications with axioms
          [propext, Quot.sound]: `noInvolutionOneFixed_of_cnf17` (17 CNFs),
          `noInvolutionOneFixed_of_cnf13` (the same 12 CNFs and the all-twin CNF
          `cnfZ2T`, Conway/Z2TwinBridge.lean) and
          `noInvolutionOneFixed_of_cnf14_25` (14 second-level CNFs and the 25
          third-level CNFs of Conway/Z2Cases3.lean left by the seven kernel
          exclusions of Conway/Z2Cases3Reuse.lean).
          Conway/Z2Quotient.lean proves the 42-orbit quotient equations (U),
          (Ue), (S), (So), axioms [propext, Quot.sound]. Refuting its necessary
          `QuotientSystem` would also imply hZ2. No such refutation is provided.
          Conway/Z2Q0Deg3.lean (2026-10-23): Theorem P′, `Z2Q0Deg3.noKDeg3`
          (no matching edge carries three distinct kind-2 edge-pairs) and
          `noInvolutionOneFixed_iff_kdeg2` (hZ2 iff no residual whose kind-2
          graph has maximum degree ≤ 2). PROVED (choice-free), axioms
          [propext, Quot.sound]. A reduction; hZ2 stays PENDING.
  - hF3   (`Z3Fixed3CnfUnsat`): one of three Lean-exported routes is refuted:
          `cnfFixed3 4`, the normal-form CNF `cnfFixed3NF`, or all 24 case CNFs
          `cnfCase r`.  Lean side PROVED (choice-free): Conway/Z3Fixed3Trace.lean
          (tr B ∈ {4, 18}), Conway/Z3Fixed3Mod3.lean (tr B = 4: oriented-triangle
          orbit count mod 3), Conway/Z3Fixed3Normal.lean (normal form),
          Conway/Z3Fixed3Cases.lean + Conway/Z3Fixed3Sym.lean (24 cases with the
          15 x 15 block fixed, symmetry data kernel-checked) and the CNF modules
          Z3Fixed3CNF / Z3Fixed3CNFNF / Z3Fixed3CNFCases (soundness).
          Refutations PENDING.  The older Python-encoder DRAT certificates under
          proofs/z3_fixed3/ are INVALID.
  - hT6   (`Z3FpfT6CnfUnsat`): for every level n ≤ 5, `cnfT6 n`, the
          strengthened `cnfT6L n`, all σ-normalized cases `cnfT6S n b`, or all
          T-T cover cases `cnfT6C n b`, or the N-row unit strengthening
          `cnfT6N n b` (b ≤ n, n - b even, (n, b) ≠ (2, 0)) are
          unsatisfiable.  Lean side PROVED
          (choice-free): normal form and exhaustive split n ≤ 5 (Z3FpfT6),
          local structure around the triangle orbit 0 (Z3FpfT6Local),
          normal form of the shift-0 matching σ (Z3FpfT6Sigma), a T-T pair
          of σ forces n ≥ 3 (Z3FpfT6Pair) and covers every orbit of
          [n+1, 5] ∪ [18-n, 32] exactly once (Z3FpfT6Cover). Every N-orbit
          has the same mass 10 on that set (Z3FpfT6NRow); the identity is
          compatible with the local count and excludes no σ-case. It does
          force the negative units of `cnfT6N` (no shift-1 or shift-2 edge
          between the T-block and the N-block, nor between two T-orbits).
          CNF soundness (Z3FpfCNFT6, Z3FpfCNFT6L, Z3FpfCNFT6S, Z3FpfT6Cover,
          Z3FpfT6NRow). `ConwayCNF.unsat_append`, `CnfT6C.unsat_of_cnfT6S` and
          `CnfT6N.unsat_of_cnfT6C` lift a refutation of `cnfT6S` or `cnfT6C` to
          `cnfT6N` for the same `(n, b)`. `hT6_of_cases` then closes
          `Z3FpfT6CnfUnsat` from the fifth disjunct, so certificates from
          different families can be mixed inside one level.
          Refutations PENDING.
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
import Conway.Z3FpfCNFT6L
import Conway.Z3FpfCNFT6S
import Conway.Z3FpfT6Cover
import Conway.Z3FpfT6NRow
import Conway.Z3Fixed3CNF
import Conway.Z3Fixed3Mod3
import Conway.Z3Fixed3CNFNF
import Conway.Z3Fixed3CNFCases
import Conway.Z3Fixed3WSort
import Conway.PrimeOrbits
import Conway.NoOrder5
import Conway.Order3Fixed
import Conway.Z11CNF
import Conway.InvolutionFixed
import Conway.Z2CNF
import Conway.Z2PartnerStructure
import Conway.Z2TwinBridge
import Conway.Z2Q0Deg3
import Conway.Z2Cases3Reuse
import Conway.Z2Quotient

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
    Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
    (∀ i j, A (t i) (t j) = A i j)

/-- hZ2 split into three cases (Conway/Z2Cases.lean): after a matching-preserving
    relabelling, the partner orbit of the far vertex {0, 2} is the orbit of {0, 3}, {0, 4}
    or {4, 6}.  Status: PROVED (choice-free) as an equivalence; each case is PENDING. -/
theorem noInvolutionOneFixed_iff_three_cases :
    NoInvolutionOneFixed ↔
      ((¬ ∃ X, Z2Block.FlipConway X ∧ Z2Block.PartnerAt X Z2Block.cn2) ∧
       (¬ ∃ X, Z2Block.FlipConway X ∧ Z2Block.PartnerAt X Z2Block.cn1) ∧
       (¬ ∃ X, Z2Block.FlipConway X ∧ Z2Block.PartnerAt X Z2Block.cn0)) :=
  Z2Block.noInvolution_iff_three_cases

/-- H_Z2 via CNF: the three Lean-exported CNFs of the normalized hZ2 cases
    (`lake exe z2cnf`, Conway/Z2CNF.lean) are unsatisfiable.  External; PENDING until
    certified. -/
def Z2CnfUnsat : Prop :=
  ¬ ConwayCNF.Satisfiable (Z2Block.Cnf.cnfZ2 Z2Block.cn2).2 ∧
  ¬ ConwayCNF.Satisfiable (Z2Block.Cnf.cnfZ2 Z2Block.cn1).2 ∧
  ¬ ConwayCNF.Satisfiable (Z2Block.Cnf.cnfZ2 Z2Block.cn0).2

/-- hZ2 follows from the three CNF refutations.  Status: PROVED (choice-free) as an
    implication (`Z2Block.noInvolution_of_cnf`, soundness `Z2Block.Cnf.cnfZ2_sound`). -/
theorem noInvolutionOneFixed_of_cnf (h : Z2CnfUnsat) : NoInvolutionOneFixed :=
  Z2Block.noInvolution_of_cnf h.1 h.2.1 h.2.2

/-- The 17 second-level formulas not excluded by partner uniqueness.
    Their unsatisfiability is PENDING. The other six graph configurations
    are excluded in the kernel by `Z2Block.elementary_subcase_excluded`. -/
def Z2RemainingCnfUnsat : Prop :=
  ∀ c ∈ Z2Block.remainingSubcases,
    ¬ ConwayCNF.Satisfiable (Z2Block.cnfZ2b c.1 c.2.1 c.2.2).2

/-- PROVED (choice-free), axioms [propext, Quot.sound], as an implication.
    Refuting the 17 remaining second-level formulas discharges hZ2. -/
theorem noInvolutionOneFixed_of_cnf17 (h : Z2RemainingCnfUnsat) : NoInvolutionOneFixed :=
  Z2Block.noInvolution_of_cnf17 h

#print axioms noInvolutionOneFixed_of_cnf17

/-- The twelve case-1/case-0 second-level formulas not excluded by partner
    uniqueness (`Z2Block.remainingSubcases10`). Their unsatisfiability is PENDING. -/
def Z2Cnf12Unsat : Prop :=
  ∀ c ∈ Z2Block.remainingSubcases10,
    ¬ ConwayCNF.Satisfiable (Z2Block.cnfZ2b c.1 c.2.1 c.2.2).2

/-- PROVED (choice-free) as an implication, axioms [propext, Quot.sound].
    `Z2NoTwin.noTwin` removes case 2, so refuting these twelve formulas discharges hZ2. -/
theorem noInvolutionOneFixed_of_cnf12 (h : Z2Cnf12Unsat) : NoInvolutionOneFixed :=
  Z2Block.noInvolution_of_cnf12 h

#print axioms noInvolutionOneFixed_of_cnf12

/-- hZ2 iff no flip84-invariant Conway residual has every matching edge with at most two
    kind-2 edge-pairs through it (Theorem P′, Conway/Z2Q0Deg3.lean). A reduction, not a proof
    of hZ2.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolutionOneFixed_iff_kdeg2 :
    NoInvolutionOneFixed ↔
    ¬ ∃ X : Matrix 84 84, Z2Block.FlipConway X ∧
      ∀ (i : Fin 7) (c1 c2 c3 : Fin 21), Z2NoTwin.inB i c1 = true →
        Z2NoTwin.inB i c2 = true → Z2NoTwin.inB i c3 = true → c1 ≠ c2 → c1 ≠ c3 →
        c2 ≠ c3 → ¬ (Z2TwoTwin.K2 X c1 ∧ Z2TwoTwin.K2 X c2 ∧ Z2TwoTwin.K2 X c3) :=
  Z2Q0Deg3.noInvolution_iff_kdeg2

#print axioms noInvolutionOneFixed_iff_kdeg2

/-- The twelve case-1/case-0 refutations and the all-twin refutation.
    These thirteen CNF obligations are PENDING. -/
def Z2Cnf13Unsat : Prop :=
  (∀ c ∈ Z2Block.remainingSubcases10,
    ¬ ConwayCNF.Satisfiable (Z2Block.cnfZ2b c.1 c.2.1 c.2.2).2) ∧
  ¬ ConwayCNF.Satisfiable Z2Block.cnfZ2T.2

/-- PROVED (choice-free) as an implication, axioms [propext, Quot.sound].
    The global twin split gives an alternative thirteen-CNF route to hZ2. -/
theorem noInvolutionOneFixed_of_cnf13 (h : Z2Cnf13Unsat) : NoInvolutionOneFixed :=
  Z2Block.noInvolution_of_cnf13 h.1 h.2

#print axioms noInvolutionOneFixed_of_cnf13

/-- The fourteen unsplit second-level and twenty-five third-level refutations.
    All thirty-nine CNF obligations are PENDING. -/
def Z2Cnf14_25Unsat : Prop :=
  (∀ c ∈ Z2Block.remaining14,
    ¬ ConwayCNF.Satisfiable (Z2Block.cnfZ2b c.1 c.2.1 c.2.2).2) ∧
  (∀ d ∈ Z2Block.subcases3r,
    ¬ ConwayCNF.Satisfiable
      (Z2Block.cnfZ2c d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2).2)

/-- PROVED (choice-free) as an implication, axioms [propext, Quot.sound].
    Third-level normalization replaces the three timed-out parent configurations. -/
theorem noInvolutionOneFixed_of_cnf14_25 (h : Z2Cnf14_25Unsat) :
    NoInvolutionOneFixed :=
  Z2Block.noInvolution_of_cnf14_25 h.1 h.2

#print axioms noInvolutionOneFixed_of_cnf14_25

/-- PROVED (choice-free) as an implication, axioms [propext, Quot.sound].
    Nonexistence of the necessary quotient system remains PENDING. -/
theorem noInvolutionOneFixed_of_noQuotient
    (h : ¬ ∃ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int),
      Z2Quotient.QuotientSystem Q S) : NoInvolutionOneFixed :=
  Z2Quotient.noInvolution_of_noQuotient h

#print axioms noInvolutionOneFixed_of_noQuotient

/-- hZ2 in block form (Conway/Z2Block.lean): no involution with one fixed vertex iff no
    `flip84`-invariant residual X makes `block_A X` a Conway matrix.  The involution is
    then the fixed permutation `Z2Block.tau0`.  Status: PROVED (choice-free) as an
    equivalence; hZ2 itself is PENDING. -/
theorem noInvolutionOneFixed_iff_block :
    NoInvolutionOneFixed ↔ ¬ ∃ X : Matrix 84 84, ConwayAdj (block_A X) ∧
      ∀ y z, X (Z2Block.flip84 y) (Z2Block.flip84 z) = X y z :=
  Z2Block.noInvolution_iff_noFlipResidual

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

/-- H_p11: the Lean-exported order-11 orbit-matrix CNF is unsatisfiable.
    External; PENDING until certified. -/
def Z11CnfUnsat : Prop := ¬ ConwayCNF.Satisfiable Z11OrbitMatrix.Cnf.cnfZ11.2

/-- The literature bounds of `ConwayLiteratureBounds` (Makhnev–Minakova 2004,
    Behbahani–Lam 2011), derived in Lean.  Orders other than 2, 3, 5, 7, 11:
    `PrimeOrbits.prime_order_cases`; order 5: `NoOrder5.conway_no_order5`;
    order 7: kept as an allowed case (refuted separately by
    `conway_no_z7_automorphism_kernel`); order 11: `PrimeOrbits.order11_fpf`
    and `no_order11_fpf_of_cnf` (needs hP11); involutions:
    `InvolutionFixed.conway_involution_fixed`; order 3:
    `Order3Fixed.conway_order3_fixed`.
    Status: PROVED (choice-free) as an implication from hP11. -/
theorem conway_literature_bounds {A : Matrix99 Nat} (hA : ConwayAdj A)
    (hP11 : Z11CnfUnsat) : ConwayLiteratureBounds A where
  prime_order := fun g p hp hbij hiso hord hnt => by
    rcases PrimeOrbits.prime_order_cases hA hbij hiso hp hord hnt with h2 | h3 | h5 | h7 | h11
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
    · subst h5
      exact (NoOrder5.conway_no_order5 hA g hbij hiso hord hnt).elim
    · exact Or.inr (Or.inr h7)
    · subst h11
      exact (no_order11_fpf_of_cnf hP11 hA g hbij hiso hord (PrimeOrbits.order11_fpf hA hiso hord hnt)).elim
  involution_fixed := fun h hb hi h2 hnt => InvolutionFixed.conway_involution_fixed hA h hb hi h2 hnt
  order3_fixed := fun h hb hi h3 hnt => Order3Fixed.conway_order3_fixed hA h hb hi h3 hnt

/-- H_f3: one of three Lean-exported routes is refuted (any one suffices):
    (1) `cnfFixed3 4` (`lake exe z3fixed3cnf`, fixed3_tr04.cnf);
    (2) `cnfFixed3NF` (normal form, fixed3_nf.cnf);
    (3) all 24 case CNFs `cnfCase r`, r ∈ `Cases.reps` (`lake exe z3fixed3cases`);
    (4) all 24 W-sorted case CNFs `cnfCaseW r` (Conway/Z3Fixed3WSort.lean,
        `lake exe z3fixed3casesw`).
    External; PENDING until certified.  The branch tr B = 18 is excluded in Lean
    (`Z3Fixed3Mod3.induced_trace_four`). -/
def Z3Fixed3CnfUnsat : Prop :=
  ¬ ConwayCNF.Satisfiable (Z3Fixed3OrbitMatrix.Cnf.cnfFixed3 4).2 ∨
  ¬ ConwayCNF.Satisfiable Z3Fixed3OrbitMatrix.Cnf.cnfFixed3NF.2 ∨
  (∀ r, r ∈ Z3Fixed3OrbitMatrix.Cases.reps →
    ¬ ConwayCNF.Satisfiable (Z3Fixed3OrbitMatrix.Cnf.cnfCase r).2) ∨
  (∀ r, r ∈ Z3Fixed3OrbitMatrix.Cases.reps →
    ¬ ConwayCNF.Satisfiable (Z3Fixed3OrbitMatrix.cnfCaseW r).2)

/-- No order-3 automorphism with three fixed points, given the CNF refutation.
    Status: PROVED (choice-free) as an implication. -/
theorem no_z3_fixed3_of_cnf_unsat (h : Z3Fixed3CnfUnsat) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧
      ∃ (g : Fin 99 → Fin 99),
        (Function.CBijective g) ∧
        (g^[3] = id) ∧
        (∃ (f1 f2 f3 : Fin 99), f1 ≠ f2 ∧ f2 ≠ f3 ∧ f1 ≠ f3 ∧
          g f1 = f1 ∧ g f2 = f2 ∧ g f3 = f3 ∧
          (∀ i, g i = i → i = f1 ∨ i = f2 ∨ i = f3)) ∧
        (∀ i j, A (g i) (g j) = A i j) :=
  match h with
  | Or.inl h4 => Z3Fixed3Mod3.conway_no_z3_fixed3_of_cnf4 h4
  | Or.inr (Or.inl hnf) => conway_no_z3_fixed3_of_cnfNF hnf
  | Or.inr (Or.inr (Or.inl hc)) => conway_no_z3_fixed3_of_cases hc
  | Or.inr (Or.inr (Or.inr hw)) => conway_no_z3_fixed3_of_casesW hw

/-- H_t6: for every level n ≤ 5, the Lean-exported t = 6 CNF `cnfT6 n`
    (`lake exe z3t6cnf`), its strengthened version `cnfT6L n`
    (`lake exe z3t6lcnf`, local structure around the triangle orbit 0), or
    every σ-normalized case `cnfT6S n b` with b ≤ n, n - b even, other than
    (2, 0) (`lake exe z3t6scnf`; (2, 0) is excluded in Lean by
    `T6P.no_case_2_0`), the T-T cover formulas `cnfT6C n b`
    (`lake exe z3t6ccnf`), or the same formulas plus the N-row units
    `cnfT6N n b` (`lake exe z3t6ncnf`) is unsatisfiable.  External; PENDING until
    certified. -/
def Z3FpfT6CnfUnsat : Prop :=
  ∀ n, n ≤ 5 → ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6.cnfT6 n).2 ∨
    ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6L.cnfT6L n).2 ∨
    (∀ b, b ≤ n → (n - b) % 2 = 0 → ¬ (n = 2 ∧ b = 0) →
      ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6S.cnfT6S n b).2) ∨
    (∀ b, b ≤ n → (n - b) % 2 = 0 → ¬ (n = 2 ∧ b = 0) →
      ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6C.cnfT6C n b).2) ∨
    (∀ b, b ≤ n → (n - b) % 2 = 0 → ¬ (n = 2 ∧ b = 0) →
      ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6N.cnfT6N n b).2)

/-- `Z3FpfT6CnfUnsat` from refutations of `cnfT6N n b` for every
    `(n, b)` in `casesT6S` other than `(2, 0)`, via the fifth disjunct of each
    level. A `cnfT6S` or `cnfT6C` refutation of the same pair lifts by
    `CnfT6N.unsat_of_cnfT6S` or `CnfT6N.unsat_of_cnfT6C`.
    Status: PROVED (choice-free) as an implication. Axioms: [propext, Quot.sound]. -/
theorem hT6_of_cases
    (h : ∀ nb ∈ Z3FpfGroupRing.CnfT6S.casesT6S, nb ≠ (2, 0) →
      ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6N.cnfT6N nb.1 nb.2).2) :
    Z3FpfT6CnfUnsat :=
  fun n hn => Or.inr (Or.inr (Or.inr (Or.inr
    (fun b hb hpar hc =>
      h (n, b) (Z3FpfGroupRing.CnfT6S.mem_casesT6S n hn b hb hpar)
        (fun e => hc ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)))))

/-- The t = 6 branch follows from the CNF refutations, level by level.
    Status: PROVED (choice-free) as an implication; soundness
    `CnfT6.cnfT6_sound`, `CnfT6L.cnfT6L_sound`, `CnfT6S.no_sysT6_of_cnfS'`,
    `CnfT6C.no_sysT6_of_cnfC` and `CnfT6N.no_sysT6_of_cnfN`. -/
theorem no_z3_fpf_t6_of_cnf_unsat (h : Z3FpfT6CnfUnsat) : NoZ3FpfT6 := by
  have hT := Z3FpfGroupRing.T6.conway_no_z3_fpf_t6 (fun n hn ⟨G, hG⟩ =>
    match h n hn with
    | Or.inl h1 => h1 (Z3FpfGroupRing.CnfT6.cnfT6_sound n G hG)
    | Or.inr (Or.inl h2) => h2 (Z3FpfGroupRing.CnfT6L.cnfT6L_sound n G hG)
    | Or.inr (Or.inr (Or.inl h3)) =>
      Z3FpfGroupRing.CnfT6S.no_sysT6_of_cnfS' n hn h3 ⟨G, hG⟩
    | Or.inr (Or.inr (Or.inr (Or.inl h4))) =>
      Z3FpfGroupRing.CnfT6C.no_sysT6_of_cnfC n hn h4 ⟨G, hG⟩
    | Or.inr (Or.inr (Or.inr (Or.inr h5))) =>
      Z3FpfGroupRing.CnfT6N.no_sysT6_of_cnfN n hn h5 ⟨G, hG⟩)
  exact hT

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
    (hbij : Function.CBijective g)
    (hiso : ∀ i j, A (g i) (g j) = A i j)
    (hord : g^[7] = id)
    (hnt : ∃ i, g i ≠ i) : False := by
  have hex : ∃ (A' : Matrix99 Nat), ConwayAdj A' ∧
    ∃ (s : Fin 99 → Fin 99),
      (Function.CBijective s) ∧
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
    (hbij : Function.CBijective g)
    (hiso : ∀ i j, A (g i) (g j) = A i j)
    (hord : g^[14] = id)
    (h2_nt : ∃ i, g^[2] i ≠ i)
    (h7_nt : ∃ i, g^[7] i ≠ i) : False := by
  have hex : ∃ (A' : Matrix99 Nat), ConwayAdj A' ∧
    ∃ (s : Fin 99 → Fin 99),
      (Function.CBijective s) ∧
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
  no 1-fixed-point involution (hZ2), the order-11 orbit-matrix CNF refutation
  (hP11), a fixed-3 orbit-matrix CNF refutation (hF3, any of three routes), the six t = 6
  CNF refutations (hT6) and the six t = 27 CNF refutations (hT27).  All
  literature bounds are proved (`conway_literature_bounds`).  The fpf trace
  dichotomy is proved (`conway_z3_fpf_trace_dichotomy_holds`).  Order 7 is refuted unconditionally in the kernel
  (`conway_no_z7_automorphism_kernel`).
-/
theorem conway_aut_trivial_of_hypotheses
    (hZ2 : NoInvolutionOneFixed)
    (hP11 : Z11CnfUnsat)
    (hF3 : Z3Fixed3CnfUnsat)
    (hT6 : Z3FpfT6CnfUnsat) (hT27 : Z3FpfT27CnfUnsat)
    (A : Matrix99 Nat) (hA : ConwayAdj A) (g : Fin 99 → Fin 99)
    (hbij : Function.CBijective g) (hiso : ∀ i j, A (g i) (g j) = A i j) :
    g = id := by
  have h_cauchy := conway_cauchy_prime_reduction A hA (conway_literature_bounds hA hP11)
  have h_fpf := conway_no_z3_fpf_of_hypotheses hT6 hT27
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

#print axioms conway_z3_fpf_trace_dichotomy_holds
#print axioms conway_literature_bounds
#print axioms no_order11_fpf_of_cnf
#print axioms no_z3_fixed3_of_cnf_unsat
#print axioms hT6_of_cases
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
#print axioms noInvolutionOneFixed_iff_block
#print axioms noInvolutionOneFixed_iff_three_cases
#print axioms noInvolutionOneFixed_of_cnf
#print axioms conway_aut_trivial_of_hypotheses

end Matrix99
