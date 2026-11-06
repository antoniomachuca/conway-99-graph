/-
# The no-isolated-line bridge to hZ2

Conway/Z2KTypeNoIso.lean (branch feat/hz2-cube-and-conquer).  Track B, the reduction of
docs/hz2_paths/47_min_degree.md §1 and docs/hz2_paths/problem_K_ge_4.md.

The kind-2 graph K of a flip84-invariant Conway residual X has the seven matching edges of
N(a) as vertices and the kind-2 edge-pairs (`K2 X c`, Conway/Z2TwoTwin.lean) as edges .  A
line (triangle) through the fixed vertex a is isolated when its edge i has no edge s ≠ i
with `K2 X (bidx i s)` (`noIsoK`; `bidx` of Conway/Z2Q0Deg3.lean).  In note 47 §2 this is the
statement δ(Δ) ≥ 1 for each of the seven lines through a.

`noInvolution_of_noIsoK` reduces hZ2 (NoInvolutionOneFixed) to:

  (i) `hNoIso`: no flip84-invariant Conway residual has an isolated line — the involution
      form of "every triangle of an srg(99,14,1,2) lies in a 3x3 grid"; and
  (ii) refutations of the 10 K-type CNFs `cnfZ2K r` for the K-types of minimum degree ≥ 1.

The kernel table: by Theorem P′ (`Z2Q0Deg3.noKDeg3`) K has maximum degree ≤ 2 on 7 vertices,
so together with (i) its type is one of ten graphs — r13 (P3∪2P2), r15 (C3∪2P2), r19
(P5∪P2), r20 (P4∪P3), r22 (P4∪C3), r23 (C4∪P3), r24 (C5∪P2), r26 (P7), r27 (C4∪C3), r28
(C7) — in the K-type numbering of docs/hz2_paths/31_ktype_triage.md.  `md1_r00` .. `md1_r28`
check each row of `repTab` (Conway/Z2KTypeDefs.lean), one kernel lemma per row; `md1_mem`
dispatches a row that passes `md1` to the ten names.  The converse is false: eleven types of
|K| ≥ 4 have an isolated line (r08, r09, r10, r11, r12, r14, r16, r17, r18, r21, r25), so
(i) is strictly stronger than |K| ≥ 4.

This is an IMPLICATION only: neither (i) nor any of the ten refutations (ii) is asserted
here.  hZ2 would close with (i) a proof of "no isolated line" for every residual (the
version with 'every triangle of an srg(99,14,1,2) lies in a 3x3 grid', no involution in the
statement) and (ii) the ten drat-trim certificates already recorded PROVED at CNF scope in
proofs/z2_ktype (note 31: r13, r15, r19, r20, r22, r23, r24, r26, r27, r28 all
`s VERIFIED`).  It does not need r10 or r12, nor the eleven |K| ≥ 4 types with an isolated
line.

Status: every theorem below is PROVED (choice-free); the exact axiom set of each is recorded
next to its statement and by the `#print axioms` lines at the end of the file.
-/
import Conway.Z2KType

namespace Matrix99
open ConwayOrbit

namespace Z2Block
namespace KType
open Z2Quotient Z2NoTwin Z2TwoTwin Z2Q0Deg3 ConwayCNF Cuts Cuts2

variable {X : Matrix 84 84}

/-! ## No isolated line -/

/-- No isolated line: every matching edge i : Fin 7 of the residual X has some other edge
    s with the edge-pair {i, s} of kind 2.  In the kind-2 graph K on the seven lines through
    the fixed vertex, vertex i has degree ≥ 1; `noIsoK` is the minimum degree ≥ 1 property of
    note 47 §1. -/
def noIsoK (X : Matrix 84 84) : Prop :=
  ∀ i : Fin 7, ∃ s : Fin 7, s ≠ i ∧ K2 X (bidx i s)

/-- The minimum-degree-≥-1 condition on a 21-bit K-vector, as a Bool: every edge i has some
    s ≠ i with the bit at the edge-pair `bidx i s` set.  `bidx i s` is the unique edge-pair
    through i and s, so this is exactly "vertex i has an incident set bit". -/
def md1 (g : List Bool) : Bool :=
  (List.finRange 7).all fun i =>
    (List.finRange 7).any fun s => !(i.val == s.val) && nth g (bidx i s).val

/-- `noIsoK` is the min-degree condition on the K-vector.  This is the position ↔ edge-pair
    conversion: bit (bidx i s).val of `kvec X` is `decide (K2 X (bidx i s))` (`nth_kvec`; the
    edge-pair of position n < 21 is `f21 n = ⟨n⟩`, so position c.val is the pair c).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem md1_of_noIsoK (h : noIsoK X) : md1 (kvec X) = true := by
  unfold md1
  rw [List.all_eq_true]
  intro i _
  obtain ⟨s, hsi, hK⟩ := h i
  rw [List.any_eq_true]
  refine ⟨s, List.mem_finRange s, ?_⟩
  cases hb : (i.val == s.val) with
  | true => exact absurd (Fin.ext (beq_iff_eq.mp hb)).symm hsi
  | false =>
      rw [Bool.not_false, Bool.true_and, nth_kvec]
      exact decide_eq_true hK

/-! ## The kernel table, one row per lemma

Each lemma `md1_rNN` decides, in the kernel, whether the K-type representative `repTab.getD
NN []` has minimum degree ≥ 1.  The comment records |K| (the count of set bits) and the
degree profile [deg of edge 0, …, edge 6].  PROVED (choice-free) throughout; the axiom lines
are at the end of the file. -/

/-- r00 (∅, |K| = 0, profile [0,0,0,0,0,0,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r00 : md1 (repTab.getD 0 []) = false := by decide +kernel

/-- r01 (P2, |K| = 1, profile [1,1,0,0,0,0,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r01 : md1 (repTab.getD 1 []) = false := by decide +kernel

/-- r02 (P3, |K| = 2, profile [1,2,1,0,0,0,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r02 : md1 (repTab.getD 2 []) = false := by decide +kernel

/-- r03 (2P2, |K| = 2, profile [1,1,1,1,0,0,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r03 : md1 (repTab.getD 3 []) = false := by decide +kernel

/-- r04 (C3, |K| = 3, profile [2,2,2,0,0,0,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r04 : md1 (repTab.getD 4 []) = false := by decide +kernel

/-- r05 (P4, |K| = 3, profile [1,2,2,1,0,0,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r05 : md1 (repTab.getD 5 []) = false := by decide +kernel

/-- r06 (P2∪P3, |K| = 3, profile [1,2,1,1,1,0,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r06 : md1 (repTab.getD 6 []) = false := by decide +kernel

/-- r07 (3P2, |K| = 3, profile [1,1,1,1,1,1,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r07 : md1 (repTab.getD 7 []) = false := by decide +kernel

/-- r08 (|K| = 4, profile [2,2,2,1,1,0,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r08 : md1 (repTab.getD 8 []) = false := by decide +kernel

/-- r09 (|K| = 4, profile [2,2,2,2,0,0,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r09 : md1 (repTab.getD 9 []) = false := by decide +kernel

/-- r10 (P5, |K| = 4, profile [1,2,2,2,1,0,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r10 : md1 (repTab.getD 10 []) = false := by decide +kernel

/-- r11 (|K| = 4, profile [1,2,2,1,1,1,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r11 : md1 (repTab.getD 11 []) = false := by decide +kernel

/-- r12 (2P3, |K| = 4, profile [1,2,1,1,2,1,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r12 : md1 (repTab.getD 12 []) = false := by decide +kernel

/-- r13 (P3∪2P2, |K| = 4, profile [1,2,1,1,1,1,1]): minimum degree ≥ 1.
    PROVED (choice-free), axioms [propext]. -/
theorem md1_r13 : md1 (repTab.getD 13 []) = true := by decide +kernel

/-- r14 (|K| = 5, profile [2,2,2,1,2,1,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r14 : md1 (repTab.getD 14 []) = false := by decide +kernel

/-- r15 (C3∪2P2, |K| = 5, profile [2,2,2,1,1,1,1]): minimum degree ≥ 1.
    PROVED (choice-free), axioms [propext]. -/
theorem md1_r15 : md1 (repTab.getD 15 []) = true := by decide +kernel

/-- r16 (|K| = 5, profile [2,2,2,2,1,1,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r16 : md1 (repTab.getD 16 []) = false := by decide +kernel

/-- r17 (|K| = 5, profile [2,2,2,2,2,0,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r17 : md1 (repTab.getD 17 []) = false := by decide +kernel

/-- r18 (|K| = 5, profile [1,2,2,2,2,1,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r18 : md1 (repTab.getD 18 []) = false := by decide +kernel

/-- r19 (P5∪P2, |K| = 5, profile [1,2,2,2,1,1,1]): minimum degree ≥ 1.
    PROVED (choice-free), axioms [propext]. -/
theorem md1_r19 : md1 (repTab.getD 19 []) = true := by decide +kernel

/-- r20 (P4∪P3, |K| = 5, profile [1,2,2,1,1,2,1]): minimum degree ≥ 1.
    PROVED (choice-free), axioms [propext]. -/
theorem md1_r20 : md1 (repTab.getD 20 []) = true := by decide +kernel

/-- r21 (|K| = 6, profile [2,2,2,2,2,2,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r21 : md1 (repTab.getD 21 []) = false := by decide +kernel

/-- r22 (P4∪C3, |K| = 6, profile [2,2,2,1,2,2,1]): minimum degree ≥ 1.
    PROVED (choice-free), axioms [propext]. -/
theorem md1_r22 : md1 (repTab.getD 22 []) = true := by decide +kernel

/-- r23 (C4∪P3, |K| = 6, profile [2,2,2,2,1,2,1]): minimum degree ≥ 1.
    PROVED (choice-free), axioms [propext]. -/
theorem md1_r23 : md1 (repTab.getD 23 []) = true := by decide +kernel

/-- r24 (C5∪P2, |K| = 6, profile [2,2,2,2,2,1,1]): minimum degree ≥ 1.
    PROVED (choice-free), axioms [propext]. -/
theorem md1_r24 : md1 (repTab.getD 24 []) = true := by decide +kernel

/-- r25 (|K| = 6, profile [2,2,2,2,2,2,0]).  PROVED (choice-free), axioms [propext]. -/
theorem md1_r25 : md1 (repTab.getD 25 []) = false := by decide +kernel

/-- r26 (P7, |K| = 6, profile [1,2,2,2,2,2,1]): minimum degree ≥ 1.
    PROVED (choice-free), axioms [propext]. -/
theorem md1_r26 : md1 (repTab.getD 26 []) = true := by decide +kernel

/-- r27 (C4∪C3, |K| = 7, profile [2,2,2,2,2,2,2]): minimum degree ≥ 1.
    PROVED (choice-free), axioms [propext]. -/
theorem md1_r27 : md1 (repTab.getD 27 []) = true := by decide +kernel

/-- r28 (C7, |K| = 7, profile [2,2,2,2,2,2,2]): minimum degree ≥ 1.
    PROVED (choice-free), axioms [propext]. -/
theorem md1_r28 : md1 (repTab.getD 28 []) = true := by decide +kernel

/-! ## The ten rows -/

/-- A row that passes `md1` is one of the ten K-types of note 47 §1.  The dispatch is a
    29-way split of `Fin 29`; each branch is discharged by its cached row lemma above.
    PROVED (choice-free), axioms [propext]. -/
theorem md1_mem : ∀ r : Fin 29, md1 (repTab.getD r.val []) = true →
    r.val ∈ [13, 15, 19, 20, 22, 23, 24, 26, 27, 28]
  | ⟨0, _⟩, h => Bool.noConfusion (h.symm.trans md1_r00)
  | ⟨1, _⟩, h => Bool.noConfusion (h.symm.trans md1_r01)
  | ⟨2, _⟩, h => Bool.noConfusion (h.symm.trans md1_r02)
  | ⟨3, _⟩, h => Bool.noConfusion (h.symm.trans md1_r03)
  | ⟨4, _⟩, h => Bool.noConfusion (h.symm.trans md1_r04)
  | ⟨5, _⟩, h => Bool.noConfusion (h.symm.trans md1_r05)
  | ⟨6, _⟩, h => Bool.noConfusion (h.symm.trans md1_r06)
  | ⟨7, _⟩, h => Bool.noConfusion (h.symm.trans md1_r07)
  | ⟨8, _⟩, h => Bool.noConfusion (h.symm.trans md1_r08)
  | ⟨9, _⟩, h => Bool.noConfusion (h.symm.trans md1_r09)
  | ⟨10, _⟩, h => Bool.noConfusion (h.symm.trans md1_r10)
  | ⟨11, _⟩, h => Bool.noConfusion (h.symm.trans md1_r11)
  | ⟨12, _⟩, h => Bool.noConfusion (h.symm.trans md1_r12)
  | ⟨13, _⟩, _ => List.Mem.head _
  | ⟨14, _⟩, h => Bool.noConfusion (h.symm.trans md1_r14)
  | ⟨15, _⟩, _ => List.Mem.tail _ (List.Mem.head _)
  | ⟨16, _⟩, h => Bool.noConfusion (h.symm.trans md1_r16)
  | ⟨17, _⟩, h => Bool.noConfusion (h.symm.trans md1_r17)
  | ⟨18, _⟩, h => Bool.noConfusion (h.symm.trans md1_r18)
  | ⟨19, _⟩, _ =>
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | ⟨20, _⟩, _ =>
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | ⟨21, _⟩, h => Bool.noConfusion (h.symm.trans md1_r21)
  | ⟨22, _⟩, _ =>
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  | ⟨23, _⟩, _ =>
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.head _)))))
  | ⟨24, _⟩, _ =>
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _))))))
  | ⟨25, _⟩, h => Bool.noConfusion (h.symm.trans md1_r25)
  | ⟨26, _⟩, _ =>
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  | ⟨27, _⟩, _ =>
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
  | ⟨28, _⟩, _ =>
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.head _)))))))))
  | ⟨n + 29, hl⟩, _ => absurd hl (Nat.not_lt.mpr (Nat.le_add_left 29 n))

/-! ## The bridge -/

/-- hZ2 from "no isolated line" and the ten K-type refutations: if no flip84-invariant
    Conway residual has an isolated line and the 10 K-type CNFs of minimum-degree-≥-1 rows
    (r13, r15, r19, r20, r22, r23, r24, r26, r27, r28) are unsatisfiable, then no involution
    of a Conway adjacency matrix fixes exactly one vertex.  An implication only, as the
    brother bridges: the no-isolated-line hypothesis is PENDING
    (docs/hz2_paths/problem_K_ge_4.md; the t-free form is 'every triangle of an
    srg(99,14,1,2) lies in a 3x3 grid'), and none of the ten refutations is asserted here
    (the drat-trim certificates of proofs/z2_ktype are PROVED at CNF scope, note 31).

    Proof as in `noInvolution_of_ktype_cnfs` (Conway/Z2KType.lean): `noInvolution_iff_
    noFlipResidual` reduces to residuals; `kvec_good` gives the K-type r of X and the
    transpositions ts; `relabel_seq` gives the residual Y with `kvec Y = repTab r`; `hNoIso`
    holds for Y because it quantifies over every residual (no invariance lemma needed), and
    `md1_of_noIsoK` turns it into `md1 (repTab r) = true`; `md1_mem` puts r in the ten rows;
    `hc10` contradicts `cnfZ2K_sound`.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_noIsoK
    (hNoIso : ∀ X : Matrix 84 84, FlipConway X →
      (∀ i : Fin 7, ∃ s : Fin 7, s ≠ i ∧ K2 X (bidx i s)))
    (hc10 : ∀ r : Fin 29, r.val ∈ [13, 15, 19, 20, 22, 23, 24, 26, 27, 28] →
        ¬ Satisfiable (cnfZ2K r.val).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  rw [noInvolution_iff_noFlipResidual]
  rintro ⟨X, hX, hinv⟩
  have hC : FlipConway X := ⟨hX, hinv⟩
  obtain ⟨r, hr, ts, hts, e⟩ := kvec_good hC
  obtain ⟨Y, hY, eY⟩ := relabel_seq ts X hC hts
  have hrow : md1 (repTab.getD r []) = true := by
    rw [← e, ← eY]
    exact md1_of_noIsoK (hNoIso Y hY)
  exact hc10 ⟨r, hr⟩ (md1_mem ⟨r, hr⟩ hrow) (cnfZ2K_sound hY (eY.trans e))

end KType
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.KType.md1_of_noIsoK
#print axioms Matrix99.Z2Block.KType.md1_r00
#print axioms Matrix99.Z2Block.KType.md1_r01
#print axioms Matrix99.Z2Block.KType.md1_r02
#print axioms Matrix99.Z2Block.KType.md1_r03
#print axioms Matrix99.Z2Block.KType.md1_r04
#print axioms Matrix99.Z2Block.KType.md1_r05
#print axioms Matrix99.Z2Block.KType.md1_r06
#print axioms Matrix99.Z2Block.KType.md1_r07
#print axioms Matrix99.Z2Block.KType.md1_r08
#print axioms Matrix99.Z2Block.KType.md1_r09
#print axioms Matrix99.Z2Block.KType.md1_r10
#print axioms Matrix99.Z2Block.KType.md1_r11
#print axioms Matrix99.Z2Block.KType.md1_r12
#print axioms Matrix99.Z2Block.KType.md1_r13
#print axioms Matrix99.Z2Block.KType.md1_r14
#print axioms Matrix99.Z2Block.KType.md1_r15
#print axioms Matrix99.Z2Block.KType.md1_r16
#print axioms Matrix99.Z2Block.KType.md1_r17
#print axioms Matrix99.Z2Block.KType.md1_r18
#print axioms Matrix99.Z2Block.KType.md1_r19
#print axioms Matrix99.Z2Block.KType.md1_r20
#print axioms Matrix99.Z2Block.KType.md1_r21
#print axioms Matrix99.Z2Block.KType.md1_r22
#print axioms Matrix99.Z2Block.KType.md1_r23
#print axioms Matrix99.Z2Block.KType.md1_r24
#print axioms Matrix99.Z2Block.KType.md1_r25
#print axioms Matrix99.Z2Block.KType.md1_r26
#print axioms Matrix99.Z2Block.KType.md1_r27
#print axioms Matrix99.Z2Block.KType.md1_r28
#print axioms Matrix99.Z2Block.KType.md1_mem
#print axioms Matrix99.Z2Block.KType.noInvolution_of_noIsoK
