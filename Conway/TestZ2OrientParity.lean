/-
  Conway/TestZ2OrientParity.lean

  Checks for Conway/Z2OrientParity.lean (note 29: G1, G2, G3, P1, P0, P0′, Law O, handshake).

  * The main statements, restated against the upstream definitions (`FlipConway`, `tA`, `oT`,
    `BlockClosed`, `Q`, `lo`, `hi`, `bidx`, `cardT`), so that a later change of a statement
    fails here.  k-general statements use λ = 1, μ = 2 only; the k = 14 statements are marked.
  * `#print axioms` for every theorem of the module and for every restatement.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line at
  the end of the file is a subset of [propext, Quot.sound]; the docstrings record the printed
  sets.  Nothing here proves hZ2.
-/
import Conway.Z2OrientParity

namespace Matrix99
namespace TestZ2OrientParity
open ConwayOrbit Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge Z2Q0Deg3 Z2BlockLaw
  Z2BlockUnion Z2TwoBlock Z2Orient Z2Mirror Z2OrientParity

/-! ## k-general statements -/

/-- G1.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_no_cross' : ∀ X : Matrix 84 84, FlipConway X → ∀ (e : Fin 7) (y z : Fin 84),
    onI e y = 1 → onI e z = 1 → X y z = 1 → tA X e (ot e y) → ¬ tA X e (ot e z) →
    tA X (ot e z) e → False :=
  fun _ hC _ _ _ hy hz hyz hA hn hB => no_cross' hC hy hz hyz hA hn hB

/-- G2.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_orient_closed_on : ∀ X : Matrix 84 84, FlipConway X → ∀ (e : Fin 7)
    (U : Fin 7 → Bool), BlockClosed X e U →
    (∀ s, U s = true → s ≠ e → tA X e s ∨ tA X s e) →
    BlockClosed X e (fun s => U s && oT X e s) :=
  fun _ hC _ _ hU hcov => orient_closed_on hC hU hcov

/-- G3 (out).  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_g3_out : ∀ X : Matrix 84 84, FlipConway X → ∀ (e s : Fin 7) (T : Fin 7 → Bool),
    BlockClosed X e T → s ≠ e → T s = true → ¬ tA X e s →
    (∀ t, t ≠ e → t ≠ s → T t = true → tA X e t) → False :=
  fun _ hC _ _ _ hB hse hTs hns hall => g3_out hC hB hse hTs hns hall

/-- G3 (in).  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_g3_in : ∀ X : Matrix 84 84, FlipConway X → ∀ (e s : Fin 7) (T : Fin 7 → Bool),
    BlockClosed X e T → s ≠ e → T s = true → ¬ tA X s e →
    (∀ t, t ≠ e → t ≠ s → T t = true → tA X t e) → False :=
  fun _ hC _ _ _ hB hse hTs hns hall => g3_in hC hB hse hTs hns hall

/-- P1.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_p1 : ∀ X : Matrix 84 84, FlipConway X → ∀ e : Fin 7,
    cardT (oT X e) ≠ 5 ∧ cardT (fun s => decide (s ≠ e) && decide (tA X s e)) ≠ 5 :=
  fun _ hC e => ⟨p1_out hC e, p1_in hC e⟩

/-! ## k = 14 statements (through `noBlockUnion3`) -/

/-- P0, κ_e = 0 (k = 14).  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_p0_k0 : ∀ X : Matrix 84 84, FlipConway X → ∀ e : Fin 7,
    (∀ s, s ≠ e → tA X e s ∨ tA X s e) → (∀ s, s ≠ e → ¬ K2 X (bidx e s)) →
    cardT (oT X e) % 2 = 0 :=
  fun _ hC _ hcov hn => p0_k0 hC hcov hn

/-- P0′ (k = 14).  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_p0_src_sink : ∀ X : Matrix 84 84, FlipConway X → ∀ e : Fin 7,
    (∀ s, s ≠ e → tA X e s ∨ tA X s e) → (∃ k, k ≠ e ∧ K2 X (bidx e k)) →
    (∀ t, t ≠ e → ¬ K2 X (bidx e t) → ¬ tA X e t) ∨ (∀ t, t ≠ e → tA X e t) :=
  fun _ hC _ hcov hk => p0_src_sink hC hcov hk

/-- Law O (k = 14).  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_lawO : ∀ X : Matrix 84 84, FlipConway X → ∀ e z : Fin 7,
    BlockClosed X e (fun s => decide (s ≠ e) && !decide (tA X e s) && !decide (tA X s e)) →
    (z ≠ e ∧ ¬ tA X e z ∧ ¬ tA X z e) →
    cardT (oT X e) % 2 =
      cardT (fun s => decide (s ≠ e) && decide (Q X (lo (bidx e s)) (hi (bidx e s)) = 2)) % 2 :=
  fun _ hC _ z hZ ⟨h1, h2, h3⟩ => lawO hC hZ (z := z) (by
    show (decide (z ≠ _) && !decide (tA _ _ z) && !decide (tA _ z _)) = true
    rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false h3]; rfl)

/-- The per-vertex law (k = 14).  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_vtx_law : ∀ X : Matrix 84 84, FlipConway X → ∀ e : Fin 7, VtxLaw X e :=
  fun _ hC e => vtx_law hC e

/-- Handshake (k = 14).  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_noEvenHandshake : ¬ ∃ X : Matrix 84 84, FlipConway X ∧
    (∀ c : Fin 21, 1 ≤ Q X (lo c) (hi c)) ∧
    (∀ e : Fin 7, cardT (fun s => decide (s ≠ e) &&
      decide (Q X (lo (bidx e s)) (hi (bidx e s)) = 2)) ≠ 1) ∧
    sumFin (fun c : Fin 21 => if Q X (lo c) (hi c) = 2 then 1 else 0) % 2 = 0 :=
  noEvenHandshake

/-- The restatement of hZ2 with the vertex law as a cut (it excludes nothing by itself).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem stmt_noInvolution_iff_vtx :
    (¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)) ↔
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ ∀ e : Fin 7, VtxLaw X e :=
  noInvolution_iff_vtx

/-! ## Axioms -/

#print axioms stmt_no_cross'
#print axioms stmt_orient_closed_on
#print axioms stmt_g3_out
#print axioms stmt_g3_in
#print axioms stmt_p1
#print axioms stmt_p0_k0
#print axioms stmt_p0_src_sink
#print axioms stmt_lawO
#print axioms stmt_vtx_law
#print axioms stmt_noEvenHandshake
#print axioms stmt_noInvolution_iff_vtx

#print axioms Z2OrientParity.card_zero
#print axioms Z2OrientParity.card_or1
#print axioms Z2OrientParity.card_five
#print axioms Z2OrientParity.card_two
#print axioms Z2OrientParity.card_three
#print axioms Z2OrientParity.card_single
#print axioms Z2OrientParity.card_all
#print axioms Z2OrientParity.card_none
#print axioms Z2OrientParity.fib2
#print axioms Z2OrientParity.cardT_congr
#print axioms Z2OrientParity.blockClosed_and
#print axioms Z2OrientParity.allT_closed
#print axioms Z2OrientParity.oT_self
#print axioms Z2OrientParity.oT_true
#print axioms Z2OrientParity.oT_of
#print axioms Z2OrientParity.iT_self
#print axioms Z2OrientParity.iT_true
#print axioms Z2OrientParity.iT_false
#print axioms Z2OrientParity.kS_self
#print axioms Z2OrientParity.kS_true
#print axioms Z2OrientParity.kS_of
#print axioms Z2OrientParity.kS_false
#print axioms Z2OrientParity.zS_self
#print axioms Z2OrientParity.zS_not_out
#print axioms Z2OrientParity.zS_cov
#print axioms Z2OrientParity.cov_of_Q
#print axioms Z2OrientParity.K2_of_tA
#print axioms Z2OrientParity.zS_empty
#print axioms Z2OrientParity.cov_of_zS
#print axioms Z2OrientParity.le5_cases
#print axioms Z2OrientParity.le4_cases
#print axioms Z2OrientParity.le2_cases
#print axioms Z2OrientParity.cz
#print axioms Z2OrientParity.cor1
#print axioms Z2OrientParity.cfive
#print axioms Z2OrientParity.ctwo
#print axioms Z2OrientParity.cthree
#print axioms Z2OrientParity.cone
#print axioms Z2OrientParity.cle6
#print axioms Z2OrientParity.no_cross'
#print axioms Z2OrientParity.orient_closed_on
#print axioms Z2OrientParity.g3_out
#print axioms Z2OrientParity.g3_in
#print axioms Z2OrientParity.p1_out
#print axioms Z2OrientParity.p1_in
#print axioms Z2OrientParity.cl_one
#print axioms Z2OrientParity.cl_three
#print axioms Z2OrientParity.cl_five
#print axioms Z2OrientParity.cl_add
#print axioms Z2OrientParity.drop_closed
#print axioms Z2OrientParity.drop_eq
#print axioms Z2OrientParity.drop_self
#print axioms Z2OrientParity.add_eq
#print axioms Z2OrientParity.add_self
#print axioms Z2OrientParity.kappa_cases
#print axioms Z2OrientParity.orient_k0
#print axioms Z2OrientParity.orient_k1
#print axioms Z2OrientParity.orient_k2
#print axioms Z2OrientParity.p0_k0
#print axioms Z2OrientParity.p0_k1
#print axioms Z2OrientParity.p0_k2
#print axioms Z2OrientParity.p0_src_sink
#print axioms Z2OrientParity.p0_bip
#print axioms Z2OrientParity.lawO
#print axioms Z2OrientParity.vtx_law
#print axioms Z2OrientParity.kS_tb
#print axioms Z2OrientParity.dcount
#print axioms Z2OrientParity.sum_kdeg
#print axioms Z2OrientParity.handshake
#print axioms Z2OrientParity.noEvenHandshake
#print axioms Z2OrientParity.noInvolution_iff_vtx

end TestZ2OrientParity
end Matrix99
