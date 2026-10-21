/-
  Conway/Z2Block.lean

  hZ2 in block form.  Let t be an involutory automorphism of a Conway matrix A
  with exactly one fixed vertex a (`InvolutionFixed.conway_involution_fixed`).

  * `adj_t_iff`, `alpha1_eq_14`: x ~ t x iff x ~ a (x ≠ a), so
    α₁ = #{x : x ~ t x} = 14.
  * `t_swaps`: for x ~ a, t x is the partner of x in N(a): t x ~ a, t x ~ x.
  * `t_comm`: in any block labelling σ of A rooted at a (A (σ i) (σ j) =
    block_A X i j, σ rootV = a), t ∘ σ = σ ∘ tau0, where `tau0` is one fixed
    permutation: the root is fixed, the neighbour a ↦ twin a (a xor 1), and the
    far vertex of the pair {p, q} ↦ the far vertex of {twin p, twin q}
    (`flip84`).  Hence X is `flip84`-invariant (`X_flip_inv`).
  * `involution_block`: every Conway matrix with a nontrivial involution has such a
    block labelling (built from `Z84Relabel.relSigma` after moving a to the root).
  * `noInvolution_iff_noFlipResidual`: hZ2 (the body of
    `GrandClassification.NoInvolutionOneFixed`) is equivalent to: no residual
    X : Matrix 84 84 with `ConwayAdj (block_A X)` is `flip84`-invariant.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.InvolutionFixed
import Conway.Z84Relabel

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single)

namespace Z2Block

/-! ## Corollaries for an involution with a unique fixed vertex -/

section corollaries
variable {A : Matrix99 Nat} {t : Fin 99 → Fin 99} {a : Fin 99}

theorem fixedNbrs_unique (ha : t a = a) (hu : ∀ i, t i = i → i = a) (x : Fin 99) :
    PrimeOrbits.fixedNbrs A t x = A x a := by
  unfold PrimeOrbits.fixedNbrs
  have hpt : ∀ v, (if t v = v then A x v else 0) = (if v = a then A x v else 0) := by
    intro v
    if hv : v = a then
      rw [if_pos (by rw [hv]; exact ha), if_pos hv]
    else
      rw [if_neg (fun e => hv (hu v e)), if_neg hv]
  rw [sumFin_congr hpt, sumFin_eq_single a (fun v => A x v)]

/-- For x ≠ a: x ~ t x iff x ~ a. -/
theorem adj_t_iff (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    (ha : t a = a) (hu : ∀ i, t i = i → i = a) (x : Fin 99) (hx : x ≠ a) :
    A x (t x) = 1 ↔ A x a = 1 := by
  have htx : t x ≠ x := fun e => hx (hu x e)
  rw [← fixedNbrs_unique (A := A) ha hu x]
  exact ⟨InvolutionFixed.aut_edge_phi_one hA hiso h2 htx,
    InvolutionFixed.phi_one_aut_edge hA hiso h2 htx⟩

/-- α₁ = 14: the vertices adjacent to their image are exactly the neighbours of a. -/
theorem alpha1_eq_14 (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j)
    (h2 : t^[2] = id) (ha : t a = a) (hu : ∀ i, t i = i → i = a) :
    sumFin (fun x => A x (t x)) = 14 := by
  have hpt : ∀ x, A x (t x) = A a x := by
    intro x
    if hx : x = a then
      rw [hx, ha]
    else
      have hiff := adj_t_iff hA hiso h2 ha hu x hx
      rw [hA.2.1 a x]
      rcases hA.2.2.1 x a with h0 | h1
      · rw [h0]
        rcases hA.2.2.1 x (t x) with k0 | k1
        · exact k0
        · exact absurd (hiff.mp k1) (by rw [h0]; decide)
      · rw [h1]
        exact hiff.mpr h1
  rw [sumFin_congr hpt]
  exact conway_row_sum A hA a

/-- t swaps the two ends of each matching edge of N(a). -/
theorem t_swaps (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    (ha : t a = a) (hu : ∀ i, t i = i → i = a) (x : Fin 99) (hx : A a x = 1) :
    A a (t x) = 1 ∧ A x (t x) = 1 ∧ t x ≠ x := by
  have hxa : x ≠ a := fun e => by
    rw [e, hA.1 a] at hx; exact absurd hx (by decide)
  refine ⟨by rw [NoOrder5.fixed_inv_left hiso ha]; exact hx,
    (adj_t_iff hA hiso h2 ha hu x hxa).mpr (PrimeOrbits.symm_adj hA hx),
    fun e => hxa (hu x e)⟩

end corollaries

/-! ## The fixed permutation tau0 of the block labelling -/

def tw14 (b : Fin 14) : Fin 14 := ⟨twin14 b.val, twin14_lt b.isLt⟩

/-- The pair {twin p, twin q} of the pair y = {p, q}. -/
def flip84 (y : Fin 84) : Fin 84 :=
  ⟨pairIndex (if twin14 (nePair y).1 < twin14 (nePair y).2
      then (twin14 (nePair y).1, twin14 (nePair y).2)
      else (twin14 (nePair y).2, twin14 (nePair y).1)) % 84, Nat.mod_lt _ (by decide)⟩

def tau0 (i : Fin 99) : Fin 99 :=
  if i.val = 0 then i
  else if h : i.val ≤ 14 then nbrV (tw14 ⟨i.val - 1, by omega⟩)
  else farV (flip84 ⟨i.val - 15, by have := i.isLt; omega⟩)

theorem tau0_root : tau0 rootV = rootV := by
  unfold tau0; rw [if_pos rootV_val]

theorem tau0_nbr (b : Fin 14) : tau0 (nbrV b) = nbrV (tw14 b) := by
  unfold tau0
  rw [if_neg (nbrV_ne_zero_val b), dif_pos (nbrV_val_le b)]
  congr 2

theorem tau0_far (y : Fin 84) : tau0 (farV y) = farV (flip84 y) := by
  unfold tau0
  rw [if_neg (farV_ne_zero_val y), dif_neg (farV_val_gt y)]
  congr 2

/-! Finite checks against the structural pair table `nePairs`. -/

def farCheck (y : Fin 84) : Bool :=
  decide ((nePair y).1 < 14) && decide ((nePair y).2 < 14) &&
  (ind (nePair y).1 (nePair y) == 1) && (ind (nePair y).2 (nePair y) == 1) &&
  (ind (twin14 (nePair y).1) (nePair (flip84 y)) == 1) &&
  (ind (twin14 (nePair y).2) (nePair (flip84 y)) == 1) &&
  (twin14 (nePair y).1 != twin14 (nePair y).2)

theorem far_check : (List.finRange 84).all farCheck = true := by decide +kernel

def flipInvCheck (y : Fin 84) : Bool :=
  ((flip84 (flip84 y)).val == y.val) && ((flip84 y).val != y.val)

theorem flipInv_check : (List.finRange 84).all flipInvCheck = true := by decide +kernel

def nfCheck (b : Nat) (y : Fin 84) : Bool :=
  ind (twin14 b) (nePair (flip84 y)) == ind b (nePair y)

theorem nf_check : (List.range 14).all (fun b => (List.finRange 84).all (nfCheck b)) = true := by
  decide +kernel

theorem tw14_invol : ∀ b : Fin 14, tw14 (tw14 b) = b := by decide
theorem tw14_ne : ∀ b : Fin 14, tw14 b ≠ b := by decide

theorem M_twin : ∀ b : Fin 14, M_val b (tw14 b) = 1 := by decide +kernel
theorem M_tw : ∀ b c : Fin 14, M_val (tw14 b) (tw14 c) = M_val b c := by decide +kernel

theorem flip84_invol (y : Fin 84) : flip84 (flip84 y) = y := by
  have h := all_of_mem flipInv_check (List.mem_finRange y)
  unfold flipInvCheck at h
  rw [Bool.and_eq_true_iff] at h
  exact Fin.ext (beq_iff_eq.mp h.1)

theorem flip84_ne (y : Fin 84) : flip84 y ≠ y := by
  have h := all_of_mem flipInv_check (List.mem_finRange y)
  unfold flipInvCheck at h
  rw [Bool.and_eq_true_iff] at h
  exact fun e => (bne_iff_ne.mp h.2) (congrArg Fin.val e)

theorem B_flip (b : Fin 14) (y : Fin 84) : B_val (tw14 b) (flip84 y) = B_val b y := by
  have hb : b.val ∈ List.range 14 := List.mem_range.mpr b.isLt
  have h0 := all_of_mem (p := fun c => (List.finRange 84).all (nfCheck c)) nf_check hb
  have h1 : (List.finRange 84).all (nfCheck b.val) = true := h0
  have h : nfCheck b.val y = true := all_of_mem h1 (List.mem_finRange y)
  unfold nfCheck at h
  rw [B_val_eq, B_val_eq]
  exact beq_iff_eq.mp h

/-- The two neighbour indices of the far vertex y and their twins. -/
structure FarData (y : Fin 84) where
  p : Fin 14
  q : Fin 14
  bp : B_val p y = 1
  bq : B_val q y = 1
  bp' : B_val (tw14 p) (flip84 y) = 1
  bq' : B_val (tw14 q) (flip84 y) = 1
  ne : tw14 p ≠ tw14 q

def farData (y : Fin 84) : FarData y := by
  have h := all_of_mem far_check (List.mem_finRange y)
  unfold farCheck at h
  simp only [Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have l1 : (nePair y).1 < 14 := of_decide_eq_true h1
  have l2 : (nePair y).2 < 14 := of_decide_eq_true h2
  exact
    { p := ⟨(nePair y).1, l1⟩, q := ⟨(nePair y).2, l2⟩
      bp := by rw [B_val_eq]; exact beq_iff_eq.mp h3
      bq := by rw [B_val_eq]; exact beq_iff_eq.mp h4
      bp' := by rw [B_val_eq]; exact beq_iff_eq.mp h5
      bq' := by rw [B_val_eq]; exact beq_iff_eq.mp h6
      ne := fun e => (bne_iff_ne.mp h7) (congrArg Fin.val e) }

/-! ## t ∘ σ = σ ∘ tau0 in any block labelling rooted at the fixed vertex -/

section comm
variable {A : Matrix99 Nat} {t : Fin 99 → Fin 99} {a : Fin 99}

theorem t_comm (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    (ha : t a = a) (hu : ∀ i, t i = i → i = a)
    (σ : Fin 99 → Fin 99) (hσinj : ∀ i j, σ i = σ j → i = j) (hσ0 : σ rootV = a)
    (X : Matrix 84 84) (hblk : ∀ i j, A (σ i) (σ j) = block_A X i j) (i : Fin 99) :
    t (σ i) = σ (tau0 i) := by
  have htt : ∀ x, t (t x) = x := fun x => congrFun h2 x
  -- neighbours
  have hnbr : ∀ b : Fin 14, t (σ (nbrV b)) = σ (nbrV (tw14 b)) := by
    intro b
    have hax : A a (σ (nbrV b)) = 1 := by rw [← hσ0, hblk, eval_rn]
    obtain ⟨h1, h2', _⟩ := t_swaps hA hiso h2 ha hu _ hax
    have hw1 : A a (σ (nbrV (tw14 b))) = 1 := by rw [← hσ0, hblk, eval_rn]
    have hw2 : A (σ (nbrV (tw14 b))) (σ (nbrV b)) = 1 := by
      rw [hblk, eval_nn, M_symm]; exact M_twin b
    exact PrimeOrbits.common_unique hA hax h1 (PrimeOrbits.symm_adj hA h2') hw1 hw2
  rcases fin99_cases i with hi | ⟨b, hi⟩ | ⟨y, hi⟩
  · rw [hi, tau0_root, hσ0, ha]
  · rw [hi, tau0_nbr]; exact hnbr b
  · rw [hi, tau0_far]
    let d := farData y
    let c1 := σ (nbrV (tw14 d.p))
    let c2 := σ (nbrV (tw14 d.q))
    let w1 := t (σ (farV y))
    let w2 := σ (farV (flip84 y))
    show w1 = w2
    if hw : w1 = w2 then exact hw
    else
      exfalso
      have hc12 : c1 ≠ c2 := fun e => d.ne (nbrV_inj (hσinj _ _ e))
      have ha1 : a ≠ w1 := fun e => by
        have e' : t (t (σ (farV y))) = t a := congrArg t e.symm
        rw [htt, ha, ← hσ0] at e'
        exact rootV_ne_farV y (hσinj _ _ e').symm
      have ha2 : a ≠ w2 := fun e => by
        rw [← hσ0] at e
        exact rootV_ne_farV _ (hσinj _ _ e)
      have e1 : A c1 a = 1 := by show A (σ _) a = 1; rw [← hσ0, hblk, eval_nr]
      have f1 : A a c2 = 1 := by show A a (σ _) = 1; rw [← hσ0, hblk, eval_rn]
      have e2 : A c1 w1 = 1 := by
        show A (σ (nbrV (tw14 d.p))) (t (σ (farV y))) = 1
        rw [← hnbr d.p, hiso, hblk, eval_nf]; exact d.bp
      have f2 : A w1 c2 = 1 := by
        show A (t (σ (farV y))) (σ (nbrV (tw14 d.q))) = 1
        rw [← hnbr d.q, hiso, hblk, eval_fn]; exact d.bq
      have e3 : A c1 w2 = 1 := by
        show A (σ (nbrV (tw14 d.p))) (σ (farV (flip84 y))) = 1
        rw [hblk, eval_nf]; exact d.bp'
      have f3 : A w2 c2 = 1 := by
        show A (σ (farV (flip84 y))) (σ (nbrV (tw14 d.q))) = 1
        rw [hblk, eval_fn]; exact d.bq'
      exact Order3Fixed.no_three_common hA hc12 ha1 ha2 hw e1 f1 e2 f2 e3 f3

/-- The residual of a block labelling rooted at the fixed vertex is `flip84`-invariant. -/
theorem X_flip_inv (hA : ConwayAdj A) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    (ha : t a = a) (hu : ∀ i, t i = i → i = a)
    (σ : Fin 99 → Fin 99) (hσinj : ∀ i j, σ i = σ j → i = j) (hσ0 : σ rootV = a)
    (X : Matrix 84 84) (hblk : ∀ i j, A (σ i) (σ j) = block_A X i j) (y z : Fin 84) :
    X (flip84 y) (flip84 z) = X y z := by
  have hc := t_comm hA hiso h2 ha hu σ hσinj hσ0 X hblk
  rw [← eval_ff X (flip84 y) (flip84 z), ← hblk, ← tau0_far, ← tau0_far, ← hc, ← hc, hiso,
    hblk, eval_ff]

end comm

/-! ## Existence of a block labelling rooted at the fixed vertex -/

/-- The transposition of `a` and the root. -/
def swapV (a i : Fin 99) : Fin 99 := if i = a then rootV else if i = rootV then a else i

theorem swapV_invol (a i : Fin 99) : swapV a (swapV a i) = i := by
  unfold swapV
  if h1 : i = a then
    rw [if_pos h1]
    if h2 : rootV = a then rw [if_pos h2, h2, h1]
    else rw [if_neg h2, if_pos rfl, h1]
  else if h3 : i = rootV then
    rw [if_neg h1, if_pos h3, if_pos rfl, h3]
  else
    rw [if_neg h1, if_neg h3, if_neg h1, if_neg h3]

theorem swapV_root (a : Fin 99) : swapV a rootV = a := by
  unfold swapV
  if h : rootV = a then rw [if_pos h, h] else rw [if_neg h, if_pos rfl]

theorem swapV_bij (a : Fin 99) : Function.CBijective (swapV a) :=
  ⟨fun i j e => by rw [← swapV_invol a i, e, swapV_invol],
   fun y => ⟨swapV a y, swapV_invol a y⟩⟩

/-- Every Conway matrix has a block labelling sending the root to any given vertex. -/
theorem block_at (A : Matrix99 Nat) (hA : ConwayAdj A) (a : Fin 99) :
    ∃ (σ : Fin 99 → Fin 99) (X : Matrix 84 84), Function.CBijective σ ∧ σ rootV = a ∧
      ∀ i j, A (σ i) (σ j) = block_A X i j := by
  let A1 : Matrix99 Nat := fun i j => A (swapV a i) (swapV a j)
  have hA1 : ConwayAdj A1 := conwayAdj_relabel A (swapV_bij a) hA
  have hrel := relMat_eq_block A1 hA1
  have hb := relSigma_bij A1 hA1
  refine ⟨fun i => swapV a (relSigma A1 i), relX A1, ⟨fun i j e => ?_, fun y => ?_⟩, ?_,
    fun i j => congrFun (congrFun hrel i) j⟩
  · exact hb.1 ((swapV_bij a).1 e)
  · obtain ⟨x, hx⟩ := hb.2 (swapV a y)
    exact ⟨x, by show swapV a (relSigma A1 x) = y; rw [hx, swapV_invol]⟩
  · show swapV a (relSigma A1 rootV) = a
    rw [relSigma_root, swapV_root]

/-- Every Conway matrix with a nontrivial involution is a relabelling of a block matrix
    whose residual is `flip84`-invariant, with the involution acting as `tau0`. -/
theorem involution_block (A : Matrix99 Nat) (hA : ConwayAdj A) (t : Fin 99 → Fin 99)
    (hbij : Function.CBijective t) (hiso : ∀ i j, A (t i) (t j) = A i j) (h2 : t^[2] = id)
    (hnt : ∃ i, t i ≠ i) :
    ∃ (σ : Fin 99 → Fin 99) (X : Matrix 84 84), Function.CBijective σ ∧
      (∀ i j, A (σ i) (σ j) = block_A X i j) ∧ (∀ i, t (σ i) = σ (tau0 i)) ∧
      ∀ y z, X (flip84 y) (flip84 z) = X y z := by
  obtain ⟨a, ha, hu⟩ := InvolutionFixed.conway_involution_fixed hA t hbij hiso h2 hnt
  obtain ⟨σ, X, hσ, hσ0, hblk⟩ := block_at A hA a
  exact ⟨σ, X, hσ, hblk, t_comm hA hiso h2 ha hu σ (fun i j e => hσ.1 e) hσ0 X hblk,
    X_flip_inv hA hiso h2 ha hu σ (fun i j e => hσ.1 e) hσ0 X hblk⟩

/-! ## The converse: a flip-invariant residual gives an involution with one fixed point -/

theorem tau0_invol (i : Fin 99) : tau0 (tau0 i) = i := by
  rcases fin99_cases i with hi | ⟨b, hi⟩ | ⟨y, hi⟩
  · rw [hi, tau0_root, tau0_root]
  · rw [hi, tau0_nbr, tau0_nbr, tw14_invol]
  · rw [hi, tau0_far, tau0_far, flip84_invol]

theorem tau0_fixed (i : Fin 99) (h : tau0 i = i) : i = rootV := by
  rcases fin99_cases i with hi | ⟨b, hi⟩ | ⟨y, hi⟩
  · exact hi
  · rw [hi, tau0_nbr] at h; exact absurd (nbrV_inj h) (tw14_ne b)
  · rw [hi, tau0_far] at h; exact absurd (farV_inj h) (flip84_ne y)

theorem tau0_aut (X : Matrix 84 84) (hX : ∀ y z, X (flip84 y) (flip84 z) = X y z)
    (i j : Fin 99) : block_A X (tau0 i) (tau0 j) = block_A X i j := by
  rcases fin99_cases i with hi | ⟨b, hi⟩ | ⟨y, hi⟩ <;>
    rcases fin99_cases j with hj | ⟨c, hj⟩ | ⟨z, hj⟩ <;> subst hi <;> subst hj
  · rw [tau0_root]
  · rw [tau0_root, tau0_nbr, eval_rn, eval_rn]
  · rw [tau0_root, tau0_far, eval_rf, eval_rf]
  · rw [tau0_root, tau0_nbr, eval_nr, eval_nr]
  · rw [tau0_nbr, tau0_nbr, eval_nn, eval_nn, M_tw]
  · rw [tau0_nbr, tau0_far, eval_nf, eval_nf, B_flip]
  · rw [tau0_root, tau0_far, eval_fr, eval_fr]
  · rw [tau0_nbr, tau0_far, eval_fn, eval_fn, B_flip]
  · rw [tau0_far, tau0_far, eval_ff, eval_ff, hX]

/-- hZ2 in block form: there is no Conway matrix with an involution fixing exactly one
    vertex iff no flip-invariant residual gives a Conway block matrix. -/
theorem noInvolution_iff_noFlipResidual :
    (¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)) ↔
    ¬ ∃ X : Matrix 84 84, ConwayAdj (block_A X) ∧ ∀ y z, X (flip84 y) (flip84 z) = X y z := by
  constructor
  · intro hno ⟨X, hX, hinv⟩
    apply hno
    refine ⟨block_A X, hX, tau0, ⟨fun i j e => ?_, fun y => ⟨tau0 y, tau0_invol y⟩⟩,
      funext tau0_invol, ⟨rootV, tau0_root, tau0_fixed⟩, tau0_aut X hinv⟩
    rw [← tau0_invol i, e, tau0_invol]
  · intro hno ⟨A, hA, t, hbij, h2, ⟨x, hx, hxu⟩, hiso⟩
    apply hno
    have hnt : ∃ i, t i ≠ i := by
      if h0 : x = rootV then
        refine ⟨nbrV ⟨0, by decide⟩, fun e => ?_⟩
        have := hxu _ e
        rw [h0] at this
        exact rootV_ne_nbrV _ this.symm
      else
        exact ⟨rootV, fun e => h0 (hxu _ e).symm⟩
    obtain ⟨σ, X, hσ, hblk, _, hinv⟩ := involution_block A hA t hbij hiso h2 hnt
    refine ⟨X, ?_, hinv⟩
    have hm : block_A X = fun i j => A (σ i) (σ j) :=
      funext fun i => funext fun j => (hblk i j).symm
    rw [hm]
    exact conwayAdj_relabel A hσ hA

#print axioms alpha1_eq_14
#print axioms t_swaps
#print axioms t_comm
#print axioms X_flip_inv
#print axioms involution_block
#print axioms noInvolution_iff_noFlipResidual

end Z2Block
end Matrix99
