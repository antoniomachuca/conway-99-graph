/-
  Conway/Z2KEmptySplit.lean

  K = ∅ under the partner normal form (docs/hz2_paths/32_ktype_v2.md §1).

  `KE X`: no edge-pair is kind 2.  Every matching-preserving relabelling keeps K = ∅
  (`ke_pull`): it sends the two orbits over an edge-pair to the two orbits over the image pair
  (`mate_rho`, from two kernel tables), so K2 of the relabelled residual at c is K2 of the
  original at the image of c (`K2_pull_iff`).  The relabellings of `Z2Twin.twin_of_no10` and
  `Z2Cases2.level2` are of this form, so both arguments go through with K = ∅ carried along
  (`twin_of_no10_KE`, `level2_KE`, re-proved here because the originals return an unspecified
  relabelled residual).  With `Z2NoTwin.noTwin` this gives: if the 12 K = ∅ subcase CNFs
  `cnfKE tail c` (c ∈ `remainingSubcases10`) are unsatisfiable, no flip84-invariant Conway
  residual has K = ∅ (`noKE_of_cnf`).

  `noInvolution_of_split`: hZ2 from refutations of a K-type family F r for r = 1..28 and of the
  12 K = ∅ subcase CNFs.  `noInvolution_of_ktype_kempty` instantiates it with v1
  (`KType.cnfZ2K`) and the tail `cutAll ++ kUnits repTab[0]`.

  Every theorem: PROVED (choice-free) where its `#print axioms` line at the end is a subset of
  [propext, Quot.sound].  These are implications: no CNF here has been refuted, and hZ2 stays
  PENDING.
-/
import Conway.Z2KType
import Conway.Z2TwinBridge

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block
namespace KEmpty
open Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge Z2Q0Deg3 KType Cuts Cuts2

variable {X : Matrix 84 84}

/-- K = ∅: no edge-pair is kind 2. -/
def KE (X : Matrix 84 84) : Prop := ∀ c : Fin 21, ¬ K2 X c

/-! ## Mates under a relabelling -/

/-- The representatives of the two orbits over c share their first point and differ by the
    twin at the second.  PROVED (choice-free), axioms [propext]. -/
theorem rep_lohi : ∀ c : Fin 21,
    np1 (rep (hi c)) = np1 (rep (lo c)) ∧ np2 (rep (hi c)) = tw14 (np2 (rep (lo c))) := by
  decide +kernel

/-- Twinning one point of a far vertex moves it to the mate orbit.
    PROVED (choice-free), axioms [propext]. -/
theorem mate_pidx : ∀ u v : Fin 14, u.val / 2 ≠ v.val / 2 →
    orb (pidx (sortP u.val (tw14 v).val)) = mt (orb (pidx (sortP u.val v.val))) := by
  decide +kernel

/-- A matching-preserving relabelling sends mates to mates.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem mate_rho (π : Fin 14 → Fin 14) (hinj : ∀ a b, π a = π b → a = b)
    (htw : ∀ a, π (tw14 a) = tw14 (π a)) (c : Fin 21) :
    orb (rhoP π (rep (hi c))) = mt (orb (rhoP π (rep (lo c)))) := by
  rw [rhoP_def π (rep (hi c)), rhoP_def π (rep (lo c)), (rep_lohi c).1, (rep_lohi c).2, htw]
  exact mate_pidx _ _ (valid_pi π hinj htw (rep (lo c)))

/-- Converse of `Z2TwoTwin.kind2_of`.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem K2_of_mate (hC : FlipConway X) {o : Fin 42} (h : Q X o (mt o) = 2) : K2 X (bs o) := by
  show Q X (lo (bs o)) (hi (bs o)) = 2
  rcases lo_or_hi o with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact h
  · rw [← h1, ← h2, Z2Quotient.Q_symm hC.1 hC.2]; exact h

/-- Kind 2 under a matching-preserving relabelling.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem K2_pull_iff (hC : FlipConway X) (π : Fin 14 → Fin 14)
    (hinj : ∀ a b, π a = π b → a = b) (htw : ∀ a, π (tw14 a) = tw14 (π a)) (c : Fin 21) :
    K2 (pullX X (rhoP π)) c ↔ K2 X (bs (orb (rhoP π (rep (lo c))))) := by
  constructor
  · intro hk
    have h : X (rhoP π (rep (lo c))) (rhoP π (rep (hi c))) +
        X (rhoP π (rep (lo c))) (flip84 (rhoP π (rep (hi c)))) = 2 := by
      rw [← rho_flip π hinj htw]; exact hk
    rw [Q_pair hC, mate_rho π hinj htw c] at h
    exact K2_of_mate hC h
  · intro hk
    exact K2_pull hC π hinj htw rfl (mate_rho π hinj htw c) hk

/-- K = ∅ is invariant under matching-preserving relabellings.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ke_pull (hC : FlipConway X) (hE : KE X) (π : Fin 14 → Fin 14)
    (hinj : ∀ a b, π a = π b → a = b) (htw : ∀ a, π (tw14 a) = tw14 (π a)) :
    KE (pullX X (rhoP π)) :=
  fun c hk => hE _ ((K2_pull_iff hC π hinj htw c).mp hk)

/-! ## K = ∅ and the K-vector -/

/-- PROVED (choice-free), axioms [propext]. -/
theorem rep0_false : ∀ c : Fin 21, nth (KType.repTab.getD 0 []) c.val = false := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ke_of_kvec (h : kvec X = KType.repTab.getD 0 []) : KE X := by
  intro c hk
  have e := nth_kvec (X := X) c
  rw [h, rep0_false c] at e
  exact of_decide_eq_false e.symm hk

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kvec_of_ke (hE : KE X) : kvec X = KType.repTab.getD 0 [] := by
  have hf : kvecF X = fun _ => false := funext fun n => decide_eq_false (hE (f21 n))
  unfold kvec
  rw [hf]
  decide

/-! ## The twin argument with K = ∅ -/

/-- `Z2Twin.twin_of_no10` restricted to K = ∅: if cases 1 and 0 admit no residual with K = ∅,
    every residual with K = ∅ is twin.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twin_of_no10_KE (h1 : ¬ ∃ X, FlipConway X ∧ KE X ∧ PartnerAt X cn1)
    (h0 : ¬ ∃ X, FlipConway X ∧ KE X ∧ PartnerAt X cn0) (hC : FlipConway X) (hE : KE X) :
    Twin X := by
  intro y
  have hc : twinCheck y = true := all_of_mem twin_check (List.mem_finRange y)
  unfold twinCheck at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨hok, hy⟩, htp⟩ := hc
  obtain ⟨hinj, hsurj, htw⟩ := permOK_spec _ hok
  obtain ⟨hX1, hinv1⟩ := relabel (tabPerm tabT y) hinj hsurj htw X hC.1 hC.2
  have hE1 := ke_pull hC hE (tabPerm tabT y) hinj htw
  obtain ⟨z, _, e1, _, e3, _, _⟩ := partner hX1 hinv1 cy0
  have hpz : PairAt (pullX X (rhoP (tabPerm tabT y))) cy0 z := ⟨e1, e3⟩
  have hzc : typeCheck z = true := all_of_mem type_check (List.mem_finRange z)
  unfold typeCheck at hzc
  rw [Bool.or_eq_true, Bool.or_eq_true] at hzc
  rcases hzc with (hz | hz) | hz
  · exfalso
    have hdiag : pullX X (rhoP (tabPerm tabT y)) cy0 cy0 = 0 := by
      have h := hX1.1 (farV cy0)
      rw [eval_ff] at h
      exact h
    have hself := X_self_flip hX1 hinv1 cy0
    rcases inOrb_spec hz with e | e
    · rw [e, hdiag] at e1; exact absurd e1 (by decide)
    · rw [e, hself] at e1; exact absurd e1 (by decide)
  · have hp := pair_push (tabPerm tabT y) hinj htw hpz
    have hzo : rhoP (tabPerm tabT y) z = rhoP (tabPerm tabT y) cn2 ∨
        rhoP (tabPerm tabT y) z = flip84 (rhoP (tabPerm tabT y) cn2) := by
      rcases inOrb_spec hz with e | e
      · exact Or.inl (by rw [e])
      · exact Or.inr (by rw [e, rho_flip _ hinj htw])
    have ha := orb_symm (inOrb_spec hy)
    have hb := orb_symm (orb_trans hzo (inOrb_spec htp))
    exact ⟨pair_four hC hp _ _ ha hb, pair_four hC hp _ _ ha (orb_flip hb)⟩
  · exfalso
    rw [Bool.and_eq_true, Bool.and_eq_true] at hz
    obtain ⟨⟨hok2, hy2⟩, hn⟩ := hz
    obtain ⟨hinj2, hsurj2, htw2⟩ := permOK_spec _ hok2
    obtain ⟨hC2, hinv2⟩ := relabel (normT z) hinj2 hsurj2 htw2 _ hX1 hinv1
    have hE2 := ke_pull ⟨hX1, hinv1⟩ hE1 (normT z) hinj2 htw2
    rw [Bool.or_eq_true] at hn
    rcases hn with e | e
    · exact h1 ⟨_, ⟨hC2, hinv2⟩, hE2, pair_pull (normT z) hinj2 htw2 ⟨hX1, hinv1⟩ hpz hy2 e⟩
    · exact h0 ⟨_, ⟨hC2, hinv2⟩, hE2, pair_pull (normT z) hinj2 htw2 ⟨hX1, hinv1⟩ hpz hy2 e⟩

/-! ## Second level with K = ∅ -/

/-- `Z2Cases2.level2` with K = ∅ carried along.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem level2_KE (cn y1 : Fin 84) (reps : List (Fin 84)) (tab : List (List Nat))
    (hchk : (List.finRange 84).all (l2Check cn y1 reps tab) = true)
    (hC : FlipConway X) (hE : KE X) (hP : PairAt X cy0 cn) :
    ∃ X' : Matrix 84 84, FlipConway X' ∧ KE X' ∧ PairAt X' cy0 cn ∧
      ∃ s ∈ reps, PairAt X' y1 s := by
  obtain ⟨hX, hinv⟩ := hC
  obtain ⟨z, _, h1, _, h3, _, _⟩ := partner hX hinv y1
  have hp1 : PairAt X y1 z := ⟨h1, h3⟩
  have hdiag : X y1 y1 = 0 := by
    have h := hX.1 (farV y1)
    rw [eval_ff] at h
    exact h
  have hself := X_self_flip hX hinv y1
  have hz1 : inOrb z y1 = false := by
    cases e : inOrb z y1 with
    | false => rfl
    | true =>
      exfalso
      rcases inOrb_spec e with e1 | e1
      · rw [e1, hdiag] at h1; exact absurd h1 (by decide)
      · rw [e1, hself] at h1; exact absurd h1 (by decide)
  have hc : l2Check cn y1 reps tab z = true := all_of_mem hchk (List.mem_finRange z)
  unfold l2Check at hc
  rw [hz1, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hok, h0⟩, hcn⟩, hy1⟩, hs⟩ := hc
  obtain ⟨hinj, hsurj, htw⟩ := permOK_spec _ hok
  obtain ⟨hC1, hC2⟩ := relabel (tabPerm tab z) hinj hsurj htw X hX hinv
  obtain ⟨s, hsm, hsz⟩ := List.any_eq_true.mp hs
  exact ⟨pullX X (rhoP (tabPerm tab z)), ⟨hC1, hC2⟩,
    ke_pull ⟨hX, hinv⟩ hE (tabPerm tab z) hinj htw,
    pair_pull _ hinj htw ⟨hX, hinv⟩ hP h0 hcn, s, hsm,
    pair_pull _ hinj htw ⟨hX, hinv⟩ hp1 hy1 hsz⟩

/-! ## The K = ∅ subcase CNFs -/

/-- The two partner units of y0 and the two of y1 for the subcase c = (n, y1, s). -/
def partUnits (c : Fin 84 × Fin 84 × Fin 84) : CNF :=
  [[Cnf.xl cy0 c.1], [Cnf.xl cy0 (flip84 c.1)], [Cnf.xl c.2.1 c.2.2],
    [Cnf.xl c.2.1 (flip84 c.2.2)]]

/-- The K = ∅ subcase CNF: the residual CNF without partner units, a tail of clauses valid
    for every residual with K = ∅, and the four partner units of c. -/
def cnfKE (tail : CNF) (c : Fin 84 × Fin 84 × Fin 84) : Nat × CNF :=
  (nvarsK, baseNP ++ tail ++ partUnits c)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem partUnits_eval (hC : FlipConway X) {c : Fin 84 × Fin 84 × Fin 84}
    (hp : PartnerAt X c.1) (hq : PairAt X c.2.1 c.2.2) :
    evalCNF (tau X) (partUnits c) = true := by
  unfold partUnits evalCNF
  rw [List.all_cons, List.all_cons, List.all_cons, List.all_cons, List.all_nil,
    evalClause_single, evalClause_single, evalClause_single, evalClause_single,
    lit_pos hC _ _ hp.1, lit_pos hC _ _ hp.2, lit_pos hC _ _ hq.1, lit_pos hC _ _ hq.2]
  rfl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cnfKE_sound (tail : CNF) (htail : evalCNF (tau X) tail = true) (hC : FlipConway X)
    {c : Fin 84 × Fin 84 × Fin 84} (hp : PartnerAt X c.1) (hq : PairAt X c.2.1 c.2.2) :
    Satisfiable (cnfKE tail c).2 := by
  refine ⟨tau X, ?_⟩
  show evalCNF (tau X) (baseNP ++ tail ++ partUnits c) = true
  rw [evalCNF_append, evalCNF_append, baseNP_eval hC, htail, partUnits_eval hC hp hq]
  rfl

section tail
variable (tail : CNF) (htail : ∀ X : Matrix 84 84, FlipConway X → KE X → evalCNF (tau X) tail = true)
  (h : ∀ c ∈ remainingSubcases10, ¬ Satisfiable (cnfKE tail c).2)

include htail h in
/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem subcase10_KE (c : Fin 84 × Fin 84 × Fin 84) (hc : c ∈ subcases) (hn : c.1 ≠ cn2) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ KE X ∧ PartnerAt X c.1 ∧ PairAt X c.2.1 c.2.2 := by
  intro ⟨X, hC, hE, hp, hq⟩
  cases he : elementaryCheck c with
  | true => exact subcase_excluded_of_reuse c he ⟨X, hC, hp, hq⟩
  | false =>
    have hr : c ∈ remainingSubcases := List.mem_filter.mpr ⟨hc, by rw [he]; rfl⟩
    have hb : (c.1 == cn2) = false := by
      cases ht : (c.1 == cn2) with
      | false => rfl
      | true => exact False.elim (hn (beq_iff_eq.mp ht))
    have hr10 : c ∈ remainingSubcases10 := List.mem_filter.mpr ⟨hr, by rw [hb]; rfl⟩
    exact h c hr10 (cnfKE_sound tail (htail X hC hE) hC hp hq)

include htail h in
/-- Cases 1 and 0 admit no residual with K = ∅.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cases10_KE :
    (¬ ∃ X, FlipConway X ∧ KE X ∧ PartnerAt X cn1) ∧
      (¬ ∃ X, FlipConway X ∧ KE X ∧ PartnerAt X cn0) := by
  refine ⟨fun ⟨X, hC, hE, hp⟩ => ?_, fun ⟨X, hC, hE, hp⟩ => ?_⟩
  · obtain ⟨X', hC', hE', hp', s, hs, hq⟩ := level2_KE cn1 y1c1 reps1 tab1 l2_check1 hC hE hp
    apply subcase10_KE tail htail h (cn1, y1c1, s) ?_
      (by change cn1 ≠ cn2; decide +kernel) ⟨X', hC', hE', hp', hq⟩
    unfold subcases
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
  · obtain ⟨X', hC', hE', hp', s, hs, hq⟩ := level2_KE cn0 y1c0 reps0 tab0 l2_check0 hC hE hp
    apply subcase10_KE tail htail h (cn0, y1c0, s) ?_
      (by change cn0 ≠ cn2; decide +kernel) ⟨X', hC', hE', hp', hq⟩
    unfold subcases
    exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)

include htail h in
/-- No flip84-invariant Conway residual has K = ∅, given the 12 K = ∅ subcase refutations.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noKE_of_cnf : ¬ ∃ X : Matrix 84 84, FlipConway X ∧ KE X := fun ⟨X, hC, hE⟩ =>
  have h10 := cases10_KE tail htail h
  noTwin ⟨X, hC, twin_of_no10_KE h10.1 h10.2 hC hE⟩

end tail

/-! ## The split bridge -/

/-- hZ2 from refutations of a K-type family F at the 28 non-empty types and of the 12 K = ∅
    subcase CNFs.  An implication.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_split (F : Nat → CNF)
    (hF : ∀ (Y : Matrix 84 84) (r : Nat), FlipConway Y → kvec Y = KType.repTab.getD r [] →
      Satisfiable (F r))
    (tail : CNF) (htail : ∀ X : Matrix 84 84, FlipConway X → KE X → evalCNF (tau X) tail = true)
    (hK : ∀ r : Fin 29, r.val ≠ 0 → ¬ Satisfiable (F r.val))
    (hE : ∀ c ∈ remainingSubcases10, ¬ Satisfiable (cnfKE tail c).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  rw [noInvolution_iff_noFlipResidual]
  rintro ⟨X, hX, hinv⟩
  have hC : FlipConway X := ⟨hX, hinv⟩
  obtain ⟨r, hr, ts, hts, e⟩ := kvec_good hC
  obtain ⟨Y, hY, eY⟩ := relabel_seq ts X hC hts
  rcases r with _ | r
  · exact noKE_of_cnf tail htail hE ⟨Y, hY, ke_of_kvec (eY.trans e)⟩
  · exact hK ⟨r + 1, hr⟩ (Nat.succ_ne_zero r) (hF Y (r + 1) hY (eY.trans e))

/-- The v1 tail for K = ∅: the proved cuts and the 21 clauses "no base is kind 2". -/
def tailV1 : CNF := cutAll ++ kUnits (KType.repTab.getD 0 [])

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tailV1_eval (hC : FlipConway X) (hE : KE X) : evalCNF (tau X) tailV1 = true := by
  unfold tailV1
  rw [evalCNF_append, cutAll_eval hC, ← kvec_of_ke hE, kUnits_eval hC]
  rfl

/-- hZ2 from refutations of the 28 non-empty v1 K-type CNFs and of the 12 K = ∅ subcase CNFs
    `cnfKE tailV1 c`.  An implication: none of these 40 CNFs has been refuted.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_ktype_kempty
    (hK : ∀ r : Fin 29, r.val ≠ 0 → ¬ Satisfiable (cnfZ2K r.val).2)
    (hE : ∀ c ∈ remainingSubcases10, ¬ Satisfiable (cnfKE tailV1 c).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_split (fun r => (cnfZ2K r).2) (fun _ _ hY e => cnfZ2K_sound hY e) tailV1
    (fun _ hC hE => tailV1_eval hC hE) hK hE

end KEmpty
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.KEmpty.rep_lohi
#print axioms Matrix99.Z2Block.KEmpty.mate_pidx
#print axioms Matrix99.Z2Block.KEmpty.mate_rho
#print axioms Matrix99.Z2Block.KEmpty.K2_of_mate
#print axioms Matrix99.Z2Block.KEmpty.K2_pull_iff
#print axioms Matrix99.Z2Block.KEmpty.ke_pull
#print axioms Matrix99.Z2Block.KEmpty.rep0_false
#print axioms Matrix99.Z2Block.KEmpty.ke_of_kvec
#print axioms Matrix99.Z2Block.KEmpty.kvec_of_ke
#print axioms Matrix99.Z2Block.KEmpty.twin_of_no10_KE
#print axioms Matrix99.Z2Block.KEmpty.level2_KE
#print axioms Matrix99.Z2Block.KEmpty.partUnits_eval
#print axioms Matrix99.Z2Block.KEmpty.cnfKE_sound
#print axioms Matrix99.Z2Block.KEmpty.subcase10_KE
#print axioms Matrix99.Z2Block.KEmpty.cases10_KE
#print axioms Matrix99.Z2Block.KEmpty.noKE_of_cnf
#print axioms Matrix99.Z2Block.KEmpty.noInvolution_of_split
#print axioms Matrix99.Z2Block.KEmpty.tailV1_eval
#print axioms Matrix99.Z2Block.KEmpty.noInvolution_of_ktype_kempty
