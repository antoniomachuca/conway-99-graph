/-
  Conway/Z2Twin.lean

  The twin question of hZ2 (docs/hZ2_twin.md, docs/hZ2_block_analysis.md §6-7c).

  For a far vertex y = {p, u} (Lean: `nePair y = (p, u)`, p < u) let `twinPair y` = {p, u'}, where
  u' = `tw14 u` is the other end of the matching edge of u.  The orbit of `twinPair y` is
  {{p, u'}, {p', u}}, the second flip84-orbit over the same edge pair as y.  A
  flip84-invariant Conway residual X has the twin property (`Twin X`) when y ~ {p, u'} and
  y ~ {p', u} for every y: every partner orbit (`Z2Partner.partner`) has type 2, and the star
  involutions μ_p, ν̃_p of the hand analysis are all the twin map.  Both positive controls
  (Paley(9), BvLS(243)) have this property (scripts/z2_twin_controls.py).

  * `pair_unique`: two partner orbits of one far vertex coincide.
  * `twin_not_case10`: a twin residual is in case 2 and in neither case 1 nor case 0.
  * `twin_of_no10`: if cases 1 and 0 admit no residual, every residual is twin.  Every orbit is
    moved onto y0 = {0, 2} by a matching-preserving relabelling (`tabT`, kernel-checked by
    `twin_check`); a non-twin partner then normalizes into case 1 or 0 (`type_check`, which
    reuses `normTab` of `Conway/Z2Cases.lean`).
  * `twin_iff_no_case10`: (∀ X, FlipConway X → Twin X) ↔ cases 1 and 0 are empty.
    So "all star maps are the twin" is equivalent to the refutation of cases 1 and 0; it is
    not a weaker lemma.
  * `twin_iff_case2_all`: (∀ X, FlipConway X → Twin X) ↔ (∀ X, FlipConway X → PartnerAt X cn2).
  * `noInvolution_iff_twin_split`: hZ2 ↔ (case 1 empty) ∧ (case 0 empty) ∧ (no twin residual).
    Case 2 may therefore be replaced by the twin case, in which the whole partner pairing is
    fixed.
  * `cnfZ2T` = `cnfZ2 cn2` + 168 twin units, `cnfZ2T_sound`, and the bridge
    `noInvolution_of_cnf_twin`: refuting the 16 level-2 subcases of cases 1 and 0
    (`Conway/Z2Cases2.lean`) and `cnfZ2T` proves hZ2.  The 7 case-2 subcases are not needed.

  Status: every theorem is PROVED (choice-free); the exact axiom set is in its docstring and
  the `#print axioms` lines at the end (all ⊆ [propext, Quot.sound]).  Nothing here refutes
  any case.  `Conway/Z2NoTwin.lean` (`noTwin`) shows that no residual is twin, so the
  universal twin statement holds only vacuously and hZ2 reduces to cases 1 and 0.
-/
import Conway.Z2Cases2

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block

/-! ## The twin pair and the twin property -/

/-- For y = {p, u} with p < u: the far vertex {p, u'}. -/
def twinPair (y : Fin 84) : Fin 84 := pidx (sortP (np1 y).val (tw14 (np2 y)).val)

/-- Twin property: y ~ {p, u'} and y ~ {p', u} for every far vertex y = {p, u}, i.e. the
    partner orbit of every orbit is the other orbit over the same edge pair. -/
def Twin (X : Matrix 84 84) : Prop := ∀ y : Fin 84, PairAt X y (twinPair y)

/-- twinPair {0, 2} = {0, 3} (= cn2).  Kernel computation.
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twinPair_cy0 : twinPair cy0 = cn2 := by decide +kernel

/-- cn1 = {0, 4} and cn0 = {4, 6} are not in the orbit of cn2.  Kernel computation.
    Status: PROVED (choice-free), axioms [propext]. -/
theorem cn_distinct : (cn1 ≠ cn2 ∧ cn1 ≠ flip84 cn2) ∧ (cn0 ≠ cn2 ∧ cn0 ≠ flip84 cn2) := by
  decide +kernel

/-! ## Orbit membership -/

/-- Orbit membership is symmetric.  Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem orb_symm {w z : Fin 84} (h : w = z ∨ w = flip84 z) : z = w ∨ z = flip84 w := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, flip84_invol])

/-- Orbit membership is transitive.  Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem orb_trans {a b c : Fin 84} (h1 : a = b ∨ a = flip84 b) (h2 : b = c ∨ b = flip84 c) :
    a = c ∨ a = flip84 c := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1.trans h2)
  · exact Or.inr (by rw [h1, h2])
  · exact Or.inl (by rw [h1, h2, flip84_invol])

/-- Orbit membership is preserved by flip84 on the left.
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem orb_flip {a b : Fin 84} (h : a = b ∨ a = flip84 b) :
    flip84 a = b ∨ flip84 a = flip84 b := by
  rcases h with h | h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, flip84_invol])

/-! ## Uniqueness of the partner orbit -/

/-- Two partner orbits of the same far vertex coincide.
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pair_unique {X : Matrix 84 84} (hC : FlipConway X) {u v w : Fin 84}
    (hv : PairAt X u v) (hw : PairAt X u w) : w = v ∨ w = flip84 v := by
  obtain ⟨hX, hinv⟩ := hC
  obtain ⟨z, _, _, _, _, _, huniq⟩ := partner hX hinv u
  have common : ∀ c : Fin 84, PairAt X u c → (c = z ∨ c = flip84 z) := by
    intro c hc
    have e1 : block_A X (farV u) (farV c) = 1 := by rw [eval_ff]; exact hc.1
    have e2 : block_A X (farV c) (farV (flip84 u)) = 1 := by
      rw [eval_ff, X_symm hX, ← hinv, flip84_invol]; exact hc.2
    rcases huniq _ e1 e2 with h | h
    · exact Or.inl (farV_inj h)
    · exact Or.inr (farV_inj h)
  exact orb_trans (common w hw) (orb_symm (common v hv))

/-- A partner orbit of the relabelled residual, read in the original residual.
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pair_push (π : Fin 14 → Fin 14) (hinj : ∀ a b, π a = π b → a = b)
    (htw : ∀ a, π (tw14 a) = tw14 (π a)) {X : Matrix 84 84} {u v : Fin 84}
    (h : PairAt (pullX X (rhoP π)) u v) : PairAt X (rhoP π u) (rhoP π v) := by
  refine ⟨h.1, ?_⟩
  have e : X (rhoP π u) (rhoP π (flip84 v)) = 1 := h.2
  rw [rho_flip π hinj htw] at e
  exact e

/-! ## Twin residuals are in case 2 only -/

/-- A twin residual is in case 2.  Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twin_partnerAt {X : Matrix 84 84} (hT : Twin X) : PartnerAt X cn2 := by
  have h := hT cy0
  rw [twinPair_cy0] at h
  exact h

/-- A twin residual is in neither case 1 nor case 0.
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twin_not_case10 {X : Matrix 84 84} (hC : FlipConway X) (hT : Twin X) :
    ¬ PartnerAt X cn1 ∧ ¬ PartnerAt X cn0 := by
  have h2 : PairAt X cy0 cn2 := twin_partnerAt hT
  refine ⟨fun h1 => ?_, fun h0 => ?_⟩
  · rcases pair_unique hC h2 (show PairAt X cy0 cn1 from h1) with e | e
    · exact cn_distinct.1.1 e
    · exact cn_distinct.1.2 e
  · rcases pair_unique hC h2 (show PairAt X cy0 cn0 from h0) with e | e
    · exact cn_distinct.2.1 e
    · exact cn_distinct.2.2 e

/-! ## Data: a relabelling sending y0 to y and cn2 to twinPair y, for every y -/

def tabT : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 5, 4, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 6, 7, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 7, 6, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 8, 9, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
  [0, 1, 9, 8, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
  [0, 1, 10, 11, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13],
  [0, 1, 11, 10, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13],
  [0, 1, 12, 13, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 13, 12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [1, 0, 4, 5, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13],
  [1, 0, 5, 4, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13],
  [1, 0, 6, 7, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13],
  [1, 0, 7, 6, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13],
  [1, 0, 8, 9, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
  [1, 0, 9, 8, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13],
  [1, 0, 10, 11, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13],
  [1, 0, 11, 10, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13],
  [1, 0, 12, 13, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [1, 0, 13, 12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [2, 3, 4, 5, 0, 1, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 5, 4, 0, 1, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 6, 7, 0, 1, 4, 5, 8, 9, 10, 11, 12, 13],
  [2, 3, 7, 6, 0, 1, 4, 5, 8, 9, 10, 11, 12, 13],
  [2, 3, 8, 9, 0, 1, 4, 5, 6, 7, 10, 11, 12, 13],
  [2, 3, 9, 8, 0, 1, 4, 5, 6, 7, 10, 11, 12, 13],
  [2, 3, 10, 11, 0, 1, 4, 5, 6, 7, 8, 9, 12, 13],
  [2, 3, 11, 10, 0, 1, 4, 5, 6, 7, 8, 9, 12, 13],
  [2, 3, 12, 13, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11],
  [2, 3, 13, 12, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11],
  [3, 2, 4, 5, 0, 1, 6, 7, 8, 9, 10, 11, 12, 13],
  [3, 2, 5, 4, 0, 1, 6, 7, 8, 9, 10, 11, 12, 13],
  [3, 2, 6, 7, 0, 1, 4, 5, 8, 9, 10, 11, 12, 13],
  [3, 2, 7, 6, 0, 1, 4, 5, 8, 9, 10, 11, 12, 13],
  [3, 2, 8, 9, 0, 1, 4, 5, 6, 7, 10, 11, 12, 13],
  [3, 2, 9, 8, 0, 1, 4, 5, 6, 7, 10, 11, 12, 13],
  [3, 2, 10, 11, 0, 1, 4, 5, 6, 7, 8, 9, 12, 13],
  [3, 2, 11, 10, 0, 1, 4, 5, 6, 7, 8, 9, 12, 13],
  [3, 2, 12, 13, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11],
  [3, 2, 13, 12, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11],
  [4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [4, 5, 7, 6, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [4, 5, 8, 9, 0, 1, 2, 3, 6, 7, 10, 11, 12, 13],
  [4, 5, 9, 8, 0, 1, 2, 3, 6, 7, 10, 11, 12, 13],
  [4, 5, 10, 11, 0, 1, 2, 3, 6, 7, 8, 9, 12, 13],
  [4, 5, 11, 10, 0, 1, 2, 3, 6, 7, 8, 9, 12, 13],
  [4, 5, 12, 13, 0, 1, 2, 3, 6, 7, 8, 9, 10, 11],
  [4, 5, 13, 12, 0, 1, 2, 3, 6, 7, 8, 9, 10, 11],
  [5, 4, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [5, 4, 7, 6, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [5, 4, 8, 9, 0, 1, 2, 3, 6, 7, 10, 11, 12, 13],
  [5, 4, 9, 8, 0, 1, 2, 3, 6, 7, 10, 11, 12, 13],
  [5, 4, 10, 11, 0, 1, 2, 3, 6, 7, 8, 9, 12, 13],
  [5, 4, 11, 10, 0, 1, 2, 3, 6, 7, 8, 9, 12, 13],
  [5, 4, 12, 13, 0, 1, 2, 3, 6, 7, 8, 9, 10, 11],
  [5, 4, 13, 12, 0, 1, 2, 3, 6, 7, 8, 9, 10, 11],
  [6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 10, 11, 12, 13],
  [6, 7, 9, 8, 0, 1, 2, 3, 4, 5, 10, 11, 12, 13],
  [6, 7, 10, 11, 0, 1, 2, 3, 4, 5, 8, 9, 12, 13],
  [6, 7, 11, 10, 0, 1, 2, 3, 4, 5, 8, 9, 12, 13],
  [6, 7, 12, 13, 0, 1, 2, 3, 4, 5, 8, 9, 10, 11],
  [6, 7, 13, 12, 0, 1, 2, 3, 4, 5, 8, 9, 10, 11],
  [7, 6, 8, 9, 0, 1, 2, 3, 4, 5, 10, 11, 12, 13],
  [7, 6, 9, 8, 0, 1, 2, 3, 4, 5, 10, 11, 12, 13],
  [7, 6, 10, 11, 0, 1, 2, 3, 4, 5, 8, 9, 12, 13],
  [7, 6, 11, 10, 0, 1, 2, 3, 4, 5, 8, 9, 12, 13],
  [7, 6, 12, 13, 0, 1, 2, 3, 4, 5, 8, 9, 10, 11],
  [7, 6, 13, 12, 0, 1, 2, 3, 4, 5, 8, 9, 10, 11],
  [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 12, 13],
  [8, 9, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 12, 13],
  [8, 9, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 10, 11],
  [8, 9, 13, 12, 0, 1, 2, 3, 4, 5, 6, 7, 10, 11],
  [9, 8, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 12, 13],
  [9, 8, 11, 10, 0, 1, 2, 3, 4, 5, 6, 7, 12, 13],
  [9, 8, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 10, 11],
  [9, 8, 13, 12, 0, 1, 2, 3, 4, 5, 6, 7, 10, 11],
  [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
  [10, 11, 13, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
  [11, 10, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
  [11, 10, 13, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]

def twinCheck (y : Fin 84) : Bool :=
  permOK (tabPerm tabT y) && inOrb (rhoP (tabPerm tabT y) cy0) y &&
    inOrb (rhoP (tabPerm tabT y) cn2) (twinPair y)

/-- Kernel check of `tabT`: each row is matching-preserving, sends y0 into the orbit of y
    and cn2 into the orbit of `twinPair y`.
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twin_check : (List.finRange 84).all twinCheck = true := by decide +kernel

/-- Every partner z of y0 outside the orbits of y0 and cn2 normalizes (by `normTab`) into
    case 1 or case 0. -/
def typeCheck (z : Fin 84) : Bool :=
  inOrb z cy0 || inOrb z cn2 ||
  (permOK (normT z) && inOrb (rhoP (normT z) cy0) cy0 &&
    (inOrb (rhoP (normT z) cn1) z || inOrb (rhoP (normT z) cn0) z))

/-- Kernel check of `typeCheck` for all 84 far vertices.
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem type_check : (List.finRange 84).all typeCheck = true := by decide +kernel

/-! ## If cases 1 and 0 are empty, every residual is twin -/

/-- If cases 1 and 0 admit no residual, every flip-invariant Conway residual is twin.
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twin_of_no10 (h1 : ¬ ∃ X, FlipConway X ∧ PartnerAt X cn1)
    (h0 : ¬ ∃ X, FlipConway X ∧ PartnerAt X cn0) {X : Matrix 84 84} (hC : FlipConway X) :
    Twin X := by
  intro y
  have hc : twinCheck y = true := all_of_mem twin_check (List.mem_finRange y)
  unfold twinCheck at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨hok, hy⟩, htp⟩ := hc
  obtain ⟨hinj, hsurj, htw⟩ := permOK_spec _ hok
  obtain ⟨hX1, hinv1⟩ := relabel (tabPerm tabT y) hinj hsurj htw X hC.1 hC.2
  obtain ⟨z, _, e1, _, e3, _, _⟩ := partner hX1 hinv1 cy0
  have hpz : PairAt (pullX X (rhoP (tabPerm tabT y))) cy0 z := ⟨e1, e3⟩
  have hzc : typeCheck z = true := all_of_mem type_check (List.mem_finRange z)
  unfold typeCheck at hzc
  rw [Bool.or_eq_true, Bool.or_eq_true] at hzc
  rcases hzc with (hz | hz) | hz
  · -- z in the orbit of y0: excluded by X y0 y0 = 0 and X y0 (flip84 y0) = 0
    exfalso
    have hdiag : pullX X (rhoP (tabPerm tabT y)) cy0 cy0 = 0 := by
      have h := hX1.1 (farV cy0)
      rw [eval_ff] at h
      exact h
    have hself := X_self_flip hX1 hinv1 cy0
    rcases inOrb_spec hz with e | e
    · rw [e, hdiag] at e1; exact absurd e1 (by decide)
    · rw [e, hself] at e1; exact absurd e1 (by decide)
  · -- z in the orbit of cn2: the partner of y is the orbit of twinPair y
    have hp := pair_push (tabPerm tabT y) hinj htw hpz
    have hzo : rhoP (tabPerm tabT y) z = rhoP (tabPerm tabT y) cn2 ∨
        rhoP (tabPerm tabT y) z = flip84 (rhoP (tabPerm tabT y) cn2) := by
      rcases inOrb_spec hz with e | e
      · exact Or.inl (by rw [e])
      · exact Or.inr (by rw [e, rho_flip _ hinj htw])
    have ha := orb_symm (inOrb_spec hy)
    have hb := orb_symm (orb_trans hzo (inOrb_spec htp))
    exact ⟨pair_four hC hp _ _ ha hb, pair_four hC hp _ _ ha (orb_flip hb)⟩
  · -- otherwise the residual normalizes into case 1 or case 0
    exfalso
    rw [Bool.and_eq_true, Bool.and_eq_true] at hz
    obtain ⟨⟨hok2, hy2⟩, hn⟩ := hz
    obtain ⟨hinj2, hsurj2, htw2⟩ := permOK_spec _ hok2
    obtain ⟨hC2, hinv2⟩ := relabel (normT z) hinj2 hsurj2 htw2 _ hX1 hinv1
    rw [Bool.or_eq_true] at hn
    rcases hn with e | e
    · exact h1 ⟨_, ⟨hC2, hinv2⟩, pair_pull (normT z) hinj2 htw2 ⟨hX1, hinv1⟩ hpz hy2 e⟩
    · exact h0 ⟨_, ⟨hC2, hinv2⟩, pair_pull (normT z) hinj2 htw2 ⟨hX1, hinv1⟩ hpz hy2 e⟩

/-! ## The equivalences -/

/-- "Every star map is the twin, in every residual" is equivalent to "cases 1 and 0 of
    `noInvolution_iff_three_cases` admit no residual".
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twin_iff_no_case10 :
    (∀ X : Matrix 84 84, FlipConway X → Twin X) ↔
      ((¬ ∃ X, FlipConway X ∧ PartnerAt X cn1) ∧ (¬ ∃ X, FlipConway X ∧ PartnerAt X cn0)) := by
  constructor
  · intro h
    exact ⟨fun ⟨X, hC, hP⟩ => (twin_not_case10 hC (h X hC)).1 hP,
      fun ⟨X, hC, hP⟩ => (twin_not_case10 hC (h X hC)).2 hP⟩
  · intro ⟨h1, h0⟩ X hC
    exact twin_of_no10 h1 h0 hC

/-- The twin property everywhere is equivalent to type 2 at the single orbit of y0.
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twin_iff_case2_all :
    (∀ X : Matrix 84 84, FlipConway X → Twin X) ↔
      (∀ X : Matrix 84 84, FlipConway X → PartnerAt X cn2) := by
  constructor
  · intro h X hC
    exact twin_partnerAt (h X hC)
  · intro h
    apply twin_iff_no_case10.mpr
    refine ⟨fun ⟨X, hC, hP⟩ => ?_, fun ⟨X, hC, hP⟩ => ?_⟩
    · rcases pair_unique hC (show PairAt X cy0 cn2 from h X hC)
        (show PairAt X cy0 cn1 from hP) with e | e
      · exact cn_distinct.1.1 e
      · exact cn_distinct.1.2 e
    · rcases pair_unique hC (show PairAt X cy0 cn2 from h X hC)
        (show PairAt X cy0 cn0 from hP) with e | e
      · exact cn_distinct.2.1 e
      · exact cn_distinct.2.2 e

/-- hZ2 with case 2 replaced by the twin case.
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_iff_twin_split :
    (¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)) ↔
    ((¬ ∃ X, FlipConway X ∧ PartnerAt X cn1) ∧ (¬ ∃ X, FlipConway X ∧ PartnerAt X cn0) ∧
      (¬ ∃ X, FlipConway X ∧ Twin X)) := by
  rw [noInvolution_iff_three_cases]
  constructor
  · intro ⟨h2, h1, h0⟩
    exact ⟨h1, h0, fun ⟨X, hC, hT⟩ => h2 ⟨X, hC, twin_partnerAt hT⟩⟩
  · intro ⟨h1, h0, hT⟩
    exact ⟨fun ⟨X, hC, _⟩ => hT ⟨X, hC, twin_of_no10 h1 h0 hC⟩, h1, h0⟩

/-! ## CNF for the twin case and the bridge -/

/-- The 168 twin units x(y, {p, u'}), x(y, {p', u}). -/
def twinUnits : CNF :=
  (List.finRange 84).flatMap fun y =>
    [[Cnf.xl y (twinPair y)], [Cnf.xl y (flip84 (twinPair y))]]

/-- Case 2 with the twin property: `cnfZ2 cn2` plus the twin units. -/
def cnfZ2T : Nat × CNF := ((Cnf.cnfZ2 cn2).1, (Cnf.cnfZ2 cn2).2 ++ twinUnits)

/-- Soundness of `cnfZ2T`: a twin flip-invariant Conway residual satisfies it.
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cnfZ2T_sound (X : Matrix 84 84) (hC : FlipConway X) (hT : Twin X) :
    Satisfiable cnfZ2T.2 := by
  refine ⟨extAll (Cnf.baseAssign X) (allocSpecs Cnf.specs Cnf.baseVars), ?_⟩
  unfold cnfZ2T
  dsimp only
  rw [evalCNF_append, Cnf.cnfZ2_eval cn2 X hC (twin_partnerAt hT), Bool.true_and]
  unfold twinUnits
  rw [evalCNF_flatMap, List.all_eq_true]
  intro y _
  unfold evalCNF
  rw [List.all_cons, List.all_cons, List.all_nil, evalClause_single, evalClause_single,
    Cnf.ext_x hC.1, Cnf.ext_x hC.1, (hT y).1, (hT y).2]
  rfl

/-- The 16 level-2 subcases of cases 1 and 0 (`Conway/Z2Cases2.lean`). -/
def subcases10 : List (Fin 84 × Fin 84 × Fin 84) :=
  (reps1.map fun s => (cn1, y1c1, s)) ++ (reps0.map fun s => (cn0, y1c0, s))

/-- Status: PROVED (choice-free), no axioms. -/
theorem subcases10_length : subcases10.length = 16 := by decide

/-- hZ2 from the refutation of the 16 level-2 subcases of cases 1 and 0 and of `cnfZ2T`.
    Status: PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_cnf_twin
    (h : ∀ c ∈ subcases10, ¬ Satisfiable (cnfZ2b c.1 c.2.1 c.2.2).2)
    (hT : ¬ Satisfiable cnfZ2T.2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  apply noInvolution_iff_twin_split.mpr
  refine ⟨fun ⟨X, hC, hP⟩ => ?_, fun ⟨X, hC, hP⟩ => ?_,
    fun ⟨X, hC, hTw⟩ => hT (cnfZ2T_sound X hC hTw)⟩
  · obtain ⟨X', hC', hP', s, hs, hq⟩ := level2 cn1 y1c1 reps1 tab1 l2_check1 hC hP
    exact h (cn1, y1c1, s) (by
      unfold subcases10
      exact List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
      (cnfZ2b_sound _ _ _ X' hC' hP' hq)
  · obtain ⟨X', hC', hP', s, hs, hq⟩ := level2 cn0 y1c0 reps0 tab0 l2_check0 hC hP
    exact h (cn0, y1c0, s) (by
      unfold subcases10
      exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
      (cnfZ2b_sound _ _ _ X' hC' hP' hq)

#print axioms twinPair_cy0
#print axioms cn_distinct
#print axioms orb_symm
#print axioms orb_trans
#print axioms orb_flip
#print axioms pair_unique
#print axioms pair_push
#print axioms twin_partnerAt
#print axioms twin_not_case10
#print axioms twin_check
#print axioms type_check
#print axioms twin_of_no10
#print axioms twin_iff_no_case10
#print axioms twin_iff_case2_all
#print axioms noInvolution_iff_twin_split
#print axioms cnfZ2T_sound
#print axioms subcases10_length
#print axioms noInvolution_of_cnf_twin

end Z2Block
end Matrix99
