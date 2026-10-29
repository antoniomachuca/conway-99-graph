/-
  Conway/Z2Mirror.lean

  Exclusivity of the star-map agreements and the closed-pair exclusion
  (docs/hz2_paths/28_twoblock_orient.md §4).

  * `mu_ex`, `nu_ex` (k-general): μ_p(x) and ν̃_p(x) exist (λ = 1 at the adjacent pair (p, {p, x}),
    μ = 2 at the non-adjacent pair (p', {p, x})).
  * `mu_inj`, `nu_inj` (k-general): both are injective in x.
  * `excl` (k-general): for v = {p, x}, the agreements μ_p(x) = ν̃_p(x) = y and
    μ_x(p) = ν̃_x(p) = w do not hold together unless y = x' and w = p'.  Otherwise v and flip v
    would have the three common neighbours {p, y}, {p', y'}, {x, w}.
  * `cp_agree` (k-general): if {s, s'} is closed at e and neither tA X e s nor tA X s e holds,
    then for p ∈ E_e, x ∈ E_s, μ_p(x) = ν̃_p(x) lies on E_s' (via `Z2TwoBlock.lemma2B`).
  * `no_mirror` (k-general): {s, s'} closed at e and {e, u} closed at s force Q ≥ 1 on the base
    {e, s}.
  * `noAllPairs` (k = 14 through `Z2Orient.noFullL`): no flip84-invariant Conway residual with
    K = ∅ has, at every anchor e, every other edge in a closed pair.  In particular the block
    pattern (2,2,2) cannot hold at all seven anchors when K = ∅.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line at
  the end of the file is a subset of [propext, Quot.sound]; the docstrings record the printed
  sets.  `noAllPairs` does not exclude a block pattern at a single anchor, and it does not prove
  hZ2.
-/
import Conway.Z2Orient
import Conway.Structural
import Conway.Order3Fixed

namespace Matrix99
open ConwayOrbit

namespace Z2Mirror
open Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge Z2Q0Deg3 Z2BlockLaw Z2BlockUnion
  Z2TwoBlock Z2Orient

/-! ## Kernel checks -/

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem mem_fv : ∀ b u v : Fin 14, half u ≠ half v → pin b.val (fv u v) = 1 → b = u ∨ b = v := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pin_fv_ex : ∀ (b : Fin 14) (y : Fin 84), pin b.val y = 1 →
    ∃ z : Fin 14, half z ≠ half b ∧ y = fv b z := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tw_ne : ∀ b : Fin 14, tw14 b ≠ b := by decide +kernel

/-- PROVED (choice-free), axioms [propext]. -/
theorem flip_ne : ∀ y : Fin 84, flip84 y ≠ y := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem M_tw : ∀ a : Fin 14, M_val a (tw14 a) = 1 := by
  intro a; rw [M_val_eq]; revert a; decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem M_one (a b : Fin 14) (h : M_val a b = 1) : b = tw14 a := by
  rw [M_val_eq] at h
  revert h; revert a b; decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem bcov : ∀ c : Fin 21, ∃ i : Fin 7, ∃ s : Fin 7, i ≠ s ∧ bidx i s = c := by decide +kernel

/-- PROVED (choice-free), no axioms. -/
theorem pairT_cases {s s' t : Fin 7} (h : pairT s s' t = true) : t = s ∨ t = s' := by
  unfold pairT at h
  cases h1 : decide (t = s)
  · rw [h1, Bool.false_or] at h
    exact Or.inr (of_decide_eq_true h)
  · exact Or.inl (of_decide_eq_true h1)

/-! ## Star maps: existence and injectivity -/

section star
variable {X : Matrix 84 84}

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem A_nf {p x : Fin 14} (hpx : half p ≠ half x) : block_A X (nbrV p) (farV (fv p x)) = 1 := by
  rw [eval_nf, B_val_eq]; exact (fv_pts p x hpx).1

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem X_irr (hC : FlipConway X) (v : Fin 84) : X v v = 0 := by
  have h := hC.1.1 (farV v)
  rw [eval_ff] at h
  exact h

/-- Distinct second points give distinct far vertices through p.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fv_ne2 {p x x2 : Fin 14} (hx : half x ≠ half p) (hx2 : half x2 ≠ half p)
    (hne : x ≠ x2) : farV (fv p x) ≠ farV (fv p x2) := fun e => by
  have h := (fv_pts p x (fun e' => hx e'.symm)).2
  rw [farV_inj e] at h
  rcases mem_fv x p x2 (fun e' => hx2 e'.symm) h with h' | h'
  · exact hx (by rw [h'])
  · exact hne h'

/-- μ_p(x) exists (λ = 1).  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem mu_ex (hC : FlipConway X) {p x : Fin 14} (hx : half x ≠ half p) :
    ∃ y, half y ≠ half p ∧ MuR X p x y := by
  have hpx : half p ≠ half x := fun e => hx e.symm
  obtain ⟨w, ⟨hw1, hw2⟩, _⟩ :=
    conway_neighborhood_one_factor (block_A X) hC.1 (nbrV p) (farV (fv p x)) (A_nf hpx)
  rcases fin99_cases w with rfl | ⟨b, rfl⟩ | ⟨z, rfl⟩
  · rw [eval_fr] at hw2; exact absurd hw2 (by decide)
  · rw [eval_nn] at hw1
    rw [eval_fn, B_val_eq] at hw2
    have hb := M_one p b hw1
    rcases mem_fv b p x hpx hw2 with h | h
    · exact absurd (hb.symm.trans h) (tw_ne p)
    · exact absurd (by rw [← h, hb, half_tw]) hx
  · rw [eval_nf, B_val_eq] at hw1
    rw [eval_ff] at hw2
    obtain ⟨y, hy, rfl⟩ := pin_fv_ex p z hw1
    exact ⟨y, hy, hw2⟩

/-- Both factors of a positive product of 0/1 entries are 1.
    PROVED (choice-free), no axioms. -/
theorem mul_one_one {A : Matrix99 Nat} (hA : ConwayAdj A) {x k y : Fin 99}
    (h : 1 ≤ A x k * A k y) : A x k = 1 ∧ A k y = 1 := by
  rcases LineLaw.zo hA x k with h1 | h1 <;> rcases LineLaw.zo hA k y with h2 | h2 <;>
    rw [h1, h2] at h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨h1, h2⟩

/-- ν̃_p(x) exists (μ = 2).  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem nu_ex (hC : FlipConway X) {p x : Fin 14} (hx : half x ≠ half p) :
    ∃ z, half z ≠ half p ∧ NuR X p x z := by
  have hpx : half p ≠ half x := fun e => hx e.symm
  have hA := hC.1
  have h0 : block_A X (nbrV (tw14 p)) (farV (fv p x)) = 0 := by
    rcases LineLaw.zo hA (nbrV (tw14 p)) (farV (fv p x)) with h | h
    · exact h
    · rw [eval_nf, B_val_eq] at h
      rcases mem_fv (tw14 p) p x hpx h with h' | h'
      · exact absurd h' (tw_ne p)
      · exact absurd (by rw [← h', half_tw]) hx
  have hs := LineLaw.sq hA (nbrV (tw14 p)) (farV (fv p x))
  rw [LineLaw.ind_ne (fun e => nbrV_ne_farV _ _ e.symm), h0] at hs
  have hw : block_A X (nbrV (tw14 p)) (nbrV p) * block_A X (nbrV p) (farV (fv p x)) = 1 := by
    rw [eval_nn, A_nf hpx]
    have := M_tw (tw14 p)
    rw [tw_tw] at this
    rw [this]
  obtain ⟨k, hk, hk1⟩ := Order3Fixed.o3_exists_other
    (fun k => block_A X (nbrV (tw14 p)) k * block_A X k (farV (fv p x))) (nbrV p)
    (by show _ + 1 ≤ _; rw [hw]; omega)
  have ⟨k1, k2⟩ := mul_one_one hA hk1
  rcases fin99_cases k with rfl | ⟨b, rfl⟩ | ⟨z, rfl⟩
  · rw [eval_rf] at k2; exact absurd k2 (by decide)
  · rw [eval_nn] at k1
    have hb := M_one _ _ k1
    rw [tw_tw] at hb
    exact absurd (by rw [hb]) hk
  · rw [eval_nf, B_val_eq] at k1
    rw [eval_ff, X_symm hA] at k2
    obtain ⟨o, ho, rfl⟩ := pin_fv_ex (tw14 p) z k1
    refine ⟨tw14 o, by rw [half_tw]; rw [half_tw] at ho; exact ho, ?_⟩
    unfold NuR
    rw [tw_tw]
    exact k2

/-- μ_p is injective.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem mu_inj (hC : FlipConway X) {p x x2 y : Fin 14} (hx : half x ≠ half p)
    (hx2 : half x2 ≠ half p) (hy : half y ≠ half p) (hne : x ≠ x2)
    (h1 : MuR X p x y) (h2 : MuR X p x2 y) : False := by
  refine adj2 hC.1 (x := nbrV p) (y := farV (fv p y)) (u := farV (fv p x))
    (v := farV (fv p x2)) (A_nf (fun e => hy e.symm)) (fv_ne2 hx hx2 hne)
    (A_nf (fun e => hx e.symm)) ?_ (A_nf (fun e => hx2 e.symm)) ?_
  · rw [eval_ff]; exact h1
  · rw [eval_ff]; exact h2

/-- ν̃_p is injective.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem nu_inj (hC : FlipConway X) {p x x2 z : Fin 14} (hx : half x ≠ half p)
    (hx2 : half x2 ≠ half p) (hz : half z ≠ half p) (hne : x ≠ x2)
    (h1 : NuR X p x z) (h2 : NuR X p x2 z) : False := by
  have hpz : half (tw14 p) ≠ half (tw14 z) := by
    rw [half_tw, half_tw]; exact fun e => hz e.symm
  refine common3 hC.1 (x := nbrV p) (y := farV (fv (tw14 p) (tw14 z))) (u := nbrV (tw14 p))
    (v := farV (fv p x)) (w := farV (fv p x2)) (nbrV_ne_farV _ _) (nbrV_ne_farV _ _)
    (nbrV_ne_farV _ _) (fv_ne2 hx hx2 hne) ?_ (A_nf hpz) (A_nf (fun e => hx e.symm)) ?_
    (A_nf (fun e => hx2 e.symm)) ?_
  · rw [eval_nn]; exact M_tw p
  · rw [eval_ff]; exact h1
  · rw [eval_ff]; exact h2

end star

/-! ## Exclusivity -/

section excl
variable {X : Matrix 84 84}

/-- Exclusivity (k-general).  For v = {p, x}, μ_p(x) = ν̃_p(x) = y and μ_x(p) = ν̃_x(p) = w do
    not hold together, unless y = x' and w = p'.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem excl (hC : FlipConway X) {p x y w : Fin 14} (hpx : half p ≠ half x)
    (hy : half y ≠ half p) (hw : half w ≠ half x)
    (h1 : MuR X p x y) (h2 : NuR X p x y) (h3 : MuR X x p w) (h4 : NuR X x p w)
    (hnd : ¬ (y = tw14 x ∧ w = tw14 p)) : False := by
  have hA := hC.1
  have hpy : half p ≠ half y := fun e => hy e.symm
  have hxw : half x ≠ half w := fun e => hw e.symm
  have hp'y' : half (tw14 p) ≠ half (tw14 y) := by rw [half_tw, half_tw]; exact hpy
  have hx'w' : half (tw14 x) ≠ half (tw14 w) := by rw [half_tw, half_tw]; exact hxw
  have fV : flip84 (fv p x) = fv (tw14 p) (tw14 x) := fv_flip p x hpx
  have fU1 : flip84 (fv (tw14 p) (tw14 y)) = fv p y := by rw [fv_flip _ _ hp'y', tw_tw, tw_tw]
  have fU3 : flip84 (fv p y) = fv (tw14 p) (tw14 y) := fv_flip p y hpy
  have fW : flip84 (fv (tw14 x) (tw14 w)) = fv x w := by rw [fv_flip _ _ hx'w', tw_tw, tw_tw]
  -- v = {p, x}, tv = {p', x'}; common neighbours U1 = {p, y}, U3 = {p', y'}, U2 = {x, w}.
  have g1 : X (fv p x) (fv p y) = 1 := h1
  have g2 : X (fv p x) (fv (tw14 p) (tw14 y)) = 1 := h2
  have g3 : X (fv p x) (fv x w) = 1 := by rw [fv_symm p x]; exact h3
  have g4 : X (fv x p) (fv (tw14 x) (tw14 w)) = 1 := h4
  have hU1 : X (fv p y) (fv (tw14 p) (tw14 x)) = 1 := by
    rw [← fU1, ← fV, hC.2, X_symm hA]; exact g2
  have hU3 : X (fv (tw14 p) (tw14 y)) (fv (tw14 p) (tw14 x)) = 1 := by
    rw [← fU3, ← fV, hC.2, X_symm hA]; exact g1
  have hU2 : X (fv x w) (fv (tw14 p) (tw14 x)) = 1 := by
    rw [← fW, fv_symm (tw14 p) (tw14 x), ← fv_flip x p (fun e => hpx e.symm), hC.2,
      X_symm hA]
    exact g4
  -- distinctness
  have hvt : farV (fv p x) ≠ farV (fv (tw14 p) (tw14 x)) := fun e => by
    rw [← fV] at e; exact flip_ne _ (farV_inj e).symm
  have d13 : farV (fv p y) ≠ farV (fv (tw14 p) (tw14 y)) := fun e => by
    have h := (fv_pts p y hpy).1
    rw [farV_inj e] at h
    rcases mem_fv p (tw14 p) (tw14 y) hp'y' h with h' | h'
    · exact tw_ne p h'.symm
    · exact hpy (by rw [h', half_tw])
  have d12 : farV (fv p y) ≠ farV (fv x w) := fun e => by
    have hp := (fv_pts p y hpy).1
    have hy' := (fv_pts p y hpy).2
    rw [farV_inj e] at hp hy'
    rcases mem_fv p x w hxw hp with h' | h'
    · exact hpx (by rw [h'])
    · rcases mem_fv y x w hxw hy' with h'' | h''
      · rw [h''] at g1; rw [X_irr hC] at g1; exact absurd g1 (by decide)
      · exact hpy (by rw [h', h''])
  have d32 : farV (fv (tw14 p) (tw14 y)) ≠ farV (fv x w) := fun e => by
    have hp := (fv_pts (tw14 p) (tw14 y) hp'y').1
    have hy' := (fv_pts (tw14 p) (tw14 y) hp'y').2
    rw [farV_inj e] at hp hy'
    rcases mem_fv (tw14 p) x w hxw hp with h' | h'
    · exact hpx (by rw [← half_tw p, h'])
    · rcases mem_fv (tw14 y) x w hxw hy' with h'' | h''
      · refine hnd ⟨?_, ?_⟩
        · rw [← h'', tw_tw]
        · exact h'.symm
      · exact hp'y' (by rw [h', h''])
  refine common3 hA (x := farV (fv p x)) (y := farV (fv (tw14 p) (tw14 x)))
    (u := farV (fv p y)) (v := farV (fv (tw14 p) (tw14 y))) (w := farV (fv x w))
    hvt d13 d12 d32 ?_ ?_ ?_ ?_ ?_ ?_
  · rw [eval_ff]; exact g1
  · rw [eval_ff]; exact hU1
  · rw [eval_ff]; exact g2
  · rw [eval_ff]; exact hU3
  · rw [eval_ff]; exact g3
  · rw [eval_ff]; exact hU2

end excl

/-! ## Closed pairs -/

section cp
variable {X : Matrix 84 84}

/-- On a closed pair {s, s'} at e with ¬ tA X e s, μ_p maps E_s into E_s'.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cp_mu (hC : FlipConway X) {e s s' : Fin 7} (hse : s ≠ e)
    (hB : BlockClosed X e (pairT s s')) (h0 : ¬ tA X e s) {p x y : Fin 14}
    (hp : half p = e) (hx : half x = s) (hy : half y ≠ half p) (hm : MuR X p x y) :
    half y = s' := by
  have hpx : half p ≠ half x := by rw [hp, hx]; exact fun h => hse h.symm
  have hpy : half p ≠ half y := fun e => hy e.symm
  have ⟨on1, ot1⟩ := fv_on p x hpx
  have ⟨on2, ot2⟩ := fv_on p y hpy
  rw [hp] at on1 ot1 on2 ot2
  have hT := hB _ _ on1 on2 hm
  rw [ot1, ot2, hx, (pairT_in s s').1] at hT
  rcases pairT_cases hT.symm with h | h
  · rcases half_eq x y (by rw [hx, h]) with h' | h'
    · rw [h'] at hm
      have := X_irr hC (fv p x)
      unfold MuR at hm
      rw [hm] at this; exact absurd this (by decide)
    · rw [h'] at hm
      exact absurd ((tA_iff hC (fun h => hse h.symm) hp hx).mpr hm) h0
  · exact h

/-- On a closed pair {s, s'} at e with ¬ tA X s e, ν̃_p maps E_s into E_s'.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cp_nu (hC : FlipConway X) {e s s' : Fin 7} (hse : s ≠ e)
    (hB : BlockClosed X e (pairT s s')) (h0 : ¬ tA X s e) {p x z : Fin 14}
    (hp : half p = e) (hx : half x = s) (hz : half z ≠ half p) (hn : NuR X p x z) :
    half z = s' := by
  have hpx : half p ≠ half x := by rw [hp, hx]; exact fun h => hse h.symm
  have hpz : half (tw14 p) ≠ half (tw14 z) := by rw [half_tw, half_tw]; exact fun e => hz e.symm
  have ⟨on1, ot1⟩ := fv_on p x hpx
  have ⟨on2, ot2⟩ := fv_on (tw14 p) (tw14 z) hpz
  rw [half_tw] at on2
  rw [half_tw, half_tw] at ot2
  rw [hp] at on1 ot1 on2 ot2
  have hT := hB _ _ on1 on2 hn
  rw [ot1, ot2, hx, (pairT_in s s').1] at hT
  rcases pairT_cases hT.symm with h | h
  · rcases half_eq x z (by rw [hx, h]) with h' | h'
    · rw [h'] at hn
      unfold NuR at hn
      rw [← fv_flip p x hpx, X_self_flip hC.1 hC.2] at hn
      exact absurd hn (by decide)
    · rw [h'] at hn
      unfold NuR at hn
      rw [tw_tw] at hn
      exact absurd ((tA_iff' hC (fun h => hse h.symm) hp hx).mpr hn) h0
  · exact h

/-- On a closed pair {s, s'} at e with Q = 0 on the base {e, s}, μ_p(x) = ν̃_p(x) ∈ E_s'.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cp_agree (hC : FlipConway X) {e s s' : Fin 7} (hse : s ≠ e) (hs'e : s' ≠ e)
    (hB : BlockClosed X e (pairT s s')) (h0 : ¬ tA X e s) (h0' : ¬ tA X s e)
    {p x : Fin 14} (hp : half p = e) (hx : half x = s) :
    ∃ y, half y = s' ∧ MuR X p x y ∧ NuR X p x y := by
  have hxp : half x ≠ half p := by rw [hp, hx]; exact hse
  have hx'p : half (tw14 x) ≠ half p := by rw [half_tw]; exact hxp
  have hx' : half (tw14 x) = s := by rw [half_tw]; exact hx
  have hs'p : s' ≠ half p := by rw [hp]; exact hs'e
  obtain ⟨y, hy, hm⟩ := mu_ex hC hxp
  obtain ⟨z, hz, hn⟩ := nu_ex hC hxp
  have ey := cp_mu hC hse hB h0 hp hx hy hm
  have ez := cp_nu hC hse hB h0' hp hx hz hn
  rcases half_eq y z (by rw [ey, ez]) with h | h
  · rw [h] at hn; exact ⟨y, ey, hm, hn⟩
  · exfalso
    obtain ⟨y2, hy2, hm2⟩ := mu_ex hC hx'p
    obtain ⟨z2, hz2, hn2⟩ := nu_ex hC hx'p
    have ey2 := cp_mu hC hse hB h0 hp hx' hy2 hm2
    have ez2 := cp_nu hC hse hB h0' hp hx' hz2 hn2
    have hyp : half y ≠ half p := by rw [ey]; exact hs'p
    have hzp : half z ≠ half p := by rw [ez]; exact hs'p
    rcases half_eq y y2 (by rw [ey, ey2]) with g | g
    · rw [g] at hm2
      exact mu_inj hC hxp hx'p hyp (tw_ne x).symm hm hm2
    · rcases half_eq z z2 (by rw [ez, ez2]) with g' | g'
      · rw [g'] at hn2
        exact nu_inj hC hxp hx'p hzp (tw_ne x).symm hn hn2
      · rw [g'] at hn2
        rw [g] at hm2
        rw [h] at hn
        rw [h, tw_tw] at hn2
        exact lemma2B hC hxp hyp hm hm2 hn hn2

/-- Mirror step (k-general): {s, s'} closed at e and {e, u} closed at s force
    tA X e s ∨ tA X s e.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem no_mirror (hC : FlipConway X) {e s s' u : Fin 7} (hse : s ≠ e) (hs'e : s' ≠ e)
    (hss' : s' ≠ s) (hus : u ≠ s)
    (hBe : BlockClosed X e (pairT s s')) (hBs : BlockClosed X s (pairT e u))
    (h0 : ¬ tA X e s) (h0' : ¬ tA X s e) : False := by
  have hes : e ≠ s := fun h => hse h.symm
  obtain ⟨y, hy, hm, hn⟩ := cp_agree hC hse hs'e hBe h0 h0' (half_p0 e) (half_p0 s)
  obtain ⟨w, hw, hm', hn'⟩ := cp_agree hC hes hus hBs h0' h0 (half_p0 s) (half_p0 e)
  refine excl hC (p := p0 e) (x := p0 s) (by rw [half_p0, half_p0]; exact hes)
    (by rw [hy, half_p0]; exact hs'e) (by rw [hw, half_p0]; exact hus) hm hn hm' hn' ?_
  intro ⟨h1, _⟩
  rw [h1, half_tw, half_p0] at hy
  exact hss' hy.symm

end cp

/-- No flip84-invariant Conway residual with K = ∅ has, at every anchor e, every other edge in a
    closed pair (k = 14 through `Z2Orient.noFullL`).  In particular, (2,2,2) at all seven anchors
    is impossible when K = ∅.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noAllPairs : ¬ ∃ X : Matrix 84 84, FlipConway X ∧ (∀ c : Fin 21, ¬ K2 X c) ∧
    ∀ e s : Fin 7, s ≠ e → ∃ s', s' ≠ e ∧ s' ≠ s ∧ BlockClosed X e (pairT s s') := by
  rintro ⟨X, hC, hK, hP⟩
  refine noFullL ⟨X, hC, fun c => ?_⟩
  obtain ⟨i, s, his, rfl⟩ := bcov c
  have hsi : s ≠ i := fun h => his h.symm
  obtain ⟨_, ha, hb, _⟩ := rep_data i s his
  have hq := Q_bidx (X := X) his
  have t1 := tA_iff hC his ha hb
  have t2 := tA_iff' hC his ha hb
  rcases X_zo hC (fv (repA i s) (repB i s)) (fv (repA i s) (tw14 (repB i s))) with z1 | z1 <;>
    rcases X_zo hC (fv (repA i s) (repB i s)) (fv (tw14 (repA i s)) (repB i s)) with z2 | z2
  · exfalso
    obtain ⟨s', hs'i, hs's, hB1⟩ := hP i s hsi
    obtain ⟨u, hus, _, hB2⟩ := hP s i his
    exact no_mirror hC hsi hs'i hs's hus hB1 hB2
      (fun h => by rw [t1.mp h] at z1; exact absurd z1 (by decide))
      (fun h => by rw [t2.mp h] at z2; exact absurd z2 (by decide))
  · rw [hq, z1, z2]
  · rw [hq, z1, z2]
  · exfalso
    apply hK (bidx i s)
    unfold K2
    rw [hq, z1, z2]

/-! ## Axiom audit -/

#print axioms mem_fv
#print axioms pin_fv_ex
#print axioms tw_ne
#print axioms flip_ne
#print axioms M_tw
#print axioms M_one
#print axioms bcov
#print axioms pairT_cases
#print axioms A_nf
#print axioms X_irr
#print axioms fv_ne2
#print axioms mu_ex
#print axioms mul_one_one
#print axioms nu_ex
#print axioms mu_inj
#print axioms nu_inj
#print axioms excl
#print axioms cp_mu
#print axioms cp_nu
#print axioms cp_agree
#print axioms no_mirror
#print axioms noAllPairs

end Z2Mirror
end Matrix99
