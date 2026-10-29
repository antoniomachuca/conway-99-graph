/-
  Conway/Z2OrientParity.lean

  Orientation parity at an anchor (docs/hz2_paths/29_orient_parity.md §2, §3.1, §5).

  At the anchor edge e the six other edges split into O_e = {s : tA X e s},
  I_e = {s : tA X s e}, K_e = O_e ∩ I_e (kind 2) and Z_e (neither, Q = 0).

  k-general (λ = 1, μ = 2 only):
  * `no_cross'` (G1): the hypothesis of `Z2Orient.no_cross` is needed at one edge only.
  * `orient_closed_on` (G2): for a union of blocks U without Z-edges, O_e ∩ U is a union of
    blocks.
  * `g3_out`, `g3_in` (G3): no union of blocks contains exactly one non-out edge, or exactly one
    non-in edge.  `p1_out`, `p1_in` (P1): |O_e| ≠ 5 and |I_e| ≠ 5.

  k = 14 (through `Z2BlockUnion.noBlockUnion3`, whose proof carries the factor k − 14; it is
  used in `cl_three` and, via `no_three_singles`, in `kappa_cases`.  `Z2BlockLaw.bl2` is
  k-general):
  * `orient_k0`, `orient_k1`, `orient_k2`: a union of blocks O at e containing K_e is, for
    κ_e = 0, 1, 2, of even size, {k} or all six, K_e or all six.
  * `p0_k0`, `p0_k1`, `p0_k2` (P0): at z_e = 0 the out-set O_e is as above;
    `p0_src_sink`, `p0_bip` (P0′): at z_e = 0 and κ_e ≥ 1 every Q = 1 base at e is oriented
    the same way, so a Q = 1 base between two such anchors joins a source to a sink.
  * `lawO` (Law O): if Z_e is a nonempty union of blocks, |O_e| ≡ κ_e (mod 2).
  * `vtx_law`: the per-vertex predicate of note 29 §3.2 (κ_e ≤ 2, P1, and P0 at z_e = 0).
  * `handshake`: if Q ≥ 1 on all 21 bases and no edge has K-degree 1, the number of kind-2
    bases is odd.  This generalizes `Z2Orient.noFullL` (K = ∅).
  * `noInvolution_iff_vtx`: hZ2 iff no flip84-invariant Conway residual satisfies `VtxLaw` at
    every anchor.  Since `vtx_law` proves `VtxLaw` for every residual, this is a restatement
    of `noInvolution_iff_noFlipResidual` that records the predicate as an admissible cut; it
    excludes nothing by itself.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line at
  the end of the file is a subset of [propext, Quot.sound]; the docstrings record the printed
  sets.  Nothing here excludes a (K, L) class beyond the Z = ∅ handshake, and nothing proves
  hZ2.
-/
import Conway.Z2Mirror
import Conway.OrbitReindex

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add)

namespace Z2OrientParity
open Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge Z2Q0Deg3 Z2BlockLaw Z2BlockUnion
  Z2TwoBlock Z2Orient Z2Mirror

/-! ## Definitions -/

/-- The in-set I_e = {s ≠ e : tA X s e}. -/
def iT (X : Matrix 84 84) (e : Fin 7) (s : Fin 7) : Bool := decide (s ≠ e) && decide (tA X s e)

/-- The kind-2 set K_e = {s ≠ e : K2 X (bidx e s)}. -/
def kS (X : Matrix 84 84) (e : Fin 7) (s : Fin 7) : Bool :=
  decide (s ≠ e) && decide (Q X (lo (bidx e s)) (hi (bidx e s)) = 2)

/-- The set Z_e = {s ≠ e : Q = 0 on the base {e, s}}. -/
def zS (X : Matrix 84 84) (e : Fin 7) (s : Fin 7) : Bool :=
  decide (s ≠ e) && !decide (tA X e s) && !decide (tA X s e)

/-- [c is kind 2]. -/
def kb (X : Matrix 84 84) (c : Fin 21) : Nat := if Q X (lo c) (hi c) = 2 then 1 else 0

/-- |K|, the number of kind-2 bases. -/
def nK (X : Matrix 84 84) : Nat := sumFin (kb X)

/-- The per-vertex predicate of note 29 §3.2 at the anchor e. -/
def VtxLaw (X : Matrix 84 84) (e : Fin 7) : Prop :=
  cardT (kS X e) ≤ 2 ∧ cardT (oT X e) ≠ 5 ∧ cardT (iT X e) ≠ 5 ∧
  (cardT (zS X e) = 0 →
    (cardT (kS X e) = 0 → cardT (oT X e) % 2 = 0) ∧
    (cardT (kS X e) = 1 → cardT (oT X e) = 1 ∨ cardT (oT X e) = 6) ∧
    (cardT (kS X e) = 2 → cardT (oT X e) = 2 ∨ cardT (oT X e) = 6))

/-! ## Kernel checks -/

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem card_zero : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, cardT (mk7 b0 b1 b2 b3 b4 b5 b6) = 0 →
    ∀ t, mk7 b0 b1 b2 b3 b4 b5 b6 t = false := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem card_or1 : ∀ (k : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : Bool),
    mk7 b0 b1 b2 b3 b4 b5 b6 k = false →
    cardT (fun t => mk7 b0 b1 b2 b3 b4 b5 b6 t || single k t) =
      cardT (mk7 b0 b1 b2 b3 b4 b5 b6) + 1 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem card_five : ∀ (e k : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : Bool), k ≠ e →
    mk7 b0 b1 b2 b3 b4 b5 b6 e = false → mk7 b0 b1 b2 b3 b4 b5 b6 k = false →
    cardT (mk7 b0 b1 b2 b3 b4 b5 b6) ≤ 5 ∧
    (cardT (mk7 b0 b1 b2 b3 b4 b5 b6) = 5 → ∀ t, t ≠ e → t ≠ k →
      mk7 b0 b1 b2 b3 b4 b5 b6 t = true) := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem card_two : ∀ (e : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : Bool),
    mk7 b0 b1 b2 b3 b4 b5 b6 e = false → cardT (mk7 b0 b1 b2 b3 b4 b5 b6) = 2 →
    ∃ u v : Fin 7, u ≠ e ∧ v ≠ e ∧ u ≠ v ∧ ∀ t, mk7 b0 b1 b2 b3 b4 b5 b6 t = pairT u v t := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem card_three : ∀ (e : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : Bool),
    mk7 b0 b1 b2 b3 b4 b5 b6 e = false → 3 ≤ cardT (mk7 b0 b1 b2 b3 b4 b5 b6) →
    ∃ u v w : Fin 7, u ≠ e ∧ v ≠ e ∧ w ≠ e ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      mk7 b0 b1 b2 b3 b4 b5 b6 u = true ∧ mk7 b0 b1 b2 b3 b4 b5 b6 v = true ∧
      mk7 b0 b1 b2 b3 b4 b5 b6 w = true := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem card_single : ∀ k : Fin 7, cardT (single k) = 1 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem card_all : ∀ e : Fin 7, cardT (fun t => decide (t ≠ e)) = 6 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem card_none : cardT (fun _ => false) = 0 := by decide +kernel

/-- Every base {e, s} is hit twice by the ordered pairs (e, s), s ≠ e.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fib2 : ∀ c : Fin 21, sumFin (fun e : Fin 7 => sumFin (fun s : Fin 7 =>
    if s = e then 0 else if c = bidx e s then 1 else 0)) = 2 := by decide +kernel

/-! ## Elementary facts -/

section basic
variable {X : Matrix 84 84}

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cardT_congr {T T' : Fin 7 → Bool} (h : ∀ t, T t = T' t) : cardT T = cardT T' := by
  unfold cardT
  exact sumFin_congr (fun t => by unfold tb; rw [h t])

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem blockClosed_and {i : Fin 7} {T1 T2 : Fin 7 → Bool} (h1 : BlockClosed X i T1)
    (h2 : BlockClosed X i T2) : BlockClosed X i (fun e => T1 e && T2 e) := by
  intro y z hy hz hyz
  show (T1 (ot i y) && T2 (ot i y)) = (T1 (ot i z) && T2 (ot i z))
  rw [h1 y z hy hz hyz, h2 y z hy hz hyz]

/-- All six edges form a union of blocks.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem allT_closed (e : Fin 7) : BlockClosed X e (fun t => decide (t ≠ e)) := by
  intro y z hy hz _
  show decide (ot e y ≠ e) = decide (ot e z ≠ e)
  rw [decide_eq_true (ot_data e y hy).1, decide_eq_true (ot_data e z hz).1]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem oT_self (e : Fin 7) : oT X e e = false := by
  unfold oT; rw [decide_eq_false (fun h => h rfl)]; rfl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem oT_true {e s : Fin 7} (h : oT X e s = true) : tA X e s := by
  unfold oT at h
  exact of_decide_eq_true (Bool.and_eq_true _ _ ▸ h).2

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem oT_of {e s : Fin 7} (hs : s ≠ e) (h : tA X e s) : oT X e s = true := by
  unfold oT; rw [decide_eq_true hs, decide_eq_true h]; rfl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem iT_self (e : Fin 7) : iT X e e = false := by
  unfold iT; rw [decide_eq_false (fun h => h rfl)]; rfl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem iT_true {e s : Fin 7} (h : iT X e s = true) : tA X s e := by
  unfold iT at h
  exact of_decide_eq_true (Bool.and_eq_true _ _ ▸ h).2

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem iT_false {e s : Fin 7} (h : iT X e s = false) (hs : s ≠ e) : ¬ tA X s e := fun hA => by
  unfold iT at h
  rw [decide_eq_true hs, decide_eq_true hA] at h
  exact absurd h (by decide)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kS_self (e : Fin 7) : kS X e e = false := by
  unfold kS; rw [decide_eq_false (fun h => h rfl)]; rfl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kS_true {e s : Fin 7} (h : kS X e s = true) : s ≠ e ∧ K2 X (bidx e s) := by
  unfold kS at h
  have h' := Bool.and_eq_true _ _ ▸ h
  exact ⟨of_decide_eq_true h'.1,
    show Q X (lo (bidx e s)) (hi (bidx e s)) = 2 from of_decide_eq_true h'.2⟩

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kS_of {e s : Fin 7} (hs : s ≠ e) (h : K2 X (bidx e s)) : kS X e s = true := by
  unfold kS; rw [decide_eq_true hs, decide_eq_true (show Q X _ _ = 2 from h)]; rfl

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kS_false {e s : Fin 7} (h : kS X e s = false) (hs : s ≠ e) : ¬ K2 X (bidx e s) :=
  fun hk => by rw [kS_of hs hk] at h; exact absurd h (by decide)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem zS_self (e : Fin 7) : zS X e e = false := by
  unfold zS; rw [decide_eq_false (fun h => h rfl)]; rfl

/-- A Z-edge is not an out-edge.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem zS_not_out {e s : Fin 7} (h : zS X e s = true) : ¬ tA X e s := fun hA => by
  unfold zS at h
  rw [decide_eq_true hA, Bool.not_true, Bool.and_false, Bool.false_and] at h
  exact absurd h (by decide)

/-- A non-Z edge s ≠ e is an out-edge or an in-edge.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem zS_cov {e s : Fin 7} (h : zS X e s = false) (hs : s ≠ e) : tA X e s ∨ tA X s e := by
  unfold zS at h
  rw [decide_eq_true hs] at h
  cases h1 : decide (tA X e s)
  · cases h2 : decide (tA X s e)
    · rw [h1, h2] at h; exact absurd h (by decide)
    · exact Or.inr (of_decide_eq_true h2)
  · exact Or.inl (of_decide_eq_true h1)

/-- Q ≥ 1 gives a twin edge.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cov_of_Q (hC : FlipConway X) {i s : Fin 7} (his : i ≠ s)
    (h1 : 1 ≤ Q X (lo (bidx i s)) (hi (bidx i s))) : tA X i s ∨ tA X s i := by
  obtain ⟨_, ha, hb, _⟩ := rep_data i s his
  have hq := Q_bidx (X := X) his
  rw [tA_iff hC his ha hb, tA_iff' hC his ha hb]
  have z1 := X_zo hC (fv (repA i s) (repB i s)) (fv (repA i s) (tw14 (repB i s)))
  have z2 := X_zo hC (fv (repA i s) (repB i s)) (fv (tw14 (repA i s)) (repB i s))
  rcases z1 with z1 | z1
  · exact Or.inr (by omega)
  · exact Or.inl z1

/-- Both twin edges give kind 2.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem K2_of_tA (hC : FlipConway X) {i s : Fin 7} (his : i ≠ s) (h1 : tA X i s)
    (h2 : tA X s i) : K2 X (bidx i s) := by
  obtain ⟨_, ha, hb, _⟩ := rep_data i s his
  have hq := Q_bidx (X := X) his
  unfold K2
  rw [hq, (tA_iff hC his ha hb).mp h1, (tA_iff' hC his ha hb).mp h2]

/-- With Q ≥ 1 on every base at e, Z_e is empty.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem zS_empty {e : Fin 7} (hcov : ∀ s, s ≠ e → tA X e s ∨ tA X s e) :
    cardT (zS X e) = 0 := by
  have hz : ∀ s, zS X e s = (fun _ : Fin 7 => false) s := fun s => by
    if hs : s = e then
      rw [hs]; exact zS_self e
    else
      unfold zS
      rw [decide_eq_true hs]
      rcases hcov s hs with h | h
      · rw [decide_eq_true h]; rfl
      · rw [decide_eq_true h]; cases h' : decide (tA X e s) <;> rfl
  rw [cardT_congr hz, card_none]

/-- Z_e empty gives Q ≥ 1 on every base at e.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cov_of_zS {e : Fin 7} (hz : cardT (zS X e) = 0) (s : Fin 7) (hs : s ≠ e) :
    tA X e s ∨ tA X s e := by
  have hT := fin7_ext (zS X e)
  have h0 := card_zero (zS X e 0) (zS X e 1) (zS X e 2) (zS X e 3) (zS X e 4) (zS X e 5)
    (zS X e 6)
  rw [← hT] at h0
  exact zS_cov (h0 hz s) hs

end basic

/-! ## Cardinality facts for an arbitrary T : Fin 7 → Bool -/

section cards

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem le5_cases : ∀ n : Nat, n ≤ 5 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | _ + 6, h => False.elim (by omega)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem le4_cases : ∀ n : Nat, n ≤ 4 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | _ + 5, h => False.elim (by omega)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem le2_cases : ∀ n : Nat, n ≤ 2 → n = 0 ∨ n = 1 ∨ n = 2
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr rfl)
  | _ + 3, h => False.elim (by omega)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cz {T : Fin 7 → Bool} (h : cardT T = 0) (t : Fin 7) : T t = false := by
  have hT := fin7_ext T
  have h0 := card_zero (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6)
  rw [← hT] at h0
  exact h0 h t

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cor1 {T : Fin 7 → Bool} {k : Fin 7} (h : T k = false) :
    cardT (fun t => T t || single k t) = cardT T + 1 := by
  have hT := fin7_ext T
  have h0 := card_or1 k (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6)
  rw [← hT] at h0
  exact h0 h

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cfive {T : Fin 7 → Bool} {e k : Fin 7} (hk : k ≠ e) (he : T e = false)
    (hTk : T k = false) :
    cardT T ≤ 5 ∧ (cardT T = 5 → ∀ t, t ≠ e → t ≠ k → T t = true) := by
  have hT := fin7_ext T
  have h0 := card_five e k (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6)
  rw [← hT] at h0
  exact h0 hk he hTk

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ctwo {T : Fin 7 → Bool} {e : Fin 7} (he : T e = false) (hc : cardT T = 2) :
    ∃ u v : Fin 7, u ≠ e ∧ v ≠ e ∧ u ≠ v ∧ ∀ t, T t = pairT u v t := by
  have hT := fin7_ext T
  have h0 := card_two e (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6)
  rw [← hT] at h0
  exact h0 he hc

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cthree {T : Fin 7 → Bool} {e : Fin 7} (he : T e = false) (hc : 3 ≤ cardT T) :
    ∃ u v w : Fin 7, u ≠ e ∧ v ≠ e ∧ w ≠ e ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      T u = true ∧ T v = true ∧ T w = true := by
  have hT := fin7_ext T
  have h0 := card_three e (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6)
  rw [← hT] at h0
  exact h0 he hc

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cone {T : Fin 7 → Bool} {e : Fin 7} (he : T e = false) (hc : cardT T = 1) :
    ∃ u : Fin 7, u ≠ e ∧ ∀ t, T t = single u t := by
  have hT := fin7_ext T
  have h0 := shape1 e (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6)
  rw [← hT] at h0
  exact ⟨_, (h0 he hc).1, (h0 he hc).2⟩

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cle6 {T : Fin 7 → Bool} {e : Fin 7} (he : T e = false) : cardT T ≤ 6 := by
  have hT := fin7_ext T
  have h0 := shape_le e (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6)
  rw [← hT] at h0
  exact h0 he

end cards

/-! ## Lemmas 1–3 (k-general) -/

section kgeneral
variable {X : Matrix 84 84}

/-- G1 core: `Z2Orient.no_cross` with its covering hypothesis read at one edge only.  An
    X-edge at the anchor e does not join a far vertex over an out-edge to one over an edge that
    is in-only.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem no_cross' (hC : FlipConway X) {e : Fin 7} {y z : Fin 84} (hy : onI e y = 1)
    (hz : onI e z = 1) (hyz : X y z = 1) (hAs : tA X e (ot e y)) (hnt : ¬ tA X e (ot e z))
    (hBt : tA X (ot e z) e) : False := by
  have hse := (ot_data e y hy).1
  have hte := (ot_data e z hz).1
  have hst : ot e y ≠ ot e z := fun h => hnt (h ▸ hAs)
  obtain ⟨ey, hq, hu⟩ := decomp e y hy
  obtain ⟨ez, hq2, hw⟩ := decomp e z hz
  generalize ptI e y = q at ey hq
  generalize ptO e y = u at ey hu
  generalize ptI e z = q2 at ez hq2
  generalize ptO e z = w at ez hw
  subst ey ez
  have hqu : half q ≠ half u := by rw [hq, hu]; exact fun h => hse h.symm
  have hqw : half q ≠ half w := by rw [hq, hw]; exact fun h => hte h.symm
  have huw : half u ≠ half w := by rw [hu, hw]; exact hst
  have hqu' : half q ≠ half (tw14 u) := by rw [half_tw]; exact hqu
  have hAu : X (fv q u) (fv q (tw14 u)) = 1 :=
    (tA_iff hC (fun h => hse h.symm) hq hu).mp hAs
  have hBw : X (fv q w) (fv (tw14 q) w) = 1 :=
    (tA_iff' hC (fun h => hte h.symm) hq hw).mp hBt
  rcases half_eq q q2 (by rw [hq, hq2]) with e2 | e2 <;> rw [e2] at hyz
  · refine adj2 hC.1 (x := nbrV q) (y := farV (fv q u)) (u := farV (fv q w))
      (v := farV (fv q (tw14 u))) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [eval_nf, B_val_eq]; exact (fv_pts q u hqu).1
    · intro h
      have e1 := (fv_pts q w hqw).2
      rw [farV_inj h, fv_pin0 q (tw14 u) w hqu' (fun h => hqw h.symm)
        (by rw [half_tw]; exact fun h => huw h.symm)] at e1
      exact absurd e1 (by decide)
    · rw [eval_nf, B_val_eq]; exact (fv_pts q w hqw).1
    · rw [eval_ff, X_symm hC.1]; exact hyz
    · rw [eval_nf, B_val_eq]; exact (fv_pts q (tw14 u) hqu').1
    · rw [eval_ff, X_symm hC.1]; exact hAu
  · have hq'w : half (tw14 q) ≠ half w := by rw [half_tw]; exact hqw
    refine common3 hC.1 (x := nbrV q) (y := farV (fv (tw14 q) w)) (u := nbrV (tw14 q))
      (v := farV (fv q u)) (w := farV (fv q w)) (nbrV_ne_farV _ _) (nbrV_ne_farV _ _)
      (nbrV_ne_farV _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h
      have e1 := (fv_pts q u hqu).2
      rw [farV_inj h, fv_pin0 q w u hqw (fun h => hqu h.symm) huw] at e1
      exact absurd e1 (by decide)
    · rw [eval_nn, M_eq_twin, if_pos rfl]
    · rw [eval_nf, B_val_eq]; exact (fv_pts (tw14 q) w hq'w).1
    · rw [eval_nf, B_val_eq]; exact (fv_pts q u hqu).1
    · rw [eval_ff]; exact hyz
    · rw [eval_nf, B_val_eq]; exact (fv_pts q w hqw).1
    · rw [eval_ff]; exact hBw

/-- G2: if U is a union of blocks at e and every edge of U has Q ≥ 1 on its base with e, then
    O_e ∩ U is a union of blocks.  For U = all six edges this is `Z2Orient.orient_closed`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem orient_closed_on (hC : FlipConway X) {e : Fin 7} {U : Fin 7 → Bool}
    (hU : BlockClosed X e U) (hcov : ∀ s, U s = true → s ≠ e → tA X e s ∨ tA X s e) :
    BlockClosed X e (fun s => U s && oT X e s) := by
  intro y z hy hz hyz
  show (U (ot e y) && oT X e (ot e y)) = (U (ot e z) && oT X e (ot e z))
  have hu := hU y z hy hz hyz
  have hse := (ot_data e y hy).1
  have hte := (ot_data e z hz).1
  rw [← hu]
  cases h0 : U (ot e y)
  · rfl
  · have hz' : U (ot e z) = true := hu ▸ h0
    cases h1 : oT X e (ot e y) <;> cases h2 : oT X e (ot e z)
    · rfl
    · exact absurd (no_cross' hC hz hy (by rw [X_symm hC.1]; exact hyz) (oT_true h2)
        (oT_false h1 hse) ((hcov _ h0 hse).resolve_left (oT_false h1 hse))) id
    · exact absurd (no_cross' hC hy hz hyz (oT_true h1) (oT_false h2 hte)
        ((hcov _ hz' hte).resolve_left (oT_false h2 hte))) id
    · rfl

/-- G3 (out): no union of blocks T at e contains exactly one edge s with ¬ tA X e s.
    μ_q would be the twin map on every edge of T but s, and closure of T would give some
    {q, y} two μ-partners.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem g3_out (hC : FlipConway X) {e s : Fin 7} {T : Fin 7 → Bool} (hB : BlockClosed X e T)
    (hse : s ≠ e) (hTs : T s = true) (hns : ¬ tA X e s)
    (hall : ∀ t, t ≠ e → t ≠ s → T t = true → tA X e t) : False := by
  have hq : half (p0 e) = e := half_p0 e
  have hx : half (p0 s) = s := half_p0 s
  have hxq : half (p0 s) ≠ half (p0 e) := by rw [hq, hx]; exact hse
  have hqx : half (p0 e) ≠ half (p0 s) := fun h => hxq h.symm
  obtain ⟨y, hy, hm⟩ := mu_ex hC hxq
  have hqy : half (p0 e) ≠ half y := fun h => hy h.symm
  have ⟨on1, ot1⟩ := fv_on (p0 e) (p0 s) hqx
  have ⟨on2, ot2⟩ := fv_on (p0 e) y hqy
  rw [hq] at on1 ot1 on2 ot2
  have hT := hB _ _ on1 on2 hm
  rw [ot1, ot2, hx, hTs] at hT
  have hys : half y ≠ s := fun h => by
    rcases half_eq (p0 s) y (by rw [hx, h]) with h' | h'
    · rw [h'] at hm
      have := X_irr hC (fv (p0 e) (p0 s))
      unfold MuR at hm
      rw [hm] at this; exact absurd this (by decide)
    · rw [h'] at hm
      exact hns ((tA_iff hC (fun h => hse h.symm) hq hx).mpr hm)
  have hye : half y ≠ e := by rw [← hq]; exact hy
  have hA := hall _ hye hys hT.symm
  have hA' : X (fv (p0 e) y) (fv (p0 e) (tw14 y)) = 1 :=
    (tA_iff hC (fun h => hye h.symm) hq rfl).mp hA
  have h2 : MuR X (p0 e) (tw14 y) y := by unfold MuR; rw [X_symm hC.1]; exact hA'
  exact mu_inj hC hxq (by rw [half_tw]; exact hy) hy
    (fun h => hys (by rw [← half_tw y, ← h, hx])) hm h2

/-- G3 (in): no union of blocks T at e contains exactly one edge s with ¬ tA X s e.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem g3_in (hC : FlipConway X) {e s : Fin 7} {T : Fin 7 → Bool} (hB : BlockClosed X e T)
    (hse : s ≠ e) (hTs : T s = true) (hns : ¬ tA X s e)
    (hall : ∀ t, t ≠ e → t ≠ s → T t = true → tA X t e) : False := by
  have hq : half (p0 e) = e := half_p0 e
  have hx : half (p0 s) = s := half_p0 s
  have hxq : half (p0 s) ≠ half (p0 e) := by rw [hq, hx]; exact hse
  have hqx : half (p0 e) ≠ half (p0 s) := fun h => hxq h.symm
  obtain ⟨z, hz, hn⟩ := nu_ex hC hxq
  have hpz : half (tw14 (p0 e)) ≠ half (tw14 z) := by
    rw [half_tw, half_tw]; exact fun h => hz h.symm
  have ⟨on1, ot1⟩ := fv_on (p0 e) (p0 s) hqx
  have ⟨on2, ot2⟩ := fv_on (tw14 (p0 e)) (tw14 z) hpz
  rw [half_tw] at on2
  rw [half_tw, half_tw] at ot2
  rw [hq] at on1 ot1 on2 ot2
  have hT := hB _ _ on1 on2 hn
  rw [ot1, ot2, hx, hTs] at hT
  have hzs : half z ≠ s := fun h => by
    rcases half_eq (p0 s) z (by rw [hx, h]) with h' | h'
    · rw [h'] at hn
      unfold NuR at hn
      rw [← fv_flip (p0 e) (p0 s) hqx, X_self_flip hC.1 hC.2] at hn
      exact absurd hn (by decide)
    · rw [h'] at hn
      unfold NuR at hn
      rw [tw_tw] at hn
      exact hns ((tA_iff' hC (fun h => hse h.symm) hq hx).mpr hn)
  have hze : half z ≠ e := by rw [← hq]; exact hz
  have hA := hall _ hze hzs hT.symm
  have h2 : NuR X (p0 e) (tw14 z) z :=
    (tA_iff' hC (fun h => hze h.symm) hq (half_tw z)).mp hA
  exact nu_inj hC hxq (by rw [half_tw]; exact hz) hz
    (fun h => hzs (by rw [← half_tw z, ← h, hx])) hn h2

/-- P1 (out): |O_e| ≠ 5.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem p1_out (hC : FlipConway X) (e : Fin 7) : cardT (oT X e) ≠ 5 := fun hc => by
  have hT := fin7_ext (oT X e)
  have s5 := shape5 e (oT X e 0) (oT X e 1) (oT X e 2) (oT X e 3) (oT X e 4) (oT X e 5)
    (oT X e 6)
  rw [← hT] at s5
  obtain ⟨hs, hS⟩ := s5 (oT_self e) hc
  generalize nthT (compl e (oT X e)) 0 = s at hs hS
  have hin : compl e (oT X e) s = true := (hS s).trans (decide_eq_true rfl)
  refine g3_out hC (allT_closed e) hs (decide_eq_true hs) (oT_false (compl_true hin) hs) ?_
  intro t hte hts _
  have h := (hS t).trans (decide_eq_false hts)
  unfold compl at h
  rw [decide_eq_true hte] at h
  cases ho : oT X e t
  · rw [ho] at h; exact absurd h (by decide)
  · exact oT_true ho

/-- P1 (in): |I_e| ≠ 5.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem p1_in (hC : FlipConway X) (e : Fin 7) : cardT (iT X e) ≠ 5 := fun hc => by
  have hT := fin7_ext (iT X e)
  have s5 := shape5 e (iT X e 0) (iT X e 1) (iT X e 2) (iT X e 3) (iT X e 4) (iT X e 5)
    (iT X e 6)
  rw [← hT] at s5
  obtain ⟨hs, hS⟩ := s5 (iT_self e) hc
  generalize nthT (compl e (iT X e)) 0 = s at hs hS
  have hin : compl e (iT X e) s = true := (hS s).trans (decide_eq_true rfl)
  refine g3_in hC (allT_closed e) hs (decide_eq_true hs) (iT_false (compl_true hin) hs) ?_
  intro t hte hts _
  have h := (hS t).trans (decide_eq_false hts)
  unfold compl at h
  rw [decide_eq_true hte] at h
  cases ho : iT X e t
  · rw [ho] at h; exact absurd h (by decide)
  · exact iT_true ho

end kgeneral

/-! ## Lemmas 4–6 (k = 14 through `noBlockUnion3`) -/

section k14
variable {X : Matrix 84 84}

/-- A closed singleton is kind 2 (`bl2`, k-general).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cl_one (hC : FlipConway X) {e : Fin 7} {T : Fin 7 → Bool} (hB : BlockClosed X e T)
    (he : T e = false) (hc : cardT T = 1) : ∃ a, a ≠ e ∧ T a = true ∧ K2 X (bidx e a) := by
  obtain ⟨a, ha, hS⟩ := cone he hc
  exact ⟨a, ha, (hS a).trans (decide_eq_true rfl), (bl2 hC ha).mp (blockClosed_congr hS hB)⟩

/-- No closed set of size 3 (k = 14, `noBlockUnion3`).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cl_three (hC : FlipConway X) {e : Fin 7} {T : Fin 7 → Bool} (hB : BlockClosed X e T)
    (he : T e = false) (hc : cardT T = 3) : False := by
  have hT := fin7_ext T
  have s3 := shape3 e (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6)
  rw [← hT] at s3
  obtain ⟨a1, a2, a3, a12, a13, a23, hS⟩ := s3 he hc
  exact noBlockUnion3 ⟨X, e, _, _, _, hC, a1, a2, a3, a12, a13, a23, blockClosed_congr hS hB⟩

/-- The edge missing from a closed set of size 5 is kind 2 (`bl2`).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cl_five (hC : FlipConway X) {e : Fin 7} {T : Fin 7 → Bool} (hB : BlockClosed X e T)
    (he : T e = false) (hc : cardT T = 5) : ∃ a, a ≠ e ∧ T a = false ∧ K2 X (bidx e a) := by
  have hT := fin7_ext T
  have s5 := shape5 e (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6)
  rw [← hT] at s5
  obtain ⟨hs, hS⟩ := s5 he hc
  exact ⟨_, hs, compl_true ((hS _).trans (decide_eq_true rfl)),
    (bl2 hC hs).mp (blockClosed_congr hS (blockClosed_compl hB))⟩

/-- Adding a kind-2 singleton to a closed set.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cl_add (hC : FlipConway X) {e k : Fin 7} {T : Fin 7 → Bool} (hB : BlockClosed X e T)
    (he : T e = false) (hk : k ≠ e) (hK : K2 X (bidx e k)) (hTk : T k = false) :
    BlockClosed X e (fun t => T t || single k t) ∧ (T e || single k e) = false ∧
      cardT (fun t => T t || single k t) = cardT T + 1 :=
  ⟨blockClosed_or hB (block_of_K2 hC hk hK),
    by rw [he]; exact decide_eq_false (fun h => hk h.symm), cor1 hTk⟩

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem drop_closed (hC : FlipConway X) {e k : Fin 7} {T : Fin 7 → Bool}
    (hB : BlockClosed X e T) (hk : k ≠ e) (hK : K2 X (bidx e k)) :
    BlockClosed X e (fun t => T t && !single k t) :=
  blockClosed_and hB (blockClosed_not (block_of_K2 hC hk hK))

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem drop_eq {T : Fin 7 → Bool} {k t : Fin 7} (h : t ≠ k) : (T t && !single k t) = T t := by
  show (T t && !decide (t = k)) = T t
  rw [decide_eq_false h]
  exact Bool.and_true _

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem drop_self {T : Fin 7 → Bool} (k : Fin 7) : (T k && !single k k) = false := by
  show (T k && !decide (k = k)) = false
  rw [decide_eq_true rfl]
  exact Bool.and_false _

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem add_eq {T : Fin 7 → Bool} {k t : Fin 7} (h : t ≠ k) : (T t || single k t) = T t := by
  show (T t || decide (t = k)) = T t
  rw [decide_eq_false h]
  exact Bool.or_false _

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem add_self {T : Fin 7 → Bool} (k : Fin 7) : (T k || single k k) = true := by
  show (T k || decide (k = k)) = true
  rw [decide_eq_true rfl]
  exact Bool.or_true _

/-- The number of kind-2 bases at e is 0, 1 or 2 (Theorem P′ via `no_three_singles`), with the
    kind-2 edges named.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kappa_cases (hC : FlipConway X) (e : Fin 7) :
    (cardT (kS X e) = 0 ∧ ∀ s, s ≠ e → ¬ K2 X (bidx e s)) ∨
    (cardT (kS X e) = 1 ∧ ∃ k, k ≠ e ∧ K2 X (bidx e k) ∧
      ∀ t, t ≠ e → t ≠ k → ¬ K2 X (bidx e t)) ∨
    (cardT (kS X e) = 2 ∧ ∃ k1 k2, k1 ≠ e ∧ k2 ≠ e ∧ k1 ≠ k2 ∧ K2 X (bidx e k1) ∧
      K2 X (bidx e k2) ∧ ∀ t, t ≠ e → t ≠ k1 → t ≠ k2 → ¬ K2 X (bidx e t)) := by
  have hle : cardT (kS X e) ≤ 2 := by
    rcases Nat.lt_or_ge 2 (cardT (kS X e)) with h3 | h3
    · exfalso
      obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw, ku, kv, kw⟩ :=
        cthree (T := kS X e) (kS_self e) h3
      exact no_three_singles hC hu hv hw huv huw hvw (block_of_K2 hC hu (kS_true ku).2)
        (block_of_K2 hC hv (kS_true kv).2) (block_of_K2 hC hw (kS_true kw).2)
    · exact h3
  rcases le2_cases _ hle with hc | hc | hc
  · exact Or.inl ⟨hc, fun s hs => kS_false (cz hc s) hs⟩
  · obtain ⟨k, hk, hS⟩ := cone (T := kS X e) (kS_self e) hc
    refine Or.inr (Or.inl ⟨hc, k, hk, (kS_true ((hS k).trans (decide_eq_true rfl))).2,
      fun t ht htk => kS_false ((hS t).trans (decide_eq_false htk)) ht⟩)
  · obtain ⟨k1, k2, h1, h2, h12, hS⟩ := ctwo (T := kS X e) (kS_self e) hc
    refine Or.inr (Or.inr ⟨hc, k1, k2, h1, h2, h12,
      (kS_true ((hS k1).trans (pairT_in k1 k2).1)).2,
      (kS_true ((hS k2).trans (pairT_in k1 k2).2)).2, fun t ht t1 t2 => kS_false ?_ ht⟩)
    rw [hS t]
    unfold pairT
    rw [decide_eq_false t1, decide_eq_false t2]
    rfl

/-- κ_e = 0: a union of blocks at e has even size (k = 14).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem orient_k0 (hC : FlipConway X) {e : Fin 7} {O : Fin 7 → Bool} (hB : BlockClosed X e O)
    (he : O e = false) (hn : ∀ s, s ≠ e → ¬ K2 X (bidx e s)) : cardT O % 2 = 0 := by
  have h1 : cardT O ≠ 1 := fun hc => by
    obtain ⟨a, ha, _, hk⟩ := cl_one hC hB he hc
    exact hn a ha hk
  have h3 : cardT O ≠ 3 := cl_three hC hB he
  have h5 : cardT O ≠ 5 := fun hc => by
    obtain ⟨a, ha, _, hk⟩ := cl_five hC hB he hc
    exact hn a ha hk
  have h6 := cle6 he
  omega

/-- κ_e = 1 with K_e = {k}: a union of blocks at e containing k is {k} or all six (k = 14).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem orient_k1 (hC : FlipConway X) {e k : Fin 7} {O : Fin 7 → Bool} (hB : BlockClosed X e O)
    (he : O e = false) (hk : k ≠ e) (hK : K2 X (bidx e k)) (hOk : O k = true)
    (hn : ∀ t, t ≠ e → t ≠ k → ¬ K2 X (bidx e t)) :
    (∀ t, t ≠ k → O t = false) ∨ (∀ t, t ≠ e → O t = true) := by
  -- O' = O minus k; U = O' ∪ {k}
  have hB' := drop_closed hC hB hk hK
  have he' : (O e && !single k e) = false := by rw [he]; rfl
  have hk' : (O k && !single k k) = false := drop_self k
  obtain ⟨hU, hUe, hUc⟩ := cl_add hC hB' he' hk hK hk'
  have h5 := cfive (T := fun t => O t && !single k t) hk he' hk'
  rcases le5_cases _ h5.1 with hc | hc | hc | hc | hc | hc
  · exact Or.inl (fun t htk => (drop_eq (T := O) htk).symm.trans (cz hc t))
  · exfalso
    obtain ⟨a, ha, hOa, hKa⟩ := cl_one hC hB' he' hc
    have hak : a ≠ k := fun h => by
      rw [h] at hOa; exact absurd (hOa.symm.trans hk') (by decide)
    exact hn a ha hak hKa
  · exact absurd (cl_three hC hU hUe (by omega)) id
  · exact absurd (cl_three hC hB' he' hc) id
  · exfalso
    obtain ⟨a, ha, hUa, hKa⟩ := cl_five hC hU hUe (by omega)
    have hak : a ≠ k := fun h => by
      rw [h] at hUa
      exact absurd (hUa.symm.trans (add_self (T := fun t => O t && !single k t) k)) (by decide)
    exact hn a ha hak hKa
  · refine Or.inr (fun t hte => ?_)
    if htk : t = k then
      rw [htk]; exact hOk
    else
      exact (drop_eq (T := O) htk).symm.trans (h5.2 hc t hte htk)

/-- κ_e = 2 with K_e = {k1, k2}: a union of blocks at e containing k1, k2 is K_e or all six
    (k = 14).  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem orient_k2 (hC : FlipConway X) {e k1 k2 : Fin 7} {O : Fin 7 → Bool}
    (hB : BlockClosed X e O) (he : O e = false) (h1 : k1 ≠ e) (h2 : k2 ≠ e) (h12 : k1 ≠ k2)
    (hK1 : K2 X (bidx e k1)) (hK2 : K2 X (bidx e k2)) (hO1 : O k1 = true) (hO2 : O k2 = true)
    (hn : ∀ t, t ≠ e → t ≠ k1 → t ≠ k2 → ¬ K2 X (bidx e t)) :
    (∀ t, t ≠ k1 → t ≠ k2 → O t = false) ∨ (∀ t, t ≠ e → O t = true) := by
  -- O'' = O minus {k1, k2}; U = O'' ∪ {k1}
  have hB1 := drop_closed hC hB h1 hK1
  have hB2 := drop_closed hC hB1 h2 hK2
  have he2 : ((O e && !single k1 e) && !single k2 e) = false := by rw [he]; rfl
  have hk1' : ((O k1 && !single k1 k1) && !single k2 k1) = false := by
    show ((O k1 && !decide (k1 = k1)) && !decide (k1 = k2)) = false
    rw [decide_eq_true (rfl : k1 = k1)]
    cases O k1 <;> rfl
  have hk2' : ((O k2 && !single k1 k2) && !single k2 k2) = false := by
    show ((O k2 && !decide (k2 = k1)) && !decide (k2 = k2)) = false
    rw [decide_eq_true (rfl : k2 = k2)]
    cases O k2 <;> cases decide (k2 = k1) <;> rfl
  obtain ⟨hU, hUe, hUc⟩ := cl_add hC hB2 he2 h1 hK1 hk1'
  have hUk2 : (((O k2 && !single k1 k2) && !single k2 k2) || single k1 k2) = false := by
    rw [hk2']; exact decide_eq_false (fun h => h12 h.symm)
  have h5 := cfive (T := fun t => ((O t && !single k1 t) && !single k2 t) || single k1 t)
    h2 hUe hUk2
  have hle : cardT (fun t => (O t && !single k1 t) && !single k2 t) ≤ 4 := by
    have := h5.1; omega
  have hdrop : ∀ t, t ≠ k1 → t ≠ k2 → ((O t && !single k1 t) && !single k2 t) = O t := by
    intro t t1 t2
    show ((O t && !decide (t = k1)) && !decide (t = k2)) = O t
    rw [decide_eq_false t1, decide_eq_false t2]
    cases O t <;> rfl
  rcases le4_cases _ hle with hc | hc | hc | hc | hc
  · exact Or.inl (fun t t1 t2 => (hdrop t t1 t2).symm.trans (cz hc t))
  · exfalso
    obtain ⟨a, ha, hOa, hKa⟩ := cl_one hC hB2 he2 hc
    have ha1 : a ≠ k1 := fun h => by
      rw [h] at hOa; exact absurd (hOa.symm.trans hk1') (by decide)
    have ha2 : a ≠ k2 := fun h => by
      rw [h] at hOa; exact absurd (hOa.symm.trans hk2') (by decide)
    exact hn a ha ha1 ha2 hKa
  · exact absurd (cl_three hC hU hUe (by omega)) id
  · exact absurd (cl_three hC hB2 he2 hc) id
  · refine Or.inr (fun t hte => ?_)
    if t1 : t = k1 then
      rw [t1]; exact hO1
    else if t2 : t = k2 then
      rw [t2]; exact hO2
    else
      have hall := h5.2 (by omega) t hte t2
      exact (hdrop t t1 t2).symm.trans
        ((add_eq (T := fun t => (O t && !single k1 t) && !single k2 t) t1).symm.trans hall)

/-- P0, κ_e = 0: at z_e = 0, |O_e| is even (= `Z2Orient.orient_even`).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem p0_k0 (hC : FlipConway X) {e : Fin 7} (hcov : ∀ s, s ≠ e → tA X e s ∨ tA X s e)
    (hn : ∀ s, s ≠ e → ¬ K2 X (bidx e s)) : cardT (oT X e) % 2 = 0 :=
  orient_k0 hC (orient_closed hC hcov) (oT_self e) hn

/-- P0, κ_e = 1: at z_e = 0 with K_e = {k}, O_e = {k} or all six.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem p0_k1 (hC : FlipConway X) {e k : Fin 7} (hcov : ∀ s, s ≠ e → tA X e s ∨ tA X s e)
    (hk : k ≠ e) (hK : K2 X (bidx e k)) (hn : ∀ t, t ≠ e → t ≠ k → ¬ K2 X (bidx e t)) :
    (∀ t, t ≠ e → t ≠ k → ¬ tA X e t) ∨ (∀ t, t ≠ e → tA X e t) := by
  rcases orient_k1 hC (orient_closed hC hcov) (oT_self e) hk hK
      (oT_of hk (K2_tA hC (fun h => hk h.symm) hK).1) hn with h | h
  · exact Or.inl (fun t hte htk => oT_false (h t htk) hte)
  · exact Or.inr (fun t hte => oT_true (h t hte))

/-- P0, κ_e = 2: at z_e = 0 with K_e = {k1, k2}, O_e = K_e or all six.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem p0_k2 (hC : FlipConway X) {e k1 k2 : Fin 7}
    (hcov : ∀ s, s ≠ e → tA X e s ∨ tA X s e) (h1 : k1 ≠ e) (h2 : k2 ≠ e) (h12 : k1 ≠ k2)
    (hK1 : K2 X (bidx e k1)) (hK2 : K2 X (bidx e k2))
    (hn : ∀ t, t ≠ e → t ≠ k1 → t ≠ k2 → ¬ K2 X (bidx e t)) :
    (∀ t, t ≠ e → t ≠ k1 → t ≠ k2 → ¬ tA X e t) ∨ (∀ t, t ≠ e → tA X e t) := by
  rcases orient_k2 hC (orient_closed hC hcov) (oT_self e) h1 h2 h12 hK1 hK2
      (oT_of h1 (K2_tA hC (fun h => h1 h.symm) hK1).1)
      (oT_of h2 (K2_tA hC (fun h => h2 h.symm) hK2).1) hn with h | h
  · exact Or.inl (fun t hte t1 t2 => oT_false (h t t1 t2) hte)
  · exact Or.inr (fun t hte => oT_true (h t hte))

/-- P0′ at one anchor: at z_e = 0 and κ_e ≥ 1, e is a sink or a source of the Q = 1 bases.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem p0_src_sink (hC : FlipConway X) {e : Fin 7} (hcov : ∀ s, s ≠ e → tA X e s ∨ tA X s e)
    (hk : ∃ k, k ≠ e ∧ K2 X (bidx e k)) :
    (∀ t, t ≠ e → ¬ K2 X (bidx e t) → ¬ tA X e t) ∨ (∀ t, t ≠ e → tA X e t) := by
  rcases kappa_cases hC e with ⟨_, hn⟩ | ⟨_, k, hk', hK, hn⟩ | ⟨_, k1, k2, h1, h2, h12, hK1, hK2, hn⟩
  · obtain ⟨k, hke, hK⟩ := hk
    exact absurd hK (hn k hke)
  · rcases p0_k1 hC hcov hk' hK hn with h | h
    · exact Or.inl (fun t hte hnK => h t hte (fun htk => hnK (by rw [htk]; exact hK)))
    · exact Or.inr h
  · rcases p0_k2 hC hcov h1 h2 h12 hK1 hK2 hn with h | h
    · exact Or.inl (fun t hte hnK => h t hte (fun t1 => hnK (by rw [t1]; exact hK1))
        (fun t2 => hnK (by rw [t2]; exact hK2)))
    · exact Or.inr h

/-- P0′: a Q = 1 base {e, s} between two anchors with z = 0 and κ ≥ 1 joins a source to a
    sink, so these anchors induce a bipartite subgraph of L.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem p0_bip (hC : FlipConway X) {e s : Fin 7} (hse : s ≠ e)
    (hce : ∀ t, t ≠ e → tA X e t ∨ tA X t e) (hcs : ∀ t, t ≠ s → tA X s t ∨ tA X t s)
    (hke : ∃ k, k ≠ e ∧ K2 X (bidx e k)) (hks : ∃ k, k ≠ s ∧ K2 X (bidx s k))
    (hL : ¬ (tA X e s ∧ tA X s e)) :
    ((∀ t, t ≠ e → tA X e t) ∧ ∀ t, t ≠ s → ¬ K2 X (bidx s t) → ¬ tA X s t) ∨
    ((∀ t, t ≠ e → ¬ K2 X (bidx e t) → ¬ tA X e t) ∧ ∀ t, t ≠ s → tA X s t) := by
  have hes : e ≠ s := fun h => hse h.symm
  have nK1 : ¬ K2 X (bidx e s) := fun hk => hL (K2_tA hC hes hk)
  have nK2 : ¬ K2 X (bidx s e) := fun hk => hL ⟨(K2_tA hC hse hk).2, (K2_tA hC hse hk).1⟩
  rcases p0_src_sink hC hce hke with he | he <;> rcases p0_src_sink hC hcs hks with hs | hs
  · exfalso
    rcases hce s hse with h | h
    · exact he s hse nK1 h
    · exact hs e hes nK2 h
  · exact Or.inr ⟨he, hs⟩
  · exact Or.inl ⟨he, hs⟩
  · exact absurd ⟨he s hse, hs e hes⟩ hL

/-- Law O: if Z_e is a nonempty union of blocks at e, |O_e| ≡ κ_e (mod 2) (k = 14).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem lawO (hC : FlipConway X) {e z : Fin 7} (hZ : BlockClosed X e (zS X e))
    (hz : zS X e z = true) : cardT (oT X e) % 2 = cardT (kS X e) % 2 := by
  have hze : z ≠ e := fun h => by rw [h, zS_self] at hz; exact absurd hz (by decide)
  have hU : BlockClosed X e (fun s => !zS X e s) := blockClosed_not hZ
  have hO := orient_closed_on hC hU (fun s hs hse => by
    have hs' : (!zS X e s) = true := hs
    have h' : zS X e s = false := by
      cases h : zS X e s
      · rfl
      · rw [h] at hs'; exact absurd hs' (by decide)
    exact zS_cov h' hse)
  have hOe : ∀ s, (!zS X e s && oT X e s) = oT X e s := fun s => by
    cases ho : oT X e s
    · exact Bool.and_false _
    · have h' : zS X e s = false := by
        cases h : zS X e s
        · rfl
        · exact absurd (oT_true ho) (zS_not_out h)
      rw [h']; rfl
  have hB : BlockClosed X e (oT X e) := blockClosed_congr hOe hO
  have hzo : oT X e z = false := by
    cases ho : oT X e z
    · rfl
    · exact absurd (oT_true ho) (zS_not_out hz)
  rcases kappa_cases hC e with ⟨hc, hn⟩ | ⟨hc, k, hk, hK, hn⟩ | ⟨hc, k1, k2, h1, h2, h12, hK1, hK2, hn⟩
  · have := orient_k0 hC hB (oT_self e) hn
    omega
  · have hOk := oT_of hk (K2_tA hC (fun h => hk h.symm) hK).1
    rcases orient_k1 hC hB (oT_self e) hk hK hOk hn with h | h
    · have hs : ∀ t, oT X e t = single k t := fun t => by
        if htk : t = k then
          rw [htk, hOk]; exact (decide_eq_true rfl).symm
        else
          rw [h t htk]; exact (decide_eq_false htk).symm
      rw [cardT_congr hs, card_single, hc]
    · rw [h z hze] at hzo; exact absurd hzo (by decide)
  · have hO1 := oT_of h1 (K2_tA hC (fun h => h1 h.symm) hK1).1
    have hO2 := oT_of h2 (K2_tA hC (fun h => h2 h.symm) hK2).1
    rcases orient_k2 hC hB (oT_self e) h1 h2 h12 hK1 hK2 hO1 hO2 hn with h | h
    · have hs : ∀ t, oT X e t = pairT k1 k2 t := fun t => by
        if t1 : t = k1 then
          rw [t1, hO1]; exact ((pairT_in k1 k2).1).symm
        else if t2 : t = k2 then
          rw [t2, hO2]; exact ((pairT_in k1 k2).2).symm
        else
          rw [h t t1 t2]
          unfold pairT
          rw [decide_eq_false t1, decide_eq_false t2]
          rfl
      rw [cardT_congr hs, pairT_card k1 k2 h12, hc]
    · rw [h z hze] at hzo; exact absurd hzo (by decide)

/-- The per-vertex predicate of note 29 §3.2 holds at every anchor of every flip84-invariant
    Conway residual: κ_e ≤ 2, P1, and P0 at z_e = 0.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem vtx_law (hC : FlipConway X) (e : Fin 7) : VtxLaw X e := by
  have hsix : (∀ t, t ≠ e → tA X e t) → cardT (oT X e) = 6 := fun h => by
    rw [← card_all e]
    exact cardT_congr (fun t => by
      if hte : t = e then
        rw [hte, oT_self]; exact (decide_eq_false (show ¬ (e ≠ e) from fun h => h rfl)).symm
      else
        rw [oT_of hte (h t hte)]; exact (decide_eq_true hte).symm)
  unfold VtxLaw
  refine ⟨?_, p1_out hC e, p1_in hC e, fun hz => ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩⟩
  · rcases kappa_cases hC e with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> decide
  · rcases kappa_cases hC e with ⟨_, hn⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
    · exact p0_k0 hC (cov_of_zS hz) hn
    · rw [hc] at h0; exact absurd h0 (by decide)
    · rw [hc] at h0; exact absurd h0 (by decide)
  · rcases kappa_cases hC e with ⟨hc, _⟩ | ⟨_, k, hk, hK, hn⟩ | ⟨hc, _⟩
    · rw [hc] at h1; exact absurd h1 (by decide)
    · have hOk := oT_of hk (K2_tA hC (fun h => hk h.symm) hK).1
      rcases p0_k1 hC (cov_of_zS hz) hk hK hn with h | h
      · refine Or.inl ?_
        rw [← card_single k]
        exact cardT_congr (fun t => by
          if htk : t = k then
            rw [htk, hOk]; exact (decide_eq_true rfl).symm
          else if hte : t = e then
            rw [hte, oT_self]; exact (decide_eq_false (fun h => htk (hte.trans h))).symm
          else
            have hf : oT X e t = false := by
              cases ho : oT X e t
              · rfl
              · exact absurd (oT_true ho) (h t hte htk)
            rw [hf]; exact (decide_eq_false htk).symm)
      · exact Or.inr (hsix h)
    · rw [hc] at h1; exact absurd h1 (by decide)
  · rcases kappa_cases hC e with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, k1, k2, h1, h2, h12, hK1, hK2, hn⟩
    · rw [hc] at h2; exact absurd h2 (by decide)
    · rw [hc] at h2; exact absurd h2 (by decide)
    · have hO1 := oT_of h1 (K2_tA hC (fun h => h1 h.symm) hK1).1
      have hO2 := oT_of h2 (K2_tA hC (fun h => h2 h.symm) hK2).1
      rcases p0_k2 hC (cov_of_zS hz) h1 h2 h12 hK1 hK2 hn with h | h
      · refine Or.inl ?_
        rw [← pairT_card k1 k2 h12]
        exact cardT_congr (fun t => by
          if t1 : t = k1 then
            rw [t1, hO1]; exact ((pairT_in k1 k2).1).symm
          else if t2 : t = k2 then
            rw [t2, hO2]; exact ((pairT_in k1 k2).2).symm
          else
            have hp : pairT k1 k2 t = false := by
              unfold pairT; rw [decide_eq_false t1, decide_eq_false t2]; rfl
            rw [hp]
            if hte : t = e then
              rw [hte, oT_self]
            else
              cases ho : oT X e t
              · rfl
              · exact absurd (oT_true ho) (h t hte t1 t2))
      · exact Or.inr (hsix h)

/-- tb of K_e as an indicator over the bases.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kS_tb (e s : Fin 7) : tb (kS X e) s = if s = e then 0 else kb X (bidx e s) := by
  if hse : s = e then
    rw [if_pos hse]
    unfold tb kS
    rw [decide_eq_false (show ¬ (s ≠ e) from fun h => h hse)]
    rfl
  else
    rw [if_neg hse]
    unfold tb kS kb
    rw [decide_eq_true hse]
    cases h : decide (Q X (lo (bidx e s)) (hi (bidx e s)) = 2)
    · rw [if_neg (of_decide_eq_false h)]; rfl
    · rw [if_pos (of_decide_eq_true h)]; rfl

/-- Double count over ordered pairs.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem dcount (f : Fin 21 → Nat) : sumFin (fun e : Fin 7 => sumFin (fun s : Fin 7 =>
    if s = e then 0 else f (bidx e s))) = 2 * sumFin f := by
  have h1 : ∀ e s : Fin 7, (if s = e then 0 else f (bidx e s)) =
      sumFin (fun c : Fin 21 => f c * (if s = e then 0 else if c = bidx e s then 1 else 0)) := by
    intro e s
    if hse : s = e then
      rw [if_pos hse, sumFin_congr (g := fun _ => 0) (fun c => by rw [if_pos hse, Nat.mul_zero])]
      unfold sumFin
      exact (sum_map_zero _).symm
    else
      rw [if_neg hse, ← sumFin_eq_single (bidx e s) f]
      exact sumFin_congr (fun c => by
        rw [if_neg hse]
        if h : c = bidx e s then
          rw [if_pos h, if_pos h, Nat.mul_one]
        else
          rw [if_neg h, if_neg h, Nat.mul_zero])
  have h2 : ∀ c : Fin 21, sumFin (fun e : Fin 7 => sumFin (fun s : Fin 7 =>
      f c * (if s = e then 0 else if c = bidx e s then 1 else 0))) = 2 * f c := by
    intro c
    rw [sumFin_congr (fun e => sumFin_mul_left (f c)
      (fun s : Fin 7 => if s = e then 0 else if c = bidx e s then 1 else 0))]
    rw [sumFin_mul_left (f c) (fun e : Fin 7 => sumFin (fun s : Fin 7 =>
      if s = e then 0 else if c = bidx e s then 1 else 0))]
    rw [fib2 c]
    exact Nat.mul_comm _ _
  rw [sumFin_congr (fun e => sumFin_congr (fun s => h1 e s))]
  rw [sumFin_congr (fun e => sumFin_swap_rect (fun (s : Fin 7) (c : Fin 21) =>
    f c * (if s = e then 0 else if c = bidx e s then 1 else 0)))]
  rw [sumFin_swap_rect (fun (e : Fin 7) (c : Fin 21) => sumFin (fun s : Fin 7 =>
    f c * (if s = e then 0 else if c = bidx e s then 1 else 0)))]
  rw [sumFin_congr h2]
  exact sumFin_mul_left 2 f

/-- Σ_e κ_e = 2 |K|.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem sum_kdeg : sumFin (fun e : Fin 7 => cardT (kS X e)) = 2 * nK X := by
  unfold nK cardT
  rw [← dcount (kb X)]
  exact sumFin_congr (fun e => sumFin_congr (fun s => kS_tb e s))

/-- Handshake (k = 14 through P0): if Q ≥ 1 on all 21 bases and no matching edge has K-degree
    1, the number of kind-2 bases is odd.  K = ∅ is `Z2Orient.noFullL`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem handshake (hC : FlipConway X) (hQ : ∀ c : Fin 21, 1 ≤ Q X (lo c) (hi c))
    (hd : ∀ e, cardT (kS X e) ≠ 1) : nK X % 2 = 1 := by
  have hcov : ∀ e s : Fin 7, s ≠ e → tA X e s ∨ tA X s e :=
    fun e s hse => cov_of_Q hC (fun h => hse h.symm) (hQ _)
  have hev : ∀ e, cardT (oT X e) % 2 = 0 := fun e => by
    have hv := vtx_law hC e
    unfold VtxLaw at hv
    obtain ⟨_, _, _, hP⟩ := hv
    obtain ⟨q0, _, q2⟩ := hP (zS_empty (hcov e))
    rcases kappa_cases hC e with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
    · exact q0 hc
    · exact absurd hc (hd e)
    · rcases q2 hc with h | h <;> omega
  have hpair : ∀ e s : Fin 7, tb (oT X e) s + tb (oT X s) e =
      (if s = e then 0 else 1) + tb (kS X e) s := by
    intro e s
    if hse : s = e then
      subst hse
      rw [if_pos rfl, tb_false (oT_self s), tb_false (kS_self s)]
    else
      rw [if_neg hse]
      have hes : e ≠ s := fun h => hse h.symm
      cases h1 : decide (tA X e s) <;> cases h2 : decide (tA X s e)
      · exact absurd (hcov e s hse) (fun h => h.elim (fun h' => by
          rw [decide_eq_true h'] at h1; exact absurd h1 (by decide))
          (fun h' => by rw [decide_eq_true h'] at h2; exact absurd h2 (by decide)))
      · have hk : kS X e s = false := by
          cases hk : kS X e s
          · rfl
          · have := (K2_tA hC hes (kS_true hk).2).1
            rw [decide_eq_true this] at h1; exact absurd h1 (by decide)
        have ho1 : oT X e s = false := by unfold oT; rw [h1]; cases decide (s ≠ e) <;> rfl
        have ho2 : oT X s e = true := oT_of hes (of_decide_eq_true h2)
        unfold tb; rw [ho1, ho2, hk]; rfl
      · have hk : kS X e s = false := by
          cases hk : kS X e s
          · rfl
          · have := (K2_tA hC hes (kS_true hk).2).2
            rw [decide_eq_true this] at h2; exact absurd h2 (by decide)
        have ho1 : oT X e s = true := oT_of hse (of_decide_eq_true h1)
        have ho2 : oT X s e = false := by unfold oT; rw [h2]; cases decide (e ≠ s) <;> rfl
        unfold tb; rw [ho1, ho2, hk]; rfl
      · have ho1 : oT X e s = true := oT_of hse (of_decide_eq_true h1)
        have ho2 : oT X s e = true := oT_of hes (of_decide_eq_true h2)
        have hk : kS X e s = true :=
          kS_of hse (K2_of_tA hC hes (of_decide_eq_true h1) (of_decide_eq_true h2))
        unfold tb; rw [ho1, ho2, hk]; rfl
  have hsum : sumFin (fun e : Fin 7 => sumFin (fun s : Fin 7 =>
      tb (oT X e) s + tb (oT X s) e)) = 42 + sumFin (fun e : Fin 7 => cardT (kS X e)) := by
    rw [sumFin_congr (fun e => sumFin_congr (fun s => hpair e s))]
    rw [sumFin_congr (fun e => sumFin_add (fun s : Fin 7 => if s = e then 0 else 1)
      (tb (kS X e)))]
    rw [sumFin_add (fun e : Fin 7 => sumFin (fun s : Fin 7 => if s = e then 0 else 1))
      (fun e : Fin 7 => sumFin (tb (kS X e))), off_diag]
    rfl
  have hsplit : sumFin (fun e : Fin 7 => sumFin (fun s : Fin 7 =>
      tb (oT X e) s + tb (oT X s) e)) =
      sumFin (fun e : Fin 7 => cardT (oT X e)) +
        sumFin (fun e : Fin 7 => sumFin (fun s : Fin 7 => tb (oT X s) e)) := by
    rw [← sumFin_add]
    exact sumFin_congr (fun e => sumFin_add _ _)
  have hswap : sumFin (fun e : Fin 7 => sumFin (fun s : Fin 7 => tb (oT X s) e)) =
      sumFin (fun e : Fin 7 => cardT (oT X e)) :=
    sumFin_swap (fun e s => tb (oT X s) e)
  have hhalf : sumFin (fun e : Fin 7 => cardT (oT X e)) =
      2 * sumFin (fun e : Fin 7 => cardT (oT X e) / 2) := by
    rw [← sumFin_mul_left]
    exact sumFin_congr (fun e => by have := hev e; omega)
  have hk := sum_kdeg (X := X)
  omega

end k14

/-- Handshake as an exclusion: no flip84-invariant Conway residual has Q ≥ 1 on all 21 bases,
    no matching edge of K-degree 1 and an even number of kind-2 bases.  With K = ∅ this is
    `Z2Orient.noFullL`; it also excludes K ∈ {C₄, C₆, C₃ + C₃} when Z = ∅.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noEvenHandshake : ¬ ∃ X : Matrix 84 84, FlipConway X ∧
    (∀ c : Fin 21, 1 ≤ Q X (lo c) (hi c)) ∧ (∀ e, cardT (kS X e) ≠ 1) ∧ nK X % 2 = 0 := by
  rintro ⟨X, hC, hQ, hd, he⟩
  have := handshake hC hQ hd
  omega

/-- hZ2 iff no flip84-invariant Conway residual satisfies `VtxLaw` at every anchor.  Every
    residual satisfies it (`vtx_law`), so this records the predicate as an admissible cut; it
    is not a reduction that excludes anything by itself.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_iff_vtx :
    (¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)) ↔
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ ∀ e : Fin 7, VtxLaw X e := by
  rw [noInvolution_iff_noFlipResidual]
  constructor
  · intro h ⟨X, hC, _⟩
    exact h ⟨X, hC⟩
  · intro h ⟨X, hX, hinv⟩
    exact h ⟨X, ⟨hX, hinv⟩, fun e => vtx_law ⟨hX, hinv⟩ e⟩

/-! ## Axiom audit -/

#print axioms card_zero
#print axioms card_or1
#print axioms card_five
#print axioms card_two
#print axioms card_three
#print axioms card_single
#print axioms card_all
#print axioms card_none
#print axioms fib2
#print axioms cardT_congr
#print axioms blockClosed_and
#print axioms allT_closed
#print axioms oT_self
#print axioms oT_true
#print axioms oT_of
#print axioms iT_self
#print axioms iT_true
#print axioms iT_false
#print axioms kS_self
#print axioms kS_true
#print axioms kS_of
#print axioms kS_false
#print axioms zS_self
#print axioms zS_not_out
#print axioms zS_cov
#print axioms cov_of_Q
#print axioms K2_of_tA
#print axioms zS_empty
#print axioms cov_of_zS
#print axioms cz
#print axioms cor1
#print axioms cfive
#print axioms ctwo
#print axioms cthree
#print axioms cone
#print axioms cle6
#print axioms le5_cases
#print axioms le4_cases
#print axioms le2_cases
#print axioms no_cross'
#print axioms orient_closed_on
#print axioms g3_out
#print axioms g3_in
#print axioms p1_out
#print axioms p1_in
#print axioms cl_one
#print axioms cl_three
#print axioms cl_five
#print axioms cl_add
#print axioms drop_closed
#print axioms drop_eq
#print axioms drop_self
#print axioms add_eq
#print axioms add_self
#print axioms kappa_cases
#print axioms orient_k0
#print axioms orient_k1
#print axioms orient_k2
#print axioms p0_k0
#print axioms p0_k1
#print axioms p0_k2
#print axioms p0_src_sink
#print axioms p0_bip
#print axioms lawO
#print axioms vtx_law
#print axioms kS_tb
#print axioms dcount
#print axioms sum_kdeg
#print axioms handshake
#print axioms noEvenHandshake
#print axioms noInvolution_iff_vtx

end Z2OrientParity
end Matrix99
