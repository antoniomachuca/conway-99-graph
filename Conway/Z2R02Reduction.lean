/-
  Conway/Z2R02Reduction.lean

  Choice-free formal derivation of the structural reduction laws used by the Decomp A
  (`R_3(12) + B_K(4) + Z_BK`) meet-in-the-middle search for K-type `r02` (`K = {(0,1), (1,2)}`,
  bases `c ∈ {0, 6}` in `repTab[2]`).

  Everything below is derived directly from `FlipConway X` / `QuotientSystem Q S`;
  no hypothesis restates a conclusion, and this module does NOT claim nonexistence of `r02`
  (which remains PENDING until the full dual-engine exhaustion of all 131,770 canonical
  `R_3(12)` blocks completes).

  Main theorems (all PROVED (choice-free), `#print axioms` at end of file):
  1. `K_share_zero`: if `QuotientSystem Q S` has a kind-2 base `c` (`Q (lo c) (hi c) = 2`) and
     an orbit `x ∉ {lo c, hi c}` shares a line `v` with `lo c`, then
     `Q x (lo c) = 0 ∧ Q x (hi c) = 0 ∧ S x (lo c) = 0 ∧ S x (hi c) = 0`.
  2. `r02_BK_zero_between`: in `r02` (`K = {0, 6}`), `Q a b = 0 ∧ S a b = 0` for all
     `a ∈ {0, 1}` (`(0,1)`) and `b ∈ {12, 13}` (`(1,2)`).
  3. `r02_ZBK_zero`: in `r02`, for every one of the 8 `Z_BK` orbits
     `x ∈ {2, 3, 16, 17, 18, 19, 20, 21}` (`(0,2), (1,4), (1,5), (1,6)`) and every
     `b ∈ {0, 1, 12, 13}` (`B_K`), `Q x b = 0 ∧ S x b = 0`.
  4. `r02_R3_no_twin2`: in `r02`, every base `c` on line `3` (`c ∈ {2, 7, 11, 15, 16, 17}`)
     satisfies `Q (lo c) (hi c) ≤ 1`.
  5. `r02_R3_S1_01` and `r02_R3_S1_12`: for any `FlipConway X` of type `r02`, every orbit
     `w ∈ R_3(12)` disjoint from `(0,1)` satisfies `Q X w 0 + Q X w 1 = 1`, and every
     `w ∈ R_3(12)` disjoint from `(1,2)` satisfies `Q X w 12 + Q X w 13 = 1`
     (via `Z2Q0Deg3.sB_oneK`, the sole `k = 14` input).
  6. `r02_CD08_idempotents`: bundles the four CD08 minimal-idempotent PSD and trace/rank
     identities (`M_sS, M_rS, M_sQ, M_rQ`, ranks `≤ 15, 20, 15, 20`) from `Conway/Z2CD08.lean`.
  7. `r02_relabel_preserves`: matching-preserving relabellings `σ` (in particular every element
     of `H_3 = Stab_{W(B_7)}(line 3, K = {(0,1), (1,2)})`) preserve `FlipConway`.
-/
import Conway.Z2Q0Deg3
import Conway.Z2CD08

namespace Matrix99
namespace Z2R02Reduction
open ConwayOrbit Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2Q0Deg3 Z2CD08
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_split sumFin_elem_le)

/-! ## Definitions for K-type `r02` (`K = {(0,1), (1,2)}`, bases `0` and `6`) -/

/-- An even quotient matrix `Q` has K-type `r02` (`K = {(0,1), (1,2)}`, bases `0` and `6`). -/
def IsR02Q (Q : Fin 42 → Fin 42 → Nat) : Prop :=
  ∀ c : Fin 21, Q (lo c) (hi c) = 2 ↔ c = ⟨0, by decide⟩ ∨ c = ⟨6, by decide⟩

/-- The 4 orbits of `B_K = {(0,1), (1,2)}`. -/
def isBK (b : Fin 42) : Bool :=
  b.val == 0 || b.val == 1 || b.val == 12 || b.val == 13

/-- The 8 orbits of `Z_BK = {(0,2), (1,4), (1,5), (1,6)}` (all have `Q = S = 0` to `B_K`). -/
def isZBK (x : Fin 42) : Bool :=
  x.val == 2 || x.val == 3 || x.val == 16 || x.val == 17 ||
  x.val == 18 || x.val == 19 || x.val == 20 || x.val == 21

/-- The 12 orbits of `R_3(12)` (on line `3`). -/
def isR3 (w : Fin 42) : Bool := E ⟨3, by decide⟩ w == 1

/-- The 6 bases on line `3`: `(0,3), (1,3), (2,3), (3,4), (3,5), (3,6)`. -/
def isR3Base (c : Fin 21) : Bool :=
  c.val == 2 || c.val == 7 || c.val == 11 || c.val == 15 || c.val == 16 || c.val == 17

/-! ## Finite kernel checks on orbit geometry -/

/-- `lo c` and `hi c` lie on the same lines (`E v (lo c) = E v (hi c)`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem E_lo_eq_hi : ∀ (v : Fin 7) (c : Fin 21), E v (lo c) = E v (hi c) := by decide +kernel

/-- `lo c ≠ hi c` for every base `c`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem lo_ne_hi : ∀ c : Fin 21, lo c ≠ hi c := by decide +kernel

/-- Exact `lo`/`hi` coordinates of bases `0` (`(0,1)`) and `6` (`(1,2)`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem bk_coords :
    lo ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧ hi ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
    lo ⟨6, by decide⟩ = ⟨12, by decide⟩ ∧ hi ⟨6, by decide⟩ = ⟨13, by decide⟩ := by decide

/-- Line 1 meets both `(0,1)` and `(1,2)`, and their orbit sets are disjoint.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem bk_share_line1 :
    E ⟨1, by decide⟩ (lo ⟨0, by decide⟩) = 1 ∧
    E ⟨1, by decide⟩ (lo ⟨6, by decide⟩) = 1 ∧
    E ⟨1, by decide⟩ (hi ⟨0, by decide⟩) = 1 ∧
    E ⟨1, by decide⟩ (hi ⟨6, by decide⟩) = 1 := by decide +kernel

/-- Every `x ∈ Z_BK` shares a line with `(0,1)` and a line with `(1,2)`, and lies outside `B_K`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem zbk_shares_both : ∀ x : Fin 42, isZBK x = true →
    isBK x = false ∧
    (∃ v0 : Fin 7, E v0 x = 1 ∧ E v0 (lo ⟨0, by decide⟩) = 1) ∧
    (∃ v6 : Fin 7, E v6 x = 1 ∧ E v6 (lo ⟨6, by decide⟩) = 1) := by decide +kernel

/-- No base on line 3 is base `0` or base `6`. PROVED (choice-free), no axioms. -/
theorem r3base_ne_K : ∀ c : Fin 21, isR3Base c = true →
    c ≠ ⟨0, by decide⟩ ∧ c ≠ ⟨6, by decide⟩ := by decide +kernel

/-- Orbits of `R_3(12)` disjoint from `(0,1)` have `meetB 0 (bs w) = false`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r3_disj_01 : ∀ w : Fin 42,
    (w.val = 22 ∨ w.val = 23 ∨ (30 ≤ w.val ∧ w.val ≤ 35)) →
    isR3 w = true ∧ meetB ⟨0, by decide⟩ (bs w) = false := by decide +kernel

/-- Orbits of `R_3(12)` disjoint from `(1,2)` have `meetB 6 (bs w) = false`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r3_disj_12 : ∀ w : Fin 42,
    (w.val = 4 ∨ w.val = 5 ∨ (30 ≤ w.val ∧ w.val ≤ 35)) →
    isR3 w = true ∧ meetB ⟨6, by decide⟩ (bs w) = false := by decide +kernel

/-! ## Core `QuotientSystem` zero-entries law for `K`-pairs -/

/-- If `Q a b = 2` and `a, b` share line `v`, then every other orbit `x ≠ b` on line `v` has
    `Q a x = 0`. Derived directly from `(Ue)` (`QuotientSystem`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem Q_zero_on_shared_line {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {v : Fin 7} {a b x : Fin 42}
    (hva : E v a = 1) (hvb : E v b = 1) (hvx : E v x = 1)
    (hq : Q a b = 2) (hxb : x ≠ b) : Q a x = 0 := by
  have hUe := h.2.2.2.2.2.1 a v
  rw [hva] at hUe
  have hsp := sumFin_split (fun w => E v w * Q a w) (fun w => w = b)
  have h1 : sumFin (fun w => if w = b then E v w * Q a w else 0) = E v b * Q a b :=
    sumFin_eq_single b (fun w => E v w * Q a w)
  rw [hvb, hq] at h1
  have hle := sumFin_elem_le (fun w => if ¬ w = b then E v w * Q a w else 0) x
  rw [if_pos hxb, hvx] at hle
  omega

/-- From `Q o w = 0`, `QuotientSystem` forces `S o w = 0`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem S_zero_of_Q_zero {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {o w : Fin 42} (hq : Q o w = 0) : S o w = 0 := by
  have hl := h.2.2.2.2.2.2.2.2.2.2 o w
  cases hdec : decide (S o w = 0) with
  | true => exact of_decide_eq_true hdec
  | false =>
    exfalso
    have hne : S o w ≠ 0 := of_decide_eq_false hdec
    have hq1 : Q o w = 1 := hl.mpr hne
    omega

/-- Any orbit `x ∉ {lo c, hi c}` sharing a line `v` with a kind-2 base `c` satisfies
    `Q x (lo c) = 0 ∧ Q x (hi c) = 0 ∧ S x (lo c) = 0 ∧ S x (hi c) = 0`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem K_share_zero {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {c : Fin 21} {v : Fin 7} {x : Fin 42}
    (hk : Q (lo c) (hi c) = 2) (hvc : E v (lo c) = 1) (hvx : E v x = 1)
    (hx1 : x ≠ lo c) (hx2 : x ≠ hi c) :
    Q x (lo c) = 0 ∧ Q x (hi c) = 0 ∧ S x (lo c) = 0 ∧ S x (hi c) = 0 := by
  have hvhi : E v (hi c) = 1 := by rw [← E_lo_eq_hi v c]; exact hvc
  have hsymQ := h.2.2.1
  have hlo : Q (lo c) x = 0 := Q_zero_on_shared_line h hvc hvhi hvx hk hx2
  have hk' : Q (hi c) (lo c) = 2 := by rw [hsymQ]; exact hk
  have hhi : Q (hi c) x = 0 := Q_zero_on_shared_line h hvhi hvc hvx hk' hx1
  have qxlo : Q x (lo c) = 0 := by rw [hsymQ]; exact hlo
  have qxhi : Q x (hi c) = 0 := by rw [hsymQ]; exact hhi
  exact ⟨qxlo, qxhi, S_zero_of_Q_zero h qxlo, S_zero_of_Q_zero h qxhi⟩

/-! ## `r02` structural theorems for Decomp A (`R_3(12) + B_K(4) + Z_BK`) -/

/-- In `r02`, `B_K` orbits `(0,1)` and `(1,2)` have `Q = 0` and `S = 0` between them.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r02_BK_zero_between {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (hr : IsR02Q Q) :
    (Q ⟨0, by decide⟩ ⟨12, by decide⟩ = 0 ∧ S ⟨0, by decide⟩ ⟨12, by decide⟩ = 0) ∧
    (Q ⟨0, by decide⟩ ⟨13, by decide⟩ = 0 ∧ S ⟨0, by decide⟩ ⟨13, by decide⟩ = 0) ∧
    (Q ⟨1, by decide⟩ ⟨12, by decide⟩ = 0 ∧ S ⟨1, by decide⟩ ⟨12, by decide⟩ = 0) ∧
    (Q ⟨1, by decide⟩ ⟨13, by decide⟩ = 0 ∧ S ⟨1, by decide⟩ ⟨13, by decide⟩ = 0) := by
  have hk6 : Q (lo ⟨6, by decide⟩) (hi ⟨6, by decide⟩) = 2 := (hr ⟨6, by decide⟩).mpr (Or.inr rfl)
  obtain ⟨h0, h6, h0', _⟩ := bk_share_line1
  obtain ⟨c0l, c0h, c6l, c6h⟩ := bk_coords
  have a0 := K_share_zero h (c := ⟨6, by decide⟩) (v := ⟨1, by decide⟩)
    (x := ⟨0, by decide⟩) hk6 h6 (by rw [← c0l]; exact h0) (by rw [c6l]; decide) (by rw [c6h]; decide)
  have a1 := K_share_zero h (c := ⟨6, by decide⟩) (v := ⟨1, by decide⟩)
    (x := ⟨1, by decide⟩) hk6 h6 (by rw [← c0h]; exact h0') (by rw [c6l]; decide) (by rw [c6h]; decide)
  rw [c6l, c6h] at a0 a1
  exact ⟨⟨a0.1, a0.2.2.1⟩, ⟨a0.2.1, a0.2.2.2⟩, ⟨a1.1, a1.2.2.1⟩, ⟨a1.2.1, a1.2.2.2⟩⟩

/-- In `r02`, ALL 8 `Z_BK` orbits (`(0,2), (1,4), (1,5), (1,6)`) have `Q x b = 0 ∧ S x b = 0`
    for ALL 4 `B_K` orbits `b ∈ {0, 1, 12, 13}`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r02_ZBK_zero {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (hr : IsR02Q Q) (x b : Fin 42)
    (hx : isZBK x = true) (hb : isBK b = true) :
    Q x b = 0 ∧ S x b = 0 := by
  obtain ⟨hnBK, ⟨v0, hv0x, hv0c⟩, ⟨v6, hv6x, hv6c⟩⟩ := zbk_shares_both x hx
  have hk0 : Q (lo ⟨0, by decide⟩) (hi ⟨0, by decide⟩) = 2 := (hr ⟨0, by decide⟩).mpr (Or.inl rfl)
  have hk6 : Q (lo ⟨6, by decide⟩) (hi ⟨6, by decide⟩) = 2 := (hr ⟨6, by decide⟩).mpr (Or.inr rfl)
  obtain ⟨c0l, c0h, c6l, c6h⟩ := bk_coords
  have hxne0 : x ≠ ⟨0, by decide⟩ := fun e => by rw [e] at hnBK; exact absurd hnBK (by decide)
  have hxne1 : x ≠ ⟨1, by decide⟩ := fun e => by rw [e] at hnBK; exact absurd hnBK (by decide)
  have hxne12 : x ≠ ⟨12, by decide⟩ := fun e => by rw [e] at hnBK; exact absurd hnBK (by decide)
  have hxne13 : x ≠ ⟨13, by decide⟩ := fun e => by rw [e] at hnBK; exact absurd hnBK (by decide)
  have z0 := K_share_zero h hk0 hv0c hv0x (by rw [c0l]; exact hxne0) (by rw [c0h]; exact hxne1)
  have z6 := K_share_zero h hk6 hv6c hv6x (by rw [c6l]; exact hxne12) (by rw [c6h]; exact hxne13)
  rw [c0l, c0h] at z0
  rw [c6l, c6h] at z6
  have hb_cases : b = ⟨0, by decide⟩ ∨ b = ⟨1, by decide⟩ ∨ b = ⟨12, by decide⟩ ∨ b = ⟨13, by decide⟩ := by
    revert hb; revert b; decide +kernel
  rcases hb_cases with rfl | rfl | rfl | rfl
  · exact ⟨z0.1, z0.2.2.1⟩
  · exact ⟨z0.2.1, z0.2.2.2⟩
  · exact ⟨z6.1, z6.2.2.1⟩
  · exact ⟨z6.2.1, z6.2.2.2⟩

/-- In `r02`, no base on line `3` is a `K`-base (`Q (lo c) (hi c) ≤ 1`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r02_R3_no_twin2 {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (hr : IsR02Q Q) (c : Fin 21) (hc : isR3Base c = true) :
    Q (lo c) (hi c) ≤ 1 := by
  have hle := h.1 (lo c) (hi c)
  obtain ⟨hne0, hne6⟩ := r3base_ne_K c hc
  have hne2 : Q (lo c) (hi c) ≠ 2 := fun h2 => by
    rcases (hr c).mp h2 with e | e
    · exact hne0 e
    · exact hne6 e
  omega

/-- `S1` on `R_3(12)` for `(0,1)` (the sole `k = 14` input, via `Z2Q0Deg3.sB_oneK`):
    every orbit `w ∈ R_3(12)` disjoint from `(0,1)` satisfies `Q X w 0 + Q X w 1 = 1`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r02_R3_S1_01 {X : Matrix 84 84} (hC : FlipConway X) (hk0 : K2 X ⟨0, by decide⟩)
    (w : Fin 42) (hw : w.val = 22 ∨ w.val = 23 ∨ (30 ≤ w.val ∧ w.val ≤ 35)) :
    Z2Quotient.Q X w ⟨0, by decide⟩ + Z2Quotient.Q X w ⟨1, by decide⟩ = 1 := by
  have hd := (r3_disj_01 w hw).2
  have hs := sB_oneK hC hk0 hd
  unfold sB at hs
  obtain ⟨c0l, c0h, _, _⟩ := bk_coords
  rw [c0l, c0h] at hs
  exact hs

/-- `S1` on `R_3(12)` for `(1,2)` (via `Z2Q0Deg3.sB_oneK`):
    every orbit `w ∈ R_3(12)` disjoint from `(1,2)` satisfies `Q X w 12 + Q X w 13 = 1`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r02_R3_S1_12 {X : Matrix 84 84} (hC : FlipConway X) (hk6 : K2 X ⟨6, by decide⟩)
    (w : Fin 42) (hw : w.val = 4 ∨ w.val = 5 ∨ (30 ≤ w.val ∧ w.val ≤ 35)) :
    Z2Quotient.Q X w ⟨12, by decide⟩ + Z2Quotient.Q X w ⟨13, by decide⟩ = 1 := by
  have hd := (r3_disj_12 w hw).2
  have hs := sB_oneK hC hk6 hd
  unfold sB at hs
  obtain ⟨_, _, c6l, c6h⟩ := bk_coords
  rw [c6l, c6h] at hs
  exact hs

/-- Bundle of the four CD08 minimal-idempotent identities (`Z2CD08`) on any `QuotientSystem Q S`:
    `MsS² = 28 MsS` (`tr = 28·15`), `MrS² = 21 MrS` (`tr = 21·20`),
    `MsQ² = 14 MsQ` (`tr = 14·15`), `MrQ² = 105 MrQ` (`tr = 105·20`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r02_CD08_idempotents {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) :
    (Idem (MsS S) 28 ∧ sumI (fun o => MsS S o o) = 28 * ((15 : Nat) : Int)) ∧
    (Idem (MrS S) 21 ∧ sumI (fun o => MrS S o o) = 21 * ((20 : Nat) : Int)) ∧
    (Idem (MsQ Q) 14 ∧ sumI (fun o => MsQ Q o o) = 14 * ((15 : Nat) : Int)) ∧
    (Idem (MrQ Q) 105 ∧ sumI (fun o => MrQ Q o o) = 105 * ((20 : Nat) : Int)) :=
  ⟨⟨idem_sS h, tr_sS h⟩, ⟨idem_rS h, tr_rS h⟩,
   ⟨idem_sQ h, tr_sQ h⟩, ⟨idem_rQ h, tr_rQ h⟩⟩

/-- Matching-preserving relabellings preserve `FlipConway X` (basis of `H_3` orbit folding).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r02_relabel_preserves {σ σ_inv : Fin 14 → Fin 14}
    (hl : ∀ a, σ_inv (σ a) = a) (hr : ∀ a, σ (σ_inv a) = a)
    (htw : ∀ a, σ (tw14 a) = tw14 (σ a)) {X : Matrix 84 84} (hC : FlipConway X) :
    FlipConway (pullX X (rhoP σ)) :=
  Z2Block.relabel σ
    (fun a b e => by have := congrArg σ_inv e; rw [hl, hl] at this; exact this)
    (fun b => ⟨σ_inv b, hr b⟩)
    htw X hC.1 hC.2

/-! ## Signed quotient action of `W(B_7)` / `H_3` on `(Q, S)` and `mod P` soundness bridge -/

/-- Orbit image under a matching-preserving relabelling `π : Fin 14 → Fin 14`. -/
def actOrb (π : Fin 14 → Fin 14) (o : Fin 42) : Fin 42 := orb (rhoP π (rep o))

/-- Sign `±1` of `rhoP π (rep o)` relative to `rep (actOrb π o)`. -/
def actSgn (π : Fin 14 → Fin 14) (o : Fin 42) : Int :=
  if rhoP π (rep o) = rep (actOrb π o) then 1 else -1

/-- `flip84` has no fixed points. PROVED (choice-free), axioms `[propext]`. -/
theorem flip84_ne_self : ∀ y : Fin 84, flip84 y ≠ y := by decide +kernel

/-- `rhoP π (rep o)` is either `rep (actOrb π o)` or `flip84 (rep (actOrb π o))`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem rhoP_rep_cases (π : Fin 14 → Fin 14) (o : Fin 42) :
    rhoP π (rep o) = rep (actOrb π o) ∨ rhoP π (rep o) = flip84 (rep (actOrb π o)) := by
  unfold actOrb
  rcases rep_orb (rhoP π (rep o)) with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, flip84_invol])

/-- Exact even-quotient transformation under any matching-preserving relabelling `π`:
    `Q (pullX X (rhoP π)) o₁ o₂ = Q X (actOrb π o₁) (actOrb π o₂)`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem Q_pullX {π : Fin 14 → Fin 14}
    (hinj : Function.Injective π) (htw : ∀ a, π (tw14 a) = tw14 (π a))
    {X : Matrix 84 84} (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (o₁ o₂ : Fin 42) :
    Z2Quotient.Q (pullX X (rhoP π)) o₁ o₂ = Z2Quotient.Q X (actOrb π o₁) (actOrb π o₂) := by
  unfold Z2Quotient.Q pullX
  rw [rho_flip π hinj htw]
  have e_fl : ∀ a b, X (flip84 a) b = X a (flip84 b) := fun a b => by
    rw [← hinv a (flip84 b), flip84_invol]
  rcases rhoP_rep_cases π o₁ with h1 | h1 <;> rcases rhoP_rep_cases π o₂ with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2, flip84_invol, Nat.add_comm]
  · rw [h1, h2, e_fl, hinv, Nat.add_comm]
  · rw [h1, h2, flip84_invol, hinv, e_fl]

/-- Exact signed-quotient transformation under any matching-preserving relabelling `π`:
    `Sg (pullX X (rhoP π)) o₁ o₂ = actSgn π o₁ * actSgn π o₂ * Sg X (actOrb π o₁) (actOrb π o₂)`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem Sg_pullX {π : Fin 14 → Fin 14}
    (hinj : Function.Injective π) (htw : ∀ a, π (tw14 a) = tw14 (π a))
    {X : Matrix 84 84} (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (o₁ o₂ : Fin 42) :
    Z2Quotient.Sg (pullX X (rhoP π)) o₁ o₂ =
      actSgn π o₁ * actSgn π o₂ * Z2Quotient.Sg X (actOrb π o₁) (actOrb π o₂) := by
  unfold Z2Quotient.Sg pullX actSgn
  rw [rho_flip π hinj htw]
  have e_fl : ∀ a b, X (flip84 a) b = X a (flip84 b) := fun a b => by
    rw [← hinv a (flip84 b), flip84_invol]
  rcases rhoP_rep_cases π o₁ with h1 | h1 <;> rcases rhoP_rep_cases π o₂ with h2 | h2
  · rw [h1, h2, if_pos rfl, if_pos rfl]; omega
  · rw [h1, h2, flip84_invol, if_pos rfl, if_neg (flip84_ne_self _)]; omega
  · rw [h1, h2, if_neg (flip84_ne_self _), if_pos rfl, e_fl, hinv]; omega
  · rw [h1, h2, flip84_invol, if_neg (flip84_ne_self _), if_neg (flip84_ne_self _), hinv, e_fl]; omega

/-- Any matching-preserving relabelling `π` stabilizing line `v` (mapping `{pt0 v, pt1 v}` to itself)
    preserves line-`v` incidence (`E v (actOrb π o) = E v o`), in particular `R_3(12)` for `v = 3`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem E_actOrb_of_fixLine {π : Fin 14 → Fin 14}
    (hinj : Function.Injective π) (htw : ∀ a, π (tw14 a) = tw14 (π a)) (v : Fin 7)
    (hfix : (π (pt0 v) = pt0 v ∧ π (pt1 v) = pt1 v) ∨ (π (pt0 v) = pt1 v ∧ π (pt1 v) = pt0 v))
    (o : Fin 42) : E v (actOrb π o) = E v o := by
  have hEv : Ev v (rep (actOrb π o)) = Ev v (rhoP π (rep o)) := by
    rcases rhoP_rep_cases π o with h | h
    · rw [h]
    · rw [h, Ev_flip]
  change Ev v (rep (actOrb π o)) = Ev v (rep o)
  rw [hEv, Ev_B, Ev_B]
  have b0 := B_rho π hinj htw (pt0 v) (rep o)
  have b1 := B_rho π hinj htw (pt1 v) (rep o)
  rcases hfix with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0] at b0; rw [h1] at b1; omega
  · rw [h0] at b0; rw [h1] at b1; omega

/-- Ring-homomorphism soundness bridge for `mod P` rank-16 refutation in Engine A:
    any integer determinant `d` with `d % p ≠ 0` is nonzero in `ℤ`.
    PROVED (choice-free), no axioms. -/
theorem modP_nonzero_ne_zero (d : Int) (p : Nat) (h : d % (p : Int) ≠ 0) : d ≠ 0 :=
  fun h0 => h (by rw [h0]; exact Int.zero_emod _)

end Z2R02Reduction
end Matrix99

#print axioms Matrix99.Z2R02Reduction.E_lo_eq_hi
#print axioms Matrix99.Z2R02Reduction.lo_ne_hi
#print axioms Matrix99.Z2R02Reduction.bk_coords
#print axioms Matrix99.Z2R02Reduction.bk_share_line1
#print axioms Matrix99.Z2R02Reduction.zbk_shares_both
#print axioms Matrix99.Z2R02Reduction.r3base_ne_K
#print axioms Matrix99.Z2R02Reduction.r3_disj_01
#print axioms Matrix99.Z2R02Reduction.r3_disj_12
#print axioms Matrix99.Z2R02Reduction.Q_zero_on_shared_line
#print axioms Matrix99.Z2R02Reduction.S_zero_of_Q_zero
#print axioms Matrix99.Z2R02Reduction.K_share_zero
#print axioms Matrix99.Z2R02Reduction.r02_BK_zero_between
#print axioms Matrix99.Z2R02Reduction.r02_ZBK_zero
#print axioms Matrix99.Z2R02Reduction.r02_R3_no_twin2
#print axioms Matrix99.Z2R02Reduction.r02_R3_S1_01
#print axioms Matrix99.Z2R02Reduction.r02_R3_S1_12
#print axioms Matrix99.Z2R02Reduction.r02_CD08_idempotents
#print axioms Matrix99.Z2R02Reduction.r02_relabel_preserves
#print axioms Matrix99.Z2R02Reduction.flip84_ne_self
#print axioms Matrix99.Z2R02Reduction.rhoP_rep_cases
#print axioms Matrix99.Z2R02Reduction.Q_pullX
#print axioms Matrix99.Z2R02Reduction.Sg_pullX
#print axioms Matrix99.Z2R02Reduction.E_actOrb_of_fixLine
#print axioms Matrix99.Z2R02Reduction.modP_nonzero_ne_zero
