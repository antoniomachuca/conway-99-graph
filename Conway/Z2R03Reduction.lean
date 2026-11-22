/-
  Conway/Z2R03Reduction.lean

  Choice-free formal derivation of the structural reduction laws used by the Decomp A
  (`R_4(12) + B_K(4) + Z_BK`) meet-in-the-middle search for K-type `r03` (`K = {(0,1), (2,3)}`,
  bases `c ∈ {0, 11}` in `repTab[3]`).

  Everything below is derived directly from `FlipConway X` / `QuotientSystem Q S`;
  no hypothesis restates a conclusion, and this module does NOT assert nonexistence of `r03`.

  Main theorems (all PROVED (choice-free), `#print axioms` at end of file):
  1. `K_share_zero`: if `QuotientSystem Q S` has a kind-2 base `c` (`Q (lo c) (hi c) = 2`) and
     an orbit `x ∉ {lo c, hi c}` shares a line `v` with `lo c`, then
     `Q x (lo c) = 0 ∧ Q x (hi c) = 0 ∧ S x (lo c) = 0 ∧ S x (hi c) = 0`.
  2. `r03_BK_S1` & `r03_BK_perm_cases`: in `r03` (`K = {0, 11}`), `S1` (`Z2Q0Deg3.sB_oneK`) forces
     the 2×2 block `Q[(0,1), (2,3)]` to be either `I_2` (`Q 0 22 = Q 1 23 = 1, Q 0 23 = Q 1 22 = 0`)
     or `swap_2` (`Q 0 23 = Q 1 22 = 1, Q 0 22 = Q 1 23 = 0`), with `S ∈ {±1}` on the two `1`s and
     `S = 0` on the two `0`s (exact 8 signed permutation blocks).
  3. `r03_unmatched_zero`: for any unmatched pair `(a, b)` of `Q[(0,1), (2,3)]` (`Q a b = 0`,
     `Q a' b = 1`, `Q a b' = 1`), `(U)` is already saturated inside `B_K` (`2·1 + 1·2 = 4`), so
     `Q a w * Q b w = 0` for EVERY orbit `w ∉ {a', b'}` (in particular all `w ∈ R_4(12)`).
  4. `r03_ZBK_zero`: in `r03`, for every one of the 8 `Z_BK` orbits
     `x ∈ {2, 3, 4, 5, 12, 13, 14, 15}` (`(0,2), (0,3), (1,2), (1,3)`) and every
     `b ∈ {0, 1, 22, 23}` (`B_K`), `Q x b = 0 ∧ S x b = 0`.
  5. `r03_R4_no_twin2`: in `r03`, every base `c` on line `4` (`c ∈ {3, 8, 12, 15, 18, 19}`)
     satisfies `Q (lo c) (hi c) ≤ 1`.
  6. `r03_R4_S1_01` and `r03_R4_S1_23`: `S1` sum-to-1 law on `R_4(12)` disjoint from `(0,1)`
     and `(2,3)` (via `Z2Q0Deg3.sB_oneK`).
  7. `r03_CD08_idempotents`: bundles the four CD08 minimal-idempotent PSD and trace/rank
     identities (`M_sS, M_rS, M_sQ, M_rQ`, ranks `≤ 15, 20, 15, 20`) from `Conway/Z2CD08.lean`.
  8. `r03_relabel_preserves`, `Q_pullX`, `Sg_pullX`, `E_actOrb_of_fixLine`, `modP_nonzero_ne_zero`.
-/
import Conway.Z2Q0Deg3
import Conway.Z2CD08

namespace Matrix99
namespace Z2R03Reduction
open ConwayOrbit Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2Q0Deg3 Z2CD08
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_split sumFin_elem_le)

/-! ## Definitions for K-type `r03` (`K = {(0,1), (2,3)}`, bases `0` and `11`) -/

/-- An even quotient matrix `Q` has K-type `r03` (`K = {(0,1), (2,3)}`, bases `0` and `11`). -/
def IsR03Q (Q : Fin 42 → Fin 42 → Nat) : Prop :=
  ∀ c : Fin 21, Q (lo c) (hi c) = 2 ↔ c = ⟨0, by decide⟩ ∨ c = ⟨11, by decide⟩

/-- The 4 orbits of `B_K = {(0,1), (2,3)}`. -/
def isBK (b : Fin 42) : Bool :=
  b.val == 0 || b.val == 1 || b.val == 22 || b.val == 23

/-- The 8 orbits of `Z_BK = {(0,2), (0,3), (1,2), (1,3)}` (all have `Q = S = 0` to `B_K`). -/
def isZBK (x : Fin 42) : Bool :=
  x.val == 2 || x.val == 3 || x.val == 4 || x.val == 5 ||
  x.val == 12 || x.val == 13 || x.val == 14 || x.val == 15

/-- The 12 orbits of `R_4(12)` (on line `4`). -/
def isR4 (w : Fin 42) : Bool := E ⟨4, by decide⟩ w == 1

/-- The 6 bases on line `4`: `(0,4), (1,4), (2,4), (3,4), (4,5), (4,6)`. -/
def isR4Base (c : Fin 21) : Bool :=
  c.val == 3 || c.val == 8 || c.val == 12 || c.val == 15 || c.val == 18 || c.val == 19

/-! ## Finite kernel checks on orbit geometry -/

/-- `lo c` and `hi c` lie on the same lines (`E v (lo c) = E v (hi c)`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem E_lo_eq_hi : ∀ (v : Fin 7) (c : Fin 21), E v (lo c) = E v (hi c) := by decide +kernel

/-- `lo c ≠ hi c` for every base `c`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem lo_ne_hi : ∀ c : Fin 21, lo c ≠ hi c := by decide +kernel

/-- Exact `lo`/`hi` coordinates of bases `0` (`(0,1)`) and `11` (`(2,3)`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem bk_coords :
    lo ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧ hi ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
    lo ⟨11, by decide⟩ = ⟨22, by decide⟩ ∧ hi ⟨11, by decide⟩ = ⟨23, by decide⟩ := by decide

/-- Bases `0` (`(0,1)`) and `11` (`(2,3)`) are disjoint (`meetB = false`, `Mq = 0`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem bk_disjoint :
    meetB ⟨0, by decide⟩ (bs ⟨22, by decide⟩) = false ∧
    meetB ⟨0, by decide⟩ (bs ⟨23, by decide⟩) = false ∧
    meetB ⟨11, by decide⟩ (bs ⟨0, by decide⟩) = false ∧
    meetB ⟨11, by decide⟩ (bs ⟨1, by decide⟩) = false ∧
    Mq ⟨0, by decide⟩ ⟨22, by decide⟩ = 0 ∧ Mq ⟨0, by decide⟩ ⟨23, by decide⟩ = 0 ∧
    Mq ⟨1, by decide⟩ ⟨22, by decide⟩ = 0 ∧ Mq ⟨1, by decide⟩ ⟨23, by decide⟩ = 0 := by
  decide +kernel

/-- Every `x ∈ Z_BK` shares a line with `(0,1)` and a line with `(2,3)`, and lies outside `B_K`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem zbk_shares_both : ∀ x : Fin 42, isZBK x = true →
    isBK x = false ∧
    (∃ v0 : Fin 7, E v0 x = 1 ∧ E v0 (lo ⟨0, by decide⟩) = 1) ∧
    (∃ v11 : Fin 7, E v11 x = 1 ∧ E v11 (lo ⟨11, by decide⟩) = 1) := by decide +kernel

/-- No base on line `4` is base `0` or base `11`. PROVED (choice-free), no axioms. -/
theorem r4base_ne_K : ∀ c : Fin 21, isR4Base c = true →
    c ≠ ⟨0, by decide⟩ ∧ c ≠ ⟨11, by decide⟩ := by decide +kernel

/-- Orbits of `R_4(12)` disjoint from `(0,1)` have `meetB 0 (bs w) = false`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r4_disj_01 : ∀ w : Fin 42,
    (w.val = 24 ∨ w.val = 25 ∨ w.val = 30 ∨ w.val = 31 ∨ (36 ≤ w.val ∧ w.val ≤ 39)) →
    isR4 w = true ∧ meetB ⟨0, by decide⟩ (bs w) = false := by decide +kernel

/-- Orbits of `R_4(12)` disjoint from `(2,3)` have `meetB 11 (bs w) = false`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r4_disj_23 : ∀ w : Fin 42,
    (w.val = 6 ∨ w.val = 7 ∨ w.val = 16 ∨ w.val = 17 ∨ (36 ≤ w.val ∧ w.val ≤ 39)) →
    isR4 w = true ∧ meetB ⟨11, by decide⟩ (bs w) = false := by decide +kernel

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

/-- From `Q o w = 1`, `QuotientSystem` forces `S o w = 1 ∨ S o w = -1`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem S_pm1_of_Q_one {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {o w : Fin 42} (hq : Q o w = 1) : S o w = 1 ∨ S o w = -1 := by
  have hne : S o w ≠ 0 := (h.2.2.2.2.2.2.2.2.2.2 o w).mp hq
  have hrg := h.2.2.2.2.2.2.1 o w
  rcases hrg with hs | hs | hs
  · exact Or.inr hs
  · exact absurd hs hne
  · exact Or.inl hs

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

/-! ## `r03` structural theorems: 8 signed permutation `B_K` blocks & unmatched-pair saturation -/

/-- `S1` between the two disjoint `K`-bases `(0,1)` and `(2,3)`: every row and column of the
    2×2 block `Q[(0,1), (2,3)]` sums to 1.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r03_BK_S1 {X : Matrix 84 84} (hC : FlipConway X)
    (hk0 : K2 X ⟨0, by decide⟩) (hk11 : K2 X ⟨11, by decide⟩) :
    Z2Quotient.Q X ⟨0, by decide⟩ ⟨22, by decide⟩ + Z2Quotient.Q X ⟨0, by decide⟩ ⟨23, by decide⟩ = 1 ∧
    Z2Quotient.Q X ⟨1, by decide⟩ ⟨22, by decide⟩ + Z2Quotient.Q X ⟨1, by decide⟩ ⟨23, by decide⟩ = 1 ∧
    Z2Quotient.Q X ⟨22, by decide⟩ ⟨0, by decide⟩ + Z2Quotient.Q X ⟨22, by decide⟩ ⟨1, by decide⟩ = 1 ∧
    Z2Quotient.Q X ⟨23, by decide⟩ ⟨0, by decide⟩ + Z2Quotient.Q X ⟨23, by decide⟩ ⟨1, by decide⟩ = 1 := by
  obtain ⟨d0_22, d0_23, d11_0, d11_1, _, _, _, _⟩ := bk_disjoint
  obtain ⟨c0l, c0h, c11l, c11h⟩ := bk_coords
  have s0 := sB_oneK hC hk11 d11_0
  have s1 := sB_oneK hC hk11 d11_1
  have s22 := sB_oneK hC hk0 d0_22
  have s23 := sB_oneK hC hk0 d0_23
  unfold sB at s0 s1 s22 s23
  rw [c11l, c11h] at s0 s1
  rw [c0l, c0h] at s22 s23
  exact ⟨s0, s1, s22, s23⟩

/-- The 2×2 block `(Q, S)[(0,1), (2,3)]` is one of the 8 signed permutation matrices:
    either `I_2` (`Q 0 22 = Q 1 23 = 1, Q 0 23 = Q 1 22 = 0`, `S 0 22, S 1 23 ∈ {±1}`, `S 0 23 = S 1 22 = 0`)
    or `swap_2` (`Q 0 23 = Q 1 22 = 1, Q 0 22 = Q 1 23 = 0`, `S 0 23, S 1 22 ∈ {±1}`, `S 0 22 = S 1 23 = 0`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r03_BK_perm_cases {X : Matrix 84 84} (hC : FlipConway X)
    (hk0 : K2 X ⟨0, by decide⟩) (hk11 : K2 X ⟨11, by decide⟩) :
    let Q := Z2Quotient.Q X
    let S := Z2Quotient.Sg X
    (Q ⟨0, by decide⟩ ⟨22, by decide⟩ = 1 ∧ Q ⟨0, by decide⟩ ⟨23, by decide⟩ = 0 ∧
     Q ⟨1, by decide⟩ ⟨22, by decide⟩ = 0 ∧ Q ⟨1, by decide⟩ ⟨23, by decide⟩ = 1 ∧
     (S ⟨0, by decide⟩ ⟨22, by decide⟩ = 1 ∨ S ⟨0, by decide⟩ ⟨22, by decide⟩ = -1) ∧
     (S ⟨1, by decide⟩ ⟨23, by decide⟩ = 1 ∨ S ⟨1, by decide⟩ ⟨23, by decide⟩ = -1) ∧
     S ⟨0, by decide⟩ ⟨23, by decide⟩ = 0 ∧ S ⟨1, by decide⟩ ⟨22, by decide⟩ = 0) ∨
    (Q ⟨0, by decide⟩ ⟨22, by decide⟩ = 0 ∧ Q ⟨0, by decide⟩ ⟨23, by decide⟩ = 1 ∧
     Q ⟨1, by decide⟩ ⟨22, by decide⟩ = 1 ∧ Q ⟨1, by decide⟩ ⟨23, by decide⟩ = 0 ∧
     (S ⟨0, by decide⟩ ⟨23, by decide⟩ = 1 ∨ S ⟨0, by decide⟩ ⟨23, by decide⟩ = -1) ∧
     (S ⟨1, by decide⟩ ⟨22, by decide⟩ = 1 ∨ S ⟨1, by decide⟩ ⟨22, by decide⟩ = -1) ∧
     S ⟨0, by decide⟩ ⟨22, by decide⟩ = 0 ∧ S ⟨1, by decide⟩ ⟨23, by decide⟩ = 0) := by
  have hsys : QuotientSystem (Z2Quotient.Q X) (Z2Quotient.Sg X) := quotient_forward hC.1 hC.2
  have hsym := hsys.2.2.1
  obtain ⟨r0, r1, c22, c23⟩ := r03_BK_S1 hC hk0 hk11
  rw [hsym ⟨22, by decide⟩ ⟨0, by decide⟩, hsym ⟨22, by decide⟩ ⟨1, by decide⟩] at c22
  rw [hsym ⟨23, by decide⟩ ⟨0, by decide⟩, hsym ⟨23, by decide⟩ ⟨1, by decide⟩] at c23
  have h022 : Z2Quotient.Q X ⟨0, by decide⟩ ⟨22, by decide⟩ = 0 ∨
      Z2Quotient.Q X ⟨0, by decide⟩ ⟨22, by decide⟩ = 1 := by omega
  rcases h022 with h0 | h1
  · right
    have q023 : Z2Quotient.Q X ⟨0, by decide⟩ ⟨23, by decide⟩ = 1 := by omega
    have q122 : Z2Quotient.Q X ⟨1, by decide⟩ ⟨22, by decide⟩ = 1 := by omega
    have q123 : Z2Quotient.Q X ⟨1, by decide⟩ ⟨23, by decide⟩ = 0 := by omega
    exact ⟨h0, q023, q122, q123,
      S_pm1_of_Q_one hsys q023, S_pm1_of_Q_one hsys q122,
      S_zero_of_Q_zero hsys h0, S_zero_of_Q_zero hsys q123⟩
  · left
    have q023 : Z2Quotient.Q X ⟨0, by decide⟩ ⟨23, by decide⟩ = 0 := by omega
    have q122 : Z2Quotient.Q X ⟨1, by decide⟩ ⟨22, by decide⟩ = 0 := by omega
    have q123 : Z2Quotient.Q X ⟨1, by decide⟩ ⟨23, by decide⟩ = 1 := by omega
    exact ⟨h1, q023, q122, q123,
      S_pm1_of_Q_one hsys h1, S_pm1_of_Q_one hsys q123,
      S_zero_of_Q_zero hsys q023, S_zero_of_Q_zero hsys q122⟩

/-- Unmatched-pair `(U)` saturation law (the key `r03` pruning identity):
    If `a, a'` form a `K`-pair (`Q a a' = 2`), `b, b'` form a disjoint `K`-pair (`Q b b' = 2`,
    `Mq a b = 0`), `a ≠ b`, `a' ≠ b'`, and `(a, b)` is an unmatched cross-pair (`Q a b = 0`,
    `Q a' b = 1`, `Q a b' = 1`), then the two `B_K` intermediates `a'` and `b'` already saturate
    `(U)` (`2·1 + 1·2 = 4`), forcing `Q a w * Q b w = 0` for EVERY orbit `w ∉ {a', b'}`!
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r03_unmatched_zero {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) {a a' b b' w : Fin 42}
    (hab : a ≠ b) (ha'b' : a' ≠ b') (hMq : Mq a b = 0)
    (hqa : Q a a' = 2) (hqb : Q b' b = 2)
    (hqab : Q a b = 0) (hqa'b : Q a' b = 1) (hqab' : Q a b' = 1)
    (hwa' : w ≠ a') (hwb' : w ≠ b') :
    Q a w * Q b w = 0 := by
  have hsym := h.2.2.1
  have hU := h.2.2.2.2.1 a b
  rw [if_neg hab, hqab, hMq] at hU
  -- Split out w = a'
  have hsp1 := sumFin_split (fun x => Q a x * Q x b) (fun x => x = a')
  have ht1 : sumFin (fun x => if x = a' then Q a x * Q x b else 0) = Q a a' * Q a' b :=
    sumFin_eq_single a' (fun x => Q a x * Q x b)
  rw [hqa, hqa'b] at ht1
  -- Split out w = b' from the remaining sum
  have hsp2 := sumFin_split (fun x => if ¬ x = a' then Q a x * Q x b else 0) (fun x => x = b')
  have ht2 : sumFin (fun x => if x = b' then (if ¬ x = a' then Q a x * Q x b else 0) else 0) =
      (if ¬ b' = a' then Q a b' * Q b' b else 0) :=
    sumFin_eq_single b' (fun x => if ¬ x = a' then Q a x * Q x b else 0)
  rw [if_pos ha'b'.symm, hqab', hqb] at ht2
  have hle := sumFin_elem_le
    (fun x => if ¬ x = b' then (if ¬ x = a' then Q a x * Q x b else 0) else 0) w
  rw [if_pos hwb', if_pos hwa', hsym w b] at hle
  omega

/-- In `r03`, ALL 8 `Z_BK` orbits (`(0,2), (0,3), (1,2), (1,3)`) have `Q x b = 0 ∧ S x b = 0`
    for ALL 4 `B_K` orbits `b ∈ {0, 1, 22, 23}`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r03_ZBK_zero {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (hr : IsR03Q Q) (x b : Fin 42)
    (hx : isZBK x = true) (hb : isBK b = true) :
    Q x b = 0 ∧ S x b = 0 := by
  obtain ⟨hnBK, ⟨v0, hv0x, hv0c⟩, ⟨v11, hv11x, hv11c⟩⟩ := zbk_shares_both x hx
  have hk0 : Q (lo ⟨0, by decide⟩) (hi ⟨0, by decide⟩) = 2 := (hr ⟨0, by decide⟩).mpr (Or.inl rfl)
  have hk11 : Q (lo ⟨11, by decide⟩) (hi ⟨11, by decide⟩) = 2 := (hr ⟨11, by decide⟩).mpr (Or.inr rfl)
  obtain ⟨c0l, c0h, c11l, c11h⟩ := bk_coords
  have hxne0 : x ≠ ⟨0, by decide⟩ := fun e => by rw [e] at hnBK; exact absurd hnBK (by decide)
  have hxne1 : x ≠ ⟨1, by decide⟩ := fun e => by rw [e] at hnBK; exact absurd hnBK (by decide)
  have hxne22 : x ≠ ⟨22, by decide⟩ := fun e => by rw [e] at hnBK; exact absurd hnBK (by decide)
  have hxne23 : x ≠ ⟨23, by decide⟩ := fun e => by rw [e] at hnBK; exact absurd hnBK (by decide)
  have z0 := K_share_zero h hk0 hv0c hv0x (by rw [c0l]; exact hxne0) (by rw [c0h]; exact hxne1)
  have z11 := K_share_zero h hk11 hv11c hv11x (by rw [c11l]; exact hxne22) (by rw [c11h]; exact hxne23)
  rw [c0l, c0h] at z0
  rw [c11l, c11h] at z11
  have hb_cases : b = ⟨0, by decide⟩ ∨ b = ⟨1, by decide⟩ ∨ b = ⟨22, by decide⟩ ∨ b = ⟨23, by decide⟩ := by
    revert hb; revert b; decide +kernel
  rcases hb_cases with rfl | rfl | rfl | rfl
  · exact ⟨z0.1, z0.2.2.1⟩
  · exact ⟨z0.2.1, z0.2.2.2⟩
  · exact ⟨z11.1, z11.2.2.1⟩
  · exact ⟨z11.2.1, z11.2.2.2⟩

/-- In `r03`, no base on line `4` is a `K`-base (`Q (lo c) (hi c) ≤ 1`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r03_R4_no_twin2 {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (hr : IsR03Q Q) (c : Fin 21) (hc : isR4Base c = true) :
    Q (lo c) (hi c) ≤ 1 := by
  have hle := h.1 (lo c) (hi c)
  obtain ⟨hne0, hne11⟩ := r4base_ne_K c hc
  have hne2 : Q (lo c) (hi c) ≠ 2 := fun h2 => by
    rcases (hr c).mp h2 with e | e
    · exact hne0 e
    · exact hne11 e
  omega

/-- `S1` on `R_4(12)` for `(0,1)` (via `Z2Q0Deg3.sB_oneK`):
    every orbit `w ∈ R_4(12)` disjoint from `(0,1)` satisfies `Q X w 0 + Q X w 1 = 1`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r03_R4_S1_01 {X : Matrix 84 84} (hC : FlipConway X) (hk0 : K2 X ⟨0, by decide⟩)
    (w : Fin 42) (hw : w.val = 24 ∨ w.val = 25 ∨ w.val = 30 ∨ w.val = 31 ∨ (36 ≤ w.val ∧ w.val ≤ 39)) :
    Z2Quotient.Q X w ⟨0, by decide⟩ + Z2Quotient.Q X w ⟨1, by decide⟩ = 1 := by
  have hd := (r4_disj_01 w hw).2
  have hs := sB_oneK hC hk0 hd
  unfold sB at hs
  obtain ⟨c0l, c0h, _, _⟩ := bk_coords
  rw [c0l, c0h] at hs
  exact hs

/-- `S1` on `R_4(12)` for `(2,3)` (via `Z2Q0Deg3.sB_oneK`):
    every orbit `w ∈ R_4(12)` disjoint from `(2,3)` satisfies `Q X w 22 + Q X w 23 = 1`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r03_R4_S1_23 {X : Matrix 84 84} (hC : FlipConway X) (hk11 : K2 X ⟨11, by decide⟩)
    (w : Fin 42) (hw : w.val = 6 ∨ w.val = 7 ∨ w.val = 16 ∨ w.val = 17 ∨ (36 ≤ w.val ∧ w.val ≤ 39)) :
    Z2Quotient.Q X w ⟨22, by decide⟩ + Z2Quotient.Q X w ⟨23, by decide⟩ = 1 := by
  have hd := (r4_disj_23 w hw).2
  have hs := sB_oneK hC hk11 hd
  unfold sB at hs
  obtain ⟨_, _, c11l, c11h⟩ := bk_coords
  rw [c11l, c11h] at hs
  exact hs

/-- Bundle of the four CD08 minimal-idempotent identities (`Z2CD08`) on any `QuotientSystem Q S`:
    `MsS² = 28 MsS` (`tr = 28·15`), `MrS² = 21 MrS` (`tr = 21·20`),
    `MsQ² = 14 MsQ` (`tr = 14·15`), `MrQ² = 105 MrQ` (`tr = 105·20`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r03_CD08_idempotents {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) :
    (Idem (MsS S) 28 ∧ sumI (fun o => MsS S o o) = 28 * ((15 : Nat) : Int)) ∧
    (Idem (MrS S) 21 ∧ sumI (fun o => MrS S o o) = 21 * ((20 : Nat) : Int)) ∧
    (Idem (MsQ Q) 14 ∧ sumI (fun o => MsQ Q o o) = 14 * ((15 : Nat) : Int)) ∧
    (Idem (MrQ Q) 105 ∧ sumI (fun o => MrQ Q o o) = 105 * ((20 : Nat) : Int)) :=
  ⟨⟨idem_sS h, tr_sS h⟩, ⟨idem_rS h, tr_rS h⟩,
   ⟨idem_sQ h, tr_sQ h⟩, ⟨idem_rQ h, tr_rQ h⟩⟩

/-- Matching-preserving relabellings preserve `FlipConway X` (basis of `H_4` orbit folding).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem r03_relabel_preserves {σ σ_inv : Fin 14 → Fin 14}
    (hl : ∀ a, σ_inv (σ a) = a) (hr : ∀ a, σ (σ_inv a) = a)
    (htw : ∀ a, σ (tw14 a) = tw14 (σ a)) {X : Matrix 84 84} (hC : FlipConway X) :
    FlipConway (pullX X (rhoP σ)) :=
  Z2Block.relabel σ
    (fun a b e => by have := congrArg σ_inv e; rw [hl, hl] at this; exact this)
    (fun b => ⟨σ_inv b, hr b⟩)
    htw X hC.1 hC.2

/-! ## Signed quotient action of `W(B_7)` / `H_4` on `(Q, S)` and `mod P` soundness bridge -/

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

/-- Any matching-preserving relabelling `π` stabilizing line `v` preserves line-`v` incidence
    (`E v (actOrb π o) = E v o`), in particular `R_4(12)` for `v = 4`.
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

end Z2R03Reduction
end Matrix99

#print axioms Matrix99.Z2R03Reduction.E_lo_eq_hi
#print axioms Matrix99.Z2R03Reduction.lo_ne_hi
#print axioms Matrix99.Z2R03Reduction.bk_coords
#print axioms Matrix99.Z2R03Reduction.bk_disjoint
#print axioms Matrix99.Z2R03Reduction.zbk_shares_both
#print axioms Matrix99.Z2R03Reduction.r4base_ne_K
#print axioms Matrix99.Z2R03Reduction.r4_disj_01
#print axioms Matrix99.Z2R03Reduction.r4_disj_23
#print axioms Matrix99.Z2R03Reduction.Q_zero_on_shared_line
#print axioms Matrix99.Z2R03Reduction.S_zero_of_Q_zero
#print axioms Matrix99.Z2R03Reduction.S_pm1_of_Q_one
#print axioms Matrix99.Z2R03Reduction.K_share_zero
#print axioms Matrix99.Z2R03Reduction.r03_BK_S1
#print axioms Matrix99.Z2R03Reduction.r03_BK_perm_cases
#print axioms Matrix99.Z2R03Reduction.r03_unmatched_zero
#print axioms Matrix99.Z2R03Reduction.r03_ZBK_zero
#print axioms Matrix99.Z2R03Reduction.r03_R4_no_twin2
#print axioms Matrix99.Z2R03Reduction.r03_R4_S1_01
#print axioms Matrix99.Z2R03Reduction.r03_R4_S1_23
#print axioms Matrix99.Z2R03Reduction.r03_CD08_idempotents
#print axioms Matrix99.Z2R03Reduction.r03_relabel_preserves
#print axioms Matrix99.Z2R03Reduction.flip84_ne_self
#print axioms Matrix99.Z2R03Reduction.rhoP_rep_cases
#print axioms Matrix99.Z2R03Reduction.Q_pullX
#print axioms Matrix99.Z2R03Reduction.Sg_pullX
#print axioms Matrix99.Z2R03Reduction.E_actOrb_of_fixLine
#print axioms Matrix99.Z2R03Reduction.modP_nonzero_ne_zero
