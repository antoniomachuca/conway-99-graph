/-
  Conway/Z2Assembly.lean

  The three assembly lemmas (L1, L2, L3) of section P4 of the round-3
  consultant text (~/conway_scratch/round_p61/CONSULTANT_ROUND3_P1P4.md), with
  the target coefficients measured by OUR OWN audit
  (~/conway_scratch/lift_p63/INFORME_LIFT.md), not the consultant's: the star
  cell of block + is EEᵀ = 10·I₇ + 2·J₇ (triple method: direct computation,
  structural count via the 21 bases, raw table matchcount; trace 84), NOT the
  consultant's earlier 8·I₇ + 4·J₇, which is false (off-diagonal 2, not 4).
  The consultant's round-3 text already concedes this cell and his own P1
  "flat arithmetic error"; his labels "PROVED" are external data, not states
  of this repository (AGENTS.md §1-§3).

  Parametrization (consultant L1, read against lift_p63 §§2-4).  Data:
  * `bm : Fin 7 → Fin 42 → Int`, the signed star B₋, entries in {0, ±1};
  * `am : Fin 42 → Fin 42 → Int`, the signed orbit matrix A₂⁻, entries in
    {0, ±1}, symmetric, zero diagonal;
  * `mt : Fin 42 → Fin 42 → Int`, the partner indicator M_τ, entries in
    {0, 1}, symmetric, zero diagonal, support disjoint from `am`.
  Derived: `Bsame = ½(E + B₋)` (positive part), `Bopp = ½(E − B₋)`
  (negative part), `Estr = Bsame + Bopp = |B₋|`; `Xf = ½(|A₂⁻| + A₂⁻) + M_τ`
  (positive part plus M_τ), `Yf = ½(|A₂⁻| − A₂⁻) + M_τ`, `Qf = Xf + Yf =
  |A₂⁻| + 2·M_τ = A₂⁺`.  These are the exact reconstruction formulae of
  lift_p63 §2 item 3 / §4 item 6 (X(rep o, rep o') = ½(Q+S), X(rep o,
  flip(rep o')) = ½(Q−S)).

  The 99 × 99 assembly lives on the vertex type `ZV` = {a} ⊎ N₁ (Bool-sign
  pairs, 7) ⊎ N₂ (Bool-sign pairs, 42), with the twin matching on N₁, the
  star blocks Bsame/Bopp on N₁ × N₂, and the blocks Xf/Yf on N₂ × N₂:

    L1 (`asm_symm`, `asm_diag`, `asm_range`, `asm_tswap`, `asm_comm`,
        `tinv_eq_self`): the assembled matrix is symmetric, zero-diagonal,
        0/1-valued, commutes with the sign-flip involution `tinv`
        (P_t), and Fix(tinv) = {a}.

    L2 (`l2_iff`): the SRG cell equation AsmSq + Asm − 12·I − 2·J = 0 on all
    99² cells holds iff the block-plus equations AND the block-minus
    equations hold.  The orthogonal change of basis U₊ ⊕ U₋ is realized
    WITHOUT constructing Q: every 2 × 2 sector block of a t-commuting
    assembly is [[m, n], [n, m]], so in the unnormalized basis
    p⁺ + p⁻ / p⁺ − p⁻ the plus block equation is the SUM of the two cell
    equations Res(p⁺, q⁺) + Res(p⁺, q⁻) and the minus block equation is
    their DIFFERENCE (the cross pairings vanish by t-commutation:
    ⟨p⁺+p⁻, Res (q⁺−q⁻)⟩ = 0).  The consultant's orthonormal Q is this
    basis divided by √2; the scale does not matter for "= 0".

    L3 (`cells_iff_shapes` and the `srg_impl_*` corollaries): expanded cell
    by cell, the block equations are the seven shapes of lift_p63
    §5.1 / §3 (each a quotient of the L2 equivalence): the a-column cells
    Σ_v E v o = 2; the (2,2)+ cell EEᵀ = 10·I₇ + 2·J₇; the (1,1)− cell
    B₋B₋ᵀ = 12·I₇; the (U_e), (S_o), (U), (S) equations (the last two exactly
    `QuotientSystem` conjuncts 5, 6, 9, 10 modulo symmetry and the
    definitional identities Mq = EᵀE, G = B₋ᵀB₋).

  Fixed star of the repository (section "The fixed star"): with
  B₋ := `Z2Quotient.g`, the three star identities are `star_colsum`
  (Σ_v E v o = 2), `star_EE` (EEᵀ = 10·I₇ + 2·J₇ — new, kernel check) and
  `Z2QuotientSpectrum.gram` (ggᵀ = 12·I₇, already proved).  The capstone
  `quotient_system_assembles` instantiates the far data from a
  `QuotientSystem Q S` (am := S, mt := [Q = 2]) and assembles the 99 × 99
  candidate satisfying the full cell system.  This is the core of the
  converse (⟸) direction of Thm 2 in the ZV model: nothing is asserted to
  exist, no residual is claimed, and no CNF is touched; hZ2 stays PENDING.

  Status: every theorem below is PROVED (choice-free) unless recorded
  otherwise; the exact axiom set of every final theorem is printed by the
  `#print axioms` block at the end of this file.
-/
import Conway.Z2QuotientSpectrum
import Conway.Z2SignedSpectrum

namespace Matrix99
namespace Z2Assembly

open Z2Quotient hiding sumI_sub
open Z2QuotientSpectrum

/-! ## Vertices and the involution -/

/-- The 99 vertices: the fixed point `a`, the 14 vertices of N₁ as sign pairs
    (7 matching edges), and the 84 vertices of N₂ as sign pairs (42 orbits). -/
inductive ZV where
  | va : ZV
  | v1 : Bool → Fin 7 → ZV
  | v2 : Bool → Fin 42 → ZV
deriving DecidableEq

/-- The sign-flip involution `t` of the assembly: `Fix(t) = {va}`, every pair
    {p⁺, p⁻} is swapped. -/
def tinv : ZV → ZV
  | .va => .va
  | .v1 s v => .v1 (!s) v
  | .v2 s o => .v2 (!s) o

theorem tinv_va : tinv ZV.va = ZV.va := rfl

theorem tinv_v1t (v : Fin 7) : tinv (ZV.v1 true v) = ZV.v1 false v := rfl

theorem tinv_v1f (v : Fin 7) : tinv (ZV.v1 false v) = ZV.v1 true v := rfl

theorem tinv_v2t (o : Fin 42) : tinv (ZV.v2 true o) = ZV.v2 false o := rfl

theorem tinv_v2f (o : Fin 42) : tinv (ZV.v2 false o) = ZV.v2 true o := rfl

/-- PROVED (choice-free): axioms [propext, Quot.sound] (`#print axioms` below). -/
theorem tinv_invol (x : ZV) : tinv (tinv x) = x := by
  cases x with
  | va => rfl
  | v1 s v => cases s <;> rfl
  | v2 s o => cases s <;> rfl

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem tinv_inj (x y : ZV) (h : tinv x = tinv y) : x = y := by
  have h2 : tinv (tinv x) = tinv (tinv y) := by rw [h]
  rw [tinv_invol, tinv_invol] at h2
  exact h2

theorem v1_ne_tinv (s : Bool) (v : Fin 7) : ¬ (tinv (ZV.v1 s v) = ZV.v1 s v) := by
  cases s with
  | false =>
    intro e
    have e' : ZV.v1 true v = ZV.v1 false v := e
    injection e' with hb _
    exact Bool.noConfusion hb
  | true =>
    intro e
    have e' : ZV.v1 false v = ZV.v1 true v := e
    injection e' with hb _
    exact Bool.noConfusion hb

theorem v2_ne_tinv (s : Bool) (o : Fin 42) : ¬ (tinv (ZV.v2 s o) = ZV.v2 s o) := by
  cases s with
  | false =>
    intro e
    have e' : ZV.v2 true o = ZV.v2 false o := e
    injection e' with hb _
    exact Bool.noConfusion hb
  | true =>
    intro e
    have e' : ZV.v2 false o = ZV.v2 true o := e
    injection e' with hb _
    exact Bool.noConfusion hb

/-- Fix(tinv) = {a}.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem tinv_eq_self (x : ZV) (h : tinv x = x) : x = ZV.va := by
  cases x with
  | va => rfl
  | v1 s v => exact absurd h (v1_ne_tinv s v)
  | v2 s o => exact absurd h (v2_ne_tinv s o)

/-- The involution is a bijection of the 99 vertices.
    PROVED (choice-free): axioms [propext] (`#print axioms` below). -/
theorem tinv_bijective : Function.CBijective tinv := by
  constructor
  · intro a b h
    exact tinv_inj a b h
  · intro x
    exact ⟨tinv x, tinv_invol x⟩

/-- The indicator of `x = y` is symmetric.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem if12_symm {x y : ZV} {n : Int} :
    (if x = y then n else 0) = if y = x then n else 0 := by
  by_cases h : x = y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun e => h e.symm)]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem tinv_eq_iff (x y : ZV) : tinv x = y ↔ x = tinv y := by
  constructor
  · intro h
    exact (tinv_invol x).symm.trans (congrArg tinv h)
  · intro h
    exact (congrArg tinv h).trans (tinv_invol y)

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem if12_tinv (x y : ZV) :
    (if tinv x = y then (12 : Int) else 0) = if x = tinv y then 12 else 0 := by
  by_cases h : tinv x = y
  · rw [if_pos h, if_pos ((tinv_eq_iff x y).mp h)]
  · rw [if_neg h, if_neg (fun e => h ((tinv_eq_iff x y).mpr e))]

/-! ## Small arithmetic helpers -/

/-- Two integers vanish together iff their sum and difference vanish.
    This realizes the 2 × 2 inversion U₊/U₋ on cell pairs.
    PROVED (choice-free): no axioms. -/
theorem pair_zero_iff {a b : Int} : (a = 0 ∧ b = 0) ↔ a + b = 0 ∧ a - b = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by omega, by omega⟩
  · intro h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by omega, by omega⟩

/-- Signed 2 × 2 product split, positive part.
    PROVED (choice-free): no axioms. -/
theorem mul_add4I (a b c e : Int) :
    (a + b) * (c + e) = (a * c + b * e) + (a * e + b * c) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

/-- Signed 2 × 2 product split, negative part.
    PROVED (choice-free): no axioms. -/
theorem mul_sub4I (a b c e : Int) :
    (a - b) * (c - e) = (a * c + b * e) - (a * e + b * c) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

/-- For an entry of {-1, 0, 1} the positive and negative parts reconstruct it.
    PROVED (choice-free): no axioms. -/
theorem toNat_pos_neg {a : Int} (h : a = 0 ∨ a = 1 ∨ a = -1) :
    (a.toNat : Int) - (-(a)).toNat = a := by
  rcases h with h | h | h <;> rw [h] <;> rfl

/-- For an entry of {-1, 0, 1}, `|a| = a⁺ + a⁻`.
    PROVED (choice-free): no axioms. -/
theorem toNat_abs_eq {a : Int} (h : a = 0 ∨ a = 1 ∨ a = -1) :
    (a.toNat : Int) + (-(a)).toNat = Int.natAbs a := by
  rcases h with h | h | h <;> rw [h] <;> rfl

/-- Indicator symmetry on `Fin 7`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem if1_symm (v w : Fin 7) :
    (if w = v then (1 : Int) else 0) = if v = w then 1 else 0 := by
  by_cases h : v = w
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun e => h e.symm), if_neg h]

/-! ## Sums over the 99 vertices -/

/-- Σ over the 99 vertices, split into the three t-sectors.
    Choice-free definition. -/
def sumV (f : ZV → Int) : Int :=
  f ZV.va + sumI (fun v => f (ZV.v1 true v) + f (ZV.v1 false v)) +
    sumI (fun o => f (ZV.v2 true o) + f (ZV.v2 false o))

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumV_congr {f g : ZV → Int} (h : ∀ z, f z = g z) : sumV f = sumV g := by
  have e1 : sumI (fun v => f (ZV.v1 true v) + f (ZV.v1 false v)) =
      sumI (fun v => g (ZV.v1 true v) + g (ZV.v1 false v)) :=
    sumI_congr (fun v => by rw [h (ZV.v1 true v), h (ZV.v1 false v)])
  have e2 : sumI (fun o => f (ZV.v2 true o) + f (ZV.v2 false o)) =
      sumI (fun o => g (ZV.v2 true o) + g (ZV.v2 false o)) :=
    sumI_congr (fun o => by rw [h (ZV.v2 true o), h (ZV.v2 false o)])
  unfold sumV
  rw [h ZV.va, e1, e2]

/-- The involution is a substitution of the vertex sum.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumV_tinv (f : ZV → Int) : sumV f = sumV (fun z => f (tinv z)) := by
  have e1 : sumV (fun z => f (tinv z)) = f ZV.va +
      sumI (fun v => f (ZV.v1 false v) + f (ZV.v1 true v)) +
      sumI (fun o => f (ZV.v2 false o) + f (ZV.v2 true o)) := rfl
  rw [e1]
  unfold sumV
  rw [sumI_congr (fun v => Int.add_comm (f (ZV.v1 true v)) (f (ZV.v1 false v))),
    sumI_congr (fun o => Int.add_comm (f (ZV.v2 true o)) (f (ZV.v2 false o)))]

/-! ## The assembly data (consultant L1) -/

/-- The 42-orbit assembly data: the signed star `Bm` (= B₋), the signed orbit
    matrix `am` (= A₂⁻) and the partner indicator `mt` (= M_τ). -/
structure AsData where
  bm : Fin 7 → Fin 42 → Int
  am : Fin 42 → Fin 42 → Int
  mt : Fin 42 → Fin 42 → Int

/-- Entry hypotheses of L1: `Bm ∈ {0, ±1}^{7×42}`; `Am ∈ {0, ±1}^{42×42}`
    symmetric with zero diagonal; `Mt ∈ {0, 1}^{42×42}` symmetric with zero
    diagonal and support disjoint from `Am`. -/
structure AsHyp (d : AsData) : Prop where
  bmr : ∀ v o, d.bm v o = 0 ∨ d.bm v o = 1 ∨ d.bm v o = -1
  amr : ∀ o o', d.am o o' = 0 ∨ d.am o o' = 1 ∨ d.am o o' = -1
  ams : ∀ o o', d.am o o' = d.am o' o
  amd : ∀ o, d.am o o = 0
  mtr : ∀ o o', d.mt o o' = 0 ∨ d.mt o o' = 1
  mts : ∀ o o', d.mt o o' = d.mt o' o
  mtd : ∀ o, d.mt o o = 0
  disj : ∀ o o', d.mt o o' = 1 → d.am o o' = 0

/-- B_same = ½(E + B₋): the positive part of the signed star.
    `X(rep o, rep o') = ½(Q + S)` of lift_p63 §2 (the u⁺ columns). -/
def Bsame (d : AsData) (v : Fin 7) (o : Fin 42) : Int := (d.bm v o).toNat

/-- B_opp = ½(E − B₋): the negative part (the u⁻ columns, by `B_flip`). -/
def Bopp (d : AsData) (v : Fin 7) (o : Fin 42) : Int := (-(d.bm v o)).toNat

/-- The unsigned star E = |B₋| (=`Z2Quotient.E` for the fixed star). -/
def Estr (d : AsData) (v : Fin 7) (o : Fin 42) : Int := Bsame d v o + Bopp d v o

/-- X = ½(|A₂⁻| + A₂⁻) + M_τ (same-sign far block). -/
def Xf (d : AsData) (o o' : Fin 42) : Int := (d.am o o').toNat + d.mt o o'

/-- Y = ½(|A₂⁻| − A₂⁻) + M_τ (opposite-sign far block). -/
def Yf (d : AsData) (o o' : Fin 42) : Int := (-(d.am o o')).toNat + d.mt o o'

/-- A₂⁺ = X + Y = |A₂⁻| + 2·M_τ. -/
def Qf (d : AsData) (o o' : Fin 42) : Int := Xf d o o' + Yf d o o'

/-! ### Entry lemmas -/

/-- PROVED (choice-free): no axioms. -/
theorem toNat_cases {a : Int} (h : a = 0 ∨ a = 1 ∨ a = -1) :
    (a.toNat : Int) = 0 ∨ (a.toNat : Int) = 1 := by
  rcases h with h | h | h
  · left; rw [h]; rfl
  · right; rw [h]; rfl
  · left; rw [h]; rfl

/-- PROVED (choice-free): no axioms. -/
theorem Bsame_range (d : AsData) (h : AsHyp d) (v : Fin 7) (o : Fin 42) :
    Bsame d v o = 0 ∨ Bsame d v o = 1 :=
  toNat_cases (h.bmr v o)

/-- PROVED (choice-free): no axioms. -/
theorem Bopp_range (d : AsData) (h : AsHyp d) (v : Fin 7) (o : Fin 42) :
    Bopp d v o = 0 ∨ Bopp d v o = 1 := by
  rcases h.bmr v o with e | e | e
  · left; unfold Bopp; rw [e]; rfl
  · left; unfold Bopp; rw [e]; rfl
  · right; unfold Bopp; rw [e]; rfl

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Bsame_sub_Bopp (d : AsData) (h : AsHyp d) (v : Fin 7) (o : Fin 42) :
    Bsame d v o - Bopp d v o = d.bm v o :=
  toNat_pos_neg (h.bmr v o)

/-- PROVED (choice-free): no axioms. -/
theorem Estr_range (d : AsData) (h : AsHyp d) (v : Fin 7) (o : Fin 42) :
    Estr d v o = 0 ∨ Estr d v o = 1 := by
  rcases h.bmr v o with e | e | e
  · left; unfold Estr Bsame Bopp; rw [e]; rfl
  · right; unfold Estr Bsame Bopp; rw [e]; rfl
  · right; unfold Estr Bsame Bopp; rw [e]; rfl

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Xf_sub_Yf (d : AsData) (h : AsHyp d) (o o' : Fin 42) :
    Xf d o o' - Yf d o o' = d.am o o' := by
  unfold Xf Yf
  have ht := toNat_pos_neg (h.amr o o')
  omega

/-- PROVED (choice-free): no axioms. -/
theorem Xf_range (d : AsData) (h : AsHyp d) (o o' : Fin 42) :
    Xf d o o' = 0 ∨ Xf d o o' = 1 := by
  rcases h.amr o o' with e | e | e
  · rcases h.mtr o o' with m | m
    · left; unfold Xf; rw [e, m]; rfl
    · right; unfold Xf; rw [e, m]; rfl
  · have hm : d.mt o o' = 0 := by
      rcases h.mtr o o' with m | m
      · exact m
      · exfalso; rw [h.disj o o' m] at e; exact absurd e (by decide)
    right; unfold Xf; rw [e, hm]; rfl
  · have hm : d.mt o o' = 0 := by
      rcases h.mtr o o' with m | m
      · exact m
      · exfalso; rw [h.disj o o' m] at e; exact absurd e (by decide)
    left; unfold Xf; rw [e, hm]; rfl

/-- PROVED (choice-free): no axioms. -/
theorem Yf_range (d : AsData) (h : AsHyp d) (o o' : Fin 42) :
    Yf d o o' = 0 ∨ Yf d o o' = 1 := by
  rcases h.amr o o' with e | e | e
  · rcases h.mtr o o' with m | m
    · left; unfold Yf; rw [e, m]; rfl
    · right; unfold Yf; rw [e, m]; rfl
  · have hm : d.mt o o' = 0 := by
      rcases h.mtr o o' with m | m
      · exact m
      · exfalso; rw [h.disj o o' m] at e; exact absurd e (by decide)
    left; unfold Yf; rw [e, hm]; rfl
  · have hm : d.mt o o' = 0 := by
      rcases h.mtr o o' with m | m
      · exact m
      · exfalso; rw [h.disj o o' m] at e; exact absurd e (by decide)
    right; unfold Yf; rw [e, hm]; rfl

/-- PROVED (choice-free): no axioms. -/
theorem Xf_diag (d : AsData) (h : AsHyp d) (o : Fin 42) : Xf d o o = 0 := by
  unfold Xf; rw [h.amd o, h.mtd o]; rfl

/-- PROVED (choice-free): no axioms. -/
theorem Yf_diag (d : AsData) (h : AsHyp d) (o : Fin 42) : Yf d o o = 0 := by
  unfold Yf; rw [h.amd o, h.mtd o]; rfl

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Xf_symm (d : AsData) (h : AsHyp d) (o o' : Fin 42) :
    Xf d o o' = Xf d o' o := by
  unfold Xf; rw [h.ams o o', h.mts o o']

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Yf_symm (d : AsData) (h : AsHyp d) (o o' : Fin 42) :
    Yf d o o' = Yf d o' o := by
  unfold Yf; rw [h.ams o o', h.mts o o']

theorem Xf_add_Yf (d : AsData) (o o' : Fin 42) :
    Xf d o o' + Yf d o o' = Qf d o o' := rfl

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Qf_symm (d : AsData) (h : AsHyp d) (o o' : Fin 42) :
    Qf d o o' = Qf d o' o := by
  unfold Qf; rw [Xf_symm d h, Yf_symm d h]

/-- A₂⁺ = |A₂⁻| + 2·M_τ, the defining identity of the far data.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem Qf_eq (d : AsData) (h : AsHyp d) (o o' : Fin 42) :
    Qf d o o' = (Int.natAbs (d.am o o') : Int) + 2 * d.mt o o' := by
  unfold Qf Xf Yf
  have hb := toNat_abs_eq (h.amr o o')
  omega

/-! ## Indicator sums -/

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumI_pick1 (i : Fin 7) : sumI (fun u => if i = u then (1 : Int) else 0) = 1 := by
  have per : ∀ u : Fin 7, (if i = u then (1 : Int) else 0) = if u = i then 1 else 0 := by
    intro u
    by_cases hu : u = i
    · rw [if_pos hu.symm, if_pos hu]
    · rw [if_neg (fun e => hu e.symm), if_neg hu]
  rw [sumI_congr per, sumI_single i 1]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumI_pickmul (i : Fin 7) (f : Fin 7 → Int) :
    sumI (fun u => (if i = u then (1 : Int) else 0) * f u) = f i := by
  have per : ∀ u : Fin 7, (if i = u then (1 : Int) else 0) * f u = if u = i then f u else 0 := by
    intro u
    by_cases hu : u = i
    · rw [if_pos hu.symm, if_pos hu, Int.one_mul]
    · rw [if_neg (fun e => hu e.symm), if_neg hu, Int.zero_mul]
  rw [sumI_congr per]
  exact sumI_pick i f

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumI_pick2 (v w : Fin 7) :
    sumI (fun u => (if v = u then (1 : Int) else 0) * (if w = u then (1 : Int) else 0)) =
      if v = w then 1 else 0 := by
  by_cases h : v = w
  · rw [h]
    have per : ∀ u : Fin 7, (if w = u then (1 : Int) else 0) * (if w = u then (1 : Int) else 0) =
        if w = u then 1 else 0 := by
      intro u
      by_cases hu : w = u
      · rw [if_pos hu, Int.one_mul]
      · rw [if_neg hu, Int.zero_mul]
    rw [sumI_congr per, sumI_pick1 w, if_pos rfl]
  · have per : ∀ u : Fin 7, (if v = u then (1 : Int) else 0) * (if w = u then (1 : Int) else 0)
        = 0 := by
      intro u
      by_cases h1 : v = u
      · rw [if_pos h1]
        have hw : ¬ (w = u) := by
          intro e
          exact h (h1.trans e.symm)
        rw [if_neg hw, Int.mul_zero]
      · rw [if_neg h1, Int.zero_mul]
    rw [sumI_congr per, sumI_zero, if_neg h]

/-! ## The assembled matrix (L1) -/

/-- The 99 × 99 assembled matrix: the block form
    {a} | N₁⁺ | N₁⁻ | N₂⁺ | N₂⁻ with the twin matching on N₁ (the
    matching edges go across the signs: u⁺ᵢ ~ u⁻ᵢ), the star blocks
    Bsame/Bopp on N₁ × N₂ and the blocks Xf/Yf on N₂ × N₂.  Every clause
    mirrors its transpose clause, so symmetry is structural except for the
    X-block, which is the `Xs` symmetry hypothesis. -/
def Asm (d : AsData) : ZV → ZV → Int
  | .va, .va => 0
  | .va, .v1 _ _ => 1
  | .v1 _ _, .va => 1
  | .va, .v2 _ _ => 0
  | .v2 _ _, .va => 0
  | .v1 true _, .v1 true _ => 0
  | .v1 true p, .v1 false q => if p = q then 1 else 0
  | .v1 false p, .v1 true q => if q = p then 1 else 0
  | .v1 false _, .v1 false _ => 0
  | .v1 true i, .v2 true u => Bsame d i u
  | .v1 false i, .v2 false u => Bsame d i u
  | .v1 true i, .v2 false u => Bopp d i u
  | .v1 false i, .v2 true u => Bopp d i u
  | .v2 true u, .v1 true i => Bsame d i u
  | .v2 false u, .v1 false i => Bsame d i u
  | .v2 true u, .v1 false i => Bopp d i u
  | .v2 false u, .v1 true i => Bopp d i u
  | .v2 true u, .v2 true u' => Xf d u u'
  | .v2 false u, .v2 false u' => Xf d u u'
  | .v2 true u, .v2 false u' => Yf d u u'
  | .v2 false u, .v2 true u' => Yf d u' u

/-- **L1, symmetry.**  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem asm_symm (d : AsData) (h : AsHyp d) :
    ∀ x y : ZV, Asm d x y = Asm d y x := by
  intro x y
  cases x with
  | va => cases y <;> rfl
  | v1 s v =>
    cases y with
    | va => rfl
    | v1 r w =>
      cases s with
      | false =>
        cases r with
        | false => rfl
        | true => rfl
      | true =>
        cases r with
        | false => rfl
        | true => rfl
    | v2 r o =>
      cases s with
      | false =>
        cases r with
        | false => rfl
        | true => rfl
      | true =>
        cases r with
        | false => rfl
        | true => rfl
  | v2 s o =>
    cases y with
    | va => rfl
    | v1 r v =>
      cases s with
      | false =>
        cases r with
        | false => rfl
        | true => rfl
      | true =>
        cases r with
        | false => rfl
        | true => rfl
    | v2 r o' =>
      cases s with
      | false =>
        cases r with
        | false => exact Xf_symm d h o o'
        | true => rfl
      | true =>
        cases r with
        | false => rfl
        | true => exact Xf_symm d h o o'

/-- **L1, zero diagonal.**  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem asm_diag (d : AsData) (h : AsHyp d) : ∀ x : ZV, Asm d x x = 0 := by
  intro x
  cases x with
  | va => rfl
  | v1 s v => cases s <;> rfl
  | v2 s o => cases s <;> exact Xf_diag d h o

/-- **L1, Boolean entries.**  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem asm_range (d : AsData) (h : AsHyp d) :
    ∀ x y : ZV, Asm d x y = 0 ∨ Asm d x y = 1 := by
  intro x y
  cases x with
  | va =>
    cases y with
    | va => exact Or.inl rfl
    | v1 s v => cases s <;> exact Or.inr rfl
    | v2 s o => cases s <;> exact Or.inl rfl
  | v1 s v =>
    cases y with
    | va => cases s <;> exact Or.inr rfl
    | v1 r w =>
      cases s with
      | false =>
        cases r with
        | false => exact Or.inl rfl
        | true =>
          by_cases hw : w = v
          · exact Or.inr (show (if w = v then (1 : Int) else 0) = 1 from by rw [if_pos hw])
          · exact Or.inl (show (if w = v then (1 : Int) else 0) = 0 from by rw [if_neg hw])
      | true =>
        cases r with
        | false =>
          by_cases hw : v = w
          · exact Or.inr (show (if v = w then (1 : Int) else 0) = 1 from by rw [if_pos hw])
          · exact Or.inl (show (if v = w then (1 : Int) else 0) = 0 from by rw [if_neg hw])
        | true => exact Or.inl rfl
    | v2 r o =>
      cases s with
      | false =>
        cases r with
        | false => exact Bsame_range d h v o
        | true => exact Bopp_range d h v o
      | true =>
        cases r with
        | false => exact Bopp_range d h v o
        | true => exact Bsame_range d h v o
  | v2 s o =>
    cases y with
    | va => cases s <;> exact Or.inl rfl
    | v1 r v =>
      cases s with
      | false =>
        cases r with
        | false => exact Bsame_range d h v o
        | true => exact Bopp_range d h v o
      | true =>
        cases r with
        | false => exact Bopp_range d h v o
        | true => exact Bsame_range d h v o
    | v2 r o' =>
      cases s with
      | false =>
        cases r with
        | false => exact Xf_range d h o o'
        | true => exact Yf_range d h o' o
      | true =>
        cases r with
        | false => exact Yf_range d h o o'
        | true => exact Xf_range d h o o'

/-- **L1, t-commutation in one-sided form**: Asm(t x, y) = Asm(x, t y).
    This is the block condition [[m,n],[n,m]] of every 2 × 2 sector.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem asm_tswap (d : AsData) (h : AsHyp d) (x y : ZV) :
    Asm d (tinv x) y = Asm d x (tinv y) := by
  cases x with
  | va =>
    cases y with
    | va => rfl
    | v1 s v => cases s <;> rfl
    | v2 s o => cases s <;> rfl
  | v1 s v =>
    cases y with
    | va => cases s <;> rfl
    | v1 r w =>
      cases s with
      | false =>
        cases r with
        | false => exact (if1_symm v w).symm
        | true => rfl
      | true =>
        cases r with
        | false => rfl
        | true => exact if1_symm v w
    | v2 r o =>
      cases s <;> cases r <;> rfl
  | v2 s o =>
    cases y with
    | va => cases s <;> rfl
    | v1 r v => cases s <;> cases r <;> rfl
    | v2 r o' =>
      cases s with
      | false =>
        cases r with
        | false => exact Yf_symm d h o o'
        | true => rfl
      | true =>
        cases r with
        | false => rfl
        | true => exact (Yf_symm d h o o').symm

/-- **L1, t-commutation**: P_t A P_t = A.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem asm_comm (d : AsData) (h : AsHyp d) (x y : ZV) :
    Asm d (tinv x) (tinv y) = Asm d x y := by
  have ht := asm_tswap d h (tinv x) y
  rw [tinv_invol x] at ht
  exact ht.symm

/-! ## The square and the SRG cell residual -/

/-- (A²)(x, y) = Σ_z Asm x z · Asm z y over the 99 vertices.
    Choice-free definition. -/
def AsmSq (d : AsData) (x y : ZV) : Int := sumV (fun z => Asm d x z * Asm d z y)

/-- The SRG cell residual (A² + A − 12·I − 2·J)(x, y) of the assembly.
    Choice-free definition. -/
def Res (d : AsData) (x y : ZV) : Int :=
  AsmSq d x y + Asm d x y - (if x = y then 12 else 0) - 2

/-- The square in unfolded three-sector form.
    PROVED (choice-free): definitionally true (`rfl`). -/
theorem AsmSq_unfold (d : AsData) (x y : ZV) :
    AsmSq d x y =
      Asm d x ZV.va * Asm d ZV.va y +
      sumI (fun u => Asm d x (ZV.v1 true u) * Asm d (ZV.v1 true u) y +
        Asm d x (ZV.v1 false u) * Asm d (ZV.v1 false u) y) +
      sumI (fun w => Asm d x (ZV.v2 true w) * Asm d (ZV.v2 true w) y +
        Asm d x (ZV.v2 false w) * Asm d (ZV.v2 false w) y) := rfl

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem AsmSq_symm (d : AsData) (h : AsHyp d) (x y : ZV) :
    AsmSq d x y = AsmSq d y x := by
  unfold AsmSq
  apply sumV_congr
  intro z
  rw [asm_symm d h x z, asm_symm d h z y]
  exact Int.mul_comm _ _

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem AsmSq_tswap (d : AsData) (h : AsHyp d) (x y : ZV) :
    AsmSq d (tinv x) y = AsmSq d x (tinv y) := by
  unfold AsmSq
  rw [sumV_tinv, sumV_congr (fun z => by rw [asm_comm d h x z, asm_tswap d h z y])]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res_symm (d : AsData) (h : AsHyp d) (x y : ZV) : Res d x y = Res d y x := by
  unfold Res
  rw [AsmSq_symm d h x y, asm_symm d h x y, if12_symm]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res_tswap (d : AsData) (h : AsHyp d) (x y : ZV) :
    Res d (tinv x) y = Res d x (tinv y) := by
  unfold Res
  rw [AsmSq_tswap d h x y, asm_tswap d h x y, if12_tinv]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res_tinv (d : AsData) (h : AsHyp d) (x y : ZV) :
    Res d (tinv x) (tinv y) = Res d x y := by
  have ht := res_tswap d h (tinv x) y
  rw [tinv_invol x] at ht
  exact ht.symm

/-! ### The structural (automatic) cells of the star -/

/-- (A²)(a, a) = 14: identity of the star, no data.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem AsmSq_va_va (d : AsData) : AsmSq d ZV.va ZV.va = 14 := by
  rw [AsmSq_unfold]
  have h0 : Asm d ZV.va ZV.va * Asm d ZV.va ZV.va = (0 : Int) := by
    show (0 : Int) * 0 = 0
    omega
  have hN : sumI (fun v => Asm d ZV.va (ZV.v1 true v) * Asm d (ZV.v1 true v) ZV.va +
      Asm d ZV.va (ZV.v1 false v) * Asm d (ZV.v1 false v) ZV.va) = (14 : Int) := by
    have per : ∀ v : Fin 7, Asm d ZV.va (ZV.v1 true v) * Asm d (ZV.v1 true v) ZV.va +
        Asm d ZV.va (ZV.v1 false v) * Asm d (ZV.v1 false v) ZV.va = (2 : Int) := by
      intro v
      show (1 : Int) * 1 + 1 * 1 = 2
      omega
    rw [sumI_congr per, sumI_const]
    decide
  have hF : sumI (fun o => Asm d ZV.va (ZV.v2 true o) * Asm d (ZV.v2 true o) ZV.va +
      Asm d ZV.va (ZV.v2 false o) * Asm d (ZV.v2 false o) ZV.va) = (0 : Int) := by
    have per : ∀ o : Fin 42, Asm d ZV.va (ZV.v2 true o) * Asm d (ZV.v2 true o) ZV.va +
        Asm d ZV.va (ZV.v2 false o) * Asm d (ZV.v2 false o) ZV.va = (0 : Int) := by
      intro o
      show (0 : Int) * 0 + 0 * 0 = 0
      omega
    rw [sumI_congr per, sumI_zero]
  rw [h0, hN, hF]
  omega

/-- (A²)(a, u) = 1: identity of the matching, no data.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem AsmSq_va_v1 (d : AsData) (s : Bool) (v : Fin 7) :
    AsmSq d ZV.va (ZV.v1 s v) = 1 := by
  rw [AsmSq_unfold]
  have h0 : Asm d ZV.va ZV.va * Asm d ZV.va (ZV.v1 s v) = (0 : Int) := by
    cases s <;> show (0 : Int) * 1 = 0 <;> omega
  have hF : sumI (fun o => Asm d ZV.va (ZV.v2 true o) * Asm d (ZV.v2 true o) (ZV.v1 s v) +
      Asm d ZV.va (ZV.v2 false o) * Asm d (ZV.v2 false o) (ZV.v1 s v)) = (0 : Int) := by
    have per : ∀ o : Fin 42, Asm d ZV.va (ZV.v2 true o) * Asm d (ZV.v2 true o) (ZV.v1 s v) +
        Asm d ZV.va (ZV.v2 false o) * Asm d (ZV.v2 false o) (ZV.v1 s v) = (0 : Int) := by
      intro o
      cases s with
      | false => show (0 : Int) * Bopp d v o + 0 * Bsame d v o = 0; omega
      | true => show (0 : Int) * Bsame d v o + 0 * Bopp d v o = 0; omega
    rw [sumI_congr per, sumI_zero]
  cases s with
  | false =>
    have hN : sumI (fun u => Asm d ZV.va (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v1 false v) +
        Asm d ZV.va (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v1 false v)) = (1 : Int) := by
      have per : ∀ u : Fin 7, Asm d ZV.va (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v1 false v) +
          Asm d ZV.va (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v1 false v) =
          if u = v then (1 : Int) else 0 := by
        intro u
        show (1 : Int) * (if u = v then 1 else 0) + 1 * 0 = if u = v then (1 : Int) else 0
        omega
      rw [sumI_congr per]
      exact sumI_single v 1
    rw [h0, hN, hF]
    omega
  | true =>
    have hN : sumI (fun u => Asm d ZV.va (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v1 true v) +
        Asm d ZV.va (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v1 true v)) = (1 : Int) := by
      have per : ∀ u : Fin 7, Asm d ZV.va (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v1 true v) +
          Asm d ZV.va (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v1 true v) =
          if v = u then (1 : Int) else 0 := by
        intro u
        show (1 : Int) * 0 + 1 * (if v = u then 1 else 0) = if v = u then (1 : Int) else 0
        omega
      rw [sumI_congr per]
      exact sumI_pick1 v
    rw [h0, hN, hF]
    omega

/-- The (a,a) cell of the SRG equation is automatic: 14 − 12 − 2 = 0.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res_va_va (d : AsData) : Res d ZV.va ZV.va = 0 := by
  unfold Res
  rw [AsmSq_va_va]
  show (14 : Int) + 0 - 12 - 2 = 0
  decide

/-- The (a, N₁) cells of the SRG equation are automatic: 1 + 1 − 2 = 0.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res_va_v1 (d : AsData) (s : Bool) (v : Fin 7) : Res d ZV.va (ZV.v1 s v) = 0 := by
  unfold Res
  rw [AsmSq_va_v1]
  cases s <;> show (1 : Int) + 1 - 0 - 2 = 0 <;> decide

/-! ### Indicator conversions for the cell conditions -/

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem v1t_inj2 (v w : Fin 7) (e : ZV.v1 true v = ZV.v1 true w) : v = w := by
  rw [ZV.v1.injEq] at e
  exact e.2

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem v1tf_ne (v w : Fin 7) : ¬ (ZV.v1 true v = ZV.v1 false w) := by
  intro e
  have e' : ZV.v1 true v = ZV.v1 false w := e
  injection e' with hb _
  exact Bool.noConfusion hb

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem if12_v1t (v w : Fin 7) :
    (if ZV.v1 true v = ZV.v1 true w then (12 : Int) else 0) =
      if v = w then 12 else 0 := by
  by_cases hvw : v = w
  · rw [if_pos (congrArg (ZV.v1 true) hvw), if_pos hvw]
  · rw [if_neg (fun e => hvw (v1t_inj2 v w e)), if_neg hvw]

/-- PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem if12_v1tf (v w : Fin 7) :
    (if ZV.v1 true v = ZV.v1 false w then (12 : Int) else 0) = 0 := by
  rw [if_neg (v1tf_ne v w)]

/-! ### The N₁ × N₁ cell families (the star cells) -/

/-- The (u⁺ᵥ, u⁺𝓌) cell: (A²) = 1 + [v = w] + Σ_o (Bsame Bsame' + Bopp Bopp').
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res11tt (d : AsData) (v w : Fin 7) :
    Res d (ZV.v1 true v) (ZV.v1 true w) =
      sumI (fun o => Bsame d v o * Bsame d w o + Bopp d v o * Bopp d w o) - 1
        - 11 * (if v = w then 1 else 0) := by
  unfold Res
  rw [AsmSq_unfold, if12_v1t v w]
  have h0 : Asm d (ZV.v1 true v) ZV.va * Asm d ZV.va (ZV.v1 true w) = (1 : Int) := by
    show (1 : Int) * 1 = 1
    rw [Int.one_mul]
  have hA : Asm d (ZV.v1 true v) (ZV.v1 true w) = (0 : Int) := rfl
  have hN : sumI (fun u => Asm d (ZV.v1 true v) (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v1 true w) +
      Asm d (ZV.v1 true v) (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v1 true w)) =
      (if v = w then (1 : Int) else 0) := by
    have per : ∀ u : Fin 7, Asm d (ZV.v1 true v) (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v1 true w) +
        Asm d (ZV.v1 true v) (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v1 true w) =
        (if v = u then (1 : Int) else 0) * (if w = u then (1 : Int) else 0) := by
      intro u
      show (0 : Int) * 0 + (if v = u then (1 : Int) else 0) * (if w = u then (1 : Int) else 0)
        = (if v = u then (1 : Int) else 0) * (if w = u then (1 : Int) else 0)
      rw [Int.zero_mul, Int.zero_add]
    rw [sumI_congr per, sumI_pick2 v w]
  have hF : sumI (fun o => Asm d (ZV.v1 true v) (ZV.v2 true o) * Asm d (ZV.v2 true o) (ZV.v1 true w) +
      Asm d (ZV.v1 true v) (ZV.v2 false o) * Asm d (ZV.v2 false o) (ZV.v1 true w)) =
      sumI (fun o => Bsame d v o * Bsame d w o + Bopp d v o * Bopp d w o) :=
    sumI_congr (fun o => rfl)
  rw [h0, hN, hF, hA]
  by_cases hvw : v = w
  · repeat rw [if_pos hvw]
    omega
  · repeat rw [if_neg hvw]
    omega

/-- The (u⁺ᵥ, u⁻𝓌) cell: (A²) = 1 + Σ_o (Bsame Bopp' + Bopp Bsame').
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res11tf (d : AsData) (v w : Fin 7) :
    Res d (ZV.v1 true v) (ZV.v1 false w) =
      sumI (fun o => Bsame d v o * Bopp d w o + Bopp d v o * Bsame d w o)
        + (if v = w then 1 else 0) - 1 := by
  unfold Res
  rw [AsmSq_unfold, if12_v1tf v w]
  have h0 : Asm d (ZV.v1 true v) ZV.va * Asm d ZV.va (ZV.v1 false w) = (1 : Int) := by
    show (1 : Int) * 1 = 1
    rw [Int.one_mul]
  have hA : Asm d (ZV.v1 true v) (ZV.v1 false w) = (if v = w then (1 : Int) else 0) := by
    show (if v = w then (1 : Int) else 0) = (if v = w then (1 : Int) else 0)
    rfl
  have hN : sumI (fun u => Asm d (ZV.v1 true v) (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v1 false w) +
      Asm d (ZV.v1 true v) (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v1 false w)) =
      (0 : Int) := by
    have per : ∀ u : Fin 7, Asm d (ZV.v1 true v) (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v1 false w) +
        Asm d (ZV.v1 true v) (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v1 false w) =
        (0 : Int) := by
      intro u
      show (0 : Int) * (if u = w then (1 : Int) else 0) + (if v = u then (1 : Int) else 0) * 0 = 0
      rw [Int.zero_mul, Int.mul_zero, Int.add_zero]
    rw [sumI_congr per, sumI_zero]
  have hF : sumI (fun o => Asm d (ZV.v1 true v) (ZV.v2 true o) * Asm d (ZV.v2 true o) (ZV.v1 false w) +
      Asm d (ZV.v1 true v) (ZV.v2 false o) * Asm d (ZV.v2 false o) (ZV.v1 false w)) =
      sumI (fun o => Bsame d v o * Bopp d w o + Bopp d v o * Bsame d w o) :=
    sumI_congr (fun o => rfl)
  rw [h0, hN, hF, hA]
  by_cases hvw : v = w
  · repeat rw [if_pos hvw]
    omega
  · repeat rw [if_neg hvw]
    omega

/-- The ± expansion of the N₁ × N₁ cells: the star cells of the assembly are
    the (2,2)+ cell EEᵀ = 10·I₇ + 2·J₇ (lift_p63's corrected coefficient, not
    the consultant's 8·I₇ + 4·J₇) and the (1,1)− cell B₋B₋ᵀ = 12·I₇.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem shapes_11 (d : AsData) (h : AsHyp d) (v w : Fin 7) :
    (Res d (ZV.v1 true v) (ZV.v1 true w) = 0 ∧
      Res d (ZV.v1 true v) (ZV.v1 false w) = 0) ↔
    (sumI (fun o => Estr d v o * Estr d w o) = (if v = w then 12 else 2) ∧
      sumI (fun o => d.bm v o * d.bm w o) = (if v = w then 12 else 0)) := by
  have e1 := res11tt d v w
  have e2 := res11tf d v w
  have hE : sumI (fun o => Estr d v o * Estr d w o) =
      sumI (fun o => Bsame d v o * Bsame d w o + Bopp d v o * Bopp d w o) +
        sumI (fun o => Bsame d v o * Bopp d w o + Bopp d v o * Bsame d w o) := by
    rw [← sumI_add]
    apply sumI_congr
    intro o
    rw [show Estr d v o = Bsame d v o + Bopp d v o from rfl,
      show Estr d w o = Bsame d w o + Bopp d w o from rfl, mul_add4I]
  have hB : sumI (fun o => d.bm v o * d.bm w o) =
      sumI (fun o => Bsame d v o * Bsame d w o + Bopp d v o * Bopp d w o) -
        sumI (fun o => Bsame d v o * Bopp d w o + Bopp d v o * Bsame d w o) := by
    rw [← sumI_sub]
    apply sumI_congr
    intro o
    rw [(Bsame_sub_Bopp d h v o).symm, (Bsame_sub_Bopp d h w o).symm, mul_sub4I]
  rw [pair_zero_iff]
  rw [e1, e2]
  by_cases hvw : v = w
  · rw [if_pos hvw] at e1 e2
    repeat rw [if_pos hvw]
    exact ⟨fun hh => ⟨by omega, by omega⟩, fun hh => ⟨by omega, by omega⟩⟩
  · rw [if_neg hvw] at e1 e2
    repeat rw [if_neg hvw]
    exact ⟨fun hh => ⟨by omega, by omega⟩, fun hh => ⟨by omega, by omega⟩⟩

/-! ### The a × N₂ cell family (the a-column of the far block) -/

theorem v1v2_ne (v : Fin 7) (o : Fin 42) : ¬ (ZV.v1 true v = ZV.v2 true o) := by
  intro e
  exact ZV.noConfusion e

theorem va_ne_v2 (s : Bool) (o : Fin 42) : ¬ (ZV.va = ZV.v2 s o) := by
  intro e
  exact ZV.noConfusion e

theorem if12_va_v2 (s : Bool) (o : Fin 42) :
    (if ZV.va = ZV.v2 s o then (12 : Int) else 0) = 0 :=
  if_neg (va_ne_v2 s o)

theorem if12_v1t_v2 (s : Bool) (v : Fin 7) (o : Fin 42) :
    (if ZV.v1 true v = ZV.v2 s o then (12 : Int) else 0) = 0 := by
  cases s
  · rw [if_neg (fun e => ZV.noConfusion (e : ZV.v1 true v = ZV.v2 false o))]
  · rw [if_neg (v1v2_ne v o)]

/-- The (a, x) cells: (A²)(a, x) = Σ_v E v o; the residual is the a-column
    cell Σ_v E v o − 2.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res_va_v2 (d : AsData) (s : Bool) (o : Fin 42) :
    Res d ZV.va (ZV.v2 s o) = sumI (fun v => Estr d v o) - 2 := by
  unfold Res
  rw [AsmSq_unfold, if12_va_v2 s o]
  have h0 : Asm d ZV.va ZV.va * Asm d ZV.va (ZV.v2 s o) = (0 : Int) := by
    cases s <;> show (0 : Int) * 0 = 0 <;> omega
  have hA : Asm d ZV.va (ZV.v2 s o) = (0 : Int) := by cases s <;> rfl
  have hF : sumI (fun w => Asm d ZV.va (ZV.v2 true w) * Asm d (ZV.v2 true w) (ZV.v2 s o) +
      Asm d ZV.va (ZV.v2 false w) * Asm d (ZV.v2 false w) (ZV.v2 s o)) = (0 : Int) := by
    have per : ∀ w : Fin 42, Asm d ZV.va (ZV.v2 true w) * Asm d (ZV.v2 true w) (ZV.v2 s o) +
        Asm d ZV.va (ZV.v2 false w) * Asm d (ZV.v2 false w) (ZV.v2 s o) = (0 : Int) := by
      intro w
      cases s with
      | false => show (0 : Int) * Yf d w o + 0 * Xf d w o = 0; omega
      | true => show (0 : Int) * Xf d w o + 0 * Yf d o w = 0; omega
    rw [sumI_congr per, sumI_zero]
  have hN : sumI (fun v => Asm d ZV.va (ZV.v1 true v) * Asm d (ZV.v1 true v) (ZV.v2 s o) +
      Asm d ZV.va (ZV.v1 false v) * Asm d (ZV.v1 false v) (ZV.v2 s o)) =
      sumI (fun v => Estr d v o) := by
    have per : ∀ v : Fin 7, Asm d ZV.va (ZV.v1 true v) * Asm d (ZV.v1 true v) (ZV.v2 s o) +
        Asm d ZV.va (ZV.v1 false v) * Asm d (ZV.v1 false v) (ZV.v2 s o) = Estr d v o := by
      intro v
      rw [show Estr d v o = Bsame d v o + Bopp d v o from rfl]
      cases s with
      | false => show (1 : Int) * Bopp d v o + 1 * Bsame d v o = Bsame d v o + Bopp d v o; omega
      | true => show (1 : Int) * Bsame d v o + 1 * Bopp d v o = Bsame d v o + Bopp d v o; omega
    rw [sumI_congr per]
  rw [h0, hN, hF, hA]
  show (0 : Int) + sumI (fun v => Estr d v o) + 0 + 0 - 0 - 2 =
    sumI (fun v => Estr d v o) - 2
  omega

/-! ### The N₁ × N₂ cell families (the (U_e) and (S_o) cells) -/

/-- The (u⁺ᵥ, x⁺ₒ) cell.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res12tt (d : AsData) (v : Fin 7) (o : Fin 42) :
    Res d (ZV.v1 true v) (ZV.v2 true o) =
      Bopp d v o + sumI (fun o' => Bsame d v o' * Xf d o' o + Bopp d v o' * Yf d o o') +
        Bsame d v o - 2 := by
  unfold Res
  rw [AsmSq_unfold, if12_v1t_v2 true v o]
  have h0 : Asm d (ZV.v1 true v) ZV.va * Asm d ZV.va (ZV.v2 true o) = (0 : Int) := by
    show (1 : Int) * 0 = 0
    omega
  have hA : Asm d (ZV.v1 true v) (ZV.v2 true o) = Bsame d v o := rfl
  have hN : sumI (fun u => Asm d (ZV.v1 true v) (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v2 true o) +
      Asm d (ZV.v1 true v) (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v2 true o)) =
      Bopp d v o := by
    have per : ∀ u : Fin 7, Asm d (ZV.v1 true v) (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v2 true o) +
        Asm d (ZV.v1 true v) (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v2 true o) =
        (if v = u then (1 : Int) else 0) * Bopp d u o := by
      intro u
      show (0 : Int) * Bsame d u o + (if v = u then (1 : Int) else 0) * Bopp d u o =
        (if v = u then (1 : Int) else 0) * Bopp d u o
      omega
    rw [sumI_congr per]
    exact sumI_pickmul v (fun u => Bopp d u o)
  have hF : sumI (fun o' => Asm d (ZV.v1 true v) (ZV.v2 true o') * Asm d (ZV.v2 true o') (ZV.v2 true o) +
      Asm d (ZV.v1 true v) (ZV.v2 false o') * Asm d (ZV.v2 false o') (ZV.v2 true o)) =
      sumI (fun o' => Bsame d v o' * Xf d o' o + Bopp d v o' * Yf d o o') :=
    sumI_congr (fun o' => rfl)
  rw [h0, hN, hF, hA]
  omega

/-- The (u⁺ᵥ, x⁻ₒ) cell.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res12tf (d : AsData) (v : Fin 7) (o : Fin 42) :
    Res d (ZV.v1 true v) (ZV.v2 false o) =
      Bsame d v o + sumI (fun o' => Bsame d v o' * Yf d o' o + Bopp d v o' * Xf d o' o) +
        Bopp d v o - 2 := by
  unfold Res
  rw [AsmSq_unfold, if12_v1t_v2 false v o]
  have h0 : Asm d (ZV.v1 true v) ZV.va * Asm d ZV.va (ZV.v2 false o) = (0 : Int) := by
    show (1 : Int) * 0 = 0
    omega
  have hA : Asm d (ZV.v1 true v) (ZV.v2 false o) = Bopp d v o := rfl
  have hN : sumI (fun u => Asm d (ZV.v1 true v) (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v2 false o) +
      Asm d (ZV.v1 true v) (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v2 false o)) =
      Bsame d v o := by
    have per : ∀ u : Fin 7, Asm d (ZV.v1 true v) (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v2 false o) +
        Asm d (ZV.v1 true v) (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v2 false o) =
        (if v = u then (1 : Int) else 0) * Bsame d u o := by
      intro u
      show (0 : Int) * Bopp d u o + (if v = u then (1 : Int) else 0) * Bsame d u o =
        (if v = u then (1 : Int) else 0) * Bsame d u o
      omega
    rw [sumI_congr per]
    exact sumI_pickmul v (fun u => Bsame d u o)
  have hF : sumI (fun o' => Asm d (ZV.v1 true v) (ZV.v2 true o') * Asm d (ZV.v2 true o') (ZV.v2 false o) +
      Asm d (ZV.v1 true v) (ZV.v2 false o') * Asm d (ZV.v2 false o') (ZV.v2 false o)) =
      sumI (fun o' => Bsame d v o' * Yf d o' o + Bopp d v o' * Xf d o' o) :=
    sumI_congr (fun o' => rfl)
  rw [h0, hN, hF, hA]
  omega

/-- Per-term positive identity for the ± expansion of the N₁ × N₂ cells:
    sum of the two sector products at (v, o, o').
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem far12_sum (d : AsData) (h : AsHyp d) (v : Fin 7) (o o' : Fin 42) :
    Bsame d v o' * Xf d o' o + Bopp d v o' * Yf d o o' +
      (Bsame d v o' * Yf d o' o + Bopp d v o' * Xf d o' o) =
      Estr d v o' * Qf d o' o := by
  rw [show Estr d v o' = Bsame d v o' + Bopp d v o' from rfl,
    (Xf_add_Yf d o' o).symm, mul_add4I, Yf_symm d h o o']

/-- Per-term negative identity for the ± expansion.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem far12_diff (d : AsData) (h : AsHyp d) (v : Fin 7) (o o' : Fin 42) :
    Bsame d v o' * Xf d o' o + Bopp d v o' * Yf d o o' -
      (Bsame d v o' * Yf d o' o + Bopp d v o' * Xf d o' o) =
      d.bm v o' * d.am o' o := by
  rw [Yf_symm d h o o', (Bsame_sub_Bopp d h v o').symm,
    (Xf_sub_Yf d h o' o).symm, mul_sub4I]

/-- The ± expansion of the N₁ × N₂ cells: the (U_e) cell
    Σ_w E v w · Qf w o + 2 · E v o = 4 and the (S_o) cell
    Σ_w B₋ v w · A₂⁻ w o = 0 (lift_p63 equations 6 and 10).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem shapes_12 (d : AsData) (h : AsHyp d) (v : Fin 7) (o : Fin 42) :
    (Res d (ZV.v1 true v) (ZV.v2 true o) = 0 ∧
      Res d (ZV.v1 true v) (ZV.v2 false o) = 0) ↔
    (sumI (fun o' => Estr d v o' * Qf d o' o) + 2 * Estr d v o = 4 ∧
      sumI (fun o' => d.bm v o' * d.am o' o) = 0) := by
  have e1 := res12tt d v o
  have e2 := res12tf d v o
  have hs : sumI (fun o' => Bsame d v o' * Xf d o' o + Bopp d v o' * Yf d o o') +
      sumI (fun o' => Bsame d v o' * Yf d o' o + Bopp d v o' * Xf d o' o) =
      sumI (fun o' => Estr d v o' * Qf d o' o) := by
    rw [← sumI_add]
    exact sumI_congr (fun o' => far12_sum d h v o o')
  have hd : sumI (fun o' => Bsame d v o' * Xf d o' o + Bopp d v o' * Yf d o o') -
      sumI (fun o' => Bsame d v o' * Yf d o' o + Bopp d v o' * Xf d o' o) =
      sumI (fun o' => d.bm v o' * d.am o' o) := by
    rw [← sumI_sub]
    exact sumI_congr (fun o' => far12_diff d h v o o')
  rw [pair_zero_iff]
  rw [e1, e2]
  have hE : Estr d v o = Bsame d v o + Bopp d v o := rfl
  constructor
  · intro hh
    obtain ⟨hh1, hh2⟩ := hh
    exact ⟨by omega, by omega⟩
  · intro hh
    obtain ⟨hh1, hh2⟩ := hh
    exact ⟨by omega, by omega⟩

/-! ### The N₂ × N₂ cell families (the (U) and (S) cells) -/

theorem v2t_inj2 (o o' : Fin 42) (e : ZV.v2 true o = ZV.v2 true o') : o = o' := by
  rw [ZV.v2.injEq] at e
  exact e.2

/-- The (x⁺ₒ, x⁺ₒ') diagonal indicator.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem if12_v2t (o o' : Fin 42) :
    (if ZV.v2 true o = ZV.v2 true o' then (12 : Int) else 0) =
      if o = o' then 12 else 0 := by
  by_cases h : o = o'
  · rw [if_pos (congrArg (ZV.v2 true) h), if_pos h]
  · rw [if_neg (fun e => h (v2t_inj2 o o' e)), if_neg h]

/-- PROVED (choice-free): axioms [propext]. -/
theorem if12_v2t_v2f (o o' : Fin 42) :
    (if ZV.v2 true o = ZV.v2 false o' then (12 : Int) else 0) = 0 := by
  rw [if_neg (fun e => by injection e with hb _; exact Bool.noConfusion hb)]

/-- The (x⁺ₒ, x⁺ₒ') cell.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res22tt (d : AsData) (o o' : Fin 42) :
    Res d (ZV.v2 true o) (ZV.v2 true o') =
      sumI (fun u => Bsame d u o * Bsame d u o' + Bopp d u o * Bopp d u o') +
      sumI (fun w => Xf d o w * Xf d w o' + Yf d o w * Yf d o' w) +
      Xf d o o' - (if o = o' then 12 else 0) - 2 := by
  unfold Res
  rw [AsmSq_unfold, if12_v2t o o']
  have h0 : Asm d (ZV.v2 true o) ZV.va * Asm d ZV.va (ZV.v2 true o') = (0 : Int) := by
    show (0 : Int) * 0 = 0
    omega
  have hA : Asm d (ZV.v2 true o) (ZV.v2 true o') = Xf d o o' := rfl
  have hN : sumI (fun u => Asm d (ZV.v2 true o) (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v2 true o') +
      Asm d (ZV.v2 true o) (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v2 true o')) =
      sumI (fun u => Bsame d u o * Bsame d u o' + Bopp d u o * Bopp d u o') :=
    sumI_congr (fun u => rfl)
  have hF : sumI (fun w => Asm d (ZV.v2 true o) (ZV.v2 true w) * Asm d (ZV.v2 true w) (ZV.v2 true o') +
      Asm d (ZV.v2 true o) (ZV.v2 false w) * Asm d (ZV.v2 false w) (ZV.v2 true o')) =
      sumI (fun w => Xf d o w * Xf d w o' + Yf d o w * Yf d o' w) :=
    sumI_congr (fun w => rfl)
  rw [h0, hN, hF, hA]
  omega

/-- The (x⁺ₒ, x⁻ₒ') cell.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res22tf (d : AsData) (o o' : Fin 42) :
    Res d (ZV.v2 true o) (ZV.v2 false o') =
      sumI (fun u => Bsame d u o * Bopp d u o' + Bopp d u o * Bsame d u o') +
      sumI (fun w => Xf d o w * Yf d w o' + Yf d o w * Xf d w o') +
      Yf d o o' - 2 := by
  unfold Res
  rw [AsmSq_unfold, if12_v2t_v2f o o']
  have h0 : Asm d (ZV.v2 true o) ZV.va * Asm d ZV.va (ZV.v2 false o') = (0 : Int) := by
    show (0 : Int) * 0 = 0
    omega
  have hA : Asm d (ZV.v2 true o) (ZV.v2 false o') = Yf d o o' := rfl
  have hN : sumI (fun u => Asm d (ZV.v2 true o) (ZV.v1 true u) * Asm d (ZV.v1 true u) (ZV.v2 false o') +
      Asm d (ZV.v2 true o) (ZV.v1 false u) * Asm d (ZV.v1 false u) (ZV.v2 false o')) =
      sumI (fun u => Bsame d u o * Bopp d u o' + Bopp d u o * Bsame d u o') :=
    sumI_congr (fun u => rfl)
  have hF : sumI (fun w => Asm d (ZV.v2 true o) (ZV.v2 true w) * Asm d (ZV.v2 true w) (ZV.v2 false o') +
      Asm d (ZV.v2 true o) (ZV.v2 false w) * Asm d (ZV.v2 false w) (ZV.v2 false o')) =
      sumI (fun w => Xf d o w * Yf d w o' + Yf d o w * Xf d w o') :=
    sumI_congr (fun w => rfl)
  rw [h0, hN, hF, hA]
  omega

/-- Per-term positive identity for the N₁-sectors of the ± expansion (EᵀE).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem near22_sum (d : AsData) (v : Fin 7) (o o' : Fin 42) :
    (Bsame d v o * Bsame d v o' + Bopp d v o * Bopp d v o') +
      (Bsame d v o * Bopp d v o' + Bopp d v o * Bsame d v o') =
      Estr d v o * Estr d v o' := by
  rw [show Estr d v o = Bsame d v o + Bopp d v o from rfl,
    show Estr d v o' = Bsame d v o' + Bopp d v o' from rfl, mul_add4I]

/-- Per-term negative identity for the N₁-sectors (B₋ᵀB₋).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem near22_diff (d : AsData) (h : AsHyp d) (v : Fin 7) (o o' : Fin 42) :
    (Bsame d v o * Bsame d v o' + Bopp d v o * Bopp d v o') -
      (Bsame d v o * Bopp d v o' + Bopp d v o * Bsame d v o') =
      d.bm v o * d.bm v o' := by
  rw [(Bsame_sub_Bopp d h v o).symm, (Bsame_sub_Bopp d h v o').symm, mul_sub4I]

/-- Per-term positive identity for the far sectors (Qf).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem far22_sum (d : AsData) (h : AsHyp d) (o w o' : Fin 42) :
    (Xf d o w * Xf d w o' + Yf d o w * Yf d o' w) +
      (Xf d o w * Yf d w o' + Yf d o w * Xf d w o') =
      Qf d o w * Qf d w o' := by
  rw [(Xf_add_Yf d o w).symm, (Xf_add_Yf d w o').symm, mul_add4I, Yf_symm d h o' w]

/-- Per-term negative identity for the far sectors (A₂⁻).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem far22_diff (d : AsData) (h : AsHyp d) (o w o' : Fin 42) :
    (Xf d o w * Xf d w o' + Yf d o w * Yf d o' w) -
      (Xf d o w * Yf d w o' + Yf d o w * Xf d w o') =
      d.am o w * d.am w o' := by
  rw [Yf_symm d h o' w, (Xf_sub_Yf d h o w).symm, (Xf_sub_Yf d h w o').symm, mul_sub4I]

/-- The ± expansion of the N₂ × N₂ cells: the (U) cell
    Σ_w A₂⁺ o w · A₂⁺ w o' + A₂⁺ o o' + (EᵀE) o o' = 12·δ + 4 and the (S) cell
    Σ_w A₂⁻ o w · A₂⁻ w o' + A₂⁻ o o' + (B₋ᵀB₋) o o' = 12·δ
    (lift_p63 equations 5 and 9; the (U) form is exactly `QuotientSystem`
    conjunct 5 with Mq = EᵀE, the (S) form exactly conjunct 9 with
    G = B₋ᵀB₋).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem shapes_22 (d : AsData) (h : AsHyp d) (o o' : Fin 42) :
    (Res d (ZV.v2 true o) (ZV.v2 true o') = 0 ∧
      Res d (ZV.v2 true o) (ZV.v2 false o') = 0) ↔
    ((sumI (fun w => Qf d o w * Qf d w o') + Qf d o o' +
        sumI (fun v => Estr d v o * Estr d v o') = (if o = o' then 16 else 4)) ∧
      (sumI (fun w => d.am o w * d.am w o') + d.am o o' +
        sumI (fun v => d.bm v o * d.bm v o') = (if o = o' then 12 else 0))) := by
  have e1 := res22tt d o o'
  have e2 := res22tf d o o'
  have hsN : sumI (fun u => Bsame d u o * Bsame d u o' + Bopp d u o * Bopp d u o') +
      sumI (fun u => Bsame d u o * Bopp d u o' + Bopp d u o * Bsame d u o') =
      sumI (fun v => Estr d v o * Estr d v o') := by
    rw [← sumI_add]
    exact sumI_congr (fun u => near22_sum d u o o')
  have hdN : sumI (fun u => Bsame d u o * Bsame d u o' + Bopp d u o * Bopp d u o') -
      sumI (fun u => Bsame d u o * Bopp d u o' + Bopp d u o * Bsame d u o') =
      sumI (fun v => d.bm v o * d.bm v o') := by
    rw [← sumI_sub]
    exact sumI_congr (fun u => near22_diff d h u o o')
  have hsF : sumI (fun w => Xf d o w * Xf d w o' + Yf d o w * Yf d o' w) +
      sumI (fun w => Xf d o w * Yf d w o' + Yf d o w * Xf d w o') =
      sumI (fun w => Qf d o w * Qf d w o') := by
    rw [← sumI_add]
    exact sumI_congr (fun w => far22_sum d h o w o')
  have hdF : sumI (fun w => Xf d o w * Xf d w o' + Yf d o w * Yf d o' w) -
      sumI (fun w => Xf d o w * Yf d w o' + Yf d o w * Xf d w o') =
      sumI (fun w => d.am o w * d.am w o') := by
    rw [← sumI_sub]
    exact sumI_congr (fun w => far22_diff d h o w o')
  have hQ : Qf d o o' = Xf d o o' + Yf d o o' := Xf_add_Yf d o o'
  have hA : Xf d o o' - Yf d o o' = d.am o o' := Xf_sub_Yf d h o o'
  rw [pair_zero_iff]
  rw [e1, e2]
  by_cases hoo : o = o'
  · rw [if_pos hoo] at e1
    rw [pair_zero_iff, if_pos hoo, if_pos hoo]
    constructor
    · intro hh
      obtain ⟨hh1, hh2⟩ := hh
      exact ⟨by omega, by omega⟩
    · intro hh
      obtain ⟨hh1, hh2⟩ := hh
      exact ⟨by omega, by omega⟩
  · rw [if_neg hoo] at e1
    rw [pair_zero_iff, if_neg hoo, if_neg hoo]
    constructor
    · intro hh
      obtain ⟨hh1, hh2⟩ := hh
      exact ⟨by omega, by omega⟩
    · intro hh
      obtain ⟨hh1, hh2⟩ := hh
      exact ⟨by omega, by omega⟩

/-! ## The full cell system (L2, L3) -/

/-- The 99² cells reduce to the seven representative families: the (a, x⁺)
    cells, the four N₁-N₁/N₁-N₂ sign pairs and the two N₂-N₂ sign pairs.  The
    (a, a) and (a, u) cells are discharged unconditionally by `res_va_va` and
    `res_va_v1` (star identities); all other cells follow from symmetry,
    t-equivariance and sign flipping.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem res_all_iff_families (d : AsData) (h : AsHyp d) :
    (∀ x y : ZV, Res d x y = 0) ↔
    ((∀ o : Fin 42, Res d ZV.va (ZV.v2 true o) = 0) ∧
     (∀ v w : Fin 7, Res d (ZV.v1 true v) (ZV.v1 true w) = 0) ∧
     (∀ v w : Fin 7, Res d (ZV.v1 true v) (ZV.v1 false w) = 0) ∧
     (∀ v : Fin 7, ∀ o : Fin 42, Res d (ZV.v1 true v) (ZV.v2 true o) = 0) ∧
     (∀ v : Fin 7, ∀ o : Fin 42, Res d (ZV.v1 true v) (ZV.v2 false o) = 0) ∧
     (∀ o o' : Fin 42, Res d (ZV.v2 true o) (ZV.v2 true o') = 0) ∧
     (∀ o o' : Fin 42, Res d (ZV.v2 true o) (ZV.v2 false o') = 0)) := by
  constructor
  · intro hf
    exact ⟨fun o => hf ZV.va (ZV.v2 true o), fun v w => hf (ZV.v1 true v) (ZV.v1 true w),
      fun v w => hf (ZV.v1 true v) (ZV.v1 false w),
      fun v o => hf (ZV.v1 true v) (ZV.v2 true o),
      fun v o => hf (ZV.v1 true v) (ZV.v2 false o),
      fun o o' => hf (ZV.v2 true o) (ZV.v2 true o'),
      fun o o' => hf (ZV.v2 true o) (ZV.v2 false o')⟩
  · rintro ⟨f2, f33, f34, f51, f61, f71, f81⟩
    intro x y
    cases x with
    | va =>
      cases y with
      | va => exact res_va_va d
      | v1 s v => exact res_va_v1 d s v
      | v2 s o =>
        cases s with
        | false =>
          have ht := res_tswap d h ZV.va (ZV.v2 false o)
          rw [tinv_va, tinv_v2f] at ht
          exact ht.trans (f2 o)
        | true => exact f2 o
    | v1 s v =>
      cases y with
      | va =>
        rw [res_symm d h]
        exact res_va_v1 d s v
      | v1 r w =>
        cases s with
        | false =>
          cases r with
          | false =>
            have ht := res_tinv d h (ZV.v1 true v) (ZV.v1 true w)
            exact ht.trans (f33 v w)
          | true =>
            have ht := res_tswap d h (ZV.v1 true v) (ZV.v1 true w)
            exact ht.trans (f34 v w)
        | true =>
          cases r with
          | false => exact f34 v w
          | true => exact f33 v w
      | v2 r o =>
        cases s with
        | false =>
          cases r with
          | false =>
            have ht := res_tinv d h (ZV.v1 true v) (ZV.v2 true o)
            exact ht.trans (f51 v o)
          | true =>
            have ht := res_tswap d h (ZV.v1 true v) (ZV.v2 true o)
            exact ht.trans (f61 v o)
        | true =>
          cases r with
          | false => exact f61 v o
          | true => exact f51 v o
    | v2 s o =>
      cases y with
      | va =>
        rw [res_symm d h]
        cases s with
        | false =>
          have ht := res_tswap d h ZV.va (ZV.v2 false o)
          rw [tinv_va, tinv_v2f] at ht
          exact ht.trans (f2 o)
        | true => exact f2 o
      | v1 r v =>
        rw [res_symm d h]
        cases s with
        | false =>
          cases r with
          | false =>
            have ht := res_tinv d h (ZV.v1 true v) (ZV.v2 true o)
            exact ht.trans (f51 v o)
          | true => exact f61 v o
        | true =>
          cases r with
          | false =>
            have ht := res_tswap d h (ZV.v1 true v) (ZV.v2 true o)
            rw [tinv_v1t, tinv_v2t] at ht
            exact ht.trans (f61 v o)
          | true => exact f51 v o
      | v2 r o' =>
        cases s with
        | false =>
          cases r with
          | false =>
            have ht := res_tinv d h (ZV.v2 true o) (ZV.v2 true o')
            exact ht.trans (f71 o o')
          | true =>
            have ht := res_tswap d h (ZV.v2 true o) (ZV.v2 true o')
            exact ht.trans (f81 o o')
        | true =>
          cases r with
          | false => exact f81 o o'
          | true => exact f71 o o'

/-- The pair index type of the 49 sign pairs (7 N₁ pairs, 42 N₂ pairs). -/
inductive Px where
  | p1 (v : Fin 7) : Px
  | p2 (o : Fin 42) : Px

/-- The pair vertex of index `α` with sign `s`. -/
def pvx (s : Bool) : Px → ZV
  | .p1 v => .v1 s v
  | .p2 o => .v2 s o

/-- Block-plus cell sum at the pair coordinates (the U₊ coordinates without
    the 1/√2 normalization).
    Choice-free definition. -/
def sumres (d : AsData) (α β : Px) : Int :=
  Res d (pvx true α) (pvx true β) + Res d (pvx true α) (pvx false β)

/-- Block-minus cell difference at the pair coordinates (the U₋ coordinates).
    Choice-free definition. -/
def diffres (d : AsData) (α β : Px) : Int :=
  Res d (pvx true α) (pvx true β) - Res d (pvx true α) (pvx false β)

/-- **L2**: the full SRG cell system on the 99² cells is the pair of block
    equations of the orthogonal (unnormalized, hence √2-free) change of
    basis U₊ ⊕ U₋.  `sumres` is the U₊ matrix of the residual on the pair
    coordinates, `diffres` the U₋ matrix, and the a-row of the U₊ block is
    the (a, x⁺) cell family (the (a, a) and (a, u) cells are unconditional
    star identities).  Nothing about Q is needed: ⟨p⁺+p⁻, Res (q⁺+q⁻)⟩ =
    2·sumres, ⟨p⁺−p⁻, Res (q⁺−q⁻)⟩ = 2·diffres, and the mixed pairings
    vanish by t-commutation (`res_tswap`).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem srg_iff_block_pm (d : AsData) (h : AsHyp d) :
    (∀ x y : ZV, Res d x y = 0) ↔
    ((∀ o : Fin 42, Res d ZV.va (ZV.v2 true o) = 0) ∧
      ∀ α β : Px, sumres d α β = 0) ∧
    (∀ α β : Px, diffres d α β = 0) := by
  rw [res_all_iff_families d h]
  constructor
  · rintro ⟨f2, f33, f34, f51, f61, f71, f81⟩
    refine ⟨⟨f2, ?_⟩, ?_⟩
    · intro α β
      cases α with
      | p1 v =>
        cases β with
        | p1 w =>
          show Res d (ZV.v1 true v) (ZV.v1 true w) + Res d (ZV.v1 true v) (ZV.v1 false w) = 0
          have h1 := f33 v w
          have h2 := f34 v w
          omega
        | p2 o =>
          show Res d (ZV.v1 true v) (ZV.v2 true o) + Res d (ZV.v1 true v) (ZV.v2 false o) = 0
          have h1 := f51 v o
          have h2 := f61 v o
          omega
      | p2 o =>
        cases β with
        | p1 v =>
          show Res d (ZV.v2 true o) (ZV.v1 true v) + Res d (ZV.v2 true o) (ZV.v1 false v) = 0
          rw [res_symm d h (ZV.v2 true o) (ZV.v1 true v), res_symm d h (ZV.v2 true o) (ZV.v1 false v)]
          have ht := res_tswap d h (ZV.v1 true v) (ZV.v2 true o)
          rw [tinv_v1t, tinv_v2t] at ht
          have h1 := f51 v o
          have h2 := f61 v o
          omega
        | p2 o' =>
          show Res d (ZV.v2 true o) (ZV.v2 true o') + Res d (ZV.v2 true o) (ZV.v2 false o') = 0
          have h1 := f71 o o'
          have h2 := f81 o o'
          omega
    · intro α β
      cases α with
      | p1 v =>
        cases β with
        | p1 w =>
          show Res d (ZV.v1 true v) (ZV.v1 true w) - Res d (ZV.v1 true v) (ZV.v1 false w) = 0
          have h1 := f33 v w
          have h2 := f34 v w
          omega
        | p2 o =>
          show Res d (ZV.v1 true v) (ZV.v2 true o) - Res d (ZV.v1 true v) (ZV.v2 false o) = 0
          have h1 := f51 v o
          have h2 := f61 v o
          omega
      | p2 o =>
        cases β with
        | p1 v =>
          show Res d (ZV.v2 true o) (ZV.v1 true v) - Res d (ZV.v2 true o) (ZV.v1 false v) = 0
          rw [res_symm d h (ZV.v2 true o) (ZV.v1 true v), res_symm d h (ZV.v2 true o) (ZV.v1 false v)]
          have ht := res_tswap d h (ZV.v1 true v) (ZV.v2 true o)
          rw [tinv_v1t, tinv_v2t] at ht
          have h1 := f51 v o
          have h2 := f61 v o
          omega
        | p2 o' =>
          show Res d (ZV.v2 true o) (ZV.v2 true o') - Res d (ZV.v2 true o) (ZV.v2 false o') = 0
          have h1 := f71 o o'
          have h2 := f81 o o'
          omega
  · rintro ⟨⟨f2, hs⟩, hd⟩
    have h33 : ∀ v w : Fin 7, Res d (ZV.v1 true v) (ZV.v1 true w) = 0 := by
      intro v w
      have h1 := hs (Px.p1 v) (Px.p1 w)
      have h2 := hd (Px.p1 v) (Px.p1 w)
      have hs' : Res d (ZV.v1 true v) (ZV.v1 true w) + Res d (ZV.v1 true v) (ZV.v1 false w) = 0 := h1
      have hd' : Res d (ZV.v1 true v) (ZV.v1 true w) - Res d (ZV.v1 true v) (ZV.v1 false w) = 0 := h2
      omega
    have h34 : ∀ v w : Fin 7, Res d (ZV.v1 true v) (ZV.v1 false w) = 0 := by
      intro v w
      have h1 := hs (Px.p1 v) (Px.p1 w)
      have h2 := hd (Px.p1 v) (Px.p1 w)
      have hs' : Res d (ZV.v1 true v) (ZV.v1 true w) + Res d (ZV.v1 true v) (ZV.v1 false w) = 0 := h1
      have hd' : Res d (ZV.v1 true v) (ZV.v1 true w) - Res d (ZV.v1 true v) (ZV.v1 false w) = 0 := h2
      omega
    have h51 : ∀ v : Fin 7, ∀ o : Fin 42, Res d (ZV.v1 true v) (ZV.v2 true o) = 0 := by
      intro v o
      have h1 := hs (Px.p1 v) (Px.p2 o)
      have h2 := hd (Px.p1 v) (Px.p2 o)
      have hs' : Res d (ZV.v1 true v) (ZV.v2 true o) + Res d (ZV.v1 true v) (ZV.v2 false o) = 0 := h1
      have hd' : Res d (ZV.v1 true v) (ZV.v2 true o) - Res d (ZV.v1 true v) (ZV.v2 false o) = 0 := h2
      omega
    have h61 : ∀ v : Fin 7, ∀ o : Fin 42, Res d (ZV.v1 true v) (ZV.v2 false o) = 0 := by
      intro v o
      have h1 := hs (Px.p1 v) (Px.p2 o)
      have h2 := hd (Px.p1 v) (Px.p2 o)
      have hs' : Res d (ZV.v1 true v) (ZV.v2 true o) + Res d (ZV.v1 true v) (ZV.v2 false o) = 0 := h1
      have hd' : Res d (ZV.v1 true v) (ZV.v2 true o) - Res d (ZV.v1 true v) (ZV.v2 false o) = 0 := h2
      omega
    have h71 : ∀ o o' : Fin 42, Res d (ZV.v2 true o) (ZV.v2 true o') = 0 := by
      intro o o'
      have h1 := hs (Px.p2 o) (Px.p2 o')
      have h2 := hd (Px.p2 o) (Px.p2 o')
      have hs' : Res d (ZV.v2 true o) (ZV.v2 true o') + Res d (ZV.v2 true o) (ZV.v2 false o') = 0 := h1
      have hd' : Res d (ZV.v2 true o) (ZV.v2 true o') - Res d (ZV.v2 true o) (ZV.v2 false o') = 0 := h2
      omega
    have h81 : ∀ o o' : Fin 42, Res d (ZV.v2 true o) (ZV.v2 false o') = 0 := by
      intro o o'
      have h1 := hs (Px.p2 o) (Px.p2 o')
      have h2 := hd (Px.p2 o) (Px.p2 o')
      have hs' : Res d (ZV.v2 true o) (ZV.v2 true o') + Res d (ZV.v2 true o) (ZV.v2 false o') = 0 := h1
      have hd' : Res d (ZV.v2 true o) (ZV.v2 true o') - Res d (ZV.v2 true o) (ZV.v2 false o') = 0 := h2
      omega
    exact ⟨f2, h33, h34, h51, h61, h71, h81⟩

/-! ### L3: the cell-by-cell expansion of the block equations -/

/-- **L3**: cell by cell, the block equations of L2 are the seven shapes of
    lift_p63 §5.1 (with OUR coefficients, not the consultant's): the
    a-column cells Σ_v Est v o = 2; the corrected star cell
    EEᵀ = 10·I₇ + 2·J₇; the Gram cell B₋B₋ᵀ = 12·I₇; and the (U_e), (S_o),
    (U), (S) equations — the last three exactly `QuotientSystem` conjuncts
    6, 10, 5, 9 modulo symmetry and the definitional identities
    Mq = EᵀE, G = B₋ᵀB₋.  Each shape is thus a quotient of the L2
    equivalence, and conversely they assemble it.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem srg_iff_shapes (d : AsData) (h : AsHyp d) :
    (∀ x y : ZV, Res d x y = 0) ↔
    ((∀ o : Fin 42, sumI (fun v => Estr d v o) = 2) ∧
     (∀ v w : Fin 7,
        sumI (fun o => Estr d v o * Estr d w o) = (if v = w then 12 else 2)) ∧
     (∀ v w : Fin 7,
        sumI (fun o => d.bm v o * d.bm w o) = (if v = w then 12 else 0)) ∧
     (∀ v : Fin 7, ∀ o : Fin 42,
        sumI (fun o' => Estr d v o' * Qf d o' o) + 2 * Estr d v o = 4) ∧
     (∀ v : Fin 7, ∀ o : Fin 42,
        sumI (fun o' => d.bm v o' * d.am o' o) = 0) ∧
     (∀ o o' : Fin 42, sumI (fun w => Qf d o w * Qf d w o') + Qf d o o' +
        sumI (fun v => Estr d v o * Estr d v o') = (if o = o' then 16 else 4)) ∧
     (∀ o o' : Fin 42, sumI (fun w => d.am o w * d.am w o') + d.am o o' +
        sumI (fun v => d.bm v o * d.bm v o') = (if o = o' then 12 else 0))) := by
  rw [res_all_iff_families d h]
  constructor
  · rintro ⟨f2, f33, f34, f51, f61, f71, f81⟩
    have s1 : ∀ o : Fin 42, sumI (fun v => Estr d v o) = 2 := by
      intro o
      have he := res_va_v2 d true o
      have hf := f2 o
      rw [he] at hf
      omega
    have s2 : ∀ v w : Fin 7,
        sumI (fun o => Estr d v o * Estr d w o) = (if v = w then 12 else 2) :=
      fun v w => ((shapes_11 d h v w).mp ⟨f33 v w, f34 v w⟩).1
    have s3 : ∀ v w : Fin 7,
        sumI (fun o => d.bm v o * d.bm w o) = (if v = w then 12 else 0) :=
      fun v w => ((shapes_11 d h v w).mp ⟨f33 v w, f34 v w⟩).2
    have s4 : ∀ v : Fin 7, ∀ o : Fin 42,
        sumI (fun o' => Estr d v o' * Qf d o' o) + 2 * Estr d v o = 4 :=
      fun v o => ((shapes_12 d h v o).mp ⟨f51 v o, f61 v o⟩).1
    have s5 : ∀ v : Fin 7, ∀ o : Fin 42,
        sumI (fun o' => d.bm v o' * d.am o' o) = 0 :=
      fun v o => ((shapes_12 d h v o).mp ⟨f51 v o, f61 v o⟩).2
    have s6 : ∀ o o' : Fin 42, sumI (fun w => Qf d o w * Qf d w o') + Qf d o o' +
        sumI (fun v => Estr d v o * Estr d v o') = (if o = o' then 16 else 4) :=
      fun o o' => ((shapes_22 d h o o').mp ⟨f71 o o', f81 o o'⟩).1
    have s7 : ∀ o o' : Fin 42, sumI (fun w => d.am o w * d.am w o') + d.am o o' +
        sumI (fun v => d.bm v o * d.bm v o') = (if o = o' then 12 else 0) :=
      fun o o' => ((shapes_22 d h o o').mp ⟨f71 o o', f81 o o'⟩).2
    exact ⟨s1, s2, s3, s4, s5, s6, s7⟩
  · rintro ⟨s1, s2, s3, s4, s5, s6, s7⟩
    have f2 : ∀ o : Fin 42, Res d ZV.va (ZV.v2 true o) = 0 := by
      intro o
      rw [res_va_v2 d true o]
      have := s1 o
      omega
    have f33 : ∀ v w : Fin 7, Res d (ZV.v1 true v) (ZV.v1 true w) = 0 :=
      fun v w => ((shapes_11 d h v w).mpr ⟨s2 v w, s3 v w⟩).1
    have f34 : ∀ v w : Fin 7, Res d (ZV.v1 true v) (ZV.v1 false w) = 0 :=
      fun v w => ((shapes_11 d h v w).mpr ⟨s2 v w, s3 v w⟩).2
    have f51 : ∀ v : Fin 7, ∀ o : Fin 42, Res d (ZV.v1 true v) (ZV.v2 true o) = 0 :=
      fun v o => ((shapes_12 d h v o).mpr ⟨s4 v o, s5 v o⟩).1
    have f61 : ∀ v : Fin 7, ∀ o : Fin 42, Res d (ZV.v1 true v) (ZV.v2 false o) = 0 :=
      fun v o => ((shapes_12 d h v o).mpr ⟨s4 v o, s5 v o⟩).2
    have f71 : ∀ o o' : Fin 42, Res d (ZV.v2 true o) (ZV.v2 true o') = 0 :=
      fun o o' => ((shapes_22 d h o o').mpr ⟨s6 o o', s7 o o'⟩).1
    have f81 : ∀ o o' : Fin 42, Res d (ZV.v2 true o) (ZV.v2 false o') = 0 :=
      fun o o' => ((shapes_22 d h o o').mpr ⟨s6 o o', s7 o o'⟩).2
    exact ⟨f2, f33, f34, f51, f61, f71, f81⟩

/-- Each cell shape is a quotient (corollary) of the L2 equivalence: forward
    readings.  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem srg_impl_colsumE (d : AsData) (h : AsHyp d)
    (hsrg : ∀ x y : ZV, Res d x y = 0) (o : Fin 42) :
    sumI (fun v => Estr d v o) = 2 :=
  ((srg_iff_shapes d h).mp hsrg).1 o

/-- The (2,2)+ cell: EEᵀ = 10·I₇ + 2·J₇ with OUR coefficients.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem srg_impl_EE (d : AsData) (h : AsHyp d)
    (hsrg : ∀ x y : ZV, Res d x y = 0) (v w : Fin 7) :
    sumI (fun o => Estr d v o * Estr d w o) = if v = w then 12 else 2 :=
  (((srg_iff_shapes d h).mp hsrg).2.1) v w

/-- The (1,1)− cell: B₋B₋ᵀ = 12·I₇.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem srg_impl_BmBmT (d : AsData) (h : AsHyp d)
    (hsrg : ∀ x y : ZV, Res d x y = 0) (v w : Fin 7) :
    sumI (fun o => d.bm v o * d.bm w o) = if v = w then 12 else 0 :=
  (((srg_iff_shapes d h).mp hsrg).2.2.1) v w

/-- The (2,3)+ cell (U_e), `QuotientSystem` conjunct 6.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem srg_impl_Ue (d : AsData) (h : AsHyp d)
    (hsrg : ∀ x y : ZV, Res d x y = 0) (v : Fin 7) (o : Fin 42) :
    sumI (fun o' => Estr d v o' * Qf d o' o) + 2 * Estr d v o = 4 :=
  (((srg_iff_shapes d h).mp hsrg).2.2.2.1) v o

/-- The (1,2)− cell (S_o), `QuotientSystem` conjunct 10.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem srg_impl_So (d : AsData) (h : AsHyp d)
    (hsrg : ∀ x y : ZV, Res d x y = 0) (v : Fin 7) (o : Fin 42) :
    sumI (fun o' => d.bm v o' * d.am o' o) = 0 :=
  (((srg_iff_shapes d h).mp hsrg).2.2.2.2.1) v o

/-- The (3,3)+ cell (U), `QuotientSystem` conjunct 5 with Mq = EᵀE.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem srg_impl_U (d : AsData) (h : AsHyp d)
    (hsrg : ∀ x y : ZV, Res d x y = 0) (o o' : Fin 42) :
    sumI (fun w => Qf d o w * Qf d w o') + Qf d o o' +
      sumI (fun v => Estr d v o * Estr d v o') = if o = o' then 16 else 4 :=
  (((srg_iff_shapes d h).mp hsrg).2.2.2.2.2.1) o o'

/-- The (2,2)− cell (S), `QuotientSystem` conjunct 9 with G = B₋ᵀB₋.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem srg_impl_S (d : AsData) (h : AsHyp d)
    (hsrg : ∀ x y : ZV, Res d x y = 0) (o o' : Fin 42) :
    sumI (fun w => d.am o w * d.am w o') + d.am o o' +
      sumI (fun v => d.bm v o * d.bm v o') = if o = o' then 12 else 0 :=
  (((srg_iff_shapes d h).mp hsrg).2.2.2.2.2.2) o o'

/-! ## The fixed star of the repository -/

/-- Kernel check of the corrected star cell, OUR coefficient: EEᵀ = 10·I₇ + 2·J₇
    (the consultant's 8·I₇ + 4·J₇ is FALSE: trace 84 and diagonal 12 are right
    but the off-diagonal is 2, not 4; lift_p63 §3, triple method). -/
def eGramCheck (v w : Fin 7) : Bool :=
  sumI (fun o => (E v o : Int) * (E w o : Int)) == (if v == w then 12 else 2)

/-- PROVED (choice-free): axioms [propext], if the kernel accepts the check. -/
theorem eGram_check :
    (List.finRange 7).all (fun v => (List.finRange 7).all (eGramCheck v)) = true := by
  decide +kernel

/-- **The (2,2)+ cell on the fixed star** (lift_p63's corrected coefficient).
    PROVED (choice-free): axioms [propext]. -/
theorem star_EE (v w : Fin 7) :
    sumI (fun o => (E v o : Int) * (E w o : Int)) = if v = w then 12 else 2 := by
  have h0 := all_of_mem (p := fun c => (List.finRange 7).all (eGramCheck c)) eGram_check
    (List.mem_finRange v)
  have h : eGramCheck v w = true := all_of_mem (p := eGramCheck v) h0 (List.mem_finRange w)
  unfold eGramCheck at h
  have hb : (if (v == w) = true then (12 : Int) else 2) = if v = w then 12 else 2 := by
    if hh : v = w then
      rw [if_pos (beq_iff_eq.mpr hh), if_pos hh]
    else
      rw [if_neg (fun e => hh (beq_iff_eq.mp e)), if_neg hh]
  rw [← hb]
  exact beq_iff_eq.mp h

/-- Kernel check of the a-column of the star: each orbit meets exactly two
    matching edges ("colsum B = 2"). -/
def colsumCheck (o : Fin 42) : Bool :=
  sumI (fun v => (E v o : Int)) == 2

/-- PROVED (choice-free): axioms [propext], if the kernel accepts the check. -/
theorem colsum_check : (List.finRange 42).all colsumCheck = true := by
  decide +kernel

/-- The a-column of the star.  PROVED (choice-free): axioms [propext]. -/
theorem star_colsum (o : Fin 42) : sumI (fun v => (E v o : Int)) = 2 := by
  have h : colsumCheck o = true := all_of_mem colsum_check (List.mem_finRange o)
  exact beq_iff_eq.mp h

/-- Kernel check of |g| = E on the fixed star (|B₋| is the repository's E). -/
def estrCheck (v : Fin 7) (o : Fin 42) : Bool :=
  ((g v o).toNat + (-(g v o)).toNat : Int) == (E v o : Int)

/-- PROVED (choice-free): axioms [propext], if the kernel accepts the check. -/
theorem estr_check :
    (List.finRange 7).all (fun v => (List.finRange 42).all (estrCheck v)) = true := by
  decide +kernel

/-- |B₋| = E on the fixed star.  PROVED (choice-free): axioms [propext]. -/
theorem posneg_eq_E (v : Fin 7) (o : Fin 42) :
    (g v o).toNat + (-(g v o)).toNat = (E v o : Int) := by
  have h0 := all_of_mem
    (p := fun c => (List.finRange 42).all (estrCheck c)) estr_check (List.mem_finRange v)
  have h : estrCheck v o = true := all_of_mem (p := estrCheck v) h0 (List.mem_finRange o)
  exact beq_iff_eq.mp h

/-! ## The capstone: a quotient system assembles -/

/-- The assembly data carried by a quotient system: B₋ = `g` (the repository's
    fixed signed star), A₂⁻ = `S`, M_τ = the partner indicator [Q = 2]. -/
def asDataOfQ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) : AsData :=
  ⟨fun v o => g v o, S, fun o o' => if Q o o' = 2 then 1 else 0⟩

theorem bm_ofQ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (v : Fin 7) (o : Fin 42) : (asDataOfQ Q S).bm v o = g v o := rfl

theorem am_ofQ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (o o' : Fin 42) : (asDataOfQ Q S).am o o' = S o o' := rfl

theorem mt_ofQ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (o o' : Fin 42) :
    (asDataOfQ Q S).mt o o' = if Q o o' = 2 then (1 : Int) else 0 := rfl

/-- Every quotient system satisfies the entry hypotheses of the assembly
    (the 11 conditions of `QuotientSystem` carry the entries, the symmetries,
    the diagonals and the disjoint support).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem asHyp_ofQ {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) : AsHyp (asDataOfQ Q S) := by
  constructor
  · intro v o
    rcases Z2SignedSpectrum.g_mem v o with e | e | e
    · exact Or.inr (Or.inr e)
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · intro o o'
    rcases sys_Srange h o o' with e | e | e
    · exact Or.inr (Or.inr e)
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · intro o o'
    rw [am_ofQ Q S o o', am_ofQ Q S o' o]
    exact sys_Ssym h o o'
  · intro o
    rw [am_ofQ Q S o o]
    exact S_diag_zero h o
  · intro o o'
    rw [mt_ofQ Q S o o']
    by_cases hq : Q o o' = 2
    · rw [if_pos hq]
      exact Or.inr rfl
    · rw [if_neg hq]
      exact Or.inl rfl
  · intro o o'
    rw [mt_ofQ Q S o o', mt_ofQ Q S o' o, sys_Qsym h o o']
  · intro o
    rw [mt_ofQ Q S o o, sys_Qdiag h o]
    rfl
  · intro o o' hmt
    rw [mt_ofQ Q S o o'] at hmt
    by_cases hq : Q o o' = 2
    · rw [if_pos hq] at hmt
      rw [am_ofQ]
      by_cases hs : S o o' = 0
      · exact hs
      · exfalso
        have hq1 := (sys_link h o o').mpr hs
        rw [hq] at hq1
        exact absurd hq1 (by decide)
    · exfalso
      rw [if_neg hq] at hmt
      exact absurd hmt (by decide)

/-- Estr (the unsigned star of the assembled data) is the repository's E.
    PROVED (choice-free): axioms [propext]. -/
theorem estr_ofQ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (v : Fin 7) (o : Fin 42) : Estr (asDataOfQ Q S) v o = (E v o : Int) := by
  unfold Estr Bsame Bopp
  rw [bm_ofQ]
  exact posneg_eq_E v o

/-- A₂⁺ of the assembled data is the repository's Q.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem qf_ofQ {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    Qf (asDataOfQ Q S) o o' = (Q o o' : Int) := by
  have hle : Q o o' ≤ 2 := h.1 o o'
  have hs0 : Q o o' = 0 → S o o' = 0 := by
    intro e
    by_cases hc : S o o' = 0
    · exact hc
    · exfalso
      have hq1 := (sys_link h o o').mpr hc
      rw [e] at hq1
      exact absurd hq1 (by decide)
  have hs1 : Q o o' = 1 → S o o' ≠ 0 := by
    intro
    intro he0
    exact absurd ((sys_link h o o').mp ‹Q o o' = 1›) (fun hc => hc he0)
  unfold Qf Xf Yf
  rw [am_ofQ Q S o o', mt_ofQ Q S o o']
  by_cases hq2 : Q o o' = 2
  · have hS : S o o' = 0 := by
      by_cases hs : S o o' = 0
      · exact hs
      · exfalso
        have hq1 := (sys_link h o o').mpr hs
        rw [hq2] at hq1
        exact absurd hq1 (by decide)
    rw [hq2, hS]
    decide
  · have hQ0 : Q o o' = 0 ∨ Q o o' = 1 := by omega
    rcases hQ0 with e | e
    · have hS := hs0 e
      rw [e, hS]
      decide
    · have hSne := hs1 e
      rw [e]
      rcases sys_Srange h o o' with f | f | f
      · rw [f]
        decide
      · exact absurd f hSne
      · rw [f]
        decide

/-- **P4 capstone (⟸ direction, ZV model)**: a `QuotientSystem Q S` (the
    repository's 11-condition gateway) assembles, through the P4
    construction on OUR star, a 99 × 99 candidate satisfying every cell of
    A² + A − 12·I = 2·J, with the full L1 structural package (symmetry,
    zero diagonal, Boolean entries, t-commutation, Fix(t) = {a}).
    This is the core of the converse direction of Thm 2 in the ZV model.
    Nothing is claimed to exist as a graph in the `Matrix99` model (the
    transport to `block_A X` / `ConwayAdj` is future work), no CNF is
    touched and nothing is refuted; hZ2 stays PENDING.
    PROVED (choice-free): axioms [.. per `#print axioms` below ..]. -/
theorem quotient_system_assembles {Q : Fin 42 → Fin 42 → Nat}
    {S : Fin 42 → Fin 42 → Int} (h : QuotientSystem Q S) :
    AsHyp (asDataOfQ Q S) ∧ ∀ x y : ZV, Res (asDataOfQ Q S) x y = 0 := by
  have hd : AsHyp (asDataOfQ Q S) := asHyp_ofQ h
  refine ⟨hd, ?_⟩
  rw [srg_iff_shapes _ hd]
  have s1 : ∀ o : Fin 42, sumI (fun v => Estr (asDataOfQ Q S) v o) = 2 := by
    intro o
    have per : ∀ v : Fin 7, Estr (asDataOfQ Q S) v o = (E v o : Int) :=
      fun v => estr_ofQ Q S v o
    rw [sumI_congr per]
    exact star_colsum o
  have s2 : ∀ v w : Fin 7, sumI (fun o => Estr (asDataOfQ Q S) v o *
      Estr (asDataOfQ Q S) w o) = (if v = w then 12 else 2) := by
    intro v w
    have per : ∀ o : Fin 42, Estr (asDataOfQ Q S) v o * Estr (asDataOfQ Q S) w o
        = (E v o : Int) * (E w o : Int) := by
      intro o
      rw [estr_ofQ Q S v o, estr_ofQ Q S w o]
    rw [sumI_congr per]
    exact star_EE v w
  have s3 : ∀ v w : Fin 7, sumI (fun o => (asDataOfQ Q S).bm v o *
      (asDataOfQ Q S).bm w o) = (if v = w then 12 else 0) := by
    intro v w
    have per : ∀ o : Fin 42, (asDataOfQ Q S).bm v o * (asDataOfQ Q S).bm w o
        = g v o * g w o := by
      intro o
      rw [bm_ofQ Q S v o, bm_ofQ Q S w o]
    rw [sumI_congr per]
    exact gram v w
  have s4 : ∀ v : Fin 7, ∀ o : Fin 42,
      sumI (fun o' => Estr (asDataOfQ Q S) v o' * Qf (asDataOfQ Q S) o' o) +
      2 * Estr (asDataOfQ Q S) v o = 4 := by
    intro v o
    have per : ∀ o' : Fin 42,
        Estr (asDataOfQ Q S) v o' * Qf (asDataOfQ Q S) o' o =
        ((E v o' * Q o o' : Nat) : Int) := by
      intro o'
      rw [estr_ofQ Q S v o', qf_ofQ h o' o, sys_Qsym h o' o,
        (Int.natCast_mul (E v o') (Q o o')).symm]
    rw [sumI_congr per, sumI_coe (fun o' => E v o' * Q o o'), estr_ofQ Q S v o]
    have hu := congrArg (fun n : Nat => (n : Int)) (sys_Ue h o v)
    rw [Int.natCast_add, Int.natCast_mul] at hu
    omega
  have s5 : ∀ v : Fin 7, ∀ o : Fin 42,
      sumI (fun o' => (asDataOfQ Q S).bm v o' * (asDataOfQ Q S).am o' o) = 0 := by
    intro v o
    have per : ∀ o' : Fin 42,
        (asDataOfQ Q S).bm v o' * (asDataOfQ Q S).am o' o =
        g v o' * S o o' := by
      intro o'
      rw [bm_ofQ Q S v o', am_ofQ Q S o' o, sys_Ssym h o' o]
    rw [sumI_congr per]
    exact sys_So h o v
  have s6 : ∀ o o' : Fin 42, sumI (fun w => Qf (asDataOfQ Q S) o w *
      Qf (asDataOfQ Q S) w o') + Qf (asDataOfQ Q S) o o' +
      sumI (fun v => Estr (asDataOfQ Q S) v o * Estr (asDataOfQ Q S) v o') =
      (if o = o' then 16 else 4) := by
    intro o o'
    have per : ∀ w : Fin 42,
        Qf (asDataOfQ Q S) o w * Qf (asDataOfQ Q S) w o' =
        ((Q o w * Q w o' : Nat) : Int) := by
      intro w
      rw [qf_ofQ h o w, qf_ofQ h w o', (Int.natCast_mul (Q o w) (Q w o')).symm]
    have per2 : ∀ v : Fin 7,
        Estr (asDataOfQ Q S) v o * Estr (asDataOfQ Q S) v o' =
        ((E v o * E v o' : Nat) : Int) := by
      intro v
      rw [estr_ofQ Q S v o, estr_ofQ Q S v o', (Int.natCast_mul (E v o) (E v o')).symm]
    by_cases hoo : o = o'
    · rw [if_pos hoo, sumI_congr per, sumI_coe (fun w => Q o w * Q w o'),
        sumI_congr per2, sumI_coe (fun v => E v o * E v o'), qf_ofQ h o o']
      have hu := sys_U h o o'
      rw [if_pos hoo] at hu
      have hc := congrArg (fun n : Nat => (n : Int)) hu
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_add] at hc
      rw [show Mq o o' = ConwayOrbit.sumFin (fun v => E v o * E v o') from rfl] at hc
      omega
    · rw [if_neg hoo, sumI_congr per, sumI_coe (fun w => Q o w * Q w o'),
        sumI_congr per2, sumI_coe (fun v => E v o * E v o'), qf_ofQ h o o']
      have hu := sys_U h o o'
      rw [if_neg hoo] at hu
      have hc := congrArg (fun n : Nat => (n : Int)) hu
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_add] at hc
      rw [show Mq o o' = ConwayOrbit.sumFin (fun v => E v o * E v o') from rfl] at hc
      omega
  have s7 : ∀ o o' : Fin 42, sumI (fun w => (asDataOfQ Q S).am o w *
      (asDataOfQ Q S).am w o') + (asDataOfQ Q S).am o o' +
      sumI (fun v => (asDataOfQ Q S).bm v o * (asDataOfQ Q S).bm v o') =
      (if o = o' then 12 else 0) := by
    intro o o'
    have per : ∀ w : Fin 42,
        (asDataOfQ Q S).am o w * (asDataOfQ Q S).am w o' =
        S o w * S w o' := by
      intro w
      rw [am_ofQ Q S o w, am_ofQ Q S w o']
    have per2 : ∀ v : Fin 7,
        (asDataOfQ Q S).bm v o * (asDataOfQ Q S).bm v o' =
        g v o * g v o' := by
      intro v
      rw [bm_ofQ Q S v o, bm_ofQ Q S v o']
    rw [sumI_congr per, sumI_congr per2, am_ofQ Q S o o']
    have hss := system_S h o o'
    have hG : G o o' = sumI (fun v => g v o * g v o') := rfl
    rw [hG] at hss
    by_cases hoo : o = o'
    · rw [if_pos hoo] at hss ⊢
      omega
    · rw [if_neg hoo] at hss ⊢
      omega
  exact ⟨s1, s2, s3, s4, s5, s6, s7⟩

/-! ## Axiom table -/
/-! ## Axiom table -/

#print axioms tinv_invol
#print axioms tinv_inj
#print axioms tinv_eq_self
#print axioms tinv_bijective
#print axioms asm_symm
#print axioms asm_diag
#print axioms asm_range
#print axioms asm_tswap
#print axioms asm_comm
#print axioms AsmSq_symm
#print axioms AsmSq_tswap
#print axioms res_symm
#print axioms res_tswap
#print axioms res_tinv
#print axioms res_va_va
#print axioms res_va_v1
#print axioms res_va_v2
#print axioms res11tt
#print axioms res11tf
#print axioms res12tt
#print axioms res12tf
#print axioms res22tt
#print axioms res22tf
#print axioms shapes_11
#print axioms shapes_12
#print axioms shapes_22
#print axioms res_all_iff_families
#print axioms srg_iff_block_pm
#print axioms srg_iff_shapes
#print axioms srg_impl_colsumE
#print axioms srg_impl_EE
#print axioms srg_impl_BmBmT
#print axioms srg_impl_Ue
#print axioms srg_impl_So
#print axioms srg_impl_U
#print axioms srg_impl_S
#print axioms eGram_check
#print axioms star_EE
#print axioms colsum_check
#print axioms star_colsum
#print axioms estr_check
#print axioms posneg_eq_E
#print axioms asHyp_ofQ
#print axioms estr_ofQ
#print axioms qf_ofQ
#print axioms quotient_system_assembles

end Z2Assembly
end Matrix99
