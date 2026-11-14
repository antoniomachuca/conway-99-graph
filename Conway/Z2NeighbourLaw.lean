-- Status (2026-11-14): nbr_law, nbr_law_residual, triple_law PROVED (choice-free), axioms [propext, Quot.sound].
-- Source: scratch/il_lift_20261114/ILNeighbourLaw.lean (coordinator-audited; recompiled). Removes no K-type of r00-r07.

/-
  scratch/il_lift_20261114/ILNeighbourLaw.lean  (route IL, lift obstruction; not a tracked file)

  Law N (shared line neighbourhood).  Let o, p be orbits over two different edge-pairs through
  the matching edge v (so Mq o p = 1), and let x ≠ y be orbits over v with
  Q o x = Q o y = Q p x = Q p y = 1 (the line-v neighbourhood of o and of p is {x, y}).
  Let z ∉ {x, y} be a further common neighbour, Q o z = Q p z = 1.  Then column z has a third
  entry 1 over v: some w over v, w ∉ {o, p}, has Q z w = 1.  (Stated below as: the hypothesis
  that no such w exists gives False.)

  Proof.  (Ue) at (o, v): the mass 2 over v is used by x, y, so Q o p = 0 (p is over v, p ≠ x, y
  since Q p p = 0).  (U) at (o, p), Mq = 1: Σ_w Q o w Q w p = 3, used by x, y, z, so no other
  common neighbour.  (So) at (o, v) and (p, v): g_x S(o,x) + g_y S(o,y) = 0 and the same for p,
  hence S(o,y)S(y,p) = S(o,x)S(x,p) =: P = ±1.  (So) at (z, v), whose only entries 1 over v are
  o and p: g_o S(z,o) + g_p S(z,p) = 0, hence S(o,z)S(z,p) = -g_o g_p.  (S) at (o, p),
  S(o,p) = 0 and G(o,p) = g_o g_p (the two edge-pairs share only v; kernel table):
  2P - g_o g_p = -g_o g_p, so P = 0, contradiction.

  Non-circularity: the proof uses only the fields of `QuotientSystem Q S` (Conway/Z2Quotient.lean)
  and finite kernel tables of the fixed functions E, Mq, g, G; no hypothesis about isolation,
  K-types, the lift, or any SAT result enters.

  Law T (`triple_law`, section at the end): see its comment.

  Status: PROVED (choice-free) exactly when the `#print axioms` lines at the end are subsets of
  [propext, Quot.sound].
-/
import Conway.Z2QuotientMate
import Conway.Z2QuotientMod7

namespace Matrix99
namespace ILNeighbourLaw
open ConwayOrbit
open Z2Quotient Z2TwinQuotient Z2QuotientMate Z2Block
open Z3FpfOrbitMatrix (sumFin_split sumFin_eq_single sumFin_elem_le)

/-! ## Sums -/

theorem three_le {n : Nat} (f : Fin n → Nat) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : f a + f b + f c ≤ sumFin f := by
  have hs := sumFin_split f (fun j => j = a)
  have h1 : sumFin (fun j => if j = a then f j else 0) = f a := sumFin_eq_single a f
  have h2 : (if ¬ b = a then f b else 0) + (if ¬ c = a then f c else 0) ≤
      sumFin (fun j => if ¬ j = a then f j else 0) :=
    two_le_sum (fun j => if ¬ j = a then f j else 0) b c hbc
  rw [if_pos (fun e => hab e.symm), if_pos (fun e => hac e.symm)] at h2
  omega

theorem four_le {n : Nat} (f : Fin n → Nat) (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    f a + f b + f c + f d ≤ sumFin f := by
  have hs := sumFin_split f (fun j => j = a)
  have h1 : sumFin (fun j => if j = a then f j else 0) = f a := sumFin_eq_single a f
  have h2 : (if ¬ b = a then f b else 0) + (if ¬ c = a then f c else 0) +
      (if ¬ d = a then f d else 0) ≤ sumFin (fun j => if ¬ j = a then f j else 0) :=
    three_le (fun j => if ¬ j = a then f j else 0) b c d hbc hbd hcd
  rw [if_pos (fun e => hab e.symm), if_pos (fun e => hac e.symm),
    if_pos (fun e => had e.symm)] at h2
  omega

theorem rest2 {n : Nat} (f : Fin n → Nat) (a b : Fin n) (hab : a ≠ b)
    (hs : sumFin f ≤ f a + f b) (x : Fin n) (hxa : x ≠ a) (hxb : x ≠ b) : f x = 0 := by
  have := three_le f a b x hab (fun e => hxa e.symm) (fun e => hxb e.symm)
  omega

theorem rest3 {n : Nat} (f : Fin n → Nat) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hs : sumFin f ≤ f a + f b + f c) (x : Fin n) (hxa : x ≠ a) (hxb : x ≠ b)
    (hxc : x ≠ c) : f x = 0 := by
  have := four_le f a b c x hab hac (fun e => hxa e.symm) hbc (fun e => hxb e.symm)
    (fun e => hxc e.symm)
  omega

theorem sumI2 {n : Nat} (f : Fin n → Int) (a b : Fin n) (hab : a ≠ b)
    (h0 : ∀ x, x ≠ a → x ≠ b → f x = 0) : sumI f = f a + f b := by
  have e : ∀ j, f j = (if j = a then f a else 0) + (if j = b then f b else 0) := by
    intro j
    if ha : j = a then
      rw [if_pos ha, if_neg (fun e => hab (ha.symm.trans e)), ha, Int.add_zero]
    else if hb : j = b then
      rw [if_neg ha, if_pos hb, hb, Int.zero_add]
    else
      rw [if_neg ha, if_neg hb, h0 j ha hb, Int.add_zero]
  rw [sumI_congr e, Z2QuotientMod7.sumI_add (fun j => if j = a then f a else 0)
    (fun j => if j = b then f b else 0), Z2QuotientMod7.sumI_single,
    Z2QuotientMod7.sumI_single]

theorem sumI3 {n : Nat} (f : Fin n → Int) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h0 : ∀ x, x ≠ a → x ≠ b → x ≠ c → f x = 0) :
    sumI f = f a + f b + f c := by
  have e : ∀ j, f j = ((if j = a then f a else 0) + (if j = b then f b else 0)) +
      (if j = c then f c else 0) := by
    intro j
    if ha : j = a then
      rw [if_pos ha, if_neg (fun e => hab (ha.symm.trans e)),
        if_neg (fun e => hac (ha.symm.trans e)), ha, Int.add_zero, Int.add_zero]
    else if hb : j = b then
      rw [if_neg ha, if_pos hb, if_neg (fun e => hbc (hb.symm.trans e)), hb, Int.zero_add,
        Int.add_zero]
    else if hc : j = c then
      rw [if_neg ha, if_neg hb, if_pos hc, hc, Int.zero_add, Int.zero_add]
    else
      rw [if_neg ha, if_neg hb, if_neg hc, h0 j ha hb hc, Int.add_zero, Int.add_zero]
  rw [sumI_congr e,
    Z2QuotientMod7.sumI_add
      (fun j => (if j = a then f a else 0) + (if j = b then f b else 0))
      (fun j => if j = c then f c else 0),
    Z2QuotientMod7.sumI_add (fun j => if j = a then f a else 0)
      (fun j => if j = b then f b else 0),
    Z2QuotientMod7.sumI_single, Z2QuotientMod7.sumI_single, Z2QuotientMod7.sumI_single]

/-! ## Kernel tables for g, Mq, G -/

def gChk (v : Fin 7) (w : Fin 42) : Bool :=
  if E v w == 1 then (g v w == 1 || g v w == -1) else g v w == 0

/-- g_v(w) = ±1 over v, 0 elsewhere. -/
theorem g_table :
    (List.finRange 7).all (fun v => (List.finRange 42).all (gChk v)) = true := by
  decide +kernel

theorem gChk_of (v : Fin 7) (w : Fin 42) : gChk v w = true :=
  all_of_mem (p := gChk v)
    (all_of_mem (p := fun v => (List.finRange 42).all (gChk v)) g_table (List.mem_finRange v))
    (List.mem_finRange w)

theorem g_pm1 (v : Fin 7) (w : Fin 42) (hw : E v w = 1) : g v w = 1 ∨ g v w = -1 := by
  have h := gChk_of v w
  unfold gChk at h
  rw [if_pos (beq_iff_eq.mpr hw)] at h
  cases h1 : (g v w == 1) with
  | true => exact Or.inl (beq_iff_eq.mp h1)
  | false =>
    rw [h1, Bool.false_or] at h
    exact Or.inr (beq_iff_eq.mp h)

theorem g_zero0 (v : Fin 7) (w : Fin 42) (hw : E v w = 0) : g v w = 0 := by
  have h := gChk_of v w
  unfold gChk at h
  rw [if_neg (fun e => by rw [beq_iff_eq.mp e] at hw; exact absurd hw (by decide))] at h
  exact beq_iff_eq.mp h

/-- Mq o o = 2. -/
theorem mq_diag_table : (List.finRange 42).all (fun o => Mq o o == 2) = true := by
  decide +kernel

theorem ne_of_mq_one {o p : Fin 42} (h : Mq o p = 1) : o ≠ p := by
  intro e
  rw [e] at h
  have h2 : Mq p p = 2 :=
    beq_iff_eq.mp (all_of_mem (p := fun o => Mq o o == 2) mq_diag_table (List.mem_finRange p))
  rw [h2] at h
  exact absurd h (by decide)

def GChk (v : Fin 7) (o p : Fin 42) : Bool :=
  if E v o == 1 then
    if E v p == 1 then
      if Mq o p == 1 then G o p == g v o * g v p else true
    else true
  else true

/-- Two edge-pairs through v that share only v: G o p = g_v(o) g_v(p). -/
theorem G_table :
    (List.finRange 7).all (fun v => (List.finRange 42).all (fun o =>
      (List.finRange 42).all (GChk v o))) = true := by
  decide +kernel

theorem G_one_line {v : Fin 7} {o p : Fin 42} (ho : E v o = 1) (hp : E v p = 1)
    (hm : Mq o p = 1) : G o p = g v o * g v p := by
  have h0 := all_of_mem (p := fun v => (List.finRange 42).all (fun o =>
      (List.finRange 42).all (GChk v o))) G_table (List.mem_finRange v)
  have h1 := all_of_mem (p := fun o => (List.finRange 42).all (GChk v o)) h0
    (List.mem_finRange o)
  have h := all_of_mem (p := GChk v o) h1 (List.mem_finRange p)
  unfold GChk at h
  rw [if_pos (beq_iff_eq.mpr ho), if_pos (beq_iff_eq.mpr hp), if_pos (beq_iff_eq.mpr hm)] at h
  exact beq_iff_eq.mp h

/-! ## Sign arithmetic -/

theorem pm_mul (a b : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Doublet: p a + q c = 0 and p b + q d = 0 give c d = a b. -/
theorem core_dbl (a b c d p q : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1)
    (e1 : p * a + q * c = 0) (e2 : p * b + q * d = 0) : c * d = a * b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    revert e1 e2 <;> decide

/-- Forced product: p e + q f = 0 gives e f = -(p q). -/
theorem core_forced (e f p q : Int) (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (e1 : p * e + q * f = 0) :
    e * f = -(p * q) := by
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> rcases hp with rfl | rfl <;>
    rcases hq with rfl | rfl <;> revert e1 <;> decide

theorem core_final (P C F k : Int) (hP : P = 1 ∨ P = -1) (hC : C = P) (hF : F = -k)
    (hS : P + C + F = 0 - k) : False := by
  subst hC
  subst hF
  rcases hP with rfl | rfl <;> omega

/-! ## Law N -/

section law
variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

theorem S_pm1 (h : QuotientSystem Q S) {o x : Fin 42} (hq : Q o x = 1) :
    S o x = 1 ∨ S o x = -1 := by
  have hne := (Q_one h o x).1 hq
  rcases h.2.2.2.2.2.2.1 o x with e | e | e
  · exact Or.inr e
  · exact absurd e hne
  · exact Or.inl e

theorem ne_of_one (h : QuotientSystem Q S) {o x : Fin 42} (hq : Q o x = 1) : o ≠ x := by
  intro e
  rw [e, Q_diag h x] at hq
  exact absurd hq (by decide)

/-- (Ue) at (o, v) with two entries 1 over v: no other mass over v. -/
theorem line_rest2 (h : QuotientSystem Q S) {v : Fin 7} {o x y : Fin 42} (ho : E v o = 1)
    (hx : E v x = 1) (hy : E v y = 1) (hxy : x ≠ y) (h1 : Q o x = 1) (h2 : Q o y = 1)
    (w : Fin 42) (hwx : w ≠ x) (hwy : w ≠ y) : E v w * Q o w = 0 := by
  have hL := Ue_at h o v
  rw [ho] at hL
  have hs : sumFin (fun u => E v u * Q o u) ≤ E v x * Q o x + E v y * Q o y := by
    rw [hx, hy, h1, h2]
    omega
  exact rest2 (fun u => E v u * Q o u) x y hxy hs w hwx hwy

/-- (So) at (o, v) reduced to its two entries 1 over v. -/
theorem so_two' (h : QuotientSystem Q S) {v : Fin 7} {o x y : Fin 42} (ho : E v o = 1)
    (hx : E v x = 1) (hy : E v y = 1) (hxy : x ≠ y) (h1 : Q o x = 1) (h2 : Q o y = 1) :
    g v x * S o x + g v y * S o y = 0 := by
  have hSo := h.2.2.2.2.2.2.2.2.2.1 o v
  have h0 : ∀ w, w ≠ x → w ≠ y → g v w * S o w = 0 := by
    intro w hwx hwy
    rcases E_bit v w with e | e
    · rw [g_zero0 v w e, Int.zero_mul]
    · have hz := line_rest2 h ho hx hy hxy h1 h2 w hwx hwy
      rw [e, Nat.one_mul] at hz
      rw [S_zero_of_not_one h (o := o) (o' := w)
        (fun e1 => by rw [hz] at e1; exact absurd e1 (by decide)), Int.mul_zero]
  rw [sumI2 (fun w => g v w * S o w) x y hxy h0] at hSo
  exact hSo

/-- **Law N.**  PROVED (choice-free) iff its axiom line is ⊆ [propext, Quot.sound]. -/
theorem nbr_law (h : QuotientSystem Q S) {v : Fin 7} {o p x y z : Fin 42}
    (ho : E v o = 1) (hp : E v p = 1) (hx : E v x = 1) (hy : E v y = 1) (hm : Mq o p = 1)
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (h1 : Q o x = 1) (h2 : Q o y = 1) (h3 : Q p x = 1) (h4 : Q p y = 1)
    (h5 : Q o z = 1) (h6 : Q p z = 1)
    (hcol : ∀ w, E v w = 1 → w ≠ o → w ≠ p → Q z w ≠ 1) : False := by
  have hop : o ≠ p := ne_of_mq_one hm
  -- Q o p = 0
  have hpx : p ≠ x := ne_of_one h h3
  have hpy : p ≠ y := ne_of_one h h4
  have hqop : Q o p = 0 := by
    have hz := line_rest2 h ho hx hy hxy h1 h2 p hpx hpy
    rw [hp, Nat.one_mul] at hz
    exact hz
  -- (U) at (o, p): the common neighbours are x, y, z
  have hU := U_at h o p
  rw [if_neg hop, hqop, hm] at hU
  have tx : Q o x * Q x p = 1 := by rw [Q_symm h x p, h1, h3]
  have ty : Q o y * Q y p = 1 := by rw [Q_symm h y p, h2, h4]
  have tz : Q o z * Q z p = 1 := by rw [Q_symm h z p, h5, h6]
  have hs : sumFin (fun w => Q o w * Q w p) ≤
      Q o x * Q x p + Q o y * Q y p + Q o z * Q z p := by
    rw [tx, ty, tz]
    omega
  have hxz : x ≠ z := fun e => hzx e.symm
  have hyz : y ≠ z := fun e => hzy e.symm
  have h0 : ∀ w, w ≠ x → w ≠ y → w ≠ z → S o w * S w p = 0 := by
    intro w hwx hwy hwz
    have hz0 : Q o w * Q w p = 0 :=
      rest3 (fun w => Q o w * Q w p) x y z hxy hxz hyz hs w hwx hwy hwz
    rcases Nat.mul_eq_zero.mp hz0 with e | e
    · rw [S_zero_of_not_one h (o := o) (o' := w)
        (fun e1 => by rw [e] at e1; exact absurd e1 (by decide)), Int.zero_mul]
    · rw [S_zero_of_not_one h (o := w) (o' := p)
        (fun e1 => by rw [e] at e1; exact absurd e1 (by decide)), Int.mul_zero]
  -- (S) at (o, p)
  have hS := S_at h o p
  rw [if_neg hop, S_zero_of_not_one h (o := o) (o' := p)
    (fun e1 => by rw [hqop] at e1; exact absurd e1 (by decide)), Int.add_zero,
    sumI3 (fun w => S o w * S w p) x y z hxy hxz hyz h0,
    G_one_line ho hp hm] at hS
  -- (So) at (o, v), (p, v), (z, v)
  have e1 := so_two' h ho hx hy hxy h1 h2
  have e2 : g v x * S x p + g v y * S y p = 0 := by
    rw [S_symm h x p, S_symm h y p]
    exact so_two' h hp hx hy hxy h3 h4
  have e3 : g v o * S o z + g v p * S z p = 0 := by
    have hSo := h.2.2.2.2.2.2.2.2.2.1 z v
    have hz0 : ∀ w, w ≠ o → w ≠ p → g v w * S z w = 0 := by
      intro w hwo hwp
      rcases E_bit v w with e | e
      · rw [g_zero0 v w e, Int.zero_mul]
      · rw [S_zero_of_not_one h (hcol w e hwo hwp), Int.mul_zero]
    rw [sumI2 (fun w => g v w * S z w) o p hop hz0] at hSo
    rw [S_symm h o z]
    exact hSo
  have hxp : Q x p = 1 := by rw [Q_symm h x p]; exact h3
  have hyp : Q y p = 1 := by rw [Q_symm h y p]; exact h4
  have hzp : Q z p = 1 := by rw [Q_symm h z p]; exact h6
  have dbl := core_dbl (S o x) (S x p) (S o y) (S y p) (g v x) (g v y)
    (S_pm1 h h1) (S_pm1 h hxp) (S_pm1 h h2) (S_pm1 h hyp) (g_pm1 v x hx) (g_pm1 v y hy) e1 e2
  have frc := core_forced (S o z) (S z p) (g v o) (g v p) (S_pm1 h h5) (S_pm1 h hzp)
    (g_pm1 v o ho) (g_pm1 v p hp) e3
  exact core_final (S o x * S x p) (S o y * S y p) (S o z * S z p) (g v o * g v p)
    (pm_mul _ _ (S_pm1 h h1) (S_pm1 h hxp)) dbl frc hS

/-- Law N for flip-invariant Conway residuals, through `quotient_forward`.
    PROVED (choice-free) iff its axiom line is ⊆ [propext, Quot.sound]. -/
theorem nbr_law_residual {X : Matrix 84 84} (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) {v : Fin 7} {o p x y z : Fin 42}
    (ho : E v o = 1) (hp : E v p = 1) (hx : E v x = 1) (hy : E v y = 1) (hm : Mq o p = 1)
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (h1 : Z2Quotient.Q X o x = 1) (h2 : Z2Quotient.Q X o y = 1)
    (h3 : Z2Quotient.Q X p x = 1) (h4 : Z2Quotient.Q X p y = 1)
    (h5 : Z2Quotient.Q X o z = 1) (h6 : Z2Quotient.Q X p z = 1)
    (hcol : ∀ w, E v w = 1 → w ≠ o → w ≠ p → Z2Quotient.Q X z w ≠ 1) : False :=
  nbr_law (quotient_forward hX hinv) ho hp hx hy hm hxy hzx hzy h1 h2 h3 h4 h5 h6 hcol

/-! ## Law T (forced doublet and a third row)

  Rows o, p share a line-j doublet {x, y}: the entries 1 of row o over j and of row p over j are
  exactly x and y.  Their common neighbours are x, y, y' (any orbit y' ∉ {x, y}), Q o p ≠ 1 and
  G o p = 1.  A third orbit q has C(o, q) = C(p, q) = {x} and Q o q ≠ 1, Q p q ≠ 1.  Then
  G o q · G p q = -1.

  Proof.  (So) at (o, j) and (p, j) give S(o,y)S(y,p) = S(o,x)S(x,p) =: P.  (S) at (o, p):
  2P + t = -1 with t = S(o,y')S(y',p) = ±1, so P = -1.  (S) at (o, q) and (p, q):
  S(o,x)S(x,q) = -G(o,q) and S(p,x)S(x,q) = -G(p,q); their product is P.

  This is the core of Lead 1's non-lifting triple (0,4,9) of the ep7out model (rows 01a, 03a,
  05b; doublet {13a, 16b} on line 1, y' = 24b, x = 13a): there G(o,q) = G(p,q) = 1. -/

/-- (So) at (o, j) when the entries 1 of row o over j are exactly x and y. -/
theorem so_two_gen (h : QuotientSystem Q S) {j : Fin 7} {o x y : Fin 42} (hxy : x ≠ y)
    (hr : ∀ w, E j w = 1 → w ≠ x → w ≠ y → Q o w ≠ 1) :
    g j x * S o x + g j y * S o y = 0 := by
  have hSo := h.2.2.2.2.2.2.2.2.2.1 o j
  have h0 : ∀ w, w ≠ x → w ≠ y → g j w * S o w = 0 := by
    intro w hwx hwy
    rcases E_bit j w with e | e
    · rw [g_zero0 j w e, Int.zero_mul]
    · rw [S_zero_of_not_one h (hr w e hwx hwy), Int.mul_zero]
  rw [sumI2 (fun w => g j w * S o w) x y hxy h0] at hSo
  exact hSo

/-- (S) at (o, q) with the single common neighbour x and Q o q ≠ 1. -/
theorem s_single (h : QuotientSystem Q S) {o q x : Fin 42} (hoq : o ≠ q) (hq : Q o q ≠ 1)
    (hc : ∀ w, w ≠ x → Q o w = 1 → Q w q ≠ 1) : S o x * S x q = 0 - G o q := by
  have hS := S_at h o q
  have h0 : ∀ w, w ≠ x → S o w * S w q = 0 := by
    intro w hwx
    if e : Q o w = 1 then
      rw [S_zero_of_not_one h (hc w hwx e), Int.mul_zero]
    else
      rw [S_zero_of_not_one h e, Int.zero_mul]
  have hsum : sumI (fun w => S o w * S w q) = S o x * S x q := by
    have e : ∀ w, S o w * S w q = (if w = x then S o x * S x q else 0) := by
      intro w
      if hw : w = x then
        rw [if_pos hw, hw]
      else
        rw [if_neg hw, h0 w hw]
    rw [sumI_congr e, Z2QuotientMod7.sumI_single]
  rw [if_neg hoq, S_zero_of_not_one h hq, Int.add_zero, hsum] at hS
  exact hS

theorem core_P (P t : Int) (hP : P = 1 ∨ P = -1) (ht : t = 1 ∨ t = -1)
    (hS : P + P + t = 0 - 1) : P = -1 := by
  rcases hP with rfl | rfl <;> rcases ht with rfl | rfl <;> omega

theorem core_sq (a b s : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hs : s = 1 ∨ s = -1) (hab : a * b = -1) : (-(a * s)) * (-(b * s)) = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hs with rfl | rfl <;>
    revert hab <;> decide

/-- **Law T.**  PROVED (choice-free) iff its axiom line is ⊆ [propext, Quot.sound]. -/
theorem triple_law (h : QuotientSystem Q S) {j : Fin 7} {o p q x y y' : Fin 42}
    (hxy : x ≠ y) (hy'x : y' ≠ x) (hy'y : y' ≠ y) (hop : o ≠ p) (hoq : o ≠ q) (hpq : p ≠ q)
    (h1 : Q o x = 1) (h2 : Q o y = 1) (h3 : Q p x = 1) (h4 : Q p y = 1)
    (h5 : Q o y' = 1) (h6 : Q p y' = 1)
    (hro : ∀ w, E j w = 1 → w ≠ x → w ≠ y → Q o w ≠ 1)
    (hrp : ∀ w, E j w = 1 → w ≠ x → w ≠ y → Q p w ≠ 1)
    (hx : E j x = 1) (hy : E j y = 1)
    (hcop : ∀ w, w ≠ x → w ≠ y → w ≠ y' → Q o w = 1 → Q w p ≠ 1)
    (hqop : Q o p ≠ 1) (hG : G o p = 1)
    (hcoq : ∀ w, w ≠ x → Q o w = 1 → Q w q ≠ 1) (hqoq : Q o q ≠ 1)
    (hcpq : ∀ w, w ≠ x → Q p w = 1 → Q w q ≠ 1) (hqpq : Q p q ≠ 1) (hxq : Q x q = 1) :
    G o q * G p q = -1 := by
  have hxy' : x ≠ y' := fun e => hy'x e.symm
  have hyy' : y ≠ y' := fun e => hy'y e.symm
  -- (S) at (o, p)
  have h0 : ∀ w, w ≠ x → w ≠ y → w ≠ y' → S o w * S w p = 0 := by
    intro w hwx hwy hwy'
    if e : Q o w = 1 then
      rw [S_zero_of_not_one h (hcop w hwx hwy hwy' e), Int.mul_zero]
    else
      rw [S_zero_of_not_one h e, Int.zero_mul]
  have hS := S_at h o p
  rw [if_neg hop, S_zero_of_not_one h hqop, Int.add_zero,
    sumI3 (fun w => S o w * S w p) x y y' hxy hxy' hyy' h0, hG] at hS
  have e1 := so_two_gen h hxy hro
  have e2 : g j x * S x p + g j y * S y p = 0 := by
    rw [S_symm h x p, S_symm h y p]
    exact so_two_gen h hxy hrp
  have hxp : Q x p = 1 := by rw [Q_symm h x p]; exact h3
  have hyp : Q y p = 1 := by rw [Q_symm h y p]; exact h4
  have hy'p : Q y' p = 1 := by rw [Q_symm h y' p]; exact h6
  have dbl := core_dbl (S o x) (S x p) (S o y) (S y p) (g j x) (g j y)
    (S_pm1 h h1) (S_pm1 h hxp) (S_pm1 h h2) (S_pm1 h hyp) (g_pm1 j x hx) (g_pm1 j y hy) e1 e2
  rw [dbl] at hS
  have hP := core_P (S o x * S x p) (S o y' * S y' p)
    (pm_mul _ _ (S_pm1 h h1) (S_pm1 h hxp)) (pm_mul _ _ (S_pm1 h h5) (S_pm1 h hy'p)) hS
  rw [← S_symm h p x] at hP
  -- (S) at (o, q) and (p, q)
  have hq1 := s_single h hoq hqoq hcoq
  have hq2 := s_single h hpq hqpq hcpq
  have hGo : G o q = -(S o x * S x q) := by
    generalize S o x * S x q = u at hq1
    omega
  have hGp : G p q = -(S p x * S x q) := by
    generalize S p x * S x q = u at hq2
    omega
  rw [hGo, hGp]
  exact core_sq (S o x) (S p x) (S x q) (S_pm1 h h1) (S_pm1 h h3) (S_pm1 h hxq) hP

end law

end ILNeighbourLaw
end Matrix99

#print axioms Matrix99.ILNeighbourLaw.three_le
#print axioms Matrix99.ILNeighbourLaw.four_le
#print axioms Matrix99.ILNeighbourLaw.sumI3
#print axioms Matrix99.ILNeighbourLaw.g_table
#print axioms Matrix99.ILNeighbourLaw.G_table
#print axioms Matrix99.ILNeighbourLaw.G_one_line
#print axioms Matrix99.ILNeighbourLaw.ne_of_mq_one
#print axioms Matrix99.ILNeighbourLaw.core_dbl
#print axioms Matrix99.ILNeighbourLaw.core_forced
#print axioms Matrix99.ILNeighbourLaw.core_final
#print axioms Matrix99.ILNeighbourLaw.line_rest2
#print axioms Matrix99.ILNeighbourLaw.so_two'
#print axioms Matrix99.ILNeighbourLaw.nbr_law
#print axioms Matrix99.ILNeighbourLaw.nbr_law_residual
#print axioms Matrix99.ILNeighbourLaw.so_two_gen
#print axioms Matrix99.ILNeighbourLaw.s_single
#print axioms Matrix99.ILNeighbourLaw.core_P
#print axioms Matrix99.ILNeighbourLaw.core_sq
#print axioms Matrix99.ILNeighbourLaw.triple_law
