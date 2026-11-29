/-
  Conway/Z2BlockUnion3.lean

  Promoted from Batch 5 Direction 20
  (`scratch/r00_batch5_20261129/dir20_odd_cycles_tree_compression/Draft.lean`).

  Quotient-system lemmas for a closed 3-point block on one line of
  `Matrix99.Z2Quotient.QuotientSystem Q S`. The nine reported theorems
  are PROVED (choice-free), each with axiom set `[propext, Quot.sound]`:
  `MsQ_null_of_quad_zero`, `block_quad_zero`, `block_law_sys`,
  `no_block_union3_sys`, `no_K13_partner_cycle_sys`,
  `K3_partner_cycle_structure`, `MsS_eq_S_sq_sub_3S`, `line_ker_MsS`,
  `single_arc_summary`. In particular every `K_{1,3}` partner cycle is
  excluded. `r00` and `hZ2` stay PENDING: the lemmas do not refute an
  arbitrary quotient system.

  Section variables that a declaration does not use are dropped with
  `omit ... in`, so the unused-section-variable linter is silent.
-/
import Conway.Z2CD08
import Conway.Z2BaseAB
import Conway.Z2ApexCycle

namespace Matrix99
namespace Z2BlockUnion3

open ConwayOrbit
open Z2Quotient Z2TwinQuotient Z2QuotientMate
open Z2QuotientSpectrum hiding sumI_sub
open Z2CD08
open Z2SingleArc Z2BaseAB Z2ApexCycle HZ2PointFactor
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add)

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

/-! ## Arithmetic that stays off `Classical.choice` -/

theorem add_eq_zero_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha0 : a ≤ 0 := by
    have hle : a ≤ a + b := Int.le_add_of_nonneg_right hb
    rwa [hs] at hle
  have hae : a = 0 := Int.le_antisymm ha0 ha
  have hbe : b = 0 := by
    rw [hae, Int.zero_add] at hs
    exact hs
  exact ⟨hae, hbe⟩

theorem list_sum_eq_zero_of_nonneg {α : Type} (l : List α) (f : α → Int)
    (hnn : ∀ x, 0 ≤ f x) (hs : (l.map f).sum = 0) : ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil =>
    intro x hx
    cases hx
  | cons y ys ih =>
    intro x hx
    rw [List.map_cons, List.sum_cons] at hs
    have hy : 0 ≤ f y := hnn y
    have hys : 0 ≤ (ys.map f).sum := list_sum_nonneg ys f (fun z => hnn z)
    have hz := add_eq_zero_of_nonneg hy hys hs
    cases List.mem_cons.mp hx with
    | inl hxy =>
      rw [hxy]
      exact hz.1
    | inr hmem =>
      exact ih hz.2 x hmem

theorem sumI_eq_zero_of_nonneg {n : Nat} (f : Fin n → Int) (hnn : ∀ j, 0 ≤ f j)
    (hs : sumI f = 0) : ∀ j, f j = 0 := by
  intro j
  exact list_sum_eq_zero_of_nonneg (List.finRange n) f hnn hs j (List.mem_finRange j)

theorem sq_eq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  have hcast : ((a.natAbs * a.natAbs : Nat) : Int) = a * a := Int.natAbs_mul_self
  rw [h] at hcast
  have hnat : a.natAbs * a.natAbs = 0 := Int.ofNat_eq_zero.mp hcast
  have hz : a.natAbs = 0 := (Nat.mul_eq_zero.mp hnat).elim id id
  exact Int.natAbs_eq_zero.mp hz

theorem sub_sub_cancel (a b c : Int) (h : a - b - c = 0) : a = b + c := by
  have h1 : a - b = c := by
    have hc : (a - b) - c + c = 0 + c := congrArg (fun t => t + c) h
    rw [Int.sub_add_cancel, Int.zero_add] at hc
    exact hc
  have h2 : a - b + b = c + b := congrArg (fun t => t + b) h1
  rw [Int.sub_add_cancel, Int.add_comm c b] at h2
  exact h2

theorem two_cancel (a b c : Int) (h : (2 : Int) * a - 2 * b - 2 * c = 0) : a = b + c := by
  have h2 : (2 : Int) * (a - b - c) = 0 := by
    rw [Int.mul_sub, Int.mul_sub]
    exact h
  have hz : a - b - c = 0 := by
    rcases Int.mul_eq_zero.mp h2 with htwo | hz
    · exact absurd htwo (by decide)
    · exact hz
  exact sub_sub_cancel a b c hz

theorem sumFin_pick {n : Nat} (i : Fin n) (c : Nat) :
    sumFin (fun j => if j = i then c else 0) = c := by
  have hfun : ∀ j, ((if j = i then c else 0 : Nat) : Int) =
      if j = i then (c : Int) else 0 := by
    intro j
    if hj : j = i then
      rw [if_pos hj, if_pos hj]
    else
      rw [if_neg hj, if_neg hj]
      rfl
  have hI : sumI (fun j => ((if j = i then c else 0 : Nat) : Int)) = (c : Int) := by
    rw [sumI_congr hfun]
    exact sumI_single i ((c : Nat) : Int)
  have hcoe := sumI_coe (fun j => if j = i then c else 0)
  rw [hI] at hcoe
  exact (Int.ofNat_inj.mp hcoe).symm

theorem nat_le_two {q : Nat} (hq : q ≤ 2) : q = 0 ∨ q = 1 ∨ q = 2 := by
  if h0 : q = 0 then
    exact Or.inl h0
  else if h1 : q = 1 then
    exact Or.inr (Or.inl h1)
  else
    have h2 : q = 2 := by
      match q with
      | 0 => exact absurd rfl h0
      | 1 => exact absurd rfl h1
      | 2 => rfl
      | n + 3 =>
        have h3 : 3 ≤ n + 3 := Nat.le_add_left 3 n
        exact absurd (Nat.le_trans h3 hq) (by decide : ¬ (3 ≤ 2))
    exact Or.inr (Or.inr h2)

theorem listSum_emod (m : Int) (l : List Int) :
    l.sum % m = (l.map (fun x => x % m)).sum % m := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    rw [Int.add_emod x xs.sum m, ih]
    have hr : (x % m + (xs.map (fun y => y % m)).sum) % m =
        ((x % m) % m + (xs.map (fun y => y % m)).sum % m) % m :=
      Int.add_emod (x % m) ((xs.map (fun y => y % m)).sum) m
    rw [hr, Int.emod_emod]

theorem sumI_emod_congr {n : Nat} (m : Int) (f g : Fin n → Int)
    (h : ∀ j, f j % m = g j % m) : sumI f % m = sumI g % m := by
  have hf := listSum_emod m ((List.finRange n).map f)
  have hg := listSum_emod m ((List.finRange n).map g)
  have hmap : ((List.finRange n).map f).map (fun x => x % m) =
      ((List.finRange n).map g).map (fun x => x % m) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro j _
    exact h j
  unfold sumI
  rw [hf, hg, hmap]

theorem sq_mod8_of_odd (n : Int) (hn : n % 2 = 1) : n * n % 8 = 1 := by
  have hdvd : (2 : Int) ∣ 8 := ⟨4, by decide⟩
  have h2 : (n % 8) % 2 = 1 := by
    rw [Int.emod_emod_of_dvd n hdvd]
    exact hn
  have hnn : 0 ≤ n % 8 := Int.emod_nonneg n (by decide : (8 : Int) ≠ 0)
  have hlt : n % 8 < 8 := Int.emod_lt_of_pos n (by decide : (0 : Int) < 8)
  have hto : ((n % 8).toNat : Int) = n % 8 := Int.toNat_of_nonneg hnn
  have htoLt : (n % 8).toNat < 8 := by
    have hI : ((n % 8).toNat : Int) < ((8 : Nat) : Int) := by
      rw [hto]
      exact hlt
    exact Int.ofNat_lt.mp hI
  have htoPar : (n % 8).toNat % 2 = 1 := by
    have hcast : (((n % 8).toNat % 2 : Nat) : Int) =
        ((n % 8).toNat : Int) % (2 : Int) :=
      (Int.natCast_emod (n % 8).toNat 2).symm
    rw [hto, h2] at hcast
    exact Int.ofNat_inj.mp hcast
  have hmod : n * n % 8 = ((n % 8) * (n % 8)) % 8 := Int.mul_emod n n 8
  rw [hmod, ← hto]
  generalize hk : (n % 8).toNat = k at htoLt htoPar
  match k, htoLt, htoPar with
  | 0, _, hp => exact absurd hp (by decide : (0 : Nat) % 2 ≠ 1)
  | 1, _, _ => decide
  | 2, _, hp => exact absurd hp (by decide : (2 : Nat) % 2 ≠ 1)
  | 3, _, _ => decide
  | 4, _, hp => exact absurd hp (by decide : (4 : Nat) % 2 ≠ 1)
  | 5, _, _ => decide
  | 6, _, hp => exact absurd hp (by decide : (6 : Nat) % 2 ≠ 1)
  | 7, _, _ => decide
  | r + 8, hr, _ =>
    exact absurd hr (Nat.not_lt.mpr (Nat.le_add_left 8 r))

theorem mul_pm_emod2 (a s : Int) (ha : a = 1 ∨ a = -1) : (a * s) % 2 = s % 2 := by
  rcases ha with rfl | rfl
  · rw [Int.one_mul]
  · rw [Int.neg_one_mul]
    have hneg : -s = (-1) * s := (Int.neg_one_mul s).symm
    rw [hneg, Int.mul_emod, show (-1 : Int) % 2 = 1 by decide, Int.one_mul, Int.emod_emod]

theorem sumI_split_eq {n : Nat} (f : Fin n → Int) (p : Fin n → Prop) [DecidablePred p] :
    sumI f =
      sumI (fun j => if p j then f j else 0) +
        sumI (fun j => if p j then 0 else f j) := by
  rw [← Z2QuotientSpectrum.sumI_add]
  apply sumI_congr
  intro j
  if h : p j then
    rw [if_pos h, if_pos h, Int.add_zero]
  else
    rw [if_neg h, if_neg h, Int.zero_add]

theorem dot_sq (u : Fin 42 → Int) (A : Fin 42 → Fin 42 → Int) :
    sumI (fun z => sumI (fun x => u x * A x z) * sumI (fun y => u y * A y z)) =
      sumI (fun x => sumI (fun y => u x * u y * sumI (fun z => A x z * A y z))) := by
  have h1 : ∀ z, sumI (fun x => u x * A x z) * sumI (fun y => u y * A y z) =
      sumI (fun x => sumI (fun y => (u x * A x z) * (u y * A y z))) :=
    fun z => sum_mul_sum (fun x => u x * A x z) (fun y => u y * A y z)
  rw [sumI_congr h1, sumI_swap]
  have h2 : ∀ x, sumI (fun z => sumI (fun y => (u x * A x z) * (u y * A y z))) =
      sumI (fun y => sumI (fun z => (u x * A x z) * (u y * A y z))) :=
    fun x => sumI_swap _
  rw [sumI_congr h2]
  apply sumI_congr
  intro x
  apply sumI_congr
  intro y
  have h3 : ∀ z, (u x * A x z) * (u y * A y z) =
      u x * u y * (A x z * A y z) := by
    intro z
    ac_rfl
  rw [sumI_congr h3, Z2QuotientSpectrum.sumI_mul_left]

/-! ## `M_sQ` null vectors -/

/-- A vector of quadratic form 0 for `M_sQ` is a null vector.
    PROVED (choice-free) when the `#print axioms` line is a subset of
    `[propext, Quot.sound]`. -/
theorem MsQ_null_of_quad_zero (h : QuotientSystem Q S) (v : Fin 42 → Int)
    (hz : quad (MsQ Q) id v = 0) :
    ∀ z : Fin 42, img (MsQ Q) id v z = 0 := by
  have hmul := quad_mul (symm_sQ h) (idem_sQ h) id v
  rw [hz, Int.mul_zero] at hmul
  have hsum : sumI (fun k => img (MsQ Q) id v k * img (MsQ Q) id v k) = 0 := hmul.symm
  have hzero := sumI_eq_zero_of_nonneg _
    (fun k => sq_nonneg' (img (MsQ Q) id v k)) hsum
  intro z
  exact sq_eq_zero (hzero z)

theorem msq_entry (a b : Fin 42) :
    MsQ Q a b =
      6 * (if a = b then (1 : Int) else 0) + 1 - (Mq a b : Int) - 2 * (Q a b : Int) := by
  unfold MsQ lc
  rw [sum4]
  have a0 : αsQ (0 : Fin 4) = 6 := by decide
  have a1 : αsQ (1 : Fin 4) = 1 := by decide
  have a2 : αsQ (2 : Fin 4) = -1 := by decide
  have a3 : αsQ (3 : Fin 4) = -2 := by decide
  rw [a0, a1, a2, a3]
  have x0 : XQ Q (0 : Fin 4) a b = if a = b then 1 else 0 := by
    unfold XQ dl
    rfl
  have x1 : XQ Q (1 : Fin 4) a b = 1 := by
    unfold XQ Jm
    rfl
  have x2 : XQ Q (2 : Fin 4) a b = (Mq a b : Int) := by
    unfold XQ Mi
    rfl
  have x3 : XQ Q (3 : Fin 4) a b = (Q a b : Int) := by
    unfold XQ Qi
    rfl
  rw [x0, x1, x2, x3]
  omega

theorem mss_entry (o o2 : Fin 42) :
    MsS S o o2 =
      12 * (if o = o2 then (1 : Int) else 0) - G o o2 - 4 * S o o2 := by
  unfold MsS lc
  rw [sum3]
  have a0 : αsS (0 : Fin 3) = 12 := by decide
  have a1 : αsS (1 : Fin 3) = -1 := by decide
  have a2 : αsS (2 : Fin 3) = -4 := by decide
  rw [a0, a1, a2]
  have x0 : XS S (0 : Fin 3) o o2 = if o = o2 then 1 else 0 := by
    unfold XS dl
    rfl
  have x1 : XS S (1 : Fin 3) o o2 = G o o2 := by
    unfold XS Gm
    rfl
  have x2 : XS S (2 : Fin 3) o o2 = S o o2 := by
    unfold XS
    rfl
  rw [x0, x1, x2]
  omega

/-- `M_sS = S² - 3 S` on a quotient system.
    PROVED (choice-free) when the `#print axioms` line is a subset of
    `[propext, Quot.sound]`. -/
theorem MsS_eq_S_sq_sub_3S (h : QuotientSystem Q S) (o o2 : Fin 42) :
    MsS S o o2 = sumI (fun w => S o w * S w o2) - 3 * S o o2 := by
  have hS := system_S h o o2
  have hsq : sumI (fun w => S o w * S w o2) =
      (if o = o2 then 12 else 0) - G o o2 - S o o2 := by
    rw [← hS]
    exact (Int.add_sub_cancel (sumI (fun w => S o w * S w o2)) (S o o2)).symm
  rw [mss_entry, hsq]
  have hδ : 12 * (if o = o2 then (1 : Int) else 0) = if o = o2 then 12 else 0 := by
    if ho : o = o2 then
      rw [if_pos ho, if_pos ho, Int.mul_one]
    else
      rw [if_neg ho, if_neg ho, Int.mul_zero]
  rw [hδ]
  omega

/-- The gauge vector of a line lies in the kernel of `M_sS`.
    PROVED (choice-free) when the `#print axioms` line is a subset of
    `[propext, Quot.sound]`. -/
theorem line_ker_MsS (h : QuotientSystem Q S) (v0 : Fin 7) (o : Fin 42) :
    sumI (fun w => if E v0 w = 1 then MsS S o w * g v0 w else 0) = 0 := by
  have hoff : ∀ w, E v0 w = 0 → MsS S o w * g v0 w = 0 := by
    intro w hw
    rw [g_zero v0 w hw, Int.mul_zero]
  have hsum : sumI (fun w => if E v0 w = 1 then MsS S o w * g v0 w else 0) =
      sumI (fun w => MsS S o w * g v0 w) := by
    apply sumI_congr
    intro w
    if he : E v0 w = 1 then
      rw [if_pos he]
    else
      have h0 : E v0 w = 0 := by
        rcases E_bit v0 w with hz | ho
        · exact hz
        · exact absurd ho he
      rw [if_neg he, hoff w h0]
  rw [hsum]
  have hms : ∀ w, MsS S o w * g v0 w =
      (sumI (fun u => S o u * S u w) - 3 * S o w) * g v0 w := by
    intro w
    rw [MsS_eq_S_sq_sub_3S h o w]
  rw [sumI_congr hms]
  have hsplit : ∀ w, (sumI (fun u => S o u * S u w) - 3 * S o w) * g v0 w =
      sumI (fun u => S o u * S u w) * g v0 w + - (3 * S o w * g v0 w) := by
    intro w
    rw [Int.sub_mul]
    rfl
  rw [sumI_congr hsplit, Z2QuotientSpectrum.sumI_add]
  have hcross : sumI (fun w => sumI (fun u => S o u * S u w) * g v0 w) =
      sumI (fun u => S o u * sumI (fun w => S u w * g v0 w)) := by
    have h1 : ∀ w, sumI (fun u => S o u * S u w) * g v0 w =
        sumI (fun u => (S o u * S u w) * g v0 w) := by
      intro w
      exact (Z2QuotientSpectrum.sumI_mul_right (fun u => S o u * S u w) (g v0 w)).symm
    rw [sumI_congr h1, sumI_swap]
    apply sumI_congr
    intro u
    have h2 : ∀ w, (S o u * S u w) * g v0 w = S o u * (S u w * g v0 w) := by
      intro w
      ac_rfl
    rw [sumI_congr h2, Z2QuotientSpectrum.sumI_mul_left]
  have hso : ∀ u, sumI (fun w => S u w * g v0 w) = 0 := by
    intro u
    rw [sumI_congr (fun w => Int.mul_comm (S u w) (g v0 w))]
    exact sys_So h u v0
  rw [hcross, sumI_congr (fun u => by rw [hso u, Int.mul_zero]), sumI_zero, Int.zero_add]
  have hline : sumI (fun w => 3 * S o w * g v0 w) = 0 := by
    rw [sumI_congr (fun w => by ac_rfl : ∀ w, 3 * S o w * g v0 w = 3 * (g v0 w * S o w)),
      Z2QuotientSpectrum.sumI_mul_left, sys_So h o v0, Int.mul_zero]
  rw [← Int.neg_eq_zero] at hline
  -- goal is sum of the negation
  have hneg : sumI (fun w => - (3 * S o w * g v0 w)) =
      - sumI (fun w => 3 * S o w * g v0 w) := Z2QuotientSpectrum.sumI_neg _
  rw [hneg, sumI_congr (fun w => by ac_rfl : ∀ w, 3 * S o w * g v0 w = 3 * (g v0 w * S o w)),
    Z2QuotientSpectrum.sumI_mul_left, sys_So h o v0, Int.mul_zero, Int.neg_zero]

/-! ## Block of a subset `T` on the line through `v0` -/

def cardT (T : Fin 7 → Bool) : Nat :=
  sumFin (fun v : Fin 7 => if T v then 1 else 0)

def eT (T : Fin 7 → Bool) (z : Fin 42) : Nat :=
  sumFin (fun v : Fin 7 => if T v then E v z else 0)

def inC (v0 : Fin 7) (T : Fin 7 → Bool) (o : Fin 42) : Bool :=
  decide (E v0 o = 1 ∧ eT T o = 1)

def cardC (v0 : Fin 7) (T : Fin 7 → Bool) : Nat :=
  sumFin (fun o : Fin 42 => if inC v0 T o then 1 else 0)

def iota (v0 : Fin 7) (T : Fin 7 → Bool) (o : Fin 42) : Int :=
  if inC v0 T o then 1 else 0

theorem iota_true (v0 : Fin 7) (T : Fin 7 → Bool) (o : Fin 42) (h : inC v0 T o = true) :
    iota v0 T o = 1 := by
  unfold iota
  rw [if_pos h]

theorem iota_false (v0 : Fin 7) (T : Fin 7 → Bool) (o : Fin 42) (h : inC v0 T o = false) :
    iota v0 T o = 0 := by
  unfold iota
  rw [h]
  exact if_neg (by decide)

theorem iota_coe (v0 : Fin 7) (T : Fin 7 → Bool) (o : Fin 42) :
    iota v0 T o = ((if inC v0 T o then 1 else 0 : Nat) : Int) := by
  unfold iota
  if h : inC v0 T o = true then
    rw [if_pos h, if_pos h, Int.natCast_one]
  else
    rw [if_neg h, if_neg h, Int.natCast_zero]

theorem sumI_iota (v0 : Fin 7) (T : Fin 7 → Bool) :
    sumI (iota v0 T) = ((cardC v0 T : Nat) : Int) := by
  unfold cardC
  rw [sumI_congr (iota_coe v0 T), sumI_coe]

theorem bool_ff {b : Bool} (h : ¬ b = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

theorem inC_imp (v0 : Fin 7) (T : Fin 7 → Bool) (o : Fin 42) (ho : inC v0 T o = true) :
    E v0 o = 1 ∧ eT T o = 1 :=
  of_decide_eq_true ho

theorem not_inC_of_off (v0 : Fin 7) (T : Fin 7 → Bool) (o : Fin 42) (ho : E v0 o = 0) :
    inC v0 T o = false := by
  if hc : inC v0 T o = true then
    exact absurd (inC_imp v0 T o hc).1 (by rw [ho]; decide)
  else
    cases h : inC v0 T o with
    | false => rfl
    | true => exact absurd h hc

theorem S_zero_of_Q_ne_one (h : QuotientSystem Q S) {o o' : Fin 42} (hq : ¬ Q o o' = 1) :
    S o o' = 0 := by
  rcases sys_Srange h o o' with hs | hs | hs
  · exact absurd ((sys_link h o o').mpr (by rw [hs]; decide)) hq
  · exact hs
  · exact absurd ((sys_link h o o').mpr (by rw [hs]; decide)) hq

theorem S_mod_Q (h : QuotientSystem Q S) (o o' : Fin 42) :
    S o o' % 2 = ((Q o o' : Int) % 2) := by
  rcases sys_Srange h o o' with hs | hs | hs
  · have hQ : Q o o' = 1 := (sys_link h o o').mpr (by rw [hs]; decide)
    rw [hs, hQ]
    decide
  · have hn : ¬ Q o o' = 1 := by
      intro hQ
      exact absurd ((sys_link h o o').mp hQ) (by rw [hs]; decide)
    rcases nat_le_two (Q_le h o o') with h0 | h1 | h2
    · rw [hs, h0]
      decide
    · exact absurd h1 hn
    · rw [hs, h2]
      decide
  · have hQ : Q o o' = 1 := (sys_link h o o').mpr (by rw [hs]; decide)
    rw [hs, hQ]
    decide

theorem g_mod_E (v : Fin 7) (o : Fin 42) : g v o % 2 = ((E v o : Int) % 2) := by
  rcases eg_cases v o with ⟨he, hg⟩ | ⟨he, hg⟩
  · rw [he, hg]
    decide
  · rcases hg with hg | hg
    · rw [he, hg]
      decide
    · rw [he, hg]
      decide

theorem Mq_symm (o p : Fin 42) : Mq o p = Mq p o := by
  unfold Mq
  apply sumFin_congr
  intro v
  exact Nat.mul_comm _ _

theorem other_mass (v0 : Fin 7) (o : Fin 42) (ho : E v0 o = 1) :
    sumFin (fun v : Fin 7 => if v ≠ v0 then E v o else 0) = 1 := by
  have hsum := edge_count o
  have hfun : ∀ v, E v o =
      (if v = v0 then E v0 o else 0) + (if v ≠ v0 then E v o else 0) := by
    intro v
    if hv : v = v0 then
      rw [if_pos hv, hv, if_neg (fun h => h rfl), Nat.add_zero]
    else
      rw [if_neg hv, if_pos hv, Nat.zero_add]
  rw [sumFin_congr hfun, sumFin_add, sumFin_pick v0 (E v0 o), ho] at hsum
  have h2 : (2 : Nat) = 1 + 1 := by decide
  rw [h2] at hsum
  exact Nat.add_left_cancel hsum

theorem exists_other (v0 : Fin 7) (o : Fin 42) (ho : E v0 o = 1) :
    ∃ u, u ≠ v0 ∧ E u o = 1 ∧ ∀ w, w ≠ v0 → w ≠ u → E w o = 0 := by
  have hm := other_mass v0 o ho
  cases e : (List.finRange 7).find? (fun v => decide (v ≠ v0 ∧ E v o = 1)) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.mp e
    have hz : sumFin (fun v => if v ≠ v0 then E v o else 0) = sumFin (fun _ : Fin 7 => 0) := by
      apply sumFin_congr
      intro v
      have hn : ¬ (v ≠ v0 ∧ E v o = 1) := fun h1 =>
        hall v (List.mem_finRange v) (decide_eq_true h1)
      if hv : v ≠ v0 then
        have hE0 : E v o = 0 := by
          rcases E_bit v o with h0 | h1
          · exact h0
          · exact absurd ⟨hv, h1⟩ hn
        rw [if_pos hv, hE0]
      else
        rw [if_neg hv]
    have hzero : sumFin (fun _ : Fin 7 => 0) = 0 := by decide
    rw [hz, hzero] at hm
    exact absurd hm (by decide : (0 : Nat) ≠ 1)
  | some u =>
    have hu : u ≠ v0 ∧ E u o = 1 :=
      of_decide_eq_true (List.find?_some (p := fun v => decide (v ≠ v0 ∧ E v o = 1)) e)
    refine ⟨u, hu.1, hu.2, ?_⟩
    intro w hw0 hwu
    rcases E_bit w o with h0 | h1
    · exact h0
    · exfalso
      have htwo := two_le_sum (fun v => if v ≠ v0 then E v o else 0) u w hwu.symm
      have fu : (if u ≠ v0 then E u o else 0) = 1 := by rw [if_pos hu.1, hu.2]
      have fw : (if w ≠ v0 then E w o else 0) = 1 := by rw [if_pos hw0, h1]
      rw [fu, fw, hm] at htwo
      exact absurd htwo (by decide : ¬ (1 + 1 ≤ 1))

theorem eT_other (T : Fin 7 → Bool) (hT0 : T v0 = false) (o : Fin 42) (ho : E v0 o = 1) :
    ∃ u, u ≠ v0 ∧ E u o = 1 ∧ eT T o = (if T u then 1 else 0) ∧
      ∀ w, w ≠ v0 → w ≠ u → E w o = 0 := by
  obtain ⟨u, hne, hEu, honly⟩ := exists_other v0 o ho
  have he : eT T o = if T u then 1 else 0 := by
    have hfun : ∀ v, (if T v then E v o else 0) =
        if v = u then (if T u then 1 else 0) else 0 := by
      intro v
      if hv : v = u then
        rw [if_pos hv, hv, hEu]
      else if hv0 : v = v0 then
        have hTf : T v = false := by rw [hv0]; exact hT0
        rw [if_neg hv, if_neg (by rw [hTf]; decide : ¬ T v = true)]
      else
        rw [honly v hv0 hv, if_neg hv]
        if hTv : T v then
          rw [if_pos hTv]
        else
          rw [if_neg hTv]
    rw [show eT T o = sumFin (fun v => if T v then E v o else 0) from rfl,
      sumFin_congr hfun, sumFin_pick u]
  exact ⟨u, hne, hEu, he, honly⟩

theorem E_zero_off_support (T : Fin 7 → Bool) (hT0 : T v0 = false) {o : Fin 42}
    (ho : inC v0 T o = true) {i : Fin 7} (hi0 : i ≠ v0) (hTi : T i = false) :
    E i o = 0 := by
  have hE : E v0 o = 1 := (inC_imp v0 T o ho).1
  obtain ⟨u, hne, hEu, heT, honly⟩ := eT_other T hT0 o hE
  have hTu : T u = true := by
    have h1 : eT T o = 1 := (inC_imp v0 T o ho).2
    rw [heT] at h1
    if hTu : T u then
      exact hTu
    else
      rw [if_neg hTu] at h1
      exact absurd h1 (by decide)
  have hiu : i ≠ u := fun e => by
    rw [e, hTu] at hTi
    exact absurd hTi (by decide)
  exact honly i hi0 hiu

theorem inC_of_base (T : Fin 7 → Bool) (hT0 : T v0 = false) {v : Fin 7}
    (hvT : T v = true) (hv : v ≠ v0) {o : Fin 42} (h0 : E v0 o = 1) (hvE : E v o = 1) :
    inC v0 T o = true := by
  obtain ⟨u, hne, hEu, heT, honly⟩ := eT_other T hT0 o h0
  have hvu : v = u := by
    if h : v = u then
      exact h
    else
      exact absurd hvE (by rw [honly v hv h]; decide)
  have he1 : eT T o = 1 := by
    rw [heT, hvu.symm, if_pos hvT]
  exact decide_eq_true ⟨h0, he1⟩

theorem cardC_twice (T : Fin 7 → Bool) (hT0 : T v0 = false) :
    cardC v0 T = 2 * cardT T := by
  have hι : ∀ o, iota v0 T o =
      sumI (fun v : Fin 7 => if T v then ((E v0 o * E v o : Nat) : Int) else 0) := by
    intro o
    rcases E_bit v0 o with h0 | h1
    · have hfun : ∀ v, (if T v then ((E v0 o * E v o : Nat) : Int) else 0) = 0 := by
        intro v
        rw [h0, Nat.zero_mul]
        if hT : T v = true then
          rw [if_pos hT]
          rfl
        else
          rw [if_neg hT]
      rw [sumI_congr hfun, sumI_zero, iota_false v0 T o (not_inC_of_off v0 T o h0)]
    · obtain ⟨u, _, _, heT, _⟩ := eT_other T hT0 o h1
      have hcast : ∀ v, (if T v then ((E v0 o * E v o : Nat) : Int) else 0) =
          ((if T v then E v0 o * E v o else 0 : Nat) : Int) := by
        intro v
        if hT : T v = true then
          rw [if_pos hT, if_pos hT]
        else
          rw [if_neg hT, if_neg hT]
          rfl
      have hrhs : sumI (fun v : Fin 7 => if T v then ((E v0 o * E v o : Nat) : Int) else 0) =
          (eT T o : Int) := by
        rw [sumI_congr hcast, sumI_coe]
        apply congrArg (fun n : Nat => (n : Int))
        apply sumFin_congr
        intro v
        rw [h1, Nat.one_mul]
      rw [hrhs, heT]
      if hTu : T u = true then
        have he1 : eT T o = 1 := by rw [heT, if_pos hTu]
        have hc : inC v0 T o = true := decide_eq_true ⟨h1, he1⟩
        rw [iota_true v0 T o hc, if_pos hTu]
        rfl
      else
        have hc : inC v0 T o = false := by
          if ht : inC v0 T o = true then
            have h1e : eT T o = 1 := (inC_imp v0 T o ht).2
            rw [heT, if_neg hTu] at h1e
            exact absurd h1e (by decide)
          else
            exact bool_ff ht
        rw [iota_false v0 T o hc, if_neg hTu]
        rfl
  have hsum : sumI (iota v0 T) =
      sumI (fun v : Fin 7 => if T v then ((if v = v0 then 12 else 2 : Nat) : Int) else 0) := by
    have hswap : sumI (iota v0 T) =
        sumI (fun v : Fin 7 => sumI (fun o : Fin 42 =>
          if T v then ((E v0 o * E v o : Nat) : Int) else 0)) := by
      rw [sumI_congr hι, sumI_swap]
    rw [hswap]
    apply sumI_congr
    intro v
    if hT : T v = true then
      have hL : ∀ o, (if T v then ((E v0 o * E v o : Nat) : Int) else 0) =
          ((E v0 o * E v o : Nat) : Int) := by
        intro o
        rw [if_pos hT]
      rw [sumI_congr hL, sumI_coe, e_gram v0 v, if_pos hT]
      if hv : v = v0 then
        rw [if_pos hv.symm, if_pos hv]
      else
        rw [if_neg (fun e => hv e.symm), if_neg hv]
    else
      have h0 : ∀ o, (if T v then ((E v0 o * E v o : Nat) : Int) else 0) = 0 := by
        intro o
        rw [if_neg hT]
      rw [sumI_congr h0, sumI_zero, if_neg hT]
  have htwo : sumI (fun v : Fin 7 => if T v then ((if v = v0 then 12 else 2 : Nat) : Int) else 0) =
      2 * (cardT T : Int) := by
    have hfun : ∀ v, (if T v then ((if v = v0 then 12 else 2 : Nat) : Int) else 0) =
        2 * (if T v then (1 : Int) else 0) := by
      intro v
      if hT : T v = true then
        have hne : v ≠ v0 := fun e => by
          rw [e, hT0] at hT
          exact absurd hT (by decide)
        rw [if_pos hT, if_neg hne, if_pos hT, Int.mul_one]
        rfl
      else
        rw [if_neg hT, if_neg hT, Int.mul_zero]
    have hcast : ∀ v, (if T v then (1 : Int) else 0) =
        ((if T v then 1 else 0 : Nat) : Int) := by
      intro v
      if h : T v = true then
        rw [if_pos h, if_pos h]
        rfl
      else
        rw [if_neg h, if_neg h]
        rfl
    unfold cardT
    rw [sumI_congr hfun, Z2QuotientSpectrum.sumI_mul_left, sumI_congr hcast, sumI_coe]
  have htwoCast : (2 : Int) * (cardT T : Int) = ((2 * cardT T : Nat) : Int) := by
    have h2 : ((2 : Nat) : Int) = 2 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, Int.natCast_add, Int.natCast_one]
      rfl
    rw [← h2, Int.natCast_mul]
  have hI : ((cardC v0 T : Nat) : Int) = ((2 * cardT T : Nat) : Int) := by
    rw [← sumI_iota v0 T, hsum, htwo, htwoCast]
  exact Int.ofNat_inj.mp hI

theorem dot_E (T : Fin 7 → Bool) (hT0 : T v0 = false) (v : Fin 7) :
    sumI (fun o => iota v0 T o * (E v o : Int)) =
      if v = v0 then (cardC v0 T : Int) else if T v then 2 else 0 := by
  if hv : v = v0 then
    rw [if_pos hv]
    have hfun : ∀ o, iota v0 T o * (E v o : Int) = iota v0 T o := by
      intro o
      rw [hv]
      if hc : inC v0 T o = true then
        rw [iota_true v0 T o hc, (inC_imp v0 T o hc).1, Int.one_mul]
        rfl
      else
        have hf : inC v0 T o = false := by
          cases h : inC v0 T o with
          | false => rfl
          | true => exact absurd h hc
        rw [iota_false v0 T o hf,
          Int.zero_mul]
    rw [sumI_congr hfun, sumI_iota v0 T]
  else
    rw [if_neg hv]
    if hT : T v then
      rw [if_pos hT]
      have hfun : ∀ o, iota v0 T o * (E v o : Int) = ((E v0 o * E v o : Nat) : Int) := by
        intro o
        rcases E_bit v0 o with h0 | h1
        · rw [iota_false v0 T o (not_inC_of_off v0 T o h0), Int.zero_mul, h0, Nat.zero_mul]
          rfl
        · rcases E_bit v o with hv0 | hv1
          · rw [hv0, Nat.mul_zero, Int.natCast_zero, Int.mul_zero]
          · have hc : inC v0 T o = true := inC_of_base T hT0 hT hv h1 hv1
            rw [iota_true v0 T o hc, h1, hv1]
            rfl
      rw [sumI_congr hfun, sumI_coe, e_gram v0 v, if_neg (Ne.symm hv)]
      rfl
    else
      rw [if_neg hT]
      have hfun : ∀ o, iota v0 T o * (E v o : Int) = 0 := by
        intro o
        if hc : inC v0 T o = true then
          have hE0 : E v o = 0 := E_zero_off_support T hT0 hc hv (bool_ff hT)
          rw [hE0, Int.natCast_zero, Int.mul_zero]
        else
          have hf : inC v0 T o = false := by
            cases h : inC v0 T o with
            | false => rfl
            | true => exact absurd h hc
          rw [iota_false v0 T o hf,
            Int.zero_mul]
      rw [sumI_congr hfun, sumI_zero]

/-! ## Closed block: quadratic form and the block law -/

section Closed
variable (h : QuotientSystem Q S) (v0 : Fin 7) (T : Fin 7 → Bool) (hT0 : T v0 = false)
variable (hClosed : ∀ x y : Fin 42, inC v0 T x = true → E v0 y = 1 →
  inC v0 T y = false → Q x y = 0)
include h hT0 hClosed

omit hT0 in
theorem row_in_block (x : Fin 42) (hx : inC v0 T x = true) :
    sumFin (fun y => if inC v0 T y then Q x y else 0) = 2 := by
  have hline := line_mass h x v0 (inC_imp v0 T x hx).1
  have hfun : ∀ y, E v0 y * Q x y = if inC v0 T y then Q x y else 0 := by
    intro y
    if hy : inC v0 T y = true then
      rw [if_pos hy, (inC_imp v0 T y hy).1, Nat.one_mul]
    else
      have hf : inC v0 T y = false := by
        cases hb : inC v0 T y with
        | false => rfl
        | true => exact absurd hb hy
      rw [if_neg (by rw [hf]; decide : ¬ inC v0 T y = true)]
      if he : E v0 y = 1 then
        rw [he, hClosed x y hx he hf, Nat.mul_zero]
      else
        have h0 : E v0 y = 0 := by
          rcases E_bit v0 y with hz | ho
          · exact hz
          · exact absurd ho he
        rw [h0, Nat.zero_mul]
  rw [sumFin_congr hfun] at hline
  exact hline

omit hT0 in
theorem quad_Q_block :
    sumI (fun x => sumI (fun y => iota v0 T x * iota v0 T y * (Q x y : Int))) =
      2 * (cardC v0 T : Int) := by
  have hterm : ∀ x y, iota v0 T x * iota v0 T y * (Q x y : Int) =
      iota v0 T x * ((if inC v0 T y then Q x y else 0 : Nat) : Int) := by
    intro x y
    if hy : inC v0 T y = true then
      rw [iota_true v0 T y hy, if_pos hy, Int.mul_one]
    else
      rw [iota_false v0 T y (bool_ff hy), if_neg hy, Int.mul_zero, Int.zero_mul, Int.natCast_zero]
      exact (Int.mul_zero _).symm
  have hinner : ∀ x, sumI (fun y => iota v0 T x * iota v0 T y * (Q x y : Int)) =
      iota v0 T x * ((sumFin (fun y => if inC v0 T y then Q x y else 0) : Nat) : Int) := by
    intro x
    rw [sumI_congr (hterm x), Z2QuotientSpectrum.sumI_mul_left, sumI_coe]
  rw [sumI_congr hinner]
  have hrow : ∀ x, iota v0 T x *
      ((sumFin (fun y => if inC v0 T y then Q x y else 0) : Nat) : Int) =
      2 * iota v0 T x := by
    intro x
    if hx : inC v0 T x = true then
      rw [row_in_block h v0 T hClosed x hx, iota_true v0 T x hx, Int.one_mul, Int.mul_one]
      rw [show ((2 : Nat) : Int) = 2 by
        rw [show (2 : Nat) = 1 + 1 from rfl, Int.natCast_add, Int.natCast_one]
        rfl]
    else
      rw [iota_false v0 T x (bool_ff hx), Int.zero_mul, Int.mul_zero]
  rw [sumI_congr hrow, Z2QuotientSpectrum.sumI_mul_left, sumI_iota v0 T]

omit h hClosed in
theorem quad_M_block :
    sumI (fun x => sumI (fun y => iota v0 T x * iota v0 T y * (Mq x y : Int))) =
      (cardC v0 T : Int) * cardC v0 T + 2 * cardC v0 T := by
  have hMq : ∀ x y, (Mq x y : Int) =
      sumI (fun v : Fin 7 => (E v x : Int) * E v y) := by
    intro x y
    rw [show Mq x y = sumFin (fun v => E v x * E v y) from rfl, ← sumI_prod]
  have h1 : sumI (fun x => sumI (fun y => iota v0 T x * iota v0 T y * (Mq x y : Int))) =
      sumI (fun v : Fin 7 =>
        sumI (fun x => iota v0 T x * (E v x : Int)) *
          sumI (fun y => iota v0 T y * (E v y : Int))) := by
    have hA : sumI (fun x => sumI (fun y => iota v0 T x * iota v0 T y *
        sumI (fun v : Fin 7 => (E v x : Int) * E v y))) =
        sumI (fun v : Fin 7 => sumI (fun x => iota v0 T x * (E v x : Int)) *
          sumI (fun y => iota v0 T y * (E v y : Int))) := by
      have hmul : ∀ x y, iota v0 T x * iota v0 T y *
          sumI (fun v : Fin 7 => (E v x : Int) * E v y) =
          sumI (fun v : Fin 7 => (iota v0 T x * (E v x : Int)) *
            (iota v0 T y * (E v y : Int))) := by
        intro x y
        rw [(Z2QuotientSpectrum.sumI_mul_left (iota v0 T x * iota v0 T y) _).symm]
        apply sumI_congr
        intro v
        ac_rfl
      rw [sumI_congr (fun x => sumI_congr (fun y => hmul x y)),
        sumI_congr (fun x => sumI_swap _), sumI_swap]
      apply sumI_congr
      intro v
      exact (sum_mul_sum _ _).symm
    have hsub : sumI (fun x => sumI (fun y => iota v0 T x * iota v0 T y * (Mq x y : Int))) =
        sumI (fun x => sumI (fun y => iota v0 T x * iota v0 T y *
          sumI (fun v : Fin 7 => (E v x : Int) * E v y))) := by
      apply sumI_congr
      intro x
      apply sumI_congr
      intro y
      rw [hMq x y]
    rw [hsub, hA]
  rw [h1]
  have hdot : ∀ v, sumI (fun x => iota v0 T x * (E v x : Int)) *
      sumI (fun y => iota v0 T y * (E v y : Int)) =
      (if v = v0 then (cardC v0 T : Int) else if T v then 2 else 0) *
        (if v = v0 then (cardC v0 T : Int) else if T v then 2 else 0) := by
    intro v
    rw [dot_E T hT0 v]
  rw [sumI_congr hdot]
  have hfun : ∀ v, (if v = v0 then (cardC v0 T : Int) else if T v then 2 else 0) *
      (if v = v0 then (cardC v0 T : Int) else if T v then 2 else 0) =
      (if v = v0 then (cardC v0 T : Int) * cardC v0 T else 0) +
        (if v ≠ v0 ∧ T v then (4 : Int) else 0) := by
    intro v
    if hv : v = v0 then
      rw [show (if v = v0 then (cardC v0 T : Int) else if T v then 2 else 0) =
          (cardC v0 T : Int) from if_pos hv]
      rw [show (if v = v0 then (cardC v0 T : Int) * cardC v0 T else 0) =
          (cardC v0 T : Int) * cardC v0 T from if_pos hv]
      rw [show (if v ≠ v0 ∧ T v = true then (4 : Int) else 0) = 0 from
          if_neg (fun h => h.1 hv)]
      exact (Int.add_zero _).symm
    else if hT : T v = true then
      rw [show (if v = v0 then (cardC v0 T : Int) else if T v then 2 else 0) = 2 by
        rw [if_neg hv, if_pos hT]]
      rw [show (if v = v0 then (cardC v0 T : Int) * cardC v0 T else 0) = 0 from if_neg hv]
      rw [show (if v ≠ v0 ∧ T v = true then (4 : Int) else 0) = 4 from if_pos ⟨hv, hT⟩]
      rw [Int.zero_add]
      decide
    else
      rw [show (if v = v0 then (cardC v0 T : Int) else if T v then 2 else 0) = 0 by
        rw [if_neg hv, if_neg hT]]
      rw [show (if v = v0 then (cardC v0 T : Int) * cardC v0 T else 0) = 0 from if_neg hv]
      rw [show (if v ≠ v0 ∧ T v = true then (4 : Int) else 0) = 0 from
          if_neg (fun h => hT h.2)]
      rw [Int.mul_zero, Int.add_zero]
  rw [sumI_congr hfun, Z2QuotientSpectrum.sumI_add]
  have hdiag : sumI (fun v : Fin 7 => if v = v0 then (cardC v0 T : Int) * cardC v0 T else 0) =
      (cardC v0 T : Int) * cardC v0 T :=
    sumI_single v0 _
  have hrest : sumI (fun v : Fin 7 => if v ≠ v0 ∧ T v = true then (4 : Int) else 0) =
      4 * (cardT T : Int) := by
    have hfun2 : ∀ v, (if v ≠ v0 ∧ T v = true then (4 : Int) else 0) =
        4 * (if T v then 1 else 0) := by
      intro v
      if hT : T v = true then
        have hne : v ≠ v0 := fun e => by
          rw [e, hT0] at hT
          exact absurd hT (by decide)
        rw [if_pos ⟨hne, hT⟩, if_pos hT, Int.mul_one]
      else
        rw [if_neg (fun h => hT h.2), if_neg hT, Int.mul_zero]
    have hcast : ∀ v, (if T v then (1 : Int) else 0) =
        ((if T v then 1 else 0 : Nat) : Int) := by
      intro v
      if h : T v = true then
        rw [if_pos h, if_pos h, Int.natCast_one]
      else
        rw [if_neg h, if_neg h, Int.natCast_zero]
    unfold cardT
    rw [sumI_congr hfun2, Z2QuotientSpectrum.sumI_mul_left, sumI_congr hcast, sumI_coe]
  have hc : (cardC v0 T : Int) = 2 * (cardT T : Int) := by
    rw [cardC_twice T hT0, Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, Int.natCast_add, Int.natCast_one]
      rfl
    rw [h2]
  have hfour : (2 : Int) * 2 = 4 := by decide
  have htail : 2 * (2 * (cardT T : Int)) = 4 * (cardT T : Int) := by
    rw [← Int.mul_assoc, hfour]
  rw [hdiag, hrest, hc]
  exact congrArg (fun n => (2 * (cardT T : Int)) * (2 * (cardT T : Int)) + n) htail.symm

/-- The indicator of a line-closed block is isotropic for `M_sQ`. -/
theorem block_quad_zero :
    quad (MsQ Q) id (fun o => if inC v0 T o then 1 else 0) = 0 := by
  have hι : (fun o => if inC v0 T o then (1 : Int) else 0) = iota v0 T := rfl
  rw [hι]
  have hentry : ∀ a b, iota v0 T a * iota v0 T b * MsQ Q a b =
      iota v0 T a * iota v0 T b *
        (6 * (if a = b then (1 : Int) else 0) + 1 - (Mq a b : Int) - 2 * (Q a b : Int)) := by
    intro a b
    rw [msq_entry a b]
  unfold quad
  simp only [id]
  rw [sumI_congr (fun a => sumI_congr (fun b => hentry a b))]
  have hsplit : ∀ a b, iota v0 T a * iota v0 T b *
      (6 * (if a = b then (1 : Int) else 0) + 1 - (Mq a b : Int) - 2 * (Q a b : Int)) =
      6 * (iota v0 T a * iota v0 T b * (if a = b then 1 else 0)) +
        (iota v0 T a * iota v0 T b +
          (- (iota v0 T a * iota v0 T b * (Mq a b : Int)) +
            - (2 * (iota v0 T a * iota v0 T b * (Q a b : Int))))) := by
    intro a b
    generalize hp : iota v0 T a * iota v0 T b = p
    generalize hq : (if a = b then (1 : Int) else 0) = q
    generalize hr : (Mq a b : Int) = r
    generalize hs : (Q a b : Int) = s
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_one, Int.mul_neg, Int.mul_neg]
    ac_rfl
  rw [sumI_congr (fun a => sumI_congr (fun b => hsplit a b))]
  have hlin : sumI (fun a => sumI (fun b =>
      6 * (iota v0 T a * iota v0 T b * (if a = b then 1 else 0)) +
        (iota v0 T a * iota v0 T b +
          (- (iota v0 T a * iota v0 T b * (Mq a b : Int)) +
            - (2 * (iota v0 T a * iota v0 T b * (Q a b : Int))))))) =
      6 * sumI (fun a => iota v0 T a * iota v0 T a) +
        ((sumI (iota v0 T)) * sumI (iota v0 T) +
          (- sumI (fun a => sumI (fun b => iota v0 T a * iota v0 T b * (Mq a b : Int))) +
            - (2 * sumI (fun a => sumI (fun b =>
              iota v0 T a * iota v0 T b * (Q a b : Int)))))) := by
    have hpiece :
        sumI (fun a => sumI (fun b =>
          6 * (iota v0 T a * iota v0 T b * (if a = b then 1 else 0)))) =
        6 * sumI (fun a => iota v0 T a * iota v0 T a) := by
      rw [sumI_congr (fun a => Z2QuotientSpectrum.sumI_mul_left 6 _),
        Z2QuotientSpectrum.sumI_mul_left]
      apply congrArg (fun t => 6 * t)
      apply sumI_congr
      intro a
      have hpick : sumI (fun b => iota v0 T a * iota v0 T b * (if a = b then 1 else 0)) =
          iota v0 T a * iota v0 T a := by
        have hfun : ∀ b, iota v0 T a * iota v0 T b * (if a = b then (1 : Int) else 0) =
            if b = a then iota v0 T a * iota v0 T a else 0 := by
          intro b
          if hb : b = a then
            rw [if_pos hb, if_pos hb.symm, hb, Int.mul_one]
          else
            rw [if_neg hb, if_neg (fun e => hb e.symm), Int.mul_zero]
        rw [sumI_congr hfun, sumI_single a]
      exact hpick
    have hJ : sumI (fun a => sumI (fun b => iota v0 T a * iota v0 T b)) =
        sumI (iota v0 T) * sumI (iota v0 T) := by
      rw [sum_mul_sum]
    have hMneg : sumI (fun a => sumI (fun b =>
        - (iota v0 T a * iota v0 T b * (Mq a b : Int)))) =
        - sumI (fun a => sumI (fun b => iota v0 T a * iota v0 T b * (Mq a b : Int))) := by
      rw [sumI_congr (fun a => Z2QuotientSpectrum.sumI_neg _), Z2QuotientSpectrum.sumI_neg]
    have hQ : sumI (fun a => sumI (fun b =>
        - (2 * (iota v0 T a * iota v0 T b * (Q a b : Int))))) =
        - (2 * sumI (fun a => sumI (fun b => iota v0 T a * iota v0 T b * (Q a b : Int)))) := by
      rw [sumI_congr (fun a => Z2QuotientSpectrum.sumI_neg _), Z2QuotientSpectrum.sumI_neg]
      apply congrArg Neg.neg
      rw [sumI_congr (fun a => Z2QuotientSpectrum.sumI_mul_left 2 _),
        Z2QuotientSpectrum.sumI_mul_left]
    have hsum4 : sumI (fun a => sumI (fun b =>
        6 * (iota v0 T a * iota v0 T b * (if a = b then 1 else 0)) +
          (iota v0 T a * iota v0 T b +
            (- (iota v0 T a * iota v0 T b * (Mq a b : Int)) +
              - (2 * (iota v0 T a * iota v0 T b * (Q a b : Int))))))) =
        sumI (fun a => sumI (fun b =>
          6 * (iota v0 T a * iota v0 T b * (if a = b then 1 else 0)))) +
        (sumI (fun a => sumI (fun b => iota v0 T a * iota v0 T b)) +
          (sumI (fun a => sumI (fun b =>
            - (iota v0 T a * iota v0 T b * (Mq a b : Int)))) +
            sumI (fun a => sumI (fun b =>
              - (2 * (iota v0 T a * iota v0 T b * (Q a b : Int))))))) := by
      rw [sumI_congr (fun a => by
        rw [Z2QuotientSpectrum.sumI_add, Z2QuotientSpectrum.sumI_add, Z2QuotientSpectrum.sumI_add])]
      rw [Z2QuotientSpectrum.sumI_add, Z2QuotientSpectrum.sumI_add, Z2QuotientSpectrum.sumI_add]
    rw [hsum4, hpiece, hJ, hMneg, hQ]
  rw [hlin]
  have hdiag : sumI (fun a => iota v0 T a * iota v0 T a) = (cardC v0 T : Int) := by
    have hfun : ∀ a, iota v0 T a * iota v0 T a = iota v0 T a := by
      intro a
      if hc : inC v0 T a = true then
        rw [iota_true v0 T a hc,
          Int.mul_one]
      else
        have hf : inC v0 T a = false := by
          cases hb : inC v0 T a with
          | false => rfl
          | true => exact absurd hb hc
        rw [iota_false v0 T a hf,
          Int.mul_zero]
    rw [sumI_congr hfun, sumI_iota v0 T]
  have hcard : sumI (iota v0 T) = (cardC v0 T : Int) := sumI_iota v0 T
  rw [hdiag, hcard, quad_M_block v0 T hT0, quad_Q_block h v0 T hClosed]
  generalize hc : (cardC v0 T : Int) = c
  have hfour : (2 : Int) * (2 * c) = 4 * c := by
    rw [← Int.mul_assoc]
    have h22 : (2 : Int) * 2 = 4 := by decide
    rw [h22]
  rw [hfour, Int.neg_add, ← Int.add_assoc, Int.add_assoc, ← Int.add_assoc (c * c)]
  have hpair : (c : Int) * c + (- (c * c) + - (2 * c)) = - (2 * c) := by
    rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
  rw [hpair, ← Int.neg_add, (Int.add_mul (2 : Int) 4 c).symm]
  have h6 : (2 : Int) + 4 = 6 := by decide
  rw [h6, Int.add_right_neg]

/-- Off the line, the block meets `z` in `cardT - e_T(z)` quotient neighbours. -/
theorem block_law_sys (z : Fin 42) (hz : E v0 z = 0) :
    sumFin (fun x => if inC v0 T x then Q z x else 0) + eT T z = cardT T := by
  have hnull := MsQ_null_of_quad_zero h (iota v0 T) (block_quad_zero h v0 T hT0 hClosed)
  have himg := hnull z
  unfold img at himg
  simp only [id] at himg
  have hent : ∀ a, iota v0 T a * MsQ Q a z =
      iota v0 T a * (6 * (if a = z then 1 else 0) + 1 - (Mq a z : Int) - 2 * (Q a z : Int)) := by
    intro a
    rw [msq_entry a z]
  rw [sumI_congr hent] at himg
  have hιz : iota v0 T z = 0 := iota_false v0 T z (not_inC_of_off v0 T z hz)
  have hsplit : sumI (fun a => iota v0 T a *
      (6 * (if a = z then (1 : Int) else 0) + 1 - (Mq a z : Int) - 2 * (Q a z : Int))) =
      6 * iota v0 T z + sumI (iota v0 T) -
        sumI (fun a => iota v0 T a * (Mq a z : Int)) -
        2 * sumI (fun a => iota v0 T a * (Q a z : Int)) := by
    have hfun : ∀ a, iota v0 T a *
        (6 * (if a = z then (1 : Int) else 0) + 1 - (Mq a z : Int) - 2 * (Q a z : Int)) =
        6 * (iota v0 T a * (if a = z then 1 else 0)) + iota v0 T a +
          (- (iota v0 T a * (Mq a z : Int)) + - (2 * (iota v0 T a * (Q a z : Int)))) := by
      intro a
      generalize hp : iota v0 T a = p
      generalize hq : (if a = z then (1 : Int) else 0) = q
      generalize hr : (Mq a z : Int) = r
      generalize hs : (Q a z : Int) = s
      show p * (6 * q + 1 - r - 2 * s) =
        6 * (p * q) + p + (- (p * r) + - (2 * (p * s)))
      have hsub : p * (6 * q + 1 - r - 2 * s) =
          p * (6 * q + 1) - p * r - p * (2 * s) := by
        rw [Int.mul_sub, Int.mul_sub]
      rw [hsub, Int.mul_add, Int.mul_one]
      have h6 : p * (6 * q) = 6 * (p * q) := by
        rw [← Int.mul_assoc, Int.mul_comm p 6, Int.mul_assoc]
      have h2s : p * (2 * s) = 2 * (p * s) := by
        rw [← Int.mul_assoc, Int.mul_comm p 2, Int.mul_assoc]
      rw [h6, h2s, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ← Int.add_assoc]
    rw [sumI_congr hfun, Z2QuotientSpectrum.sumI_add, Z2QuotientSpectrum.sumI_add,
      Z2QuotientSpectrum.sumI_add]
    have hδ : sumI (fun a => 6 * (iota v0 T a * (if a = z then 1 else 0))) = 6 * iota v0 T z := by
      rw [Z2QuotientSpectrum.sumI_mul_left]
      apply congrArg (fun t => 6 * t)
      have hfun2 : ∀ a, iota v0 T a * (if a = z then (1 : Int) else 0) =
          if a = z then iota v0 T z else 0 := by
        intro a
        if ha : a = z then
          rw [if_pos ha, ha, if_pos rfl, Int.mul_one]
        else
          rw [if_neg ha, if_neg ha, Int.mul_zero]
      rw [sumI_congr hfun2, sumI_single z]
    have hM : sumI (fun a => - (iota v0 T a * (Mq a z : Int))) =
        - sumI (fun a => iota v0 T a * (Mq a z : Int)) :=
      Z2QuotientSpectrum.sumI_neg _
    have hQ2 : sumI (fun a => - (2 * (iota v0 T a * (Q a z : Int)))) =
        - (2 * sumI (fun a => iota v0 T a * (Q a z : Int))) := by
      rw [Z2QuotientSpectrum.sumI_neg, Z2QuotientSpectrum.sumI_mul_left]
    rw [hδ, hM, hQ2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ← Int.add_assoc]
  rw [hsplit, hιz, Int.mul_zero, Int.zero_add] at himg
  have hcard : sumI (iota v0 T) = (cardC v0 T : Int) := sumI_iota v0 T
  have hMq : sumI (fun a => iota v0 T a * (Mq a z : Int)) = 2 * (eT T z : Int) := by
    have hfun : ∀ a, iota v0 T a * (Mq a z : Int) =
        sumI (fun v : Fin 7 => iota v0 T a * (E v a : Int) * (E v z : Int)) := by
      intro a
      rw [show (Mq a z : Int) = sumI (fun v => (E v a : Int) * E v z) by
        rw [show Mq a z = sumFin (fun v => E v a * E v z) from rfl, ← sumI_prod],
        (Z2QuotientSpectrum.sumI_mul_left (iota v0 T a) _).symm]
      apply sumI_congr
      intro v
      ac_rfl
    rw [sumI_congr hfun, sumI_swap]
    apply Eq.trans
    · apply sumI_congr
      intro v
      rw [Z2QuotientSpectrum.sumI_mul_right, dot_E T hT0 v]
    · have hfun2 : ∀ v, (if v = v0 then (cardC v0 T : Int) else if T v then 2 else 0) *
          (E v z : Int) =
          2 * (if T v then (E v z : Int) else 0) := by
        intro v
        if hv : v = v0 then
          rw [if_pos hv, hv, hz, Int.natCast_zero, Int.mul_zero]
          have hTf : T v0 = false := hT0
          rw [if_neg (by rw [hTf]; decide)]
          exact (Int.mul_zero (2 : Int)).symm
        else
          rw [if_neg hv]
          if hT : T v = true then
            rw [if_pos hT, if_pos hT]
          else
            rw [if_neg hT, if_neg hT, Int.zero_mul, Int.mul_zero]
      have hcastE : ∀ j, (if T j then (E j z : Int) else 0) =
          ((if T j then E j z else 0 : Nat) : Int) := by
        intro j
        if hTj : T j = true then
          rw [if_pos hTj, if_pos hTj]
        else
          rw [if_neg hTj, if_neg hTj, Int.natCast_zero]
      rw [sumI_congr hfun2, Z2QuotientSpectrum.sumI_mul_left, sumI_congr hcastE, sumI_coe]
      unfold eT
      rfl
  have hQ : sumI (fun a => iota v0 T a * (Q a z : Int)) =
      (sumFin (fun x => if inC v0 T x then Q z x else 0) : Int) := by
    have hfun : ∀ a, iota v0 T a * (Q a z : Int) =
        ((if inC v0 T a then Q z a else 0 : Nat) : Int) := by
      intro a
      rw [Q_symm h a z]
      if hc : inC v0 T a = true then
        rw [iota_true v0 T a hc, if_pos hc, Int.one_mul]
      else
        have hf : inC v0 T a = false := bool_ff hc
        rw [iota_false v0 T a hf, if_neg (by rw [hf]; decide), Int.zero_mul, Int.natCast_zero]
    rw [sumI_congr hfun, sumI_coe]
  generalize hA : sumI (iota v0 T) = A at himg
  generalize hB : sumI (fun a => iota v0 T a * (Mq a z : Int)) = B at himg
  generalize hC : sumI (fun a => iota v0 T a * (Q a z : Int)) = C at himg
  rw [hcard] at hA
  rw [hMq] at hB
  rw [hQ] at hC
  rw [← hA, ← hB, ← hC, cardC_twice T hT0] at himg
  have hcast : ((2 * cardT T : Nat) : Int) = 2 * (cardT T : Int) := by
    rw [Int.natCast_mul]
    have h2n : ((2 : Nat) : Int) = 2 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, Int.natCast_add, Int.natCast_one]
      rfl
    rw [h2n]
  rw [hcast] at himg
  have h2 : (2 : Int) * (cardT T : Int) -
      2 * (eT T z : Int) - 2 * (sumFin (fun x => if inC v0 T x then Q z x else 0) : Int) = 0 := himg
  have hsum : (cardT T : Int) =
      (eT T z : Int) + (sumFin (fun x => if inC v0 T x then Q z x else 0) : Int) :=
    two_cancel _ _ _ h2
  have hnat : ((cardT T : Nat) : Int) =
      ((eT T z + sumFin (fun x => if inC v0 T x then Q z x else 0) : Nat) : Int) := by
    rw [hsum, ← Int.natCast_add]
  have heq : cardT T = eT T z + sumFin (fun x => if inC v0 T x then Q z x else 0) :=
    Int.ofNat_inj.mp hnat
  rw [Nat.add_comm]
  exact heq.symm

end Closed

/-! ## Mod-8 exclusion of a closed 3-block -/

def uC (v0 : Fin 7) (T : Fin 7 → Bool) (o : Fin 42) : Int :=
  if inC v0 T o then g v0 o else 0

def sigAt (S : Fin 42 → Fin 42 → Int) (v0 : Fin 7) (T : Fin 7 → Bool) (z : Fin 42) : Int :=
  sumI (fun x => uC v0 T x * S x z)

def gamAt (T : Fin 7 → Bool) (z : Fin 42) : Int :=
  sumI (fun v : Fin 7 => if T v then g v z else 0)

section Mod8
variable (h : QuotientSystem Q S) (v0 : Fin 7) (T : Fin 7 → Bool) (hT0 : T v0 = false)
variable (hClosed : ∀ x y : Fin 42, inC v0 T x = true → E v0 y = 1 →
  inC v0 T y = false → Q x y = 0)
include h hT0 hClosed

omit hT0 in
theorem sig_on_line (z : Fin 42) (hz : E v0 z = 1) : sigAt S v0 T z = 0 := by
  if hc : inC v0 T z = true then
    have hso := sys_So h z v0
    have hfun : ∀ w, g v0 w * S z w =
        (if inC v0 T w then g v0 w * S w z else 0) +
          (if E v0 w = 1 ∧ inC v0 T w = false then g v0 w * S z w else 0) := by
      intro w
      rw [sys_Ssym h z w]
      if hw : inC v0 T w = true then
        have hE : E v0 w = 1 := (inC_imp v0 T w hw).1
        rw [if_pos hw, if_neg (fun h => by
          have := h.2
          rw [hw] at this
          cases this), Int.add_zero]
      else
        have hf : inC v0 T w = false := by
          cases hb : inC v0 T w with
          | false => rfl
          | true => exact absurd hb hw
        rw [if_neg (by rw [hf]; decide)]
        if he : E v0 w = 1 then
          rw [if_pos ⟨he, hf⟩, Int.zero_add]
        else
          have h0 : E v0 w = 0 := by
            rcases E_bit v0 w with hz0 | ho
            · exact hz0
            · exact absurd ho he
          rw [g_zero v0 w h0, if_neg (fun h => he h.1), Int.zero_mul, Int.zero_add]
    rw [sumI_congr hfun, Z2QuotientSpectrum.sumI_add] at hso
    have hextra : sumI (fun w => if E v0 w = 1 ∧ inC v0 T w = false then g v0 w * S z w else 0) = 0 := by
      have h0 : ∀ w, (if E v0 w = 1 ∧ inC v0 T w = false then g v0 w * S z w else 0) = 0 := by
        intro w
        if hp : E v0 w = 1 ∧ inC v0 T w = false then
          have hQ : Q z w = 0 := hClosed z w hc hp.1 hp.2
          have hS0 : S z w = 0 := S_zero_of_Q_ne_one h (by rw [hQ]; decide)
          rw [if_pos hp, hS0, Int.mul_zero]
        else
          rw [if_neg hp]
      rw [sumI_congr h0, sumI_zero]
    rw [hextra, Int.add_zero] at hso
    have hsame : ∀ w, (if inC v0 T w = true then g v0 w * S w z else 0) =
        (if inC v0 T w = true then g v0 w else 0) * S w z := by
      intro w
      if hw : inC v0 T w = true then
        rw [if_pos hw, if_pos hw]
      else
        rw [if_neg hw, if_neg hw, Int.zero_mul]
    rw [sumI_congr hsame] at hso
    simpa [sigAt, uC] using hso
  else
    have hf : inC v0 T z = false := by
      cases hb : inC v0 T z with
      | false => rfl
      | true => exact absurd hb hc
    have h0 : ∀ x, uC v0 T x * S x z = 0 := by
      intro x
      if hx : inC v0 T x = true then
        have hQ : Q x z = 0 := hClosed x z hx hz hf
        have hS0 : S x z = 0 := S_zero_of_Q_ne_one h (by rw [hQ]; decide)
        rw [hS0, Int.mul_zero]
      else
        have hxf : inC v0 T x = false := by
          cases hb : inC v0 T x with
          | false => rfl
          | true => exact absurd hb hx
        simp [uC, hxf]
    simpa [sigAt] using (sumI_congr h0).trans sumI_zero

omit hT0 hClosed in
theorem cross_zero : sumI (fun z => sigAt S v0 T z * gamAt T z) = 0 := by
  have h1 : sumI (fun z => sigAt S v0 T z * gamAt T z) =
      sumI (fun x => uC v0 T x * sumI (fun z => S x z * gamAt T z)) := by
    unfold sigAt
    have hrew : sumI (fun z => sumI (fun x => uC v0 T x * S x z) * gamAt T z) =
        sumI (fun x => uC v0 T x * sumI (fun z => S x z * gamAt T z)) := by
      have hmul : ∀ z, sumI (fun x => uC v0 T x * S x z) * gamAt T z =
          sumI (fun x => uC v0 T x * (S x z * gamAt T z)) := by
        intro z
        rw [(Z2QuotientSpectrum.sumI_mul_right _ (gamAt T z)).symm]
        apply sumI_congr
        intro x
        ac_rfl
      rw [sumI_congr hmul, sumI_swap]
      apply sumI_congr
      intro x
      rw [Z2QuotientSpectrum.sumI_mul_left]
    simpa [sigAt] using hrew
  rw [h1]
  have hso : ∀ x, sumI (fun z => S x z * gamAt T z) = 0 := by
    intro x
    unfold gamAt
    have hswap : sumI (fun z => S x z * sumI (fun v : Fin 7 => if T v then g v z else 0)) =
        sumI (fun v : Fin 7 => if T v then sumI (fun z => g v z * S x z) else 0) := by
      rw [sumI_congr (fun z => (Z2QuotientSpectrum.sumI_mul_left (S x z) _).symm), sumI_swap]
      apply sumI_congr
      intro v
      if hT : T v = true then
        rw [if_pos hT]
        apply sumI_congr
        intro z
        rw [if_pos hT]
        ac_rfl
      else
        rw [if_neg hT]
        have h0 : ∀ z, S x z * (if T v then g v z else 0) = 0 := by
          intro z
          rw [if_neg hT, Int.mul_zero]
        rw [sumI_congr h0, sumI_zero]
    rw [hswap]
    have h0 : ∀ v, (if T v then sumI (fun z => g v z * S x z) else 0) = 0 := by
      intro v
      if hT : T v then
        rw [if_pos hT, sys_So h x v]
      else
        rw [if_neg hT]
    rw [sumI_congr h0, sumI_zero]
  rw [sumI_congr (fun x => by rw [hso x, Int.mul_zero]), sumI_zero]

omit h hClosed in
theorem u_norm (hT3 : cardT T = 3) :
    sumI (fun o => uC v0 T o * uC v0 T o) = 6 := by
  have hfun : ∀ o, uC v0 T o * uC v0 T o = iota v0 T o := by
    intro o
    if hc : inC v0 T o = true then
      have hg := g_of_line v0 o (inC_imp v0 T o hc).1
      unfold uC
      rw [show (if inC v0 T o then g v0 o else 0) = g v0 o from if_pos hc,
        pm_sq _ hg, iota_true v0 T o hc]
    else
      have hf : inC v0 T o = false := bool_ff hc
      unfold uC
      rw [show (if inC v0 T o then g v0 o else 0) = 0 from if_neg hc,
        Int.zero_mul, iota_false v0 T o hf]
  rw [sumI_congr hfun, sumI_iota v0 T, cardC_twice T hT0, hT3]
  decide

omit h hClosed in
theorem dot_u (hT3 : cardT T = 3) (i : Fin 7) :
    sumI (fun x => uC v0 T x * g i x) = if i = v0 then (6 : Int) else 0 := by
  if hi : i = v0 then
    rw [if_pos hi]
    have hfun : ∀ x, uC v0 T x * g i x = iota v0 T x := by
      intro x
      rw [hi]
      if hc : inC v0 T x = true then
        have hg := g_of_line v0 x (inC_imp v0 T x hc).1
        unfold uC iota
        rw [show (if inC v0 T x then g v0 x else 0) = g v0 x from if_pos hc, pm_sq _ hg, if_pos hc]
      else
        have hf : inC v0 T x = false := bool_ff hc
        unfold uC iota
        rw [show (if inC v0 T x then g v0 x else 0) = 0 from if_neg hc, Int.zero_mul, if_neg hc]
    rw [sumI_congr hfun, sumI_iota v0 T, cardC_twice T hT0, hT3]
    decide
  else
    rw [if_neg hi]
    if hTi : T i = true then
      have hfun : ∀ x, uC v0 T x * g i x = g v0 x * g i x := by
        intro x
        if hc : inC v0 T x = true then
          unfold uC
          rw [show (if inC v0 T x then g v0 x else 0) = g v0 x from if_pos hc]
        else
          have hf : inC v0 T x = false := bool_ff hc
          unfold uC
          rw [show (if inC v0 T x then g v0 x else 0) = 0 from if_neg hc, Int.zero_mul]
          rcases eg_cases i x with ⟨_, hgi⟩ | ⟨hei, _⟩
          · rw [hgi, Int.mul_zero]
          · rcases eg_cases v0 x with ⟨_, hgv⟩ | ⟨he0, _⟩
            · rw [hgv, Int.zero_mul]
            · exfalso
              have hc' := inC_of_base T hT0 hTi hi he0 hei
              rw [hf] at hc'
              exact absurd hc' (by decide)
      rw [sumI_congr hfun, sumI_congr (fun x => Int.mul_comm (g v0 x) (g i x)),
        gram i v0, if_neg hi]
    else
      have hFf : T i = false := by
        cases hb : T i with
        | false => rfl
        | true => exact absurd hb hTi
      have hfun : ∀ x, uC v0 T x * g i x = 0 := by
        intro x
        if hc : inC v0 T x = true then
          rw [g_zero i x (E_zero_off_support T hT0 hc hi hFf), Int.mul_zero]
        else
          have hf : inC v0 T x = false := by
            cases hb : inC v0 T x with
            | false => rfl
            | true => exact absurd hb hc
          unfold uC
          rw [show (if inC v0 T x then g v0 x else 0) = 0 from if_neg hc, Int.zero_mul]
      rw [sumI_congr hfun, sumI_zero]

omit h hClosed in
theorem uG_norm (hT3 : cardT T = 3) :
    sumI (fun x => sumI (fun y => uC v0 T x * G x y * uC v0 T y)) = 36 := by
  have hG : ∀ x y, uC v0 T x * G x y * uC v0 T y =
      sumI (fun i : Fin 7 => (uC v0 T x * g i x) * (uC v0 T y * g i y)) := by
    intro x y
    rw [show G x y = sumI (fun i : Fin 7 => g i x * g i y) from rfl]
    rw [(Z2QuotientSpectrum.sumI_mul_left (uC v0 T x) _).symm,
      (Z2QuotientSpectrum.sumI_mul_right _ (uC v0 T y)).symm]
    apply sumI_congr
    intro i
    ac_rfl
  rw [sumI_congr (fun x => sumI_congr (fun y => hG x y)),
    sumI_congr (fun x => sumI_swap _), sumI_swap]
  have hprod : ∀ i, sumI (fun x => sumI (fun y =>
      (uC v0 T x * g i x) * (uC v0 T y * g i y))) =
      sumI (fun x => uC v0 T x * g i x) * sumI (fun y => uC v0 T y * g i y) :=
    fun i => (sum_mul_sum _ _).symm
  rw [sumI_congr hprod, sumI_congr (fun i => by rw [dot_u v0 T hT0 hT3 i])]
  have hfun : ∀ i, (if i = v0 then (6 : Int) else 0) * (if i = v0 then (6 : Int) else 0) =
      if i = v0 then 36 else 0 := by
    intro i
    if hi : i = v0 then
      rw [if_pos hi, if_pos hi]
      decide
    else
      rw [if_neg hi, if_neg hi, Int.mul_zero]
  rw [sumI_congr hfun, sumI_single v0]

omit hT0 in
theorem uS_zero :
    sumI (fun x => sumI (fun y => uC v0 T x * S x y * uC v0 T y)) = 0 := by
  have hsig : ∀ y, sumI (fun x => uC v0 T x * S x y) = sigAt S v0 T y :=
    fun _ => by unfold sigAt; rfl
  have hre : sumI (fun x => sumI (fun y => uC v0 T x * S x y * uC v0 T y)) =
      sumI (fun y => sigAt S v0 T y * uC v0 T y) := by
    rw [sumI_swap]
    apply sumI_congr
    intro y
    rw [Z2QuotientSpectrum.sumI_mul_right, hsig y]
  rw [hre]
  have h0 : ∀ y, sigAt S v0 T y * uC v0 T y = 0 := by
    intro y
    if hc : inC v0 T y = true then
      rw [sig_on_line h v0 T hClosed y (inC_imp v0 T y hc).1, Int.zero_mul]
    else
      have hf : inC v0 T y = false := by
        cases hb : inC v0 T y with
        | false => rfl
        | true => exact absurd hb hc
      unfold uC
      rw [show (if inC v0 T y then g v0 y else 0) = 0 from if_neg hc, Int.mul_zero]
  rw [sumI_congr h0, sumI_zero]

theorem sig_sq (hT3 : cardT T = 3) : sumI (fun z => sigAt S v0 T z * sigAt S v0 T z) = 36 := by
  have hdot := dot_sq (uC v0 T) (fun x z => S x z)
  have hsig : ∀ z, sumI (fun x => uC v0 T x * S x z) = sigAt S v0 T z :=
    fun _ => by unfold sigAt; rfl
  have hstep : ∀ z, sumI (fun x => uC v0 T x * S x z) * sumI (fun y => uC v0 T y * S y z) =
      sigAt S v0 T z * sigAt S v0 T z := by
    intro z
    rw [hsig z]
  rw [sumI_congr hstep] at hdot
  have hS2 : ∀ x y, sumI (fun z => S x z * S y z) =
      (if x = y then 12 else 0) - G x y - S x y := by
    intro x y
    have hsym : sumI (fun z => S x z * S y z) = sumI (fun z => S x z * S z y) :=
      sumI_congr (fun z => by rw [sys_Ssym h y z])
    rw [hsym]
    have hs := system_S h x y
    rw [← Int.add_sub_cancel (sumI (fun z => S x z * S z y)) (S x y), hs]
  rw [hdot]
  have hsub : sumI (fun x => sumI (fun y => uC v0 T x * uC v0 T y *
      ((if x = y then 12 else 0) - G x y - S x y))) =
      12 * sumI (fun x => uC v0 T x * uC v0 T x) -
        sumI (fun x => sumI (fun y => uC v0 T x * G x y * uC v0 T y)) -
        sumI (fun x => sumI (fun y => uC v0 T x * S x y * uC v0 T y)) := by
    have hfun : ∀ x y, uC v0 T x * uC v0 T y *
        ((if x = y then 12 else 0) - G x y - S x y) =
        uC v0 T x * uC v0 T y * (if x = y then 12 else 0) +
          (- (uC v0 T x * G x y * uC v0 T y) +
            - (uC v0 T x * S x y * uC v0 T y)) := by
      intro x y
      generalize hp : uC v0 T x = p
      generalize hq : uC v0 T y = q
      generalize hd : (if x = y then (12 : Int) else 0) = d
      generalize hg : G x y = gv
      generalize hs : S x y = sv
      show p * q * (d - gv - sv) =
        p * q * d + (- (p * gv * q) + - (p * sv * q))
      have hsub : p * q * (d - gv - sv) = p * q * d - p * q * gv - p * q * sv := by
        rw [Int.mul_sub, Int.mul_sub]
      have hGv : p * q * gv = p * gv * q := by ac_rfl
      have hSv : p * q * sv = p * sv * q := by ac_rfl
      rw [hsub, hGv, hSv, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ← Int.add_assoc]
    rw [sumI_congr (fun x => sumI_congr (fun y => hfun x y)),
      sumI_congr (fun x => by rw [Z2QuotientSpectrum.sumI_add, Z2QuotientSpectrum.sumI_add]),
      Z2QuotientSpectrum.sumI_add, Z2QuotientSpectrum.sumI_add]
    have hδ : sumI (fun x => sumI (fun y =>
        uC v0 T x * uC v0 T y * (if x = y then 12 else 0))) =
        12 * sumI (fun x => uC v0 T x * uC v0 T x) := by
      rw [sumI_congr (fun x => by
        have hpick : sumI (fun y => uC v0 T x * uC v0 T y * (if x = y then (12 : Int) else 0)) =
            12 * (uC v0 T x * uC v0 T x) := by
          have hf : ∀ y, uC v0 T x * uC v0 T y * (if x = y then (12 : Int) else 0) =
              if y = x then 12 * (uC v0 T x * uC v0 T x) else 0 := by
            intro y
            if hy : y = x then
              rw [if_pos hy, hy, if_pos rfl, Int.mul_comm (uC v0 T x) (uC v0 T x)]
              ac_rfl
            else
              rw [if_neg hy, if_neg (fun e => hy e.symm), Int.mul_zero]
          rw [sumI_congr hf, sumI_single x]
        exact hpick), Z2QuotientSpectrum.sumI_mul_left]
    have hGn : sumI (fun x => sumI (fun y => - (uC v0 T x * G x y * uC v0 T y))) =
        - sumI (fun x => sumI (fun y => uC v0 T x * G x y * uC v0 T y)) := by
      rw [sumI_congr (fun x => Z2QuotientSpectrum.sumI_neg _), Z2QuotientSpectrum.sumI_neg]
    have hSn : sumI (fun x => sumI (fun y => - (uC v0 T x * S x y * uC v0 T y))) =
        - sumI (fun x => sumI (fun y => uC v0 T x * S x y * uC v0 T y)) := by
      rw [sumI_congr (fun x => Z2QuotientSpectrum.sumI_neg _), Z2QuotientSpectrum.sumI_neg]
    rw [hδ, hGn, hSn, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]
  rw [sumI_congr (fun x => sumI_congr (fun y => by rw [hS2 x y])), hsub,
    u_norm v0 T hT0 hT3, uG_norm v0 T hT0 hT3,
    uS_zero h v0 T hClosed]
  decide

omit h hT0 hClosed in
theorem sum_off_all (f : Fin 42 → Int) (hf : ∀ z, E v0 z = 1 → f z = 0) :
    sumI (fun z => if E v0 z = 0 then f z else 0) = sumI f := by
  apply sumI_congr
  intro z
  if he : E v0 z = 0 then
    rw [if_pos he]
  else
    have h1 : E v0 z = 1 := by
      rcases E_bit v0 z with hz | ho
      · exact absurd hz he
      · exact ho
    rw [if_neg he, hf z h1]

omit h hClosed in
theorem gam_sq_line (z : Fin 42) (hz : E v0 z = 1) :
    gamAt T z * gamAt T z = iota v0 T z := by
  obtain ⟨u, hne, hEu, heT, honly⟩ := eT_other T hT0 z hz
  have hfun : ∀ v, (if T v then g v z else (0 : Int)) =
      if v = u then (if T u then g u z else 0) else 0 := by
    intro v
    if hv : v = u then
      rw [if_pos hv, hv]
    else if hv0 : v = v0 then
      have hTf : T v = false := by rw [hv0]; exact hT0
      rw [if_neg hv, if_neg (by rw [hTf]; decide : ¬ T v = true)]
    else
      rw [g_zero v z (honly v hv0 hv), if_neg hv]
      if hTv : T v = true then
        rw [if_pos hTv]
      else
        rw [if_neg hTv]
  have hgam : gamAt T z = if T u then g u z else 0 := by
    unfold gamAt
    rw [sumI_congr hfun, sumI_single u]
  if hTu : T u = true then
    have he1 : eT T z = 1 := by rw [heT, if_pos hTu]
    have hc : inC v0 T z = true := decide_eq_true ⟨hz, he1⟩
    have hg := g_of_line u z hEu
    rw [hgam, if_pos hTu, pm_sq _ hg, iota_true v0 T z hc]
  else
    have he0 : eT T z = 0 := by rw [heT, if_neg hTu]
    have hc : inC v0 T z = false := by
      if ht : inC v0 T z = true then
        exact absurd (inC_imp v0 T z ht).2 (by rw [he0]; decide)
      else
        exact bool_ff ht
    rw [hgam, if_neg hTu, Int.mul_zero, iota_false v0 T z hc]

omit h hT0 hClosed in
theorem off_count : sumFin (fun z : Fin 42 => if E v0 z = 0 then 1 else 0) = 30 := by
  have h12 := edge_support v0
  have hfun : ∀ z, (1 : Nat) = (if E v0 z = 0 then 1 else 0) + E v0 z := by
    intro z
    rcases E_bit v0 z with h0 | h1
    · rw [if_pos h0, h0, Nat.add_zero]
    · rw [if_neg (fun h => by rw [h] at h1; exact absurd h1 (by decide)), h1]
  have h42 : sumFin (fun _ : Fin 42 => (1 : Nat)) = 42 := by decide
  rw [sumFin_congr hfun, sumFin_add, h12] at h42
  generalize hOff : sumFin (fun z : Fin 42 => if E v0 z = 0 then 1 else 0) = off at h42
  have h30 : (30 : Nat) + 12 = 42 := by decide
  have h := h42.trans h30.symm
  exact Nat.add_right_cancel h

theorem odd_off (hT3 : cardT T = 3) (z : Fin 42) (hz : E v0 z = 0) :
    (sigAt S v0 T z + gamAt T z) % 2 = 1 := by
  have hlaw := block_law_sys h v0 T hT0 hClosed z hz
  rw [hT3] at hlaw
  have hsig : sigAt S v0 T z % 2 =
      ((sumFin (fun x => if inC v0 T x then Q z x else 0) : Nat) : Int) % 2 := by
    have hterm : ∀ x, (uC v0 T x * S x z) % 2 =
        ((if inC v0 T x then Q z x else 0 : Nat) : Int) % 2 := by
      intro x
      if hc : inC v0 T x = true then
        have hg := g_of_line v0 x (inC_imp v0 T x hc).1
        unfold uC
        rw [show (if inC v0 T x then g v0 x else 0) = g v0 x from if_pos hc,
          mul_pm_emod2 _ _ hg, S_mod_Q h x z, Q_symm h x z, if_pos hc]
      else
        have hf : inC v0 T x = false := bool_ff hc
        unfold uC
        rw [show (if inC v0 T x then g v0 x else 0) = 0 from if_neg hc,
          Int.zero_mul, if_neg (by rw [hf]; decide)]
        decide
    unfold sigAt
    have hs := sumI_emod_congr 2 (fun x => uC v0 T x * S x z)
      (fun x => ((if inC v0 T x then Q z x else 0 : Nat) : Int)) hterm
    rw [hs, sumI_coe]
  have hgam : gamAt T z % 2 = ((eT T z : Nat) : Int) % 2 := by
    have hterm : ∀ v, (if T v then g v z else (0 : Int)) % 2 =
        ((if T v then E v z else 0 : Nat) : Int) % 2 := by
      intro v
      if hTv : T v = true then
        rw [if_pos hTv, if_pos hTv, g_mod_E v z]
      else
        rw [if_neg hTv, if_neg hTv]
        decide
    unfold gamAt
    rw [sumI_emod_congr 2 _ _ hterm, sumI_coe]
    unfold eT
    rfl
  rw [Int.add_emod, hsig, hgam, ← Int.add_emod, ← Int.natCast_add, hlaw]
  decide

theorem closed_block_false (hT3 : cardT T = 3) : False := by
  have hsig : sumI (fun z => if E v0 z = 0 then sigAt S v0 T z * sigAt S v0 T z else 0) = 36 := by
    rw [sum_off_all v0 (fun z => sigAt S v0 T z * sigAt S v0 T z)
        (fun z hz => by rw [sig_on_line h v0 T hClosed z hz, Int.mul_zero]),
      sig_sq h v0 T hT0 hClosed hT3]
  have hcross : sumI (fun z => if E v0 z = 0 then sigAt S v0 T z * gamAt T z else 0) = 0 := by
    rw [sum_off_all v0 (fun z => sigAt S v0 T z * gamAt T z)
        (fun z hz => by rw [sig_on_line h v0 T hClosed z hz, Int.zero_mul]),
      cross_zero h v0 T]
  have hgamAll : sumI (fun z => gamAt T z * gamAt T z) = 36 := by
    have hcount : sumI (fun z => gamAt T z * gamAt T z) =
        sumI (fun v : Fin 7 => if T v then (12 : Int) else 0) := by
      have hexp : ∀ z, gamAt T z * gamAt T z =
          sumI (fun v : Fin 7 => sumI (fun w : Fin 7 =>
            (if T v then g v z else 0) * (if T w then g w z else 0))) := by
        intro z
        unfold gamAt
        rw [sum_mul_sum]
      rw [sumI_congr hexp, sumI_swap]
      apply sumI_congr
      intro v
      rw [sumI_swap]
      if hv : T v = true then
        have hinner : ∀ w, sumI (fun z =>
            (if T v then g v z else 0) * (if T w then g w z else 0)) =
            if T w then (if v = w then 12 else 0) else 0 := by
          intro w
          if hw : T w = true then
            have hgv : ∀ z, (if T v then g v z else (0 : Int)) = g v z := fun _ => if_pos hv
            have hgw : ∀ z, (if T w then g w z else (0 : Int)) = g w z := fun _ => if_pos hw
            rw [sumI_congr (fun z => by rw [hgv z, hgw z]), gram v w, if_pos hw]
          else
            have h0 : ∀ z, (if T v then g v z else 0) * (if T w then g w z else 0) = 0 := by
              intro z
              rw [if_neg hw, Int.mul_zero]
            rw [sumI_congr h0, sumI_zero, if_neg hw]
        rw [sumI_congr hinner]
        have hpick : ∀ w, (if T w then if v = w then (12 : Int) else 0 else 0) =
            if w = v then 12 else 0 := by
          intro w
          if hwv : w = v then
            rw [hwv, if_pos hv, if_pos rfl]
          else
            rw [if_neg hwv]
            if hTw : T w = true then
              rw [if_pos hTw, if_neg (fun e => hwv e.symm)]
            else
              rw [if_neg hTw]
        rw [sumI_congr hpick, sumI_single v, if_pos hv]
      else
        have h0 : ∀ w, sumI (fun z =>
            (if T v then g v z else 0) * (if T w then g w z else 0)) = 0 := by
          intro w
          have hz : ∀ z, (if T v then g v z else 0) * (if T w then g w z else 0) = 0 := by
            intro z
            rw [if_neg hv, Int.zero_mul]
          rw [sumI_congr hz, sumI_zero]
        rw [sumI_congr h0, sumI_zero, if_neg hv]
    rw [hcount]
    have hfun : ∀ v, (if T v then (12 : Int) else 0) = 12 * (if T v then 1 else 0) := by
      intro v
      if hv : T v = true then
        rw [if_pos hv, if_pos hv, Int.mul_one]
      else
        rw [if_neg hv, if_neg hv, Int.mul_zero]
    have hcast : ∀ v, (if T v then (1 : Int) else 0) =
        ((if T v then 1 else 0 : Nat) : Int) := by
      intro v
      if hv : T v = true then
        rw [if_pos hv, if_pos hv, Int.natCast_one]
      else
        rw [if_neg hv, if_neg hv, Int.natCast_zero]
    rw [sumI_congr hfun, Z2QuotientSpectrum.sumI_mul_left, sumI_congr hcast, sumI_coe,
      show (sumFin fun j : Fin 7 => if T j then 1 else 0) = cardT T from rfl, hT3]
    decide
  have hline : sumI (fun z => if E v0 z = 1 then gamAt T z * gamAt T z else 0) = 6 := by
    have hfun : ∀ z, (if E v0 z = 1 then gamAt T z * gamAt T z else 0) =
        if E v0 z = 1 then iota v0 T z else 0 := by
      intro z
      if he : E v0 z = 1 then
        rw [if_pos he, if_pos he, gam_sq_line v0 T hT0 z he]
      else
        rw [if_neg he, if_neg he]
    rw [sumI_congr hfun]
    have hι : ∀ z, (if E v0 z = 1 then iota v0 T z else 0) = iota v0 T z := by
      intro z
      if he : E v0 z = 1 then
        rw [if_pos he]
      else
        have h0 : E v0 z = 0 := by
          rcases E_bit v0 z with hz | ho
          · exact hz
          · exact absurd ho he
        rw [if_neg he, iota_false v0 T z (not_inC_of_off v0 T z h0)]
    rw [sumI_congr hι, sumI_iota v0 T, cardC_twice T hT0, hT3]
    decide
  have hsplit := sumI_split_eq (fun z => gamAt T z * gamAt T z) (fun z => E v0 z = 0)
  have hgamOff : sumI (fun z => if E v0 z = 0 then gamAt T z * gamAt T z else 0) = 30 := by
    have hrest : sumI (fun z => if E v0 z = 0 then 0 else gamAt T z * gamAt T z) = 6 := by
      have hfun : ∀ z, (if E v0 z = 0 then (0 : Int) else gamAt T z * gamAt T z) =
          if E v0 z = 1 then gamAt T z * gamAt T z else 0 := by
        intro z
        rcases E_bit v0 z with h0 | h1
        · rw [if_pos h0, if_neg (by rw [h0]; decide)]
        · rw [if_neg (fun h => by rw [h] at h1; exact absurd h1 (by decide)), if_pos h1]
      rw [sumI_congr hfun, hline]
    rw [hgamAll, hrest] at hsplit
    have h36 : (36 : Int) = 30 + 6 := by decide
    rw [h36] at hsplit
    have hsub := congrArg (fun t => t - 6) hsplit
    rw [Int.add_sub_cancel, Int.add_sub_cancel] at hsub
    exact hsub.symm
  have hsq : ∀ a b : Int, (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    intro a b
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  have hfun : ∀ z, (if E v0 z = 0 then (sigAt S v0 T z + gamAt T z) *
      (sigAt S v0 T z + gamAt T z) else 0) =
      (if E v0 z = 0 then sigAt S v0 T z * sigAt S v0 T z else 0) +
        2 * (if E v0 z = 0 then sigAt S v0 T z * gamAt T z else 0) +
        (if E v0 z = 0 then gamAt T z * gamAt T z else 0) := by
    intro z
    if he : E v0 z = 0 then
      rw [if_pos he, if_pos he, if_pos he, if_pos he, hsq]
    else
      rw [if_neg he, if_neg he, if_neg he, if_neg he]
      decide
  have htot : sumI (fun z => if E v0 z = 0 then (sigAt S v0 T z + gamAt T z) *
      (sigAt S v0 T z + gamAt T z) else 0) = 66 := by
    rw [sumI_congr hfun, Z2QuotientSpectrum.sumI_add, Z2QuotientSpectrum.sumI_add,
      Z2QuotientSpectrum.sumI_mul_left, hsig, hcross, hgamOff]
    decide
  have hmod : ∀ z, (if E v0 z = 0 then (sigAt S v0 T z + gamAt T z) *
      (sigAt S v0 T z + gamAt T z) else 0) % 8 =
      (if E v0 z = 0 then (1 : Int) else 0) % 8 := by
    intro z
    if he : E v0 z = 0 then
      rw [if_pos he, if_pos he]
      exact sq_mod8_of_odd _ (odd_off h v0 T hT0 hClosed hT3 z he)
    else
      rw [if_neg he, if_neg he]
  have hcong := sumI_emod_congr 8
    (fun z => if E v0 z = 0 then (sigAt S v0 T z + gamAt T z) *
      (sigAt S v0 T z + gamAt T z) else 0)
    (fun z => if E v0 z = 0 then (1 : Int) else 0) hmod
  rw [htot] at hcong
  have hrhs : sumI (fun z => if E v0 z = 0 then (1 : Int) else 0) = 30 := by
    have hcast : ∀ z, (if E v0 z = 0 then (1 : Int) else 0) =
        ((if E v0 z = 0 then 1 else 0 : Nat) : Int) := by
      intro z
      if he : E v0 z = 0 then
        rw [if_pos he, if_pos he, Int.natCast_one]
      else
        rw [if_neg he, if_neg he, Int.natCast_zero]
    rw [sumI_congr hcast, sumI_coe, off_count v0]
    decide
  rw [hrhs] at hcong
  have h2 : ((66 : Int) % 8) = 2 := by decide
  have h6 : ((30 : Int) % 8) = 6 := by decide
  rw [h2, h6] at hcong
  exact absurd hcong (by decide)

end Mod8

/-- A line-closed 3-point block cannot occur.
    PROVED (choice-free) when the `#print axioms` line is a subset of
    `[propext, Quot.sound]`. -/
theorem no_block_union3_sys (h : QuotientSystem Q S) (v0 : Fin 7) (T : Fin 7 → Bool)
    (hT0 : T v0 = false) (hT3 : cardT T = 3) :
    ¬ (∀ x y : Fin 42, inC v0 T x = true → E v0 y = 1 → inC v0 T y = false → Q x y = 0) := by
  intro hClosed
  exact closed_block_false h v0 T hT0 hClosed hT3

def triad (s1 s2 s3 : Fin 7) : Fin 7 → Bool :=
  fun v => decide (v = s1 ∨ v = s2 ∨ v = s3)

theorem cardT_triad {s1 s2 s3 : Fin 7} (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3) :
    cardT (triad s1 s2 s3) = 3 := by
  have hfun : ∀ v, (if triad s1 s2 s3 v then 1 else 0) =
      (if v = s1 then 1 else 0) + ((if v = s2 then 1 else 0) + (if v = s3 then 1 else 0)) := by
    intro v
    if h1 : v = s1 then
      have ht : triad s1 s2 s3 v = true := by
        unfold triad
        rw [h1]
        exact decide_eq_true (Or.inl rfl)
      rw [if_pos ht, h1, if_pos rfl, if_neg h12, if_neg h13, Nat.add_zero]
    else if h2 : v = s2 then
      have ht : triad s1 s2 s3 v = true := by
        unfold triad
        rw [h2]
        exact decide_eq_true (Or.inr (Or.inl rfl))
      rw [if_pos ht, h2, if_neg (fun e => h1 (h2.trans e)), if_pos rfl, if_neg h23,
        Nat.zero_add, Nat.add_zero]
    else if h3 : v = s3 then
      have ht : triad s1 s2 s3 v = true := by
        unfold triad
        rw [h3]
        exact decide_eq_true (Or.inr (Or.inr rfl))
      rw [if_pos ht, h3, if_neg (fun e => h1 (h3.trans e)), if_neg (fun e => h2 (h3.trans e)),
        if_pos rfl, Nat.zero_add, Nat.zero_add]
    else
      have hf : triad s1 s2 s3 v = false := by
        unfold triad
        apply decide_eq_false
        intro h
        rcases h with hv | hv | hv
        · exact h1 hv
        · exact h2 hv
        · exact h3 hv
      rw [if_neg (by rw [hf]; decide), if_neg h1, if_neg h2, if_neg h3, Nat.zero_add, Nat.zero_add]
  unfold cardT
  rw [sumFin_congr hfun, sumFin_add, sumFin_add, sumFin_pick s1 1, sumFin_pick s2 1, sumFin_pick s3 1]

theorem triad_avoids {v0 s1 s2 s3 : Fin 7} (h0 : v0 ≠ s1) (h1 : v0 ≠ s2) (h2 : v0 ≠ s3) :
    triad s1 s2 s3 v0 = false := by
  unfold triad
  rw [decide_eq_false_iff_not]
  intro h
  rcases h with hv | hv | hv
  · exact h0 hv
  · exact h1 hv
  · exact h2 hv

/-- A K_{1,3} partner cycle is a closed 3-block, hence impossible.
    PROVED (choice-free) when the `#print axioms` line is a subset of
    `[propext, Quot.sound]`. -/
theorem no_K13_partner_cycle_sys (h : QuotientSystem Q S) (v0 s1 s2 s3 : Fin 7)
    (h01 : v0 ≠ s1) (h02 : v0 ≠ s2) (h03 : v0 ≠ s3)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (hpart : ∀ x, inC v0 (triad s1 s2 s3) x = true →
      ∃ p, Q x p = 2 ∧ inC v0 (triad s1 s2 s3) p = true) : False := by
  have hT0 := triad_avoids h01 h02 h03
  have hT3 := cardT_triad h12 h13 h23
  have hClosed : ∀ x y, inC v0 (triad s1 s2 s3) x = true → E v0 y = 1 →
      inC v0 (triad s1 s2 s3) y = false → Q x y = 0 := by
    intro x y hx hy hyf
    obtain ⟨p, hpQ, hpC⟩ := hpart x hx
    have hne : y ≠ p := fun e => by
      rw [e, hpC] at hyf
      exact absurd hyf (by decide)
    have hz := b1_absorb h v0 x p (inC_imp v0 _ x hx).1 (inC_imp v0 _ p hpC).1 hpQ y hne
    rw [hy, Nat.one_mul] at hz
    exact hz
  exact no_block_union3_sys h v0 (triad s1 s2 s3) hT0 hT3 hClosed

theorem E_only (o : Fin 42) {v w : Fin 7} (hvw : v ≠ w) (hv : E v o = 1) (hw : E w o = 1)
    {u : Fin 7} (huv : u ≠ v) (huw : u ≠ w) : E u o = 0 := by
  have hsum := edge_count o
  have hfun : ∀ i, E i o =
      (if i = v then 1 else 0) + ((if i = w then 1 else 0) +
        (if i ≠ v ∧ i ≠ w then E i o else 0)) := by
    intro i
    if hiv : i = v then
      subst hiv
      rw [if_pos rfl, hv, if_neg hvw, if_neg (fun h => h.1 rfl), Nat.add_zero]
    else if hiw : i = w then
      subst hiw
      rw [if_neg hiv, if_pos rfl, hw, if_neg (fun h => h.2 rfl), Nat.zero_add]
    else
      rw [if_neg hiv, if_neg hiw, if_pos ⟨hiv, hiw⟩, Nat.zero_add, Nat.zero_add]
  rw [sumFin_congr hfun, sumFin_add, sumFin_add, sumFin_pick v 1, sumFin_pick w 1] at hsum
  have hrest : sumFin (fun i => if i ≠ v ∧ i ≠ w then E i o else 0) = 0 := by
    have h2 : (2 : Nat) = 1 + (1 + 0) := by decide
    rw [h2] at hsum
    exact Nat.add_left_cancel (Nat.add_left_cancel hsum)
  have hz := Z3FpfOrbitMatrix.sumFin_eq_zero_of hrest u
  rw [if_pos ⟨huv, huw⟩] at hz
  exact hz

theorem Mq_one_line (o p : Fin 42) {v w u : Fin 7}
    (hvw : v ≠ w) (hvu : v ≠ u) (hwu : w ≠ u)
    (hov : E v o = 1) (how : E w o = 1) (hpv : E v p = 1) (hpu : E u p = 1) :
    Mq o p = 1 := by
  have hfun : ∀ i, E i o * E i p = if i = v then 1 else 0 := by
    intro i
    if hi : i = v then
      rw [if_pos hi, hi, hov, hpv]
    else if hiw : i = w then
      have hEp : E w p = 0 :=
        E_only p (v := v) (w := u) hvu hpv hpu (u := w) (Ne.symm hvw) hwu
      rw [if_neg hi, hiw, hEp, Nat.mul_zero]
    else if hiu : i = u then
      have hEo : E u o = 0 := E_only o hvw hov how (Ne.symm hvu) (Ne.symm hwu)
      rw [if_neg hi, hiu, hEo, Nat.zero_mul]
    else
      have hEo : E i o = 0 := E_only o hvw hov how hi hiw
      rw [if_neg hi, hEo, Nat.zero_mul]
  unfold Mq
  rw [sumFin_congr hfun, sumFin_pick v 1]

/-- Three star partners around a triangle of bases: twin entries and the
    cross/absorption zeros forced by `a1_two_star` and `b1_absorb`.
    PROVED (choice-free) when the `#print axioms` line is a subset of
    `[propext, Quot.sound]`. -/
theorem K3_partner_cycle_structure (h : QuotientSystem Q S)
    (a b c : Fin 7) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (o0 o1 o2 : Fin 42)
    (h0a : E a o0 = 1) (h0b : E b o0 = 1)
    (h1b : E b o1 = 1) (h1c : E c o1 = 1)
    (h2c : E c o2 = 1) (h2a : E a o2 = 1)
    (hq01 : Q o0 o1 = 2) (hq12 : Q (mate o1) o2 = 2)
    (hq20 : Q (mate o2) (mate o0) = 2) :
    Q o0 (mate o0) = 0 ∧ Q o1 (mate o1) = 0 ∧ Q o2 (mate o2) = 0 ∧
      Q o1 (mate o0) = 0 ∧ Q o0 (mate o2) = 0 ∧
      Q o0 (mate o1) = 0 ∧ Q o1 o2 = 0 ∧
      Q (mate o1) (mate o2) = 0 ∧ Q o2 (mate o0) = 0 ∧
      (∀ w, w ≠ o1 → E b w * Q o0 w = 0) ∧
      (∀ w, w ≠ o0 → E b w * Q o1 w = 0) ∧
      (∀ w, w ≠ o2 → E c w * Q (mate o1) w = 0) ∧
      (∀ w, w ≠ mate o1 → E c w * Q o2 w = 0) ∧
      (∀ w, w ≠ mate o0 → E a w * Q (mate o2) w = 0) ∧
      (∀ w, w ≠ mate o2 → E a w * Q (mate o0) w = 0) := by
  have hmq01 : Mq o0 o1 = 1 :=
    Mq_one_line o0 o1 (Ne.symm hab) hbc hac h0b h0a h1b h1c
  have hmq02 : Mq o0 o2 = 1 := Mq_one_line o0 o2 hab hac hbc h0a h0b h2a h2c
  have hmq12 : Mq o1 o2 = 1 :=
    Mq_one_line o1 o2 (Ne.symm hbc) (Ne.symm hac) (Ne.symm hab) h1c h1b h2c h2a
  have hMqL : ∀ o p, Mq (mate o) p = Mq o p := by
    intro o p
    unfold Mq
    apply sumFin_congr
    intro v
    rw [E_mate]
  have hMqR : ∀ o p, Mq o (mate p) = Mq o p := by
    intro o p
    unfold Mq
    apply sumFin_congr
    intro v
    rw [E_mate]
  have h01 := a1_two_star h o0 o1 (mate o2) hq01 hmq01
    (by rw [Q_symm h (mate o0) (mate o2)]; exact hq20)
    (by rw [hMqL, hMqR]; exact hmq02)
  have h12 := a1_two_star h o1 o0 o2 (by rw [Q_symm h o1 o0]; exact hq01)
    (by rw [Mq_symm]; exact hmq01) hq12 (by rw [hMqL]; exact hmq12)
  have h20 := a1_two_star h o2 (mate o1) (mate o0)
    (by rw [Q_symm h o2 (mate o1)]; exact hq12)
    (by rw [hMqR, Mq_symm]; exact hmq12)
    hq20 (by rw [hMqL, hMqR, Mq_symm]; exact hmq02)
  refine ⟨h01.1, h12.1, h20.1, h01.2.1, h01.2.2.1, h12.2.1, h12.2.2.1, h20.2.1, h20.2.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact b1_absorb h b o0 o1 h0b h1b hq01 w hw
  · intro w hw
    exact b1_absorb h b o1 o0 h1b h0b (by rw [Q_symm h o1 o0]; exact hq01) w hw
  · intro w hw
    exact b1_absorb h c (mate o1) o2 (by rw [E_mate]; exact h1c) h2c hq12 w hw
  · intro w hw
    exact b1_absorb h c o2 (mate o1) h2c (by rw [E_mate]; exact h1c)
      (by rw [Q_symm h o2 (mate o1)]; exact hq12) w hw
  · intro w hw
    exact b1_absorb h a (mate o2) (mate o0) (by rw [E_mate]; exact h2a) (by rw [E_mate]; exact h0a)
      hq20 w hw
  · intro w hw
    exact b1_absorb h a (mate o0) (mate o2) (by rw [E_mate]; exact h0a) (by rw [E_mate]; exact h2a)
      (by rw [Q_symm h (mate o0) (mate o2)]; exact hq20) w hw

/-- Single-arc data together with the mate-apex zero.
    PROVED (choice-free) when the `#print axioms` line is a subset of
    `[propext, Quot.sound]`. -/
theorem single_arc_summary (h : QuotientSystem Q S) (o : Fin 42) (hq : Q o (mate o) = 1) :
    ∃ w0, Q o w0 = 1 ∧ Q (mate o) w0 = 1 ∧ Mq o w0 = 0 ∧
      S o w0 * S w0 (mate o) = - S o (mate o) ∧
      (∀ w, Q o w * Q w (mate o) ≠ 0 → w = w0) ∧
      (∀ p, Q o p = 2 → Mq o p = 0 ∧ Q (mate o) p = 0) ∧
      (∀ p, Q (mate o) p = 2 → Mq (mate o) p = 0 ∧ Q o p = 0) := by
  obtain ⟨w0, ho, hm, hmq, hs, huniq, hp, hp'⟩ := single_arc h o hq
  refine ⟨w0, ho, hm, hmq, hs, huniq, ?_, ?_⟩
  · intro p hqp
    exact ⟨hp p hqp, mate_not_apex_sys h (mate o) p
      (by rw [mate_mate]; exact hqp)
      (by rw [mate_mate, Q_symm h (mate o) o]; exact hq)⟩
  · intro p hqp
    exact ⟨hp' p hqp, mate_not_apex_sys h o p hqp hq⟩

end Z2BlockUnion3
end Matrix99

#print axioms Matrix99.Z2BlockUnion3.MsQ_null_of_quad_zero
#print axioms Matrix99.Z2BlockUnion3.block_quad_zero
#print axioms Matrix99.Z2BlockUnion3.block_law_sys
#print axioms Matrix99.Z2BlockUnion3.no_block_union3_sys
#print axioms Matrix99.Z2BlockUnion3.no_K13_partner_cycle_sys
#print axioms Matrix99.Z2BlockUnion3.K3_partner_cycle_structure
#print axioms Matrix99.Z2BlockUnion3.MsS_eq_S_sq_sub_3S
#print axioms Matrix99.Z2BlockUnion3.line_ker_MsS
#print axioms Matrix99.Z2BlockUnion3.single_arc_summary
