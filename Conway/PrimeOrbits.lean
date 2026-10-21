/-
  Conway/PrimeOrbits.lean

  Orbit counting for automorphisms of prime order, and consequences for a
  Conway adjacency matrix (srg(99, 14, 1, 2)).

  * `orbit_count`: for s with s^[p] = id, p prime, and an s-invariant weight
    f : Fin n → Nat,
        Σ f = Σ_{s x = x} f + p * K        (K explicit).
    Proof: non-fixed points have orbits of exactly p distinct points (gcd
    argument, `no_short_return`); an orbit-minimum indicator `omin` sums to 1
    over each such orbit; reindex along s^[i] with `sumFin_comp_eq`.
  * `fixed_count_eq`: 99 = #fixed + p * K.
  * `fixed_nbr_count_eq`: for a fixed vertex a, 14 = #(fixed neighbours of a) + p * K.
  * `fixed_nbr_even`: for a fixed vertex a, #(fixed neighbours of a) is even
    (λ = 1: the common-neighbour partner map on N(a) is a fixed-point-free
    involution preserving fixedness; `orbit_count` with p = 2).
  * `prime_ge11_fixed_id`: p prime, p ≥ 11, g^[p] = id, g fixes a vertex
    ⇒ g = id.
  * `order11_fpf`, `prime_ge11_eq_11`, `prime_order_cases`: a nontrivial
    automorphism of prime order p has p ∈ {2, 3, 5, 7, 11}; for p = 11 it is
    fixed-point-free.

  Status: every theorem in this file is PROVED (choice-free); `#print axioms`
  lists only [propext, Quot.sound] (checked 2026-10-16, Lean 4.33.1).
  Scope: excludes all primes except 2, 3, 5, 7, 11 and shows order 11 is
  fixed-point-free.  Excluding p = 5 and p = 11 is NOT done here.
-/
import Conway.CauchyReduction
import Conway.CharIntegrality
import Conway.OrbitReindex

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_eq_single sumFin_le sumFin_lt_of_lt
  zero_fun_sumFin)

namespace PrimeOrbits

theorem ite_congr_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a b : Nat) :
    (if P then a else b) = if Q then a else b := by
  if hp : P then
    rw [if_pos hp, if_pos (h.mp hp)]
  else
    rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem list_sum_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => exact (Nat.zero_mul c).symm
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]
    omega

theorem sumFin_const {p : Nat} (c : Nat) : sumFin (fun _ : Fin p => c) = p * c := by
  unfold sumFin
  rw [list_sum_const, List.length_finRange]

/-! ## Iterates of a map of period p -/

section iterates
variable {n : Nat} {s : Fin n → Fin n}

theorem iter_comm (s : Fin n → Fin n) (k : Nat) (x : Fin n) : s (s^[k] x) = s^[k] (s x) :=
  iterate_succ_apply s k x

theorem iter_mul {m : Nat} {x : Fin n} (hx : s^[m] x = x) : ∀ q, s^[m * q] x = x
  | 0 => rfl
  | q + 1 => by rw [Nat.mul_succ, iterate_add_apply, hx, iter_mul hx q]

theorem iter_mod {m k : Nat} {x : Fin n} (hm : s^[m] x = x) :
    s^[k] x = s^[k % m] x := by
  have h := iterate_add_apply s (k % m) (m * (k / m)) x
  rw [iter_mul hm (k / m), Nat.mod_add_div] at h
  exact h

theorem iter_gcd (x : Fin n) (a b : Nat) :
    s^[a] x = x → s^[b] x = x → s^[Nat.gcd a b] x = x := by
  refine Nat.gcd.induction (P := fun a b => s^[a] x = x → s^[b] x = x →
    s^[Nat.gcd a b] x = x) a b ?_ ?_
  · intro b _ hb
    rw [Nat.gcd_zero_left]
    exact hb
  · intro a b _ ih ha hb
    rw [Nat.gcd_rec]
    exact ih ((iter_mod ha).symm.trans hb) ha

variable {p : Nat}

theorem iter_left_inv (hp : s^[p] = id) {i : Nat} (hi : i ≤ p) (y : Fin n) :
    s^[p - i] (s^[i] y) = y := by
  rw [← iterate_add_apply, Nat.sub_add_cancel hi]
  exact congrFun hp y

theorem iter_right_inv (hp : s^[p] = id) {i : Nat} (hi : i ≤ p) (y : Fin n) :
    s^[i] (s^[p - i] y) = y := by
  rw [← iterate_add_apply, Nat.add_sub_of_le hi]
  exact congrFun hp y

theorem iter_inj (hp : s^[p] = id) {i : Nat} (hi : i ≤ p) {a b : Fin n}
    (h : s^[i] a = s^[i] b) : a = b := by
  have e := congrArg (s^[p - i]) h
  rw [iter_left_inv hp hi, iter_left_inv hp hi] at e
  exact e

theorem iter_surj (hp : s^[p] = id) {i : Nat} (hi : i ≤ p) (y : Fin n) :
    ∃ x, s^[i] x = y :=
  ⟨s^[p - i] y, iter_right_inv hp hi y⟩

theorem iter_fixed {x : Fin n} (hx : s x = x) : ∀ k, s^[k] x = x
  | 0 => rfl
  | k + 1 => by
    show s (s^[k] x) = x
    rw [iter_fixed hx k]
    exact hx

theorem iter_invariant (f : Fin n → Nat) (hf : ∀ x, f (s x) = f x) :
    ∀ k x, f (s^[k] x) = f x
  | 0, _ => rfl
  | k + 1, x => by
    show f (s (s^[k] x)) = f x
    rw [hf, iter_invariant f hf k x]

/-- A non-fixed point does not return before p steps (p prime). -/
theorem no_short_return (hpr : IsPrimeNat p) (hp : s^[p] = id) {x : Fin n}
    (hmove : s x ≠ x) (k : Nat) (hk0 : 0 < k) (hkp : k < p) : s^[k] x ≠ x := by
  intro hk
  have hpx : s^[p] x = x := congrFun hp x
  have hg := iter_gcd x k p hk hpx
  rcases hpr.2 (Nat.gcd k p) (Nat.gcd_dvd_right k p) with h1 | h2
  · rw [h1] at hg
    exact hmove hg
  · have hle := Nat.gcd_le_left p hk0
    omega

/-- The orbit of a non-fixed point has p distinct points. -/
theorem orbit_inj (hpr : IsPrimeNat p) (hp : s^[p] = id) {x : Fin n} (hmove : s x ≠ x)
    (a b : Fin p) (hab : s^[a.val] x = s^[b.val] x) : a = b := by
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  if hlt : a.val < b.val then
    exfalso
    have hc : s^[a.val] (s^[b.val - a.val] x) = s^[a.val] x := by
      rw [← iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      exact hab.symm
    have hret := iter_inj hp (Nat.le_of_lt ha) hc
    exact no_short_return hpr hp hmove (b.val - a.val) (by omega) (by omega) hret
  else if hgt : b.val < a.val then
    exfalso
    have hc : s^[b.val] (s^[a.val - b.val] x) = s^[b.val] x := by
      rw [← iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
      exact hab
    have hret := iter_inj hp (Nat.le_of_lt hb) hc
    exact no_short_return hpr hp hmove (a.val - b.val) (by omega) (by omega) hret
  else
    omega

end iterates

/-! ## Orbit minimum -/

section orbitmin
variable {n : Nat} {s : Fin n → Fin n} {p : Nat}

def isMin (s : Fin n → Fin n) (p : Nat) (y : Fin n) : Bool :=
  (List.finRange p).all (fun j => decide (y.val ≤ (s^[j.val] y).val))

def omin (s : Fin n → Fin n) (p : Nat) (y : Fin n) : Nat :=
  if s y = y then 0 else if isMin s p y = true then 1 else 0

theorem isMin_iff {y : Fin n} :
    isMin s p y = true ↔ ∀ j : Fin p, y.val ≤ (s^[j.val] y).val := by
  unfold isMin
  rw [List.all_eq_true]
  constructor
  · intro h j
    exact of_decide_eq_true (h j (List.mem_finRange j))
  · intro h j _
    exact decide_eq_true (h j)

/-- Over Fin p, the minimum over all iterates equals the minimum over all naturals. -/
theorem forall_iter_iff (hp0 : 0 < p) (hp : s^[p] = id) (y : Fin n) (c : Nat) :
    (∀ j : Fin p, c ≤ (s^[j.val] y).val) ↔ ∀ k : Nat, c ≤ (s^[k] y).val := by
  constructor
  · intro h k
    have hpy : s^[p] y = y := congrFun hp y
    rw [iter_mod hpy]
    exact h ⟨k % p, Nat.mod_lt k hp0⟩
  · intro h j
    exact h j.val

/-- Unique minimiser of an injective function on Fin p. -/
theorem exists_min_list {α : Type} (h : α → Nat) :
    ∀ (l : List α), l ≠ [] → ∃ i ∈ l, ∀ j ∈ l, h i ≤ h j
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, List.mem_singleton_self a, fun j hj => by
      rw [List.mem_singleton.mp hj]
      exact Nat.le_refl _⟩
  | a :: b :: t, _ => by
    obtain ⟨i, hi, hmin⟩ := exists_min_list h (b :: t) (List.cons_ne_nil b t)
    if hai : h a ≤ h i then
      refine ⟨a, List.mem_cons_self, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact Nat.le_refl _
      · exact Nat.le_trans hai (hmin j hj')
    else
      refine ⟨i, List.mem_cons_of_mem a hi, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj'
      · omega
      · exact hmin j hj'

def minsB {p : Nat} (h : Fin p → Nat) (i : Fin p) : Bool :=
  (List.finRange p).all (fun j => decide (h i ≤ h j))

theorem minsB_iff {p : Nat} (h : Fin p → Nat) (i : Fin p) :
    minsB h i = true ↔ ∀ j : Fin p, h i ≤ h j := by
  unfold minsB
  rw [List.all_eq_true]
  constructor
  · intro hh j
    exact of_decide_eq_true (hh j (List.mem_finRange j))
  · intro hh j _
    exact decide_eq_true (hh j)

theorem sum_minsB {p : Nat} (hp0 : 0 < p) (h : Fin p → Nat)
    (hinj : ∀ a b, h a = h b → a = b) :
    sumFin (fun i => if minsB h i = true then 1 else 0) = 1 := by
  have hne : List.finRange p ≠ [] := by
    intro he
    have hm : (⟨0, hp0⟩ : Fin p) ∈ List.finRange p := List.mem_finRange _
    rw [he] at hm
    exact List.not_mem_nil hm
  obtain ⟨i0, _, hmin⟩ := exists_min_list h (List.finRange p) hne
  have hpt : ∀ i, (if minsB h i = true then (1 : Nat) else 0) = if i = i0 then 1 else 0 := by
    intro i
    apply ite_congr_iff
    rw [minsB_iff]
    constructor
    · intro hi
      have h1 := hi i0
      have h2 := hmin i (List.mem_finRange i)
      exact hinj i i0 (Nat.le_antisymm h1 h2)
    · intro hi j
      rw [hi]
      exact hmin j (List.mem_finRange j)
  rw [sumFin_congr hpt]
  exact sumFin_eq_single i0 (fun _ => 1)

/-- Each orbit of a non-fixed point contains exactly one orbit minimum. -/
theorem orbit_omin_sum (hpr : IsPrimeNat p) (hp : s^[p] = id) {x : Fin n} (hmove : s x ≠ x) :
    sumFin (fun i : Fin p => omin s p (s^[i.val] x)) = 1 := by
  have hp0 : 0 < p := by have := hpr.1; omega
  let h : Fin p → Nat := fun i => (s^[i.val] x).val
  have hinj : ∀ a b, h a = h b → a = b := fun a b hab =>
    orbit_inj hpr hp hmove a b (Fin.ext hab)
  have hpt : ∀ i : Fin p, omin s p (s^[i.val] x) = if minsB h i = true then 1 else 0 := by
    intro i
    have hi := i.isLt
    have hnf : s (s^[i.val] x) ≠ s^[i.val] x := by
      intro e
      rw [iter_comm s i.val x] at e
      exact hmove (iter_inj hp (Nat.le_of_lt hi) e)
    unfold omin
    rw [if_neg hnf]
    apply ite_congr_iff
    rw [isMin_iff, minsB_iff, forall_iter_iff hp0 hp]
    constructor
    · intro hk j
      have := hk (j.val + (p - i.val))
      rw [iterate_add_apply, iter_left_inv hp (Nat.le_of_lt hi)] at this
      exact this
    · intro hj k
      have hall := (forall_iter_iff hp0 hp x (s^[i.val] x).val).mp hj
      have := hall (k + i.val)
      rw [iterate_add_apply] at this
      exact this
  rw [sumFin_congr hpt]
  exact sum_minsB hp0 h hinj

/-- Orbit counting: Σ f = Σ_{fixed} f + p * Σ f * omin, for s-invariant f. -/
theorem orbit_count (hpr : IsPrimeNat p) (hp : s^[p] = id) (f : Fin n → Nat)
    (hf : ∀ x, f (s x) = f x) :
    sumFin f = sumFin (fun x => if s x = x then f x else 0) +
      p * sumFin (fun x => f x * omin s p x) := by
  have hpt : ∀ x, f x = (if s x = x then f x else 0) +
      sumFin (fun i : Fin p => f x * omin s p (s^[i.val] x)) := by
    intro x
    rw [sumFin_mul_left]
    if hx : s x = x then
      rw [if_pos hx]
      have hz : sumFin (fun i : Fin p => omin s p (s^[i.val] x)) = 0 := by
        apply zero_fun_sumFin
        intro i
        unfold omin
        rw [iter_fixed hx, if_pos hx]
      rw [hz, Nat.mul_zero, Nat.add_zero]
    else
      rw [if_neg hx, orbit_omin_sum hpr hp hx, Nat.mul_one, Nat.zero_add]
  have hsum : sumFin f = sumFin (fun x => (if s x = x then f x else 0) +
      sumFin (fun i : Fin p => f x * omin s p (s^[i.val] x))) := sumFin_congr hpt
  rw [hsum, sumFin_add, sumFin_swap_rect]
  have hinner : ∀ i : Fin p,
      sumFin (fun x => f x * omin s p (s^[i.val] x)) = sumFin (fun x => f x * omin s p x) := by
    intro i
    have hi : i.val ≤ p := Nat.le_of_lt i.isLt
    have e1 : sumFin (fun x => f x * omin s p (s^[i.val] x)) =
        sumFin (fun x => f (s^[i.val] x) * omin s p (s^[i.val] x)) := by
      apply sumFin_congr
      intro x
      rw [iter_invariant f hf i.val x]
    rw [e1]
    exact sumFin_comp_eq (s^[i.val]) (fun a b h => iter_inj hp hi h) (iter_surj hp hi)
      (fun y => f y * omin s p y)
  rw [sumFin_congr hinner, sumFin_const]

end orbitmin

/-! ## Consequences for a Conway adjacency matrix -/

section conway
variable {A : Matrix99 Nat} {g : Fin 99 → Fin 99} {p : Nat}

theorem binary_of (hA : ConwayAdj A) (u v : Fin 99) : A u v = 0 ∨ A u v = 1 := hA.2.2.1 u v

/-- 99 = #fixed + p * K. -/
theorem fixed_count_eq (hpr : IsPrimeNat p) (hp : g^[p] = id) :
    ∃ K, 99 = sumFin (fun x => if g x = x then 1 else 0) + p * K := by
  have h := orbit_count hpr hp (fun _ : Fin 99 => 1) (fun _ => rfl)
  have h99 : sumFin (fun _ : Fin 99 => (1 : Nat)) = 99 := by decide
  rw [h99] at h
  exact ⟨_, h⟩

/-- Number of fixed neighbours of `a`. -/
def fixedNbrs (A : Matrix99 Nat) (g : Fin 99 → Fin 99) (a : Fin 99) : Nat :=
  sumFin (fun x => if g x = x then A a x else 0)

/-- For a fixed vertex a: 14 = #(fixed neighbours) + p * K. -/
theorem fixed_nbr_count_eq (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (hpr : IsPrimeNat p) (hp : g^[p] = id) {a : Fin 99} (ha : g a = a) :
    ∃ K, 14 = fixedNbrs A g a + p * K := by
  have hinv : ∀ x, A a (g x) = A a x := by
    intro x
    have h := hiso a x
    rw [ha] at h
    exact h
  have h := orbit_count hpr hp (fun x => A a x) hinv
  have hrow : sumFin (fun x => A a x) = 14 := conway_row_sum A hA a
  rw [hrow] at h
  exact ⟨_, h⟩

theorem common_sum_adj (hA : ConwayAdj A) {a b : Fin 99} (hab : A a b = 1) :
    sumFin (fun w => A a w * A w b) = 1 := by
  have h := CharInt.sq_eq hA a b
  have hne : a ≠ b := by
    intro e
    rw [e, hA.1 b] at hab
    exact absurd hab (by decide)
  have hd : CharInt.dl a b = 0 := by
    unfold CharInt.dl
    rw [if_neg hne]
  rw [hd, hab] at h
  omega

theorem common_sum_nonadj (hA : ConwayAdj A) {a b : Fin 99} (hne : a ≠ b) (hab : A a b = 0) :
    sumFin (fun w => A a w * A w b) = 2 := by
  have h := CharInt.sq_eq hA a b
  have hd : CharInt.dl a b = 0 := by
    unfold CharInt.dl
    rw [if_neg hne]
  rw [hd, hab] at h
  omega

/-- A positive common-neighbour count yields a common neighbour. -/
theorem exists_common (hA : ConwayAdj A) (a b : Fin 99)
    (hpos : 1 ≤ sumFin (fun w => A a w * A w b)) : ∃ w, A a w = 1 ∧ A w b = 1 := by
  cases hf : (List.finRange 99).find? (fun w => A a w == 1 && A w b == 1) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.mp hf
    have hz : sumFin (fun w => A a w * A w b) = 0 := by
      apply zero_fun_sumFin
      intro w
      have hw := hall w (List.mem_finRange w)
      rcases binary_of hA a w with h1 | h1 <;> rcases binary_of hA w b with h2 | h2 <;>
        rw [h1, h2] <;> first | rfl | exact absurd rfl (by rw [h1, h2] at hw; exact hw)
    omega
  | some w =>
    have hw := List.find?_some hf
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hw
    exact ⟨w, hw.1, hw.2⟩

/-- Two common neighbours of an adjacent pair coincide (λ = 1). -/
theorem common_unique (hA : ConwayAdj A) {a b : Fin 99} (hab : A a b = 1)
    {w c : Fin 99} (hw1 : A a w = 1) (hw2 : A w b = 1) (hc1 : A a c = 1) (hc2 : A c b = 1) :
    w = c := by
  if hwc : w = c then
    exact hwc
  else
    exfalso
    have hs := common_sum_adj hA hab
    have hpt : ∀ x, (if x = w then A a x * A x b else 0) + (if x = c then A a x * A x b else 0) ≤
        A a x * A x b := by
      intro x
      if hxw : x = w then
        have hxc : ¬ x = c := fun e => hwc (hxw ▸ e)
        rw [if_pos hxw, if_neg hxc]
        omega
      else
        rw [if_neg hxw]
        if hxc : x = c then rw [if_pos hxc]; omega else rw [if_neg hxc]; omega
    have hle := sumFin_le hpt
    rw [sumFin_add, sumFin_eq_single w (fun x => A a x * A x b),
      sumFin_eq_single c (fun x => A a x * A x b)] at hle
    rw [hw1, hw2, hc1, hc2] at hle
    omega

/-- The common neighbour of a and b (for adjacent a, b). -/
def cn (A : Matrix99 Nat) (a b : Fin 99) : Fin 99 :=
  ((List.finRange 99).find? (fun w => A a w == 1 && A w b == 1)).getD b

theorem cn_spec (hA : ConwayAdj A) {a b : Fin 99} (hab : A a b = 1) :
    A a (cn A a b) = 1 ∧ A (cn A a b) b = 1 := by
  unfold cn
  cases hf : (List.finRange 99).find? (fun w => A a w == 1 && A w b == 1) with
  | none =>
    exfalso
    obtain ⟨w, hw1, hw2⟩ := exists_common hA a b (by rw [common_sum_adj hA hab]; exact Nat.le_refl 1)
    have hall := List.find?_eq_none.mp hf w (List.mem_finRange w)
    rw [hw1, hw2] at hall
    exact hall rfl
  | some w =>
    have hw := List.find?_some hf
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hw
    exact hw

theorem symm_adj (hA : ConwayAdj A) {u v : Fin 99} (h : A u v = 1) : A v u = 1 := by
  rw [hA.2.1 v u]
  exact h

/-- Partner involution on N(a). -/
def tau (A : Matrix99 Nat) (a : Fin 99) (x : Fin 99) : Fin 99 :=
  if A a x = 1 then cn A a x else x

theorem tau_adj (hA : ConwayAdj A) {a x : Fin 99} (hx : A a x = 1) :
    tau A a x = cn A a x ∧ A a (tau A a x) = 1 ∧ A (tau A a x) x = 1 := by
  unfold tau
  rw [if_pos hx]
  exact ⟨rfl, cn_spec hA hx⟩

theorem tau_tau (hA : ConwayAdj A) (a x : Fin 99) : tau A a (tau A a x) = x := by
  if hx : A a x = 1 then
    obtain ⟨_, hc1, hc2⟩ := tau_adj hA hx
    obtain ⟨e, hd1, hd2⟩ := tau_adj hA hc1
    -- x is a common neighbour of a and c = tau x
    have hxc : A x (tau A a x) = 1 := symm_adj hA hc2
    have := common_unique hA hc1 hd1 hd2 hx hxc
    exact this
  else
    unfold tau
    rw [if_neg hx, if_neg hx]

theorem tau_period (hA : ConwayAdj A) (a : Fin 99) : (tau A a)^[2] = id := by
  funext x
  exact tau_tau hA a x

theorem tau_ne (hA : ConwayAdj A) {a x : Fin 99} (hx : A a x = 1) : tau A a x ≠ x := by
  intro e
  obtain ⟨_, _, h2⟩ := tau_adj hA hx
  rw [e, hA.1 x] at h2
  exact absurd h2 (by decide)

theorem isPrime_two : IsPrimeNat 2 := by
  refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
  have hle := Nat.le_of_dvd (by decide) hd
  have hd0 : d ≠ 0 := by
    intro e
    rw [e] at hd
    have := Nat.eq_zero_of_zero_dvd hd
    exact absurd this (by decide)
  omega

/-- For a fixed vertex a, the number of fixed neighbours of a is even. -/
theorem fixed_nbr_even (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    {a : Fin 99} (ha : g a = a) : ∃ K, fixedNbrs A g a = 2 * K := by
  let f : Fin 99 → Nat := fun x => if g x = x then A a x else 0
  have hinv_a : ∀ x, A a (g x) = A a x := by
    intro x
    have h := hiso a x
    rw [ha] at h
    exact h
  -- g preserves common neighbours of a and a fixed vertex
  have hfix_iff : ∀ x, A a x = 1 → (g x = x ↔ g (tau A a x) = tau A a x) := by
    intro x hx
    obtain ⟨_, hc1, hc2⟩ := tau_adj hA hx
    constructor
    · intro hgx
      have h1 : A a (g (tau A a x)) = 1 := by rw [hinv_a]; exact hc1
      have h2 : A (g (tau A a x)) x = 1 := by
        have := hiso (tau A a x) x
        rw [hgx] at this
        rw [this]
        exact hc2
      exact common_unique hA hx h1 h2 hc1 hc2
    · intro hgc
      have hxc : A x (tau A a x) = 1 := symm_adj hA hc2
      have h1 : A a (g x) = 1 := by rw [hinv_a]; exact hx
      have h2 : A (g x) (tau A a x) = 1 := by
        have := hiso x (tau A a x)
        rw [hgc] at this
        rw [this]
        exact hxc
      obtain ⟨_, hd1, hd2⟩ := tau_adj hA hc1
      have e1 := common_unique hA hc1 h1 h2 hd1 hd2
      have e2 := common_unique hA hc1 hx hxc hd1 hd2
      exact e1.trans e2.symm
  have hf : ∀ x, f (tau A a x) = f x := by
    intro x
    show (if g (tau A a x) = tau A a x then A a (tau A a x) else 0) =
      (if g x = x then A a x else 0)
    if hx : A a x = 1 then
      obtain ⟨_, hc1, _⟩ := tau_adj hA hx
      rw [hc1, hx]
      exact ite_congr_iff (hfix_iff x hx).symm 1 0
    else
      have ht : tau A a x = x := by unfold tau; rw [if_neg hx]
      rw [ht]
  have h := orbit_count isPrime_two (tau_period hA a) f hf
  have hz : sumFin (fun x => if tau A a x = x then f x else 0) = 0 := by
    apply zero_fun_sumFin
    intro x
    if hx : A a x = 1 then
      rw [if_neg (tau_ne hA hx)]
    else
      have hx0 : A a x = 0 := by
        rcases binary_of hA a x with h0 | h1
        · exact h0
        · exact absurd h1 hx
      show (if tau A a x = x then (if g x = x then A a x else 0) else 0) = 0
      rw [hx0]
      if ht : tau A a x = x then
        rw [if_pos ht]
        if hg : g x = x then rw [if_pos hg] else rw [if_neg hg]
      else
        rw [if_neg ht]
  rw [hz, Nat.zero_add] at h
  exact ⟨_, h⟩

theorem fixedNbrs_le (a : Fin 99) (hA : ConwayAdj A) : fixedNbrs A g a ≤ 14 := by
  have hpt : ∀ x, (if g x = x then A a x else 0) ≤ A a x := by
    intro x
    if hx : g x = x then rw [if_pos hx]; exact Nat.le_refl _ else rw [if_neg hx]; exact Nat.zero_le _
  have hle : sumFin (fun x => if g x = x then A a x else 0) ≤ sumFin (A a) := sumFin_le hpt
  have hrow : sumFin (A a) = 14 := conway_row_sum A hA a
  unfold fixedNbrs
  omega

theorem prime_odd_of_ge (hpr : IsPrimeNat p) (h3 : 3 ≤ p) : p % 2 = 1 := by
  have h2 : ¬ (2 ∣ p) := by
    intro hd
    rcases hpr.2 2 hd with h | h <;> omega
  have hm := Nat.mod_two_eq_zero_or_one p
  rcases hm with h0 | h1
  · exact absurd (Nat.dvd_of_mod_eq_zero h0) h2
  · exact h1

/-- p prime, p ≥ 11: every neighbour of a fixed vertex is fixed. -/
theorem fixed_nbrs_all (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (hpr : IsPrimeNat p) (h11 : 11 ≤ p) (hp : g^[p] = id) {a : Fin 99} (ha : g a = a) :
    ∀ x, A a x = 1 → g x = x := by
  obtain ⟨K, hK⟩ := fixed_nbr_count_eq hA hiso hpr hp ha
  obtain ⟨K', hK'⟩ := fixed_nbr_even hA hiso ha
  have hle := fixedNbrs_le (g := g) a hA
  have hodd := prime_odd_of_ge hpr (by omega)
  have h14 : fixedNbrs A g a = 14 := by
    rcases Nat.lt_or_ge K 2 with hK2 | hK2
    · have hK01 : K = 0 ∨ K = 1 := by omega
      rcases hK01 with rfl | rfl
      · rw [Nat.mul_zero] at hK
        omega
      · rw [Nat.mul_one] at hK
        omega
    · have hmul : p * 2 ≤ p * K := Nat.mul_le_mul_left p hK2
      omega
  intro x hx
  if hgx : g x = x then
    exact hgx
  else
    exfalso
    have hpt : ∀ y, (if g y = y then A a y else 0) ≤ A a y := by
      intro y
      if hy : g y = y then rw [if_pos hy]; exact Nat.le_refl _ else rw [if_neg hy]; exact Nat.zero_le _
    have hlt : (if g x = x then A a x else 0) < A a x := by
      rw [if_neg hgx, hx]
      exact Nat.zero_lt_one
    have hs : sumFin (fun y => if g y = y then A a y else 0) < sumFin (A a) :=
      sumFin_lt_of_lt hpt x hlt
    have hrow : sumFin (A a) = 14 := conway_row_sum A hA a
    unfold fixedNbrs at h14
    omega

/-- p prime, p ≥ 11, g^[p] = id, g fixes a vertex ⇒ g is the identity. -/
theorem prime_ge11_fixed_id (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (hpr : IsPrimeNat p) (h11 : 11 ≤ p) (hp : g^[p] = id) {a : Fin 99} (ha : g a = a) :
    ∀ x, g x = x := by
  intro x
  if hxa : x = a then
    rw [hxa]
    exact ha
  else if hadj : A a x = 1 then
    exact fixed_nbrs_all hA hiso hpr h11 hp ha x hadj
  else
    have hax0 : A a x = 0 := by
      rcases binary_of hA a x with h0 | h1
      · exact h0
      · exact absurd h1 hadj
    have hs := common_sum_nonadj hA (fun e => hxa e.symm) hax0
    obtain ⟨w, hw1, hw2⟩ := exists_common hA a x (by rw [hs]; decide)
    have hgw := fixed_nbrs_all hA hiso hpr h11 hp ha w hw1
    exact fixed_nbrs_all hA hiso hpr h11 hp hgw x hw2

/-- p prime, p ≥ 11, g^[p] = id, g nontrivial ⇒ g is fixed-point-free. -/
theorem prime_ge11_fpf (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (hpr : IsPrimeNat p) (h11 : 11 ≤ p) (hp : g^[p] = id) (hnt : ∃ i, g i ≠ i) :
    ∀ x, g x ≠ x := by
  intro x hx
  obtain ⟨i, hi⟩ := hnt
  exact hi (prime_ge11_fixed_id hA hiso hpr h11 hp hx i)

/-- Order 11: a nontrivial automorphism is fixed-point-free. -/
theorem order11_fpf (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (hp : g^[11] = id) (hnt : ∃ i, g i ≠ i) : ∀ x, g x ≠ x := by
  have hpr : IsPrimeNat 11 := by
    refine ⟨by decide, fun d hd => ?_⟩
    have hle := Nat.le_of_dvd (by decide) hd
    have hd0 : d ≠ 0 := by
      intro e
      rw [e] at hd
      exact absurd (Nat.eq_zero_of_zero_dvd hd) (by decide)
    have hc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨
        d = 10 ∨ d = 11 := by omega
    rcases hc with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hd (by decide)
  exact prime_ge11_fpf hA hiso hpr (Nat.le_refl 11) hp hnt

/-- A nontrivial automorphism of prime order p ≥ 11 has p = 11. -/
theorem prime_ge11_eq_11 (hA : ConwayAdj A) (hiso : ∀ i j, A (g i) (g j) = A i j)
    (hpr : IsPrimeNat p) (h11 : 11 ≤ p) (hp : g^[p] = id) (hnt : ∃ i, g i ≠ i) :
    p = 11 := by
  have hfpf := prime_ge11_fpf hA hiso hpr h11 hp hnt
  obtain ⟨K, hK⟩ := fixed_count_eq hpr hp
  have hz : sumFin (fun x => if g x = x then (1 : Nat) else 0) = 0 :=
    zero_fun_sumFin (fun x => by rw [if_neg (hfpf x)])
  rw [hz, Nat.zero_add] at hK
  have hmul : 11 * K ≤ p * K := Nat.mul_le_mul_right K h11
  have hK9 : K ≤ 9 := by omega
  have hdiv3 : ¬ (p = 33) := by
    intro e
    rcases hpr.2 3 (by rw [e]; decide) with h | h <;> omega
  have hdiv99 : ¬ (p = 99) := by
    intro e
    rcases hpr.2 3 (by rw [e]; decide) with h | h <;> omega
  have hc : K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 ∨ K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ K = 9 := by
    omega
  rcases hc with h | h | h | h | h | h | h | h | h | h <;> subst h <;> omega

/-- A nontrivial automorphism of prime order has p ∈ {2, 3, 5, 7, 11}. -/
theorem prime_order_cases (hA : ConwayAdj A) (_hbij : Function.CBijective g)
    (hiso : ∀ i j, A (g i) (g j) = A i j)
    (hpr : IsPrimeNat p) (hp : g^[p] = id) (hnt : ∃ i, g i ≠ i) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  have h2 := hpr.1
  have hnot : ∀ d, 2 ≤ d → d < p → d ∣ p → False := by
    intro d hd2 hdp hd
    rcases hpr.2 d hd with h | h <;> omega
  if h11 : 11 ≤ p then
    exact Or.inr (Or.inr (Or.inr (Or.inr (prime_ge11_eq_11 hA hiso hpr h11 hp hnt))))
  else
    have hc : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by
      omega
    rcases hc with h | h | h | h | h | h | h | h | h <;> subst h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd (hnot 2 (by decide) (by decide) (by decide)) id
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd (hnot 2 (by decide) (by decide) (by decide)) id
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd (hnot 2 (by decide) (by decide) (by decide)) id
    · exact absurd (hnot 3 (by decide) (by decide) (by decide)) id
    · exact absurd (hnot 2 (by decide) (by decide) (by decide)) id

end conway

#print axioms orbit_count
#print axioms fixed_count_eq
#print axioms fixed_nbr_count_eq
#print axioms fixed_nbr_even
#print axioms prime_ge11_fixed_id
#print axioms order11_fpf
#print axioms prime_ge11_eq_11
#print axioms prime_order_cases

end PrimeOrbits
end Matrix99
