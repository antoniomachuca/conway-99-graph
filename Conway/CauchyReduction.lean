/-
  Conway's 99-Graph Problem Formalization in Lean 4
  Cauchy Order Reduction Principle on Fin 99

  Constructive reduction from any non-trivial graph automorphism to a
  non-trivial automorphism of prime order 2, 7, or 3 (with 0 or 3 fixed points).

  Kernel Status: PROVED
  Axioms: Strictly subset of [propext, Quot.sound] (0 sorryAx, 0 Classical.choice)
-/
import Conway.Matrix

namespace Matrix99

/-! ### Section 1: Iterate Arithmetic -/

theorem iterate_succ_apply {α : Sort _} (f : α → α) (n : Nat) (x : α) :
    f^[n + 1] x = f^[n] (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (f^[n + 1] x) = f (f^[n] (f x))
    rw [ih]

theorem iterate_add_apply {α : Sort _} (f : α → α) (m n : Nat) (x : α) :
    f^[m + n] x = f^[m] (f^[n] x) := by
  induction m with
  | zero => simp [Nat.zero_add, Function.iterate]
  | succ m ih =>
    rw [Nat.succ_add]
    change f (f^[m + n] x) = f (f^[m] (f^[n] x))
    rw [ih]

theorem iterate_mul_apply {α : Sort _} (f : α → α) (a b : Nat) (x : α) :
    (f^[a])^[b] x = f^[a * b] x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (f^[a]) ((f^[a])^[b] x) = f^[a * (b + 1)] x
    rw [ih]
    rw [← iterate_add_apply]
    rw [Nat.mul_succ, Nat.add_comm]

theorem iterate_preserves_iso {n : Nat} (A : Fin n → Fin n → Nat) (g : Fin n → Fin n)
    (hiso : ∀ u v, A (g u) (g v) = A u v) (k : Nat) (u v : Fin n) :
    A (g^[k] u) (g^[k] v) = A u v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change A (g (g^[k] u)) (g (g^[k] v)) = A u v
    rw [hiso, ih]

theorem iterate_injective {α : Sort _} (g : α → α) (hinj : Function.Injective g) (k : Nat) :
    Function.Injective (g^[k]) := by
  induction k with
  | zero => intro x y h; exact h
  | succ k ih =>
    intro x y h
    change g (g^[k] x) = g (g^[k] y) at h
    exact ih (hinj h)

theorem iterate_surjective {α : Sort _} (g : α → α) (hsurj : Function.Surjective g) (k : Nat) :
    Function.Surjective (g^[k]) := by
  induction k with
  | zero => intro y; exact ⟨y, rfl⟩
  | succ k ih =>
    intro y
    obtain ⟨y', hy'⟩ := hsurj y
    obtain ⟨x, hx⟩ := ih y'
    refine ⟨x, ?_⟩
    change g (g^[k] x) = y
    rw [hx, hy']

theorem iterate_bijective {α : Sort _} (g : α → α) (hbij : Function.CBijective g) (k : Nat) :
    Function.CBijective (g^[k]) :=
  ⟨iterate_injective g hbij.1 k, iterate_surjective g hbij.2 k⟩

theorem iterate_fixed_pow {α : Sort _} (f : α → α) (x : α) (hfix : f x = x) (k : Nat) :
    f^[k] x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (f^[k] x) = x
    rw [ih, hfix]

theorem iterate_dvd_fixed {α : Sort _} (g : α → α) (x : α) (d N : Nat)
    (hd : g^[d] x = x) (hdvd : d ∣ N) : g^[N] x = x := by
  obtain ⟨k, rfl⟩ := hdvd
  rw [← iterate_mul_apply]
  exact iterate_fixed_pow (g^[d]) x hd k


/-! ### Section 2: Computable Support and Identity on Fin 99 -/

def isIdentityOn99 (f : Fin 99 → Fin 99) : Bool :=
  (List.finRange 99).all (fun i => f i == i)

theorem isIdentityOn99_eq_true_iff (f : Fin 99 → Fin 99) :
    isIdentityOn99 f = true ↔ f = id := by
  constructor
  · intro h
    rw [isIdentityOn99, List.all_eq_true] at h
    apply funext
    intro i
    have hi : i ∈ List.finRange 99 := List.mem_finRange i
    have hbeq := h i hi
    exact beq_iff_eq.mp hbeq
  · intro h
    subst h
    rw [isIdentityOn99, List.all_eq_true]
    intro i _
    exact beq_iff_eq.mpr rfl

theorem list_exists_of_all_eq_false {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.all p = false → ∃ x ∈ l, p x = false
  | [], h => by contradiction
  | a :: as, h => by
    rw [List.all_cons] at h
    cases hp : p a with
    | false => exact ⟨a, List.mem_cons_self .., hp⟩
    | true =>
      rw [hp, Bool.true_and] at h
      obtain ⟨x, hx_mem, hx_false⟩ := list_exists_of_all_eq_false p as h
      exact ⟨x, List.mem_cons_of_mem a hx_mem, hx_false⟩

theorem not_isIdentityOn99_iff (f : Fin 99 → Fin 99) :
    isIdentityOn99 f = false ↔ ∃ i : Fin 99, f i ≠ i := by
  constructor
  · intro h
    dsimp [isIdentityOn99] at h
    obtain ⟨i, _, h_false⟩ := list_exists_of_all_eq_false (fun i => f i == i) (List.finRange 99) h
    have hne : f i ≠ i := by
      intro e
      have : (f i == i) = true := beq_iff_eq.mpr e
      rw [this] at h_false
      contradiction
    exact ⟨i, hne⟩
  · intro ⟨i, hne⟩
    cases h : isIdentityOn99 f with
    | false => rfl
    | true =>
      rw [isIdentityOn99_eq_true_iff] at h
      subst h
      exact absurd rfl hne


/-! ### Section 3: List Pigeonhole and Finite Return Mechanics -/

theorem mem_get {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ l → ∃ (k : Nat) (hk : k < l.length), l[k] = x
  | [], h => nomatch h
  | y :: ys, h => by
    if hy : y = x then
      exact ⟨0, Nat.succ_pos _, hy⟩
    else
      rw [List.mem_cons] at h
      cases h with
      | inl he => exact absurd he.symm hy
      | inr hys =>
        obtain ⟨k, hk, heq⟩ := mem_get hys
        exact ⟨k + 1, Nat.succ_lt_succ hk, heq⟩

theorem list_duplicate_of_not_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α}, ¬ l.Nodup → ∃ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i < j ∧ l[i] = l[j]
  | [], h => absurd List.nodup_nil h
  | y :: ys, h => by
    if hmem : y ∈ ys then
      obtain ⟨k, hk, heq⟩ := mem_get hmem
      refine ⟨0, k + 1, Nat.succ_pos _, Nat.succ_lt_succ hk, Nat.succ_pos _, ?_⟩
      exact heq.symm
    else
      have hnd : ¬ ys.Nodup := fun hys => h (List.nodup_cons.mpr ⟨hmem, hys⟩)
      obtain ⟨i, j, hi, hj, hij, heq⟩ := list_duplicate_of_not_nodup hnd
      refine ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, Nat.succ_lt_succ hij, heq⟩

theorem mem_erase_of_ne {α : Type} [DecidableEq α] {l : List α} {a x : α}
    (hne : a ≠ x) : a ∈ l.erase x ↔ a ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons y ys ih =>
    rw [List.erase_cons]
    if hyx : y = x then
      subst hyx
      rw [beq_iff_eq.mpr rfl, if_pos rfl, List.mem_cons]
      constructor
      · intro hm; exact Or.inr hm
      · rintro (rfl | hm)
        · exact absurd rfl hne
        · exact hm
    else
      have hbeq : (y == x) = false := by
        cases he : (y == x)
        · rfl
        · exfalso; exact hyx (LawfulBEq.eq_of_beq he)
      rw [hbeq, if_neg Bool.false_ne_true, List.mem_cons, List.mem_cons]
      constructor
      · rintro (rfl | hm)
        · exact Or.inl rfl
        · exact Or.inr (ih.mp hm)
      · rintro (rfl | hm)
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr hm)

theorem length_erase_mem {α : Type} [DecidableEq α] {l : List α} {a : α}
    (h : a ∈ l) : (l.erase a).length = l.length - 1 := by
  induction l with
  | nil => exact nomatch h
  | cons y ys ih =>
    rw [List.erase_cons]
    if hyx : y = a then
      subst hyx
      rw [beq_iff_eq.mpr rfl, if_pos rfl, List.length_cons, Nat.add_sub_cancel]
    else
      have hbeq : (y == a) = false := by
        cases he : (y == a)
        · rfl
        · exfalso; exact hyx (LawfulBEq.eq_of_beq he)
      rw [hbeq, if_neg Bool.false_ne_true, List.length_cons, List.length_cons]
      rw [List.mem_cons] at h
      cases h with
      | inl he => exact absurd he.symm hyx
      | inr hm =>
        rw [ih hm]
        have hp := List.length_pos_of_mem hm
        omega

theorem nodup_sub_length_le {α : Type} [DecidableEq α] {l m : List α}
    (hl : l.Nodup) (hm : m.Nodup) (hs : ∀ a ∈ l, a ∈ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp hl
    have hxm : x ∈ m := hs x (List.mem_cons.mpr (Or.inl rfl))
    have hmpos : m.length > 0 := List.length_pos_of_mem hxm
    have hsub : ∀ a ∈ xs, a ∈ m.erase x := by
      intro a ha
      have ham : a ∈ m := hs a (List.mem_cons.mpr (Or.inr ha))
      have hne : a ≠ x := fun e => by subst e; exact hnd.1 ha
      exact (mem_erase_of_ne hne).mpr ham
    have hnd_erase : (m.erase x).Nodup := hm.erase x
    have ih' := ih hnd.2 hnd_erase hsub
    have hlen := length_erase_mem hxm
    rw [List.length_cons]
    omega

theorem vertex_has_period (g : Fin 99 → Fin 99) (hinj : Function.Injective g) (x : Fin 99) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ 99 ∧ g^[d] x = x := by
  let l := (List.range 100).map (fun k => g^[k] x)
  have hlen : l.length = 100 := by
    dsimp [l]
    rw [List.length_map, List.length_range]
  have hsub : ∀ v ∈ l, v ∈ List.finRange 99 := fun v _ => List.mem_finRange v
  have hnot_nodup : ¬ l.Nodup := by
    intro hnd
    have hle := nodup_sub_length_le hnd (List.nodup_finRange 99) hsub
    rw [hlen, List.length_finRange] at hle
    omega
  obtain ⟨i, j, hi, hj, hij, heq⟩ := list_duplicate_of_not_nodup hnot_nodup
  have hgi : l[i] = g^[i] x := by
    dsimp [l]
    rw [List.getElem_map]
    congr 1
    exact List.getElem_range (by rw [List.length_range]; rw [hlen] at hi; exact hi)
  have hgj : l[j] = g^[j] x := by
    dsimp [l]
    rw [List.getElem_map]
    congr 1
    exact List.getElem_range (by rw [List.length_range]; rw [hlen] at hj; exact hj)
  rw [hgi, hgj] at heq
  rw [hlen] at hi hj
  let d := j - i
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ 99 := by omega
  have hj_eq : j = i + d := by omega
  have hstep : g^[i] (g^[d] x) = g^[i] x := by
    rw [← iterate_add_apply, ← hj_eq]
    exact heq.symm
  have hx_eq : g^[d] x = x := iterate_injective g hinj i hstep
  exact ⟨d, hd_pos, hd_le, hx_eq⟩

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem dvd_fact : ∀ {d n : Nat}, 1 ≤ d → d ≤ n → d ∣ fact n
  | d, 0, hd, hdn => by omega
  | d, n + 1, hd, hdn => by
    if heq : d = n + 1 then
      subst heq
      exact ⟨fact n, rfl⟩
    else
      have hle : d ≤ n := by omega
      obtain ⟨k, hk⟩ := dvd_fact hd hle
      rw [fact, hk]
      exact ⟨(n + 1) * k, by rw [Nat.mul_left_comm]⟩

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fact]
    have : 1 ≤ n + 1 := by omega
    have := Nat.mul_le_mul_left (n + 1) ih
    omega

theorem exists_global_period (g : Fin 99 → Fin 99) (hinj : Function.Injective g) :
    ∃ N : Nat, 1 ≤ N ∧ g^[N] = id := by
  refine ⟨fact 99, fact_pos 99, ?_⟩
  apply funext
  intro x
  obtain ⟨d, hd1, hd99, hd_fix⟩ := vertex_has_period g hinj x
  have hdvd : d ∣ fact 99 := dvd_fact hd1 hd99
  exact iterate_dvd_fixed g x d (fact 99) hd_fix hdvd


/-! ### Section 4: Minimal Period and Prime Divisor Extraction -/

def findFirstIdentity (g : Fin 99 → Fin 99) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
    match isIdentityOn99 (g^[k]) with
    | true => k
    | false => findFirstIdentity g fuel (k + 1)

theorem findFirstIdentity_spec (g : Fin 99 → Fin 99) :
    ∀ (fuel k : Nat), (∃ j, k ≤ j ∧ j ≤ k + fuel ∧ isIdentityOn99 (g^[j]) = true) →
      let m := findFirstIdentity g fuel k
      k ≤ m ∧ m ≤ k + fuel ∧ isIdentityOn99 (g^[m]) = true ∧
      (∀ j, k ≤ j → j < m → isIdentityOn99 (g^[j]) = false)
  | 0, k, hj => by
    dsimp [findFirstIdentity]
    obtain ⟨j, hkj, hjk, hj_id⟩ := hj
    have heq : k = j := Nat.le_antisymm hkj (by simpa using hjk)
    rw [heq]
    refine ⟨Nat.le_refl j, Nat.le_refl j, hj_id, fun x hx1 hx2 =>
      absurd (Nat.lt_of_lt_of_le hx2 hx1) (Nat.lt_irrefl x)⟩
  | fuel + 1, k, hj => by
    rw [findFirstIdentity]
    cases hid : isIdentityOn99 (g^[k]) with
    | true =>
      dsimp only
      refine ⟨Nat.le_refl k, Nat.le_add_right k (fuel + 1), hid, fun j hj1 hj2 =>
        absurd (Nat.lt_of_lt_of_le hj2 hj1) (Nat.lt_irrefl j)⟩
    | false =>
      dsimp only
      have hj' : ∃ j, k + 1 ≤ j ∧ j ≤ (k + 1) + fuel ∧ isIdentityOn99 (g^[j]) = true := by
        obtain ⟨j, hkj, hj_le, hj_id⟩ := hj
        have hne : j ≠ k := by
          intro e; subst e; rw [hid] at hj_id; contradiction
        have hlt : k < j := Nat.lt_of_le_of_ne hkj (Ne.symm hne)
        have hge : k + 1 ≤ j := Nat.succ_le_of_lt hlt
        have hle : j ≤ (k + 1) + fuel := by
          have : k + (fuel + 1) = (k + 1) + fuel := by rw [Nat.add_assoc, Nat.add_comm fuel 1, ← Nat.add_assoc]
          rw [← this]
          exact hj_le
        exact ⟨j, hge, hle, hj_id⟩
      have ih := findFirstIdentity_spec g fuel (k + 1) hj'
      refine ⟨Nat.le_trans (Nat.le_succ k) ih.1, ?_, ih.2.2.1, ?_⟩
      · have : (k + 1) + fuel = k + (fuel + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 fuel, ← Nat.add_assoc]
        rw [← this]
        exact ih.2.1
      · intro j hj_k hj_m
        cases Nat.eq_or_lt_of_le hj_k with
        | inl heq =>
          subst heq
          exact hid
        | inr hlt =>
          exact ih.2.2.2 j (Nat.succ_le_of_lt hlt) hj_m

def findSmallestDivisorAux (m : Nat) : Nat → Nat → Nat
  | 0, d => d
  | fuel + 1, d =>
    match m % d == 0 with
    | true => d
    | false => findSmallestDivisorAux m fuel (d + 1)

def findSmallestDivisor (m : Nat) : Nat :=
  findSmallestDivisorAux m (m - 2) 2

theorem findSmallestDivisorAux_spec (m : Nat) :
    ∀ (fuel d : Nat), (∃ j, d ≤ j ∧ j ≤ d + fuel ∧ m % j = 0) →
      let p := findSmallestDivisorAux m fuel d
      d ≤ p ∧ p ≤ d + fuel ∧ m % p = 0 ∧
      (∀ j, d ≤ j → j < p → m % j ≠ 0)
  | 0, d, hj => by
    dsimp [findSmallestDivisorAux]
    obtain ⟨j, hdj, hjd, hj_dvd⟩ := hj
    have heq : d = j := Nat.le_antisymm hdj (by simpa using hjd)
    rw [heq]
    refine ⟨Nat.le_refl j, Nat.le_refl j, hj_dvd, fun x hx1 hx2 =>
      absurd (Nat.lt_of_lt_of_le hx2 hx1) (Nat.lt_irrefl x)⟩
  | fuel + 1, d, hj => by
    rw [findSmallestDivisorAux]
    cases hdiv : (m % d == 0) with
    | true =>
      dsimp only
      have hzero : m % d = 0 := beq_iff_eq.mp hdiv
      refine ⟨Nat.le_refl d, Nat.le_add_right d (fuel + 1), hzero, fun j hj1 hj2 =>
        absurd (Nat.lt_of_lt_of_le hj2 hj1) (Nat.lt_irrefl j)⟩
    | false =>
      dsimp only
      have hne_zero : m % d ≠ 0 := by
        intro e
        have : (m % d == 0) = true := beq_iff_eq.mpr e
        rw [this] at hdiv
        contradiction
      have hj' : ∃ j, d + 1 ≤ j ∧ j ≤ (d + 1) + fuel ∧ m % j = 0 := by
        obtain ⟨j, hdj, hj_le, hj_dvd⟩ := hj
        have hne : j ≠ d := by
          intro e; subst e; contradiction
        have hlt : d < j := Nat.lt_of_le_of_ne hdj (Ne.symm hne)
        have hge : d + 1 ≤ j := Nat.succ_le_of_lt hlt
        have hle : j ≤ (d + 1) + fuel := by
          have : d + (fuel + 1) = (d + 1) + fuel := by rw [Nat.add_assoc, Nat.add_comm fuel 1, ← Nat.add_assoc]
          rw [← this]
          exact hj_le
        exact ⟨j, hge, hle, hj_dvd⟩
      have ih := findSmallestDivisorAux_spec m fuel (d + 1) hj'
      refine ⟨Nat.le_trans (Nat.le_succ d) ih.1, ?_, ih.2.2.1, ?_⟩
      · have : (d + 1) + fuel = d + (fuel + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 fuel, ← Nat.add_assoc]
        rw [← this]
        exact ih.2.1
      · intro j hj_d hj_p
        cases Nat.eq_or_lt_of_le hj_d with
        | inl heq =>
          subst heq
          exact hne_zero
        | inr hlt =>
          exact ih.2.2.2 j (Nat.succ_le_of_lt hlt) hj_p


/-! ### Section 5: Cauchy Prime-Order Automorphism Reduction -/

/-- Primality of a natural number, defined locally (no Mathlib). -/
def IsPrimeNat (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- `h` has exactly one fixed point. -/
def HasExactlyOneFixedPoint (h : Fin 99 → Fin 99) : Prop :=
  ∃ x, h x = x ∧ ∀ i, h i = i → i = x

/-- `h` has exactly three fixed points. -/
def HasExactlyThreeFixedPoints (h : Fin 99 → Fin 99) : Prop :=
  ∃ (f1 f2 f3 : Fin 99), f1 ≠ f2 ∧ f2 ≠ f3 ∧ f1 ≠ f3 ∧ h f1 = f1 ∧ h f2 = f2 ∧ h f3 = f3 ∧
    (∀ i, h i = i → i = f1 ∨ i = f2 ∨ i = f3)

/-- If `p ≥ 2` divides `m` and no `j` with `2 ≤ j < p` divides `m`, then `p` is
    prime.  Kept as a top-level lemma: proved in-line it picked up
    `Classical.choice` through `omega` on let-bound variables. -/
theorem isPrimeNat_of_minimal_divisor (m p : Nat) (hp_ge_2 : 2 ≤ p) (hdvd : p ∣ m)
    (hp_min : ∀ j, 2 ≤ j → j < p → m % j ≠ 0) : IsPrimeNat p := by
  refine ⟨hp_ge_2, ?_⟩
  intro d hd_dvd_p
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_p (by omega)
  have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd_dvd_p
  rcases Nat.eq_or_lt_of_le hd_pos with hd1 | hdgt1
  · exact Or.inl hd1.symm
  · right
    have hd_ge2 : 2 ≤ d := hdgt1
    rcases Nat.lt_or_ge d p with hlt | hge
    · have hmd : m % d ≠ 0 := hp_min d hd_ge2 hlt
      exact absurd (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd_dvd_p hdvd)) hmd
    · exact Nat.le_antisymm hd_le hge

/-- Literature input, NOT proved here.  prime_order: Behbahani–Lam 2011 / thesis Thm 4.14 give p ∈ {2,3};
    p = 7 is admitted because Z7FinalClosure refutes it in the kernel.  involution_fixed: Makhnev–Minakova 2004.
    order3_fixed: Behbahani–Lam Thm 4.14 (fixed-point-free), weakened to "0 or 3 fixed points". -/
structure ConwayLiteratureBounds (A : Matrix99 Nat) : Prop where
  prime_order : ∀ (h : Fin 99 → Fin 99) (p : Nat), IsPrimeNat p → Function.CBijective h →
    (∀ i j, A (h i) (h j) = A i j) → h^[p] = id → (∃ i, h i ≠ i) → p = 2 ∨ p = 3 ∨ p = 7
  involution_fixed : ∀ (h : Fin 99 → Fin 99), Function.CBijective h → (∀ i j, A (h i) (h j) = A i j) →
    h^[2] = id → (∃ i, h i ≠ i) → HasExactlyOneFixedPoint h
  order3_fixed : ∀ (h : Fin 99 → Fin 99), Function.CBijective h → (∀ i j, A (h i) (h j) = A i j) →
    h^[3] = id → (∃ i, h i ≠ i) → (∀ i, h i ≠ i) ∨ HasExactlyThreeFixedPoints h

/--
  Cauchy Order Reduction Principle on Fin 99:
  Any non-trivial automorphism of Conway's 99-graph induces a non-trivial automorphism
  of prime order p ∈ {2, 7} or order 3 (with 0 or 3 fixed points).
-/
def ConwayCauchyPrimeReduction (A : Matrix99 Nat) : Prop :=
  ∀ (g : Fin 99 → Fin 99), Function.CBijective g → (∀ i j, A (g i) (g j) = A i j) →
    (∃ i, g i ≠ i) →
    ∃ (h : Fin 99 → Fin 99),
      (Function.CBijective h) ∧ (∀ i j, A (h i) (h j) = A i j) ∧ (∃ i, h i ≠ i) ∧
      ((h^[2] = id ∧ HasExactlyOneFixedPoint h) ∨
       (h^[7] = id) ∨
       (h^[3] = id ∧ ((∀ i, h i ≠ i) ∨ HasExactlyThreeFixedPoints h)))

/--
  Cauchy Prime Reduction Theorem on Fin 99 (conditional reduction):
  Any non-trivial automorphism g of a graph matrix A satisfying `ConwayAdj A`
  constructively induces a non-trivial automorphism h of prime order p ∈ {2, 7}
  or order 3 with 0 or 3 fixed points, conditional on `ConwayLiteratureBounds`.
  Axioms: strictly a subset of [propext, Quot.sound].
-/
theorem conway_cauchy_prime_reduction
    (A : Matrix99 Nat) (hA : ConwayAdj A)
    (hLit : ConwayLiteratureBounds A) :
    ConwayCauchyPrimeReduction A := by
  intro g hbij hiso hnt
  have _ := hA
  -- 1. Obtain global period N ≥ 1 such that g^[N] = id
  obtain ⟨N, hN_pos, hN_id⟩ := exists_global_period g hbij.1
  have hN_true : isIdentityOn99 (g^[N]) = true := (isIdentityOn99_eq_true_iff _).mpr hN_id
  have h_g_ne_id : g ≠ id := by
    intro e; obtain ⟨i, hi⟩ := hnt; subst e; exact absurd rfl hi
  have h1_false : isIdentityOn99 (g^[1]) = false := by
    cases heq : isIdentityOn99 (g^[1]) with
    | false => rfl
    | true =>
      rw [isIdentityOn99_eq_true_iff] at heq
      change g = id at heq
      exact absurd heq h_g_ne_id
  have hN_ge_2 : 2 ≤ N := by
    cases Nat.eq_or_lt_of_le hN_pos with
    | inl h1 =>
      subst h1
      rw [hN_true] at h1_false
      contradiction
    | inr hgt => exact hgt
  -- 2. Find minimal period m ≥ 2 such that g^[m] = id
  have hj_ex : ∃ j, 2 ≤ j ∧ j ≤ 2 + (N - 2) ∧ isIdentityOn99 (g^[j]) = true := by
    refine ⟨N, hN_ge_2, ?_, hN_true⟩
    rw [Nat.add_sub_cancel' hN_ge_2]
    exact Nat.le_refl N
  let m := findFirstIdentity g (N - 2) 2
  have hm_spec := findFirstIdentity_spec g (N - 2) 2 hj_ex
  have hm_ge_2 : 2 ≤ m := hm_spec.1
  have hm_id : g^[m] = id := (isIdentityOn99_eq_true_iff _).mp hm_spec.2.2.1
  have hm_min : ∀ j, 1 ≤ j → j < m → isIdentityOn99 (g^[j]) = false := by
    intro j hj1 hjm
    cases Nat.eq_or_lt_of_le hj1 with
    | inl heq1 => subst heq1; exact h1_false
    | inr hge2 => exact hm_spec.2.2.2 j hge2 hjm
  -- 3. Extract smallest divisor p ≥ 2 of m
  have hdiv_ex : ∃ j, 2 ≤ j ∧ j ≤ 2 + (m - 2) ∧ m % j = 0 := by
    refine ⟨m, hm_ge_2, ?_, Nat.mod_self m⟩
    rw [Nat.add_sub_cancel' hm_ge_2]
    exact Nat.le_refl m
  let p := findSmallestDivisor m
  have hp_spec := findSmallestDivisorAux_spec m (m - 2) 2 hdiv_ex
  have hp_ge_2 : 2 ≤ p := hp_spec.1
  have hp_dvd : m % p = 0 := hp_spec.2.2.1
  have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hp_dvd
  -- 4. Define quotient q = m / p
  let q := m / p
  have hq_pos : 1 ≤ q := by
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide) hp_ge_2
    have hp_le_m : p ≤ m := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide) hm_ge_2) hdvd
    exact Nat.div_pos hp_le_m hp_pos
  have hq_lt_m : q < m := by
    have hm_pos : 0 < m := Nat.lt_of_lt_of_le (by decide) hm_ge_2
    exact Nat.div_lt_self hm_pos hp_ge_2
  have hq_mul_p : q * p = m := Nat.div_mul_cancel hdvd
  -- 5. Construct prime-order element h = g^[q]
  let h := g^[q]
  have hh_pow_p : h^[p] = id := by
    apply funext
    intro x
    change (g^[q])^[p] x = id x
    rw [iterate_mul_apply, hq_mul_p, hm_id]
  have hh_bij : Function.CBijective h := iterate_bijective g hbij q
  have hh_iso : ∀ i j, A (h i) (h j) = A i j := iterate_preserves_iso A g hiso q
  have hh_not_id : isIdentityOn99 h = false := hm_min q hq_pos hq_lt_m
  obtain ⟨i, h_hne⟩ := (not_isIdentityOn99_iff h).mp hh_not_id
  have hh_nt : ∃ i, h i ≠ i := ⟨i, h_hne⟩
  -- 6. p is prime: a proper divisor d ≥ 2 of p would divide m, contradicting minimality
  have hp_min : ∀ j, 2 ≤ j → j < p → m % j ≠ 0 := hp_spec.2.2.2
  have hp_prime : IsPrimeNat p := isPrimeNat_of_minimal_divisor m p hp_ge_2 hdvd hp_min
  -- 7. Apply the literature prime-order bound, then the per-prime fixed-point bounds
  rcases hLit.prime_order h p hp_prime hh_bij hh_iso hh_pow_p hh_nt with hp2 | hp3 | hp7
  · rw [hp2] at hh_pow_p
    exact ⟨h, hh_bij, hh_iso, hh_nt,
      Or.inl ⟨hh_pow_p, hLit.involution_fixed h hh_bij hh_iso hh_pow_p hh_nt⟩⟩
  · rw [hp3] at hh_pow_p
    exact ⟨h, hh_bij, hh_iso, hh_nt,
      Or.inr (Or.inr ⟨hh_pow_p, hLit.order3_fixed h hh_bij hh_iso hh_pow_p hh_nt⟩)⟩
  · rw [hp7] at hh_pow_p
    exact ⟨h, hh_bij, hh_iso, hh_nt, Or.inr (Or.inl hh_pow_p)⟩

#print axioms isPrimeNat_of_minimal_divisor
#print axioms conway_cauchy_prime_reduction

end Matrix99
