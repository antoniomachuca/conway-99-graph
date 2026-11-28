/-
  Conway/Z2ApexCycle.lean

  Integrated from Batch 3 Direction 11 (`scratch/r00_batch3_20261128/dir11_apex_graph_odd_cycles/`):
  apex-partner avoidance (A3), index exclusivity (A2), mate trichotomy & M1, m = 7 T-saturation
  (T7), and the mod-8 cycle parity formula (C8) for Target (T1).

  Bridges included:
  * `conway_apex_partner_avoids` (A3) and `conway_index_exclusive` (A2) instantiated directly on
    `Matrix99.ConwayAdj A` via `Z2TTSGrid.conway_lam1` / `conway_mu2`.
  * `mate_trichotomy_sys` and `mate_not_apex_sys` (M1) bridged directly to `QuotientSystem Q S`.
  * `t7_m7`, `t7_general`, `sq_mod8`, `sumSq_mod8`, `c8_m7`, `c8_m7_odd`, `colour_even`,
    `colour_closes_iff_even` (choice-free arithmetic & combinatorial cores).

  Scope: closes Dir 6 §2.3 (`W* ⊂ N₀(C)` is a theorem, not a control artefact) and reduces T1
  per cycle to a mod-8 cut statistic.  Does not refute r00 or hZ2 (both remain PENDING).

  Status: PROVED (choice-free); exact `#print axioms` lines at the end of the file.
-/
import Conway.Z2TTSGrid
import Conway.Z2QuotientMate

namespace Matrix99
namespace Z2ApexCycle

open Z2TTSGrid Z2Quotient Z2TwinQuotient Z2QuotientMate

/-! ## Part 1. Graph-level A3 (apex-partner avoidance) and A2 (index exclusivity) -/

section AbstractGraph

variable {V : Type} (adj : V → V → Prop)

/-- λ = 1 (uniqueness half): adjacent x, y have at most one common neighbour. -/
def Lam1 : Prop := ∀ x y p q, adj x y → adj x p → adj y p → adj x q → adj y q → p = q

/-- μ = 2 (upper half): distinct non-adjacent x, y have no three distinct common neighbours. -/
def Mu2 : Prop := ∀ x y p q r, x ≠ y → ¬ adj x y →
  adj x p → adj y p → adj x q → adj y q → adj x r → adj y r → p ≠ q → p ≠ r → q ≠ r → False

/-- A3 (apex-partner avoidance): for a partner square `y–w–ty–tw` with apexes `z` of `y–w` and
    `tz` of `ty–tw`, any common neighbour `v` of `z` and `tz` outside `{y,w,ty,tw}` is
    non-adjacent to all four vertices of the square. -/
theorem apex_partner_avoids (symm : ∀ a b, adj a b → adj b a) (hl : Lam1 adj)
    {y w ty tw z tz v : V}
    (hyw : adj y w) (htytw : adj ty tw)
    (hzy : adj z y) (hzw : adj z w) (htzty : adj tz ty) (htztw : adj tz tw)
    (hvz : adj v z) (hvtz : adj v tz)
    (nw : v ≠ w) (ny : v ≠ y) (nty : v ≠ ty) (ntw : v ≠ tw) :
    ¬ adj v y ∧ ¬ adj v w ∧ ¬ adj v ty ∧ ¬ adj v tw := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact nw (hl y z w v (symm _ _ hzy) hyw hzw (symm _ _ h) (symm _ _ hvz)).symm
  · intro h
    exact ny (hl w z y v (symm _ _ hzw) (symm _ _ hyw) hzy (symm _ _ h) (symm _ _ hvz)).symm
  · intro h
    exact ntw (hl ty tz tw v (symm _ _ htzty) htytw htztw (symm _ _ h) (symm _ _ hvtz)).symm
  · intro h
    exact nty (hl tw tz ty v (symm _ _ htztw) (symm _ _ htytw) htzty (symm _ _ h) (symm _ _ hvtz)).symm

/-- A2 (index exclusivity): distinct non-adjacent `y, p` with common neighbour `p'` admit at
    most one other common neighbour `z`. -/
theorem index_exclusive (hm : Mu2 adj) {y p p' z z' : V}
    (hyp : y ≠ p) (hn : ¬ adj y p) (h1 : adj y p') (h2 : adj p p')
    (hz1 : adj y z) (hz2 : adj p z) (hz'1 : adj y z') (hz'2 : adj p z')
    (n1 : p' ≠ z) (n2 : p' ≠ z') : ¬ z ≠ z' :=
  fun h => hm y p p' z z' hyp hn h1 h2 hz1 hz2 hz'1 hz'2 n1 n2 h

end AbstractGraph

/-- Direct instantiation of A3 on `Matrix99.ConwayAdj`: the partner orbit of an apex orbit
    of a partner square `C = {y, w, ty, tw}` lies in `N₀(C)` (`Q(W*, O) = Q(W*, O*) = 0`). -/
theorem conway_apex_partner_avoids {A : Matrix99 Nat} (hA : ConwayAdj A)
    {y w ty tw z tz v : Fin99}
    (hyw : A y w = 1) (htytw : A ty tw = 1)
    (hzy : A z y = 1) (hzw : A z w = 1) (htzty : A tz ty = 1) (htztw : A tz tw = 1)
    (hvz : A v z = 1) (hvtz : A v tz = 1)
    (nw : v ≠ w) (ny : v ≠ y) (nty : v ≠ ty) (ntw : v ≠ tw) :
    A v y = 0 ∧ A v w = 0 ∧ A v ty = 0 ∧ A v tw = 0 := by
  have h := apex_partner_avoids (fun a b => A a b = 1)
    (fun a b hab => by rw [hA.2.1]; exact hab)
    (fun a b p q hab hap hbp haq hbq => conway_lam1 hA hab hap hbp haq hbq)
    hyw htytw hzy hzw htzty htztw hvz hvtz nw ny nty ntw
  have toZero : ∀ a b, ¬ (A a b = 1) → A a b = 0 := fun a b hn => by
    rcases hA.2.2.1 a b with h0 | h1
    · exact h0
    · exact absurd h1 hn
  exact ⟨toZero _ _ h.1, toZero _ _ h.2.1, toZero _ _ h.2.2.1, toZero _ _ h.2.2.2⟩

/-- Direct instantiation of A2 on `Matrix99.ConwayAdj`. -/
theorem conway_index_exclusive {A : Matrix99 Nat} (hA : ConwayAdj A)
    {y p p' z z' : Fin99}
    (hyp : y ≠ p) (hn : A y p = 0) (h1 : A y p' = 1) (h2 : A p p' = 1)
    (hz1 : A y z = 1) (hz2 : A p z = 1) (hz'1 : A y z' = 1) (hz'2 : A p z' = 1)
    (n1 : p' ≠ z) (n2 : p' ≠ z') : z = z' := by
  if heq : z = z' then
    exact heq
  else
    exact absurd heq (index_exclusive (fun a b => A a b = 1)
      (fun u v a b c huv hnv hua hva hub hvb huc hvc hab hac hbc => by
        have h0 : A u v = 0 := by
          rcases hA.2.2.1 u v with h0 | h1
          · exact h0
          · exact absurd h1 hnv
        exact conway_mu2 hA huv h0 hua hva hub hvb huc hvc hab hac hbc)
      hyp (fun h1 => by rw [hn] at h1; exact absurd h1 (by decide))
      h1 h2 hz1 hz2 hz'1 hz'2 n1 n2)

/-! ## Part 2. Mate trichotomy & M1 bridged to `QuotientSystem` -/

theorem mate_trichotomy (a b r k : Nat) (h : 2 * a + 2 * b + r + k = 2) (hk : k ≤ 1) :
    (k = 1 ∧ r = 1 ∧ a = 0 ∧ b = 0) ∨ (k = 0 ∧ r = 0 ∧ a + b = 1) ∨
    (k = 0 ∧ r = 2 ∧ a = 0 ∧ b = 0) := by
  have hk' : k = 0 ∨ k = 1 := by omega
  cases hk' with
  | inl h0 =>
    subst h0
    have : a + b = 1 ∨ a + b = 0 := by omega
    cases this with
    | inl hab => exact Or.inr (Or.inl ⟨rfl, by omega, hab⟩)
    | inr hab => exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩)
  | inr h1 =>
    subst h1
    exact Or.inl ⟨rfl, by omega, by omega, by omega⟩

/-- M1 (arithmetic core): `O` is never an apex orbit of its mate's partner square. -/
theorem mate_not_apex (a b r k : Nat) (h : 2 * a + 2 * b + r + k = 2) : ¬ (k = 1 ∧ a = 1) :=
  fun ⟨hk, ha⟩ => by subst hk; subst ha; omega

private theorem mq_mate_eq_two : ∀ o : Fin 42, Mq o (mate o) = 2 := by decide +kernel

/-- Bridge to `QuotientSystem Q S`: at any mate pair `(o, mate o)` with `K = ∅`
    (`Q o (mate o) ≤ 1`), `(U)` gives `Σ_w Q o w * Q w (mate o) + Q o (mate o) = 2`. -/
theorem mate_U_eq_two {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) :
    ConwayOrbit.sumFin (fun w => Q o w * Q w (mate o)) + Q o (mate o) = 2 := by
  have hU := U_at h o (mate o)
  rw [if_neg (mate_ne o).symm, Nat.zero_add, mq_mate_eq_two o] at hU
  omega

/-- Direct corollary on `QuotientSystem Q S`: if `o*` is the partner of `o` and `o'` is the
    partner of `mate o` with `Q o (mate o) = 1` (Case A), then `Q o o' = 0` (so `o` cannot be
    adjacent to both `mate o` and `(mate o)*`, i.e. `o` is not an apex of its mate's square). -/
theorem mate_not_apex_sys {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o p' : Fin 42)
    (hp' : Q (mate o) p' = 2) (hk : Q o (mate o) = 1) : Q o p' = 0 := by
  have hU := mate_U_eq_two h o
  have hterm : Q o p' * Q p' (mate o) ≤ ConwayOrbit.sumFin (fun w => Q o w * Q w (mate o)) :=
    Z3FpfOrbitMatrix.sumFin_elem_le (fun w => Q o w * Q w (mate o)) p'
  rw [Q_symm h p' (mate o), hp'] at hterm
  omega

/-! ## Part 3. T7 (`m = 7` T-saturation) and C8 (mod-8 cycle parity) -/

/-- T7 at `m = 7` (`k = 14` enters via `|T| = 3` indices, 6 orbits over `T`). -/
theorem t7_m7 (bTT bT1 b00 cTT cT1 c00 aT : Nat)
    (h1 : 2 * bTT + bT1 = 12) (h2 : bT1 + 2 * b00 = 8)
    (h3 : 2 * cTT + cT1 = 12) (h4 : cT1 + 2 * c00 = 8)
    (hpig : bTT + cTT ≤ 6 + aT) : b00 + c00 ≤ 2 + aT := by
  omega

/-- General-`m` version of T7 (vacuous for `m ≥ 9`). -/
theorem t7_general (m bTT bT1 b00 cTT cT1 c00 aT : Nat)
    (h1 : 2 * bTT + bT1 = 4 * (m - 4)) (h2 : bT1 + 2 * b00 = 8)
    (h3 : 2 * cTT + cT1 = 4 * (m - 4)) (h4 : cT1 + 2 * c00 = 8)
    (hpig : bTT + cTT ≤ (m - 4) * (m - 5) + aT) :
    4 * (m - 4) + b00 + c00 ≤ 8 + (m - 4) * (m - 5) + aT := by
  omega

theorem sq_mod8 (c : Nat) :
    c * c % 8 = (if c % 2 = 1 then 1 else if c % 4 = 2 then 4 else 0) := by
  have key : c * c % 8 = (c % 8) * (c % 8) % 8 := Nat.mul_mod c c 8
  have h2 : c % 2 = c % 8 % 2 := (Nat.mod_mod_of_dvd c (by decide : 2 ∣ 8)).symm
  have h4 : c % 4 = c % 8 % 4 := (Nat.mod_mod_of_dvd c (by decide : 4 ∣ 8)).symm
  rw [key, h2, h4]
  have hr : c % 8 < 8 := Nat.mod_lt c (by decide)
  generalize c % 8 = r at hr ⊢
  match r, hr with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl

def w8 (c : Nat) : Nat := if c % 2 = 1 then 1 else if c % 4 = 2 then 4 else 0

def sumSq : List Nat → Nat
  | [] => 0
  | c :: cs => c * c + sumSq cs

def sumW : List Nat → Nat
  | [] => 0
  | c :: cs => w8 c + sumW cs

theorem sumSq_mod8 (cs : List Nat) : sumSq cs % 8 = sumW cs % 8 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show (c * c + sumSq cs) % 8 = (w8 c + sumW cs) % 8
    have hw : w8 c % 8 = c * c % 8 := by
      have hs : c * c % 8 = w8 c := sq_mod8 c
      rw [← hs, Nat.mod_mod]
    rw [Nat.add_mod, ih, Nat.add_mod (w8 c), hw]

/-- C8 at `m = 7`: `N_odd + 4 N_2 + 2 e₁ ≡ 4 ℓ (mod 8)`. -/
theorem c8_m7 (cs : List Nat) (e1 s l : Nat)
    (hU : sumSq cs + 2 * e1 + 4 * s = 20 * l + 16 * (l * l)) (hs : s % 2 = 0) :
    (sumW cs + 2 * e1) % 8 = (4 * l) % 8 := by
  have h := sumSq_mod8 cs
  generalize l * l = q at hU
  generalize sumSq cs = A at hU h
  generalize sumW cs = B at h ⊢
  have e : A + 2 * e1 + 4 * s = 4 * l + 8 * (2 * l + 2 * q) := by omega
  have e8 : (A + 2 * e1 + 4 * s) % 8 = 4 * l % 8 := by
    rw [e, Nat.add_mul_mod_self_left]
  omega

/-- Corollary: for an odd partner cycle at `m = 7`, the cut statistic is `4 mod 8`. -/
theorem c8_m7_odd (cs : List Nat) (e1 s l : Nat)
    (hU : sumSq cs + 2 * e1 + 4 * s = 20 * l + 16 * (l * l)) (hs : s % 2 = 0) (hl : l % 2 = 1) :
    (sumW cs + 2 * e1) % 8 = 4 := by
  have h := c8_m7 cs e1 s l hU hs
  omega

theorem colour_even (φ : Nat → Bool)
    (hp : ∀ j, φ (2 * j + 1) = φ (2 * j))
    (hm : ∀ j, φ (2 * j + 2) = !φ (2 * j + 1)) :
    ∀ j, φ (2 * j) = (φ 0 != (j % 2 == 1)) := by
  intro j
  induction j with
  | zero => cases φ 0 <;> rfl
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [e, hm n, hp n, ih]
    have : (n + 1) % 2 = 1 - n % 2 := by omega
    rw [this]
    have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    cases h2 with
    | inl h => rw [h]; cases φ 0 <;> rfl
    | inr h => rw [h]; cases φ 0 <;> rfl

theorem colour_closes_iff_even (φ : Nat → Bool) (l : Nat)
    (hp : ∀ j, φ (2 * j + 1) = φ (2 * j))
    (hm : ∀ j, φ (2 * j + 2) = !φ (2 * j + 1))
    (hc : φ (2 * l) = φ 0) : l % 2 = 0 := by
  have h := colour_even φ hp hm l
  rw [hc] at h
  have h2 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  cases h2 with
  | inl h0 => exact h0
  | inr h1 =>
    rw [h1] at h
    exact absurd h (by cases φ 0 <;> decide)

end Z2ApexCycle
end Matrix99

#print axioms Matrix99.Z2ApexCycle.apex_partner_avoids
#print axioms Matrix99.Z2ApexCycle.index_exclusive
#print axioms Matrix99.Z2ApexCycle.conway_apex_partner_avoids
#print axioms Matrix99.Z2ApexCycle.conway_index_exclusive
#print axioms Matrix99.Z2ApexCycle.mate_trichotomy
#print axioms Matrix99.Z2ApexCycle.mate_not_apex
#print axioms Matrix99.Z2ApexCycle.mate_U_eq_two
#print axioms Matrix99.Z2ApexCycle.mate_not_apex_sys
#print axioms Matrix99.Z2ApexCycle.t7_m7
#print axioms Matrix99.Z2ApexCycle.t7_general
#print axioms Matrix99.Z2ApexCycle.sq_mod8
#print axioms Matrix99.Z2ApexCycle.sumSq_mod8
#print axioms Matrix99.Z2ApexCycle.c8_m7
#print axioms Matrix99.Z2ApexCycle.c8_m7_odd
#print axioms Matrix99.Z2ApexCycle.colour_even
#print axioms Matrix99.Z2ApexCycle.colour_closes_iff_even
