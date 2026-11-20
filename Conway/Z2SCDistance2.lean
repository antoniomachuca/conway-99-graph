/-
  Conway/Z2SCDistance2.lean (from scratch/hz2_sc_20261115/SCDistance2.lean)

  Distance-1 and distance-2 identities along the quotient point 2-factor Π of a quotient
  system (hZ2, task SC).  Π is the factor of Conway/Z2PointFactor.lean, 2Π = Mq∘Q + G∘S.  The
  facts of that module used here (`mg_cases`, `qs_cases`, `PiM`, `S_on_line_edge`) are imported
  from `Matrix99.HZ2PointFactor`.

  Vertex reading.  For orbits o, o' and σ = ±1 let y = rep o and y' the lift of o' that is rep o'
  for σ = 1 and its t-image for σ = -1.  Then Q o o' + σ S o o' = 2 X(y, y'),
  Mq o o' + σ G o o' = 2 |y ∩ y'|, and
      T σ o x o' = Q o x Q x o' + σ S o x S x o'
  is twice the number of common neighbours of y and y' in the orbit x.

  * `lift_resolved`: (U) + σ (S) off the diagonal,
      Σ_x T σ o x o' = 4 - (Q o o' + σ S o o') - (Mq o o' + σ G o o').
  * `T_range`: every term is 0, 2 or 4.
  * `LiftEdge Q S ε o w`: Q o w + ε S o w = 2 and Mq o w + ε G o w = 2 (adjacent lifts with a
    common point).  `liftEdge_of_piM`: every Π-edge (PiM ≥ 2) is a lift edge for some sign.
  * `edge_terms` (distance 1): on a lift edge every term T ε o x w is 0 (λ = 1).
    Special cases for line edges (Q = 1, Mq = 1): `pi_edge_terms`, `pi_edge_partner`,
    `pi_edge_apex` (every apex closes an unbalanced triangle), `pi_edge_mass`; for partner
    steps (Q = 2, Mq = 1): `pi_partner_step`.
  * `partner_mass`, `partner_unique`, `partner_exists`: Σ_w Q(Q - 1) = 2, so every orbit has
    exactly one partner.
  * Distance 2, lift edges o –ε– w –δ– o', o ≠ o', σ = ε δ:
    `dist2_chord`  Q o o' + σ S o o' = 0;
    `path_term`, `path_term_two`  T σ o w o' = 2 (partner steps are never consecutive);
    `dist2_mass`  Σ_{x ≠ w} T σ o x o' = 4 - T σ o w o' - (Mq o o' + σ G o o');
    `dist2_unique`, `dist2_exists`  for Mq o o' = 0 exactly one x ≠ w has T = 2, the others 0;
    `dist2_double_partner` (vacuous by `path_term_two`); `dist2_sign`.
  * `pi_triangle_odd`: a Π-triangle has sign product -1, so a Π-cycle of length 3 is invariant.

  None of these lemmas uses k = 14 beyond the off-diagonal constants of (U) and (S), the row sum
  and the diagonal of (U); none excludes an invariant Π-cycle.

  Status: PROVED (choice-free) for every theorem below; the `#print axioms` lines at the end print
  [propext, Quot.sound] or no axioms (scratch/hz2_sc_20261115/lean_runs/sc7.log; recompiled 2026-11-16 after the import refactor).
-/
import Conway.Z2PointFactor

namespace Matrix99
namespace HZ2SC
open Z2Quotient
open Z2QuotientSpectrum
open ConwayOrbit

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

open HZ2PointFactor (mg_cases qs_cases PiM S_on_line_edge)

/-! ## Sums of nonnegative integers -/

theorem list_sum_nonneg {α : Type} (l : List α) (f : α → Int) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => rw [List.map_nil, List.sum_nil]; exact Int.le_refl 0
  | cons x xs ih => rw [List.map_cons, List.sum_cons]; exact Int.add_nonneg (hf x) ih

theorem sumI_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ j, 0 ≤ f j) : 0 ≤ sumI f :=
  list_sum_nonneg _ f hf

/-- Split off one index: Σ f = f i + Σ_{j ≠ i} f j. -/
theorem sumI_split_at {n : Nat} (i : Fin n) (f : Fin n → Int) :
    sumI f = f i + sumI (fun j => if j = i then 0 else f j) := by
  have hj : ∀ j, f j = (if j = i then f j else 0) + (if j = i then 0 else f j) := by
    intro j
    if hji : j = i then
      rw [if_pos hji, if_pos hji, Int.add_zero]
    else
      rw [if_neg hji, if_neg hji, Int.zero_add]
  rw [sumI_congr hj, sumI_add, sumI_pick]

theorem off_nonneg {n : Nat} (i : Fin n) (f : Fin n → Int) (hf : ∀ j, 0 ≤ f j) :
    ∀ j, 0 ≤ (if j = i then 0 else f j) := by
  intro j
  if hji : j = i then
    rw [if_pos hji]; exact Int.le_refl 0
  else
    rw [if_neg hji]; exact hf j

theorem le_sumI {n : Nat} (f : Fin n → Int) (hf : ∀ j, 0 ≤ f j) (i : Fin n) : f i ≤ sumI f := by
  have h1 := sumI_split_at i f
  have h2 := sumI_nonneg _ (off_nonneg i f hf)
  omega

theorem eq_zero_of_sumI_zero {n : Nat} (f : Fin n → Int) (hf : ∀ j, 0 ≤ f j)
    (hs : sumI f = 0) (i : Fin n) : f i = 0 := by
  have h1 := le_sumI f hf i
  have h2 := hf i
  omega

/-- Two distinct indices: f i + f k ≤ Σ f. -/
theorem le_sumI_two {n : Nat} (f : Fin n → Int) (hf : ∀ j, 0 ≤ f j) (i k : Fin n) (hik : i ≠ k) :
    f i + f k ≤ sumI f := by
  have h1 := sumI_split_at i f
  have h2 := le_sumI _ (off_nonneg i f hf) k
  have h3 : (if k = i then 0 else f k) = f k := if_neg (fun e => hik e.symm)
  rw [h3] at h2
  omega

theorem list_exists_ne_zero {α : Type} (l : List α) (f : α → Int) (hs : (l.map f).sum ≠ 0) :
    ∃ x, x ∈ l ∧ f x ≠ 0 := by
  induction l with
  | nil => exact absurd (by rw [List.map_nil, List.sum_nil]) hs
  | cons x xs ih =>
    if hx : f x = 0 then
      have hs' : (xs.map f).sum ≠ 0 := by
        intro h0
        apply hs
        rw [List.map_cons, List.sum_cons, hx, h0]
        rfl
      have ⟨y, hy, hfy⟩ := ih hs'
      exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩
    else
      exact ⟨x, List.mem_cons_self, hx⟩

theorem sumI_exists_ne_zero {n : Nat} (f : Fin n → Int) (hs : sumI f ≠ 0) : ∃ j, f j ≠ 0 := by
  have ⟨j, _, hj⟩ := list_exists_ne_zero (List.finRange n) f hs
  exact ⟨j, hj⟩

/-! ## The lift-resolved identity (U) + σ (S) -/

/-- Twice the number of common neighbours, in the orbit x, of rep o and the σ-lift of o'. -/
def T (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) (σ : Int) (o x o' : Fin 42) :
    Int :=
  (Q o x : Int) * (Q x o' : Int) + σ * (S o x * S x o')

/-- (U) + σ (S) off the diagonal.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem lift_resolved (h : QuotientSystem Q S) (σ : Int) (o o' : Fin 42) (hne : o ≠ o') :
    sumI (fun x => T Q S σ o x o') =
      4 - ((Q o o' : Int) + σ * S o o') - ((Mq o o' : Int) + σ * G o o') := by
  have hU := sys_U h o o'
  rw [if_neg hne] at hU
  have hS := system_S h o o'
  rw [if_neg hne] at hS
  have hQ : sumI (fun x => (Q o x : Int) * (Q x o' : Int)) =
      ((sumFin (fun w => Q o w * Q w o') : Nat) : Int) := (sumI_prod _ _).symm
  have hU' : ((sumFin (fun w => Q o w * Q w o') : Nat) : Int) + (Q o o' : Int) + (Mq o o' : Int)
      = 4 := by
    have hc := congrArg (fun n : Nat => (n : Int)) hU
    simp only [Int.natCast_add] at hc
    exact hc
  have hSS : sumI (fun w => S o w * S w o') = -(S o o') - G o o' := by omega
  unfold T
  rw [sumI_add, sumI_mul_left, hQ, hSS, Int.mul_sub, Int.mul_neg]
  omega

theorem arith_T (q1 q2 : Nat) (s1 s2 σ : Int)
    (h1 : (q1 = 0 ∧ s1 = 0) ∨ (q1 = 1 ∧ (s1 = 1 ∨ s1 = -1)) ∨ (q1 = 2 ∧ s1 = 0))
    (h2 : (q2 = 0 ∧ s2 = 0) ∨ (q2 = 1 ∧ (s2 = 1 ∨ s2 = -1)) ∨ (q2 = 2 ∧ s2 = 0))
    (hσ : σ = 1 ∨ σ = -1) :
    (q1 : Int) * (q2 : Int) + σ * (s1 * s2) = 0 ∨ (q1 : Int) * (q2 : Int) + σ * (s1 * s2) = 2 ∨
      (q1 : Int) * (q2 : Int) + σ * (s1 * s2) = 4 := by
  rcases hσ with rfl | rfl <;>
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Every term is 0, 2 or 4.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem T_range (h : QuotientSystem Q S) (σ : Int) (hσ : σ = 1 ∨ σ = -1) (o x o' : Fin 42) :
    T Q S σ o x o' = 0 ∨ T Q S σ o x o' = 2 ∨ T Q S σ o x o' = 4 :=
  arith_T _ _ _ _ _ (qs_cases h o x) (qs_cases h x o') hσ

theorem T_nonneg (h : QuotientSystem Q S) (σ : Int) (hσ : σ = 1 ∨ σ = -1) (o o' : Fin 42) :
    ∀ x, 0 ≤ T Q S σ o x o' := by
  intro x
  rcases T_range h σ hσ o x o' with e | e | e <;> rw [e] <;> decide

theorem S_unit (h : QuotientSystem Q S) (o w : Fin 42) (hq : Q o w = 1) :
    S o w = 1 ∨ S o w = -1 := by
  rcases qs_cases h o w with ⟨hq0, _⟩ | ⟨_, hs⟩ | ⟨hq2, _⟩
  · rw [hq] at hq0; exact absurd hq0 (by decide)
  · exact hs
  · rw [hq] at hq2; exact absurd hq2 (by decide)

theorem unit_sq (s : Int) (hs : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> decide

theorem unit_mul (s r : Int) (hs : s = 1 ∨ s = -1) (hr : r = 1 ∨ r = -1) :
    s * r = 1 ∨ s * r = -1 := by
  rcases hs with rfl | rfl <;> rcases hr with rfl | rfl <;> decide

theorem ne_of_Q_one (h : QuotientSystem Q S) (o w : Fin 42) (hq : Q o w = 1) : o ≠ w := by
  intro e
  rw [e, sys_Qdiag h w] at hq
  exact absurd hq (by decide)

/-! ## Distance 1: a Π-edge with Q = 1 -/

/-- On a Π-edge o–w with one common line and Q o w = 1, every term T (S o w) o x w is zero:
    rep o and its S-neighbour lift of w have no common far neighbour (λ = 1, the triangle of the
    edge is the point).
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem pi_edge_terms (h : QuotientSystem Q S) (o w : Fin 42) (hq : Q o w = 1) (hm : Mq o w = 1)
    (hp : PiM Q S o w = 2) (x : Fin 42) : T Q S (S o w) o x w = 0 := by
  have hγ := S_unit h o w hq
  have hsg := S_on_line_edge h o w hm hq hp
  have hsum := lift_resolved h (S o w) o w (ne_of_Q_one h o w hq)
  have h1 : S o w * S o w = 1 := unit_sq _ hγ
  have h2 : S o w * G o w = 1 := by rw [← hsg]; exact h1
  rw [hq, hm, h1, h2] at hsum
  have h0 : sumI (fun x => T Q S (S o w) o x w) = 0 := by rw [hsum]; decide
  exact eq_zero_of_sumI_zero _ (T_nonneg h _ hγ o w) h0 x

/-- The partner of o (Q o x = 2) is not a quotient neighbour of w.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem pi_edge_partner (h : QuotientSystem Q S) (o w : Fin 42) (hq : Q o w = 1)
    (hm : Mq o w = 1) (hp : PiM Q S o w = 2) (x : Fin 42) (hx : Q o x = 2) : Q x w = 0 := by
  have ht := pi_edge_terms h o w hq hm hp x
  unfold T at ht
  have hs : S o x = 0 := by
    rcases qs_cases h o x with ⟨_, hs⟩ | ⟨hq1, _⟩ | ⟨_, hs⟩
    · exact hs
    · rw [hx] at hq1; exact absurd hq1 (by decide)
    · exact hs
  rw [hx, hs, Int.zero_mul, Int.mul_zero, Int.add_zero] at ht
  omega

/-- Every apex x with Q o x = Q x w = 1 closes an unbalanced triangle: S o x S x w = - S o w.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem pi_edge_apex (h : QuotientSystem Q S) (o w : Fin 42) (hq : Q o w = 1) (hm : Mq o w = 1)
    (hp : PiM Q S o w = 2) (x : Fin 42) (h1 : Q o x = 1) (h2 : Q x w = 1) :
    S o x * S x w = - S o w := by
  have ht := pi_edge_terms h o w hq hm hp x
  unfold T at ht
  rw [h1, h2] at ht
  have hγ := S_unit h o w hq
  have hp1 := unit_mul _ _ (S_unit h o x h1) (S_unit h x w h2)
  rcases hγ with e | e <;> rcases hp1 with f | f <;> rw [e] at ht ⊢ <;> rw [f] at ht ⊢ <;>
    first | rfl | exact absurd ht (by decide)

/-- Σ_x Q o x Q x w = 2 on a Π-edge with Q = 1 and one common line.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem pi_edge_mass (h : QuotientSystem Q S) (o w : Fin 42) (hq : Q o w = 1) (hm : Mq o w = 1) :
    sumFin (fun x => Q o x * Q x w) = 2 := by
  have hU := sys_U h o w
  rw [if_neg (ne_of_Q_one h o w hq), hq, hm] at hU
  omega

/-- A partner step on Π (Q o w = 2, one common line): Σ_x Q o x Q x w = 1 and every term
    T (G o w) o x w is zero.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem pi_partner_step (h : QuotientSystem Q S) (o w : Fin 42) (hq : Q o w = 2)
    (hm : Mq o w = 1) :
    sumFin (fun x => Q o x * Q x w) = 1 ∧ ∀ x, T Q S (G o w) o x w = 0 := by
  have hne : o ≠ w := by
    intro e
    rw [e, sys_Qdiag h w] at hq
    exact absurd hq (by decide)
  refine ⟨?_, ?_⟩
  · have hU := sys_U h o w
    rw [if_neg hne, hq, hm] at hU
    omega
  · have hg : G o w = 1 ∨ G o w = -1 := by
      rcases mg_cases o w with ⟨hm0, _⟩ | ⟨_, hg⟩ | ⟨hm2, _⟩
      · rw [hm] at hm0; exact absurd hm0 (by decide)
      · exact hg
      · rw [hm] at hm2; exact absurd hm2 (by decide)
    have hs : S o w = 0 := by
      rcases qs_cases h o w with ⟨_, hs⟩ | ⟨hq1, _⟩ | ⟨_, hs⟩
      · exact hs
      · rw [hq] at hq1; exact absurd hq1 (by decide)
      · exact hs
    have hsum := lift_resolved h (G o w) o w hne
    rw [hq, hm, hs, Int.mul_zero, unit_sq _ hg] at hsum
    have h0 : sumI (fun x => T Q S (G o w) o x w) = 0 := by rw [hsum]; decide
    exact eq_zero_of_sumI_zero _ (T_nonneg h _ hg o w) h0

/-! ## Lift edges: every Π-edge, in one form

`LiftEdge Q S ε o w`: the ε-lift of w is adjacent to rep o (Q o w + ε S o w = 2) and shares a
point with it (Mq o w + ε G o w = 2).  At vertex level this is an edge y ~ y' with a common
point p, so p, y, y' is the triangle of the edge and, by λ = 1, y and y' have no common far
neighbour.  Every Π-edge (PiM ≥ 2) is a lift edge for some sign (`liftEdge_of_piM`): the three
kinds are the line edges (Q = 1, Mq = 1, ε = G), the mate edges (Q = 1, Mq = 2, ε = S) and the
partner edges (Q = 2, Mq = 1, ε = G); a K-base pair (Q = 2, Mq = 2) is one for both signs. -/

def LiftEdge (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) (ε : Int) (o w : Fin 42) :
    Prop :=
  (ε = 1 ∨ ε = -1) ∧ o ≠ w ∧ (Q o w : Int) + ε * S o w = 2 ∧ (Mq o w : Int) + ε * G o w = 2

theorem arith_lift (m q : Nat) (gg s : Int)
    (hm : (m = 0 ∧ gg = 0) ∨ (m = 1 ∧ (gg = 1 ∨ gg = -1)) ∨ (m = 2 ∧ gg = 0))
    (hq : (q = 0 ∧ s = 0) ∨ (q = 1 ∧ (s = 1 ∨ s = -1)) ∨ (q = 2 ∧ s = 0))
    (hp : 2 ≤ (m : Int) * (q : Int) + gg * s) :
    ((q : Int) + 1 * s = 2 ∧ (m : Int) + 1 * gg = 2) ∨
      ((q : Int) + (-1) * s = 2 ∧ (m : Int) + (-1) * gg = 2) := by
  revert hp
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Every Π-edge is a lift edge.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem liftEdge_of_piM (h : QuotientSystem Q S) (o w : Fin 42) (hne : o ≠ w)
    (hp : 2 ≤ PiM Q S o w) : LiftEdge Q S 1 o w ∨ LiftEdge Q S (-1) o w := by
  have hm : (Mq o w = 0 ∧ G o w = 0) ∨ (Mq o w = 1 ∧ (G o w = 1 ∨ G o w = -1)) ∨
      (Mq o w = 2 ∧ G o w = 0) := by
    rcases mg_cases o w with h0 | h1 | ⟨h2, hg | ⟨_, he⟩⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨h2, hg⟩)
    · exact absurd he hne
  unfold PiM at hp
  rcases arith_lift _ _ _ _ hm (qs_cases h o w) hp with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨Or.inl rfl, hne, a, b⟩
  · exact Or.inr ⟨Or.inr rfl, hne, a, b⟩

/-- Distance 1 for every Π-edge: on a lift edge every term T ε o x w vanishes.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem edge_terms (h : QuotientSystem Q S) {ε : Int} {o w : Fin 42} (he : LiftEdge Q S ε o w)
    (x : Fin 42) : T Q S ε o x w = 0 := by
  have ⟨hε, hne, hX, hP⟩ := he
  have hsum := lift_resolved h ε o w hne
  rw [hX, hP] at hsum
  have h0 : sumI (fun x => T Q S ε o x w) = 0 := by rw [hsum]; decide
  exact eq_zero_of_sumI_zero _ (T_nonneg h ε hε o w) h0 x

theorem liftEdge_symm (h : QuotientSystem Q S) {ε : Int} {o w : Fin 42}
    (he : LiftEdge Q S ε o w) : LiftEdge Q S ε w o := by
  have ⟨hε, hne, hX, hP⟩ := he
  have hm : Mq w o = Mq o w := by
    unfold Mq
    exact congrArg sumFin (funext (fun v => Nat.mul_comm (E v w) (E v o)))
  have hg : G w o = G o w := by
    unfold G
    exact sumI_congr (fun i => Int.mul_comm (g i w) (g i o))
  refine ⟨hε, fun e => hne e.symm, ?_, ?_⟩
  · rw [sys_Qsym h w o, sys_Ssym h w o]; exact hX
  · rw [hm, hg]; exact hP

/-! ## Distance 2 along two consecutive Π-edges

o –ε– w –δ– o' with lift edges (o, w) and (w, o'), o ≠ o', σ = ε δ.  At vertex level: y, y_w,
y' with y ~ y_w ~ y' (y_w the ε-lift of w, y' the εδ-lift of o'). -/

/-- (i) The lifts at Π-distance 2 are not adjacent: Q o o' + σ S o o' = 0.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem dist2_chord (h : QuotientSystem Q S) {ε δ : Int} {o w o' : Fin 42}
    (he : LiftEdge Q S ε o w) (hd : LiftEdge Q S δ w o') :
    (Q o o' : Int) + (ε * δ) * S o o' = 0 := by
  have ht := edge_terms h he o'
  unfold T at ht
  rw [sys_Qsym h o' w, sys_Ssym h o' w] at ht
  have ⟨hδ, _, hX2, _⟩ := hd
  rcases qs_cases h w o' with ⟨hq0, hs0⟩ | ⟨hq1, hs1⟩ | ⟨hq2, hs2⟩
  · rw [hq0, hs0, Int.mul_zero] at hX2
    exact absurd hX2 (by decide)
  · have hds : δ = S w o' := by
      rw [hq1] at hX2
      rcases hδ with rfl | rfl <;> rcases hs1 with e | e <;> rw [e] at hX2 ⊢ <;>
        first | rfl | exact absurd hX2 (by decide)
    rw [hds]
    rw [hq1] at ht
    have e1 : ((1 : Nat) : Int) = 1 := rfl
    rw [e1, Int.mul_one, Int.mul_comm (S o o') (S w o'), ← Int.mul_assoc] at ht
    exact ht
  · rw [hq2, hs2, Int.mul_zero, Int.mul_zero, Int.add_zero] at ht
    have e2 : ((2 : Nat) : Int) = 2 := rfl
    rw [e2] at ht
    have hqo : Q o o' = 0 := by omega
    rcases qs_cases h o o' with ⟨_, hs⟩ | ⟨hq, _⟩ | ⟨hq, _⟩
    · rw [hqo, hs, Int.mul_zero]; rfl
    · rw [hqo] at hq; exact absurd hq (by decide)
    · rw [hqo] at hq; exact absurd hq (by decide)

theorem arith_path (a b : Nat) (s r ε δ : Int)
    (ha : (a = 0 ∧ s = 0) ∨ (a = 1 ∧ (s = 1 ∨ s = -1)) ∨ (a = 2 ∧ s = 0))
    (hb : (b = 0 ∧ r = 0) ∨ (b = 1 ∧ (r = 1 ∨ r = -1)) ∨ (b = 2 ∧ r = 0))
    (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (h1 : (a : Int) + ε * s = 2) (h2 : (b : Int) + δ * r = 2) :
    (a : Int) * (b : Int) + (ε * δ) * (s * r) = 2 ∨ (a = 2 ∧ b = 2) := by
  revert h1 h2
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;>
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The Π-path itself contributes 2, unless both steps are partner steps (Q = 2, 2).
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem path_term (h : QuotientSystem Q S) {ε δ : Int} {o w o' : Fin 42}
    (he : LiftEdge Q S ε o w) (hd : LiftEdge Q S δ w o') :
    T Q S (ε * δ) o w o' = 2 ∨ (Q o w = 2 ∧ Q w o' = 2) := by
  have ⟨hε, _, hX1, _⟩ := he
  have ⟨hδ, _, hX2, _⟩ := hd
  exact arith_path _ _ _ _ _ _ (qs_cases h o w) (qs_cases h w o') hε hδ hX1 hX2

/-- (ii) Mass of the other lift-consistent 2-paths:
    Σ_{x ≠ w} T σ o x o' = 4 - T σ o w o' - (Mq o o' + σ G o o').
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem dist2_mass (h : QuotientSystem Q S) {ε δ : Int} {o w o' : Fin 42}
    (he : LiftEdge Q S ε o w) (hd : LiftEdge Q S δ w o') (hne : o ≠ o') :
    sumI (fun x => if x = w then 0 else T Q S (ε * δ) o x o') =
      4 - T Q S (ε * δ) o w o' - ((Mq o o' : Int) + (ε * δ) * G o o') := by
  have hsum := lift_resolved h (ε * δ) o o' hne
  rw [dist2_chord h he hd] at hsum
  have hsplit := sumI_split_at w (fun x => T Q S (ε * δ) o x o')
  omega

theorem G_zero_of_Mq_zero (o o' : Fin 42) (hm : Mq o o' = 0) : G o o' = 0 := by
  rcases mg_cases o o' with ⟨_, hg⟩ | ⟨hm1, _⟩ | ⟨hm2, _⟩
  · exact hg
  · rw [hm] at hm1; exact absurd hm1 (by decide)
  · rw [hm] at hm2; exact absurd hm2 (by decide)

theorem unit_of_lift {ε δ : Int} {o w w' o' : Fin 42} (he : LiftEdge Q S ε o w)
    (hd : LiftEdge Q S δ w' o') : ε * δ = 1 ∨ ε * δ = -1 :=
  unit_mul _ _ he.1 hd.1

/-- (iii) Disjoint bases at Π-distance 2, not two partner steps: the terms with x ≠ w are 0 or 2
    and at most one of them is 2.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem dist2_unique (h : QuotientSystem Q S) {ε δ : Int} {o w o' : Fin 42}
    (he : LiftEdge Q S ε o w) (hd : LiftEdge Q S δ w o') (hne : o ≠ o')
    (hm' : Mq o o' = 0) (hpath : T Q S (ε * δ) o w o' = 2) :
    (∀ x, x ≠ w → T Q S (ε * δ) o x o' = 0 ∨ T Q S (ε * δ) o x o' = 2) ∧
    (∀ x1 x2, x1 ≠ w → x2 ≠ w → x1 ≠ x2 →
      T Q S (ε * δ) o x1 o' = 0 ∨ T Q S (ε * δ) o x2 o' = 0) := by
  have hσ := unit_of_lift he hd
  have hmass := dist2_mass h he hd hne
  rw [hm', G_zero_of_Mq_zero o o' hm', Int.mul_zero, hpath] at hmass
  have hmass2 : sumI (fun x => if x = w then 0 else T Q S (ε * δ) o x o') = 2 := by
    rw [hmass]; rfl
  have hnn := off_nonneg w (fun x => T Q S (ε * δ) o x o') (T_nonneg h _ hσ o o')
  refine ⟨?_, ?_⟩
  · intro x hx
    have hle := le_sumI _ hnn x
    rw [hmass2, if_neg hx] at hle
    rcases T_range h _ hσ o x o' with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · rw [e] at hle; exact absurd hle (by decide)
  · intro x1 x2 h1 h2 h12
    have hle := le_sumI_two _ hnn x1 x2 h12
    rw [hmass2, if_neg h1, if_neg h2] at hle
    rcases T_range h _ hσ o x1 o' with e1 | e1 | e1
    · exact Or.inl e1
    · rcases T_range h _ hσ o x2 o' with e2 | e2 | e2
      · exact Or.inr e2
      · rw [e1, e2] at hle; exact absurd hle (by decide)
      · rw [e1, e2] at hle; exact absurd hle (by decide)
    · rw [e1] at hle
      have := T_nonneg h _ hσ o o' x2
      omega

/-- (iv) Existence of w_k: some x ≠ w has T σ o x o' = 2.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem dist2_exists (h : QuotientSystem Q S) {ε δ : Int} {o w o' : Fin 42}
    (he : LiftEdge Q S ε o w) (hd : LiftEdge Q S δ w o') (hne : o ≠ o')
    (hm' : Mq o o' = 0) (hpath : T Q S (ε * δ) o w o' = 2) :
    ∃ x, x ≠ w ∧ T Q S (ε * δ) o x o' = 2 := by
  have hmass := dist2_mass h he hd hne
  rw [hm', G_zero_of_Mq_zero o o' hm', Int.mul_zero, hpath] at hmass
  have hne0 : sumI (fun x => if x = w then 0 else T Q S (ε * δ) o x o') ≠ 0 := by
    rw [hmass]; decide
  have ⟨x, hx⟩ := sumI_exists_ne_zero _ hne0
  have hxw : x ≠ w := by
    intro e
    apply hx
    rw [if_pos e]
  refine ⟨x, hxw, ?_⟩
  rw [if_neg hxw] at hx
  rcases (dist2_unique h he hd hne hm' hpath).1 x hxw with e | e
  · exact absurd e hx
  · exact e

/-- Two consecutive partner steps: the lifts share no point (Mq o o' + σ G o o' = 0) and there is
    no other 2-path.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem dist2_double_partner (h : QuotientSystem Q S) {ε δ : Int} {o w o' : Fin 42}
    (he : LiftEdge Q S ε o w) (hd : LiftEdge Q S δ w o') (hne : o ≠ o')
    (h1 : Q o w = 2) (h2 : Q w o' = 2) :
    (Mq o o' : Int) + (ε * δ) * G o o' = 0 ∧ ∀ x, x ≠ w → T Q S (ε * δ) o x o' = 0 := by
  have hσ := unit_of_lift he hd
  have hmass := dist2_mass h he hd hne
  have hs1 : S o w = 0 := by
    rcases qs_cases h o w with ⟨_, hs⟩ | ⟨hq, _⟩ | ⟨_, hs⟩
    · exact hs
    · rw [h1] at hq; exact absurd hq (by decide)
    · exact hs
  have hp : T Q S (ε * δ) o w o' = 4 := by
    unfold T; rw [h1, h2, hs1, Int.zero_mul, Int.mul_zero, Int.add_zero]; rfl
  rw [hp] at hmass
  have hnn := off_nonneg w (fun x => T Q S (ε * δ) o x o') (T_nonneg h _ hσ o o')
  have h0 := sumI_nonneg _ hnn
  have hmg : (Mq o o' : Int) + (ε * δ) * G o o' = 0 := by
    have hlow : 0 ≤ (Mq o o' : Int) + (ε * δ) * G o o' := by
      rcases mg_cases o o' with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b | ⟨_, e⟩⟩
      · rw [a, b, Int.mul_zero]; decide
      · rw [a]
        rcases hσ with s | s <;> rw [s] <;> rcases b with b | b <;> rw [b] <;> decide
      · rw [a, b, Int.mul_zero]; decide
      · exact absurd e hne
    omega
  refine ⟨hmg, ?_⟩
  have hz : sumI (fun x => if x = w then 0 else T Q S (ε * δ) o x o') = 0 := by omega
  intro x hx
  have := eq_zero_of_sumI_zero _ hnn hz x
  rw [if_neg hx] at this
  exact this

/-! ## The partner involution and consequences along Π -/

def mqDiagCheck : Bool := (List.finRange 42).all (fun o => Mq o o == 2)

theorem mq_diag_check : mqDiagCheck = true := by decide +kernel

theorem mq_diag (o : Fin 42) : Mq o o = 2 := by
  have h1 := List.all_eq_true.mp mq_diag_check o (List.mem_finRange o)
  exact beq_iff_eq.mp h1

/-- Diagonal of (U) minus the row sum: Σ_w Q(o,w)(Q(o,w) - 1) = 2.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem partner_mass (h : QuotientSystem Q S) (o : Fin 42) :
    sumI (fun w => (Q o w : Int) * (Q o w : Int) - (Q o w : Int)) = 2 := by
  have hU := sys_U h o o
  rw [if_pos rfl, sys_Qdiag h o, mq_diag o] at hU
  have hr := sys_row h o
  have h1 : sumI (fun w => (Q o w : Int) * (Q w o : Int)) = 14 := by
    rw [← sumI_prod]; omega
  have h1' : sumI (fun w => (Q o w : Int) * (Q o w : Int)) = 14 := by
    rw [← h1]
    exact sumI_congr (fun w => by rw [sys_Qsym h w o])
  have h2 : sumI (fun w => (Q o w : Int)) = 12 := by rw [sumI_coe, hr]; rfl
  rw [Z2QuotientSpectrum.sumI_sub, h1', h2]
  decide

/-- Each orbit has at most one partner (Q = 2): the partner P(o) is unique.  At vertex level
    P(o) is the orbit of the two common neighbours of y and t y.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem partner_unique (h : QuotientSystem Q S) (o x1 x2 : Fin 42) (h1 : Q o x1 = 2)
    (h2 : Q o x2 = 2) : x1 = x2 := by
  if hx : x1 = x2 then exact hx else
  have hm := partner_mass h o
  have hnn : ∀ w, 0 ≤ (Q o w : Int) * (Q o w : Int) - (Q o w : Int) := by
    intro w
    rcases qs_cases h o w with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> decide
  have hle := le_sumI_two _ hnn x1 x2 hx
  rw [h1, h2, hm] at hle
  exact absurd hle (by decide)

/-- Each orbit has a partner.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem partner_exists (h : QuotientSystem Q S) (o : Fin 42) : ∃ w, Q o w = 2 := by
  have hm := partner_mass h o
  have hne : sumI (fun w => (Q o w : Int) * (Q o w : Int) - (Q o w : Int)) ≠ 0 := by
    rw [hm]; decide
  have ⟨w, hw⟩ := sumI_exists_ne_zero _ hne
  rcases qs_cases h o w with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · rw [e] at hw; exact absurd (by decide) hw
  · rw [e] at hw; exact absurd (by decide) hw
  · exact ⟨w, e⟩

/-- Partner steps are never consecutive on Π, so the Π-path term at distance 2 is always 2.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem path_term_two (h : QuotientSystem Q S) {ε δ : Int} {o w o' : Fin 42}
    (he : LiftEdge Q S ε o w) (hd : LiftEdge Q S δ w o') (hne : o ≠ o') :
    T Q S (ε * δ) o w o' = 2 := by
  rcases path_term h he hd with e | ⟨h1, h2⟩
  · exact e
  · rw [sys_Qsym h o w] at h1
    exact absurd (partner_unique h w o o' h1 h2) hne

theorem arith_tri (q : Nat) (s ε δ η : Int)
    (hq : (q = 0 ∧ s = 0) ∨ (q = 1 ∧ (s = 1 ∨ s = -1)) ∨ (q = 2 ∧ s = 0))
    (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (hη : η = 1 ∨ η = -1)
    (h0 : (q : Int) + (ε * δ) * s = 0) (h2 : (q : Int) + η * s = 2) : ε * δ * η = -1 := by
  revert h0 h2
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> rcases hη with rfl | rfl <;>
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- A Π-triangle is unbalanced: if o0–o1–o2–o0 are lift edges with signs ε, δ, η and
    o0 ≠ o2, then ε δ η = -1.  So every Π-cycle of length 3 is t-invariant (odd holonomy).
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem pi_triangle_odd (h : QuotientSystem Q S) {ε δ η : Int} {o0 o1 o2 : Fin 42}
    (h01 : LiftEdge Q S ε o0 o1) (h12 : LiftEdge Q S δ o1 o2) (h20 : LiftEdge Q S η o2 o0) :
    ε * δ * η = -1 := by
  have hc := dist2_chord h h01 h12
  have h02 := liftEdge_symm h h20
  exact arith_tri _ _ _ _ _ (qs_cases h o0 o2) h01.1 h12.1 h20.1 hc h02.2.2.1

/-- The sign of a (1,1) second path equals σ.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem dist2_sign (h : QuotientSystem Q S) (σ : Int) (hσ : σ = 1 ∨ σ = -1) (o x o' : Fin 42)
    (h1 : Q o x = 1) (h2 : Q x o' = 1) (ht : T Q S σ o x o' = 2) : S o x * S x o' = σ := by
  unfold T at ht
  rw [h1, h2] at ht
  have hp1 := unit_mul _ _ (S_unit h o x h1) (S_unit h x o' h2)
  rcases hσ with e | e <;> rcases hp1 with f | f <;> rw [e] at ht ⊢ <;> rw [f] at ht ⊢ <;>
    first | rfl | exact absurd ht (by decide)

end HZ2SC
end Matrix99

#print axioms Matrix99.HZ2SC.le_sumI_two
#print axioms Matrix99.HZ2SC.sumI_exists_ne_zero
#print axioms Matrix99.HZ2SC.lift_resolved
#print axioms Matrix99.HZ2SC.T_range
#print axioms Matrix99.HZ2SC.pi_edge_terms
#print axioms Matrix99.HZ2SC.pi_edge_partner
#print axioms Matrix99.HZ2SC.pi_edge_apex
#print axioms Matrix99.HZ2SC.pi_edge_mass
#print axioms Matrix99.HZ2SC.pi_partner_step
#print axioms Matrix99.HZ2SC.liftEdge_of_piM
#print axioms Matrix99.HZ2SC.edge_terms
#print axioms Matrix99.HZ2SC.liftEdge_symm
#print axioms Matrix99.HZ2SC.dist2_chord
#print axioms Matrix99.HZ2SC.path_term
#print axioms Matrix99.HZ2SC.dist2_mass
#print axioms Matrix99.HZ2SC.dist2_unique
#print axioms Matrix99.HZ2SC.dist2_exists
#print axioms Matrix99.HZ2SC.dist2_double_partner
#print axioms Matrix99.HZ2SC.dist2_sign
#print axioms Matrix99.HZ2SC.partner_mass
#print axioms Matrix99.HZ2SC.partner_unique
#print axioms Matrix99.HZ2SC.partner_exists
#print axioms Matrix99.HZ2SC.path_term_two
#print axioms Matrix99.HZ2SC.pi_triangle_odd
