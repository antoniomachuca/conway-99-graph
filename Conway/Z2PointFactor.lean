/-
  Conway/Z2PointFactor.lean (from scratch/hz2_n1_parity_20261115/PointFactor.lean)

  The point 2-factor of a quotient system (hZ2, mate-pair parity at the fixed vertex a).

  At the vertex level, the shared-point graph on the 84 far vertices (y ~ z sharing a point of
  N(a)) is a 2-factor: each point p ∈ y gives exactly one neighbour of y through p (λ = 1 on the
  edge p–y).  Its quotient Π on the 42 orbits is readable from (Q, S):

      Pt v o w = E v w · Q o w + g v o · g v w · S o w        (= 2 · [Π-edge o–w through line v])
      PiM o w  = Mq o w · Q o w + G o w · S o w               (= 2 · multiplicity of o–w in Π)

  Proved here, from the linear conjuncts of `QuotientSystem` only ((Ue), (So), the ranges of Q
  and S and the link Q = 1 ↔ S ≠ 0; (U) and (S) are not used):

  * `pt_range`, `pi_line`, `pi_line_unique`: for every line v of the base of o, Pt v o w ∈ {0, 2}
    and exactly one w has Pt v o w = 2 (Π has one edge per line of the base of o).
  * `piM_eq_sum`: PiM o w = Σ_v E v o · Pt v o w.
  * `piM_row`: Σ_w PiM o w = 4 (Π is 2-regular, counted with multiplicity).
  * `piM_range`: PiM o w ∈ {0, 2, 4}.
  * `piM_mate`: PiM (2c) (2c+1) = 2 · Q (2c) (2c+1) for each base c.  Hence the mate pair of
    base c is joined in Π by Q(o, o*) edges: two for a K base, one for a kind-0b pair, none
    for a kind-00 pair.
  * `S_on_line_edge`: on a Π-edge between orbits sharing exactly one line (Mq = 1) with
    Q = 1, S o w = G o w.

  What is NOT proved here: the cycle parity (Lemma C of scratch/hz2_n1_parity_20261115/REPORT.md): the number of Π-cycles
  containing an odd number of hi-orbits (2c+1) is ≡ 21 (mod 2), and T ⟺ the number of such
  cycles of length ≥ 3 is even.  That is a hand proof, Lean PENDING.  T itself is PENDING.

  Status: PROVED (choice-free) for every theorem below, provided the `#print axioms` lines at
  the end print a subset of [propext, Quot.sound]; the printed lines are quoted in REPORT.md.
-/
import Conway.Z2QuotientSpectrum

namespace Matrix99
namespace HZ2PointFactor
open Z2Quotient
open Z2QuotientSpectrum
open ConwayOrbit

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

/-! ## Finite facts about the fixed tables (kernel checks) -/

def egCheck (v : Fin 7) (w : Fin 42) : Bool :=
  (E v w == 0 && g v w == 0) || (E v w == 1 && (g v w == 1 || g v w == -1))

theorem eg_check : (List.finRange 7).all (fun v => (List.finRange 42).all (egCheck v)) = true := by
  decide +kernel

theorem eg_cases (v : Fin 7) (w : Fin 42) :
    (E v w = 0 ∧ g v w = 0) ∨ (E v w = 1 ∧ (g v w = 1 ∨ g v w = -1)) := by
  have h1 := List.all_eq_true.mp eg_check v (List.mem_finRange v)
  have h2 := List.all_eq_true.mp h1 w (List.mem_finRange w)
  unfold egCheck at h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  exact h2

def eRowCheck' (o : Fin 42) : Bool := sumFin (fun v : Fin 7 => E v o) == 2

theorem e_row_check : (List.finRange 42).all eRowCheck' = true := by decide +kernel

theorem e_row (o : Fin 42) : sumFin (fun v : Fin 7 => E v o) = 2 := by
  have h := List.all_eq_true.mp e_row_check o (List.mem_finRange o)
  unfold eRowCheck' at h
  exact beq_iff_eq.mp h

def mgCheck (o w : Fin 42) : Bool :=
  (Mq o w == 0 && G o w == 0) || (Mq o w == 1 && (G o w == 1 || G o w == -1)) ||
    (Mq o w == 2 && (G o w == 0 || (G o w == 2 && o == w)))

theorem mg_check : (List.finRange 42).all (fun o => (List.finRange 42).all (mgCheck o)) = true := by
  decide +kernel

theorem mg_cases (o w : Fin 42) :
    (Mq o w = 0 ∧ G o w = 0) ∨ (Mq o w = 1 ∧ (G o w = 1 ∨ G o w = -1)) ∨
      (Mq o w = 2 ∧ (G o w = 0 ∨ (G o w = 2 ∧ o = w))) := by
  have h1 := List.all_eq_true.mp mg_check o (List.mem_finRange o)
  have h2 := List.all_eq_true.mp h1 w (List.mem_finRange w)
  unfold mgCheck at h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- lo c = 2c and hi c = 2c + 1 are the two orbits over base c (the mate pair). -/
def lo (c : Fin 21) : Fin 42 := ⟨2 * c.val, by have := c.isLt; omega⟩
def hi (c : Fin 21) : Fin 42 := ⟨2 * c.val + 1, by have := c.isLt; omega⟩

def mateCheck' (c : Fin 21) : Bool := Mq (lo c) (hi c) == 2 && G (lo c) (hi c) == 0

theorem mate_check' : (List.finRange 21).all mateCheck' = true := by decide +kernel

theorem mate_MqG (c : Fin 21) : Mq (lo c) (hi c) = 2 ∧ G (lo c) (hi c) = 0 := by
  have h := List.all_eq_true.mp mate_check' c (List.mem_finRange c)
  unfold mateCheck' at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-! ## Joint range of (Q, S) -/

theorem qs_cases (h : QuotientSystem Q S) (o w : Fin 42) :
    (Q o w = 0 ∧ S o w = 0) ∨ (Q o w = 1 ∧ (S o w = 1 ∨ S o w = -1)) ∨
      (Q o w = 2 ∧ S o w = 0) := by
  have hle : Q o w ≤ 2 := h.1 o w
  have hl := sys_link h o w
  have hq : Q o w = 0 ∨ Q o w = 1 ∨ Q o w = 2 := by omega
  rcases hq with hq | hq | hq
  · refine Or.inl ⟨hq, ?_⟩
    rcases sys_Srange h o w with hs | hs | hs
    · have : Q o w = 1 := hl.mpr (by rw [hs]; decide)
      omega
    · exact hs
    · have : Q o w = 1 := hl.mpr (by rw [hs]; decide)
      omega
  · refine Or.inr (Or.inl ⟨hq, ?_⟩)
    have hne : S o w ≠ 0 := hl.mp hq
    rcases sys_Srange h o w with hs | hs | hs
    · exact Or.inr hs
    · exact absurd hs hne
    · exact Or.inl hs
  · refine Or.inr (Or.inr ⟨hq, ?_⟩)
    rcases sys_Srange h o w with hs | hs | hs
    · have : Q o w = 1 := hl.mpr (by rw [hs]; decide)
      omega
    · exact hs
    · have : Q o w = 1 := hl.mpr (by rw [hs]; decide)
      omega

/-! ## The per-line point edges -/

/-- `Pt Q S v o w` = 2 if o–w is the Π-edge of o through line v, else 0 (for E v o = 1). -/
def Pt (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) (v : Fin 7) (o w : Fin 42) :
    Int :=
  (E v w : Int) * (Q o w : Int) + g v o * (g v w * S o w)

theorem arith_pt (e q : Nat) (go gw s : Int)
    (hg : go = 1 ∨ go = -1)
    (he : (e = 0 ∧ gw = 0) ∨ (e = 1 ∧ (gw = 1 ∨ gw = -1)))
    (hqs : (q = 0 ∧ s = 0) ∨ (q = 1 ∧ (s = 1 ∨ s = -1)) ∨ (q = 2 ∧ s = 0)) :
    (e : Int) * (q : Int) + go * (gw * s) = 0 ∨ (e : Int) * (q : Int) + go * (gw * s) = 2 := by
  rcases hg with rfl | rfl <;>
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
  rcases hqs with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem g_of_line (v : Fin 7) (o : Fin 42) (hv : E v o = 1) : g v o = 1 ∨ g v o = -1 := by
  rcases eg_cases v o with ⟨h0, _⟩ | ⟨_, hg⟩
  · rw [hv] at h0; exact absurd h0 (by decide)
  · exact hg

/-- PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem pt_range (h : QuotientSystem Q S) (v : Fin 7) (o w : Fin 42) (hv : E v o = 1) :
    Pt Q S v o w = 0 ∨ Pt Q S v o w = 2 :=
  arith_pt _ _ _ _ _ (g_of_line v o hv) (eg_cases v w) (qs_cases h o w)

/-- Exactly one Π-edge of o through each line of its base, as a sum:
    Σ_w Pt v o w = 2.  Uses (Ue) and (So) only.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem pi_line (h : QuotientSystem Q S) (v : Fin 7) (o : Fin 42) (hv : E v o = 1) :
    sumI (Pt Q S v o) = 2 := by
  have hUe := sys_Ue h o v
  rw [hv] at hUe
  have h1 : sumFin (fun w => E v w * Q o w) = 2 := by omega
  have h2 : sumI (fun w => (E v w : Int) * (Q o w : Int)) = 2 := by
    rw [← sumI_prod, h1]; rfl
  have h3 : sumI (fun w => g v o * (g v w * S o w)) = 0 := by
    rw [sumI_mul_left, sys_So h o v, Int.mul_zero]
  unfold Pt
  rw [sumI_add, h2, h3]
  decide

theorem two_ind (x : Int) (hx : x = 0 ∨ x = 2) :
    x = 2 * (((if x = 2 then 1 else 0 : Nat)) : Int) := by
  rcases hx with rfl | rfl <;> decide

/-- Uniqueness: exactly one w has Pt v o w = 2.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem pi_line_unique (h : QuotientSystem Q S) (v : Fin 7) (o : Fin 42) (hv : E v o = 1) :
    sumFin (fun w => if Pt Q S v o w = 2 then 1 else 0) = 1 := by
  have hs := pi_line h v o hv
  have hc : sumI (Pt Q S v o) =
      sumI (fun w => 2 * (((if Pt Q S v o w = 2 then 1 else 0 : Nat)) : Int)) :=
    sumI_congr (fun w => two_ind _ (pt_range h v o w hv))
  rw [hc, sumI_mul_left, sumI_coe] at hs
  omega

/-! ## The closed form PiM = Mq ∘ Q + G ∘ S -/

/-- `PiM Q S o w` = 2 × (multiplicity of the edge o–w in Π). -/
def PiM (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) (o w : Fin 42) : Int :=
  (Mq o w : Int) * (Q o w : Int) + G o w * S o w

theorem eg_mul (v : Fin 7) (o : Fin 42) : (E v o : Int) * g v o = g v o := by
  rcases eg_cases v o with ⟨h0, hg⟩ | ⟨h1, _⟩
  · rw [hg, Int.mul_zero]
  · rw [h1]; exact Int.one_mul _

/-- PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem piM_eq_sum (o w : Fin 42) :
    PiM Q S o w = sumI (fun v : Fin 7 => (E v o : Int) * Pt Q S v o w) := by
  have hterm : ∀ v : Fin 7, (E v o : Int) * Pt Q S v o w =
      ((E v o : Int) * (E v w : Int)) * (Q o w : Int) + (g v o * g v w) * S o w := by
    intro v
    unfold Pt
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, eg_mul, Int.mul_assoc (g v o)]
  rw [sumI_congr hterm, sumI_add, sumI_mul_right, sumI_mul_right, ← sumI_prod]
  rfl

/-- Π is 2-regular with multiplicity: Σ_w PiM o w = 4.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem piM_row (h : QuotientSystem Q S) (o : Fin 42) : sumI (PiM Q S o) = 4 := by
  have h1 : sumI (PiM Q S o) =
      sumI (fun w => sumI (fun v : Fin 7 => (E v o : Int) * Pt Q S v o w)) :=
    sumI_congr (fun w => piM_eq_sum o w)
  have h2 : sumI (fun w => sumI (fun v : Fin 7 => (E v o : Int) * Pt Q S v o w)) =
      sumI (fun v : Fin 7 => sumI (fun w => (E v o : Int) * Pt Q S v o w)) :=
    sumI_swap (fun (w : Fin 42) (v : Fin 7) => (E v o : Int) * Pt Q S v o w)
  have h3 : ∀ v : Fin 7, sumI (fun w => (E v o : Int) * Pt Q S v o w) = 2 * (E v o : Int) := by
    intro v
    rw [sumI_mul_left]
    rcases eg_cases v o with ⟨h0, _⟩ | ⟨h1', _⟩
    · rw [h0]; exact (Int.zero_mul _).trans (Int.mul_zero 2).symm
    · rw [pi_line h v o h1', h1']; decide
  rw [h1, h2, sumI_congr h3, sumI_mul_left, sumI_coe, e_row]
  decide

/-- PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem arith_piM (m q : Nat) (gg s : Int)
    (hmg : (m = 0 ∧ gg = 0) ∨ (m = 1 ∧ (gg = 1 ∨ gg = -1)) ∨ (m = 2 ∧ gg = 0))
    (hqs : (q = 0 ∧ s = 0) ∨ (q = 1 ∧ (s = 1 ∨ s = -1)) ∨ (q = 2 ∧ s = 0)) :
    (m : Int) * (q : Int) + gg * s = 0 ∨ (m : Int) * (q : Int) + gg * s = 2 ∨
      (m : Int) * (q : Int) + gg * s = 4 := by
  rcases hmg with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hqs with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Entries of 2 Π are 0, 2 or 4.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem piM_range (h : QuotientSystem Q S) (o w : Fin 42) :
    PiM Q S o w = 0 ∨ PiM Q S o w = 2 ∨ PiM Q S o w = 4 := by
  unfold PiM
  rcases mg_cases o w with hm | hm | ⟨hm2, hg | ⟨hg2, hoe⟩⟩
  · exact arith_piM _ _ _ _ (Or.inl hm) (qs_cases h o w)
  · exact arith_piM _ _ _ _ (Or.inr (Or.inl hm)) (qs_cases h o w)
  · exact arith_piM _ _ _ _ (Or.inr (Or.inr ⟨hm2, hg⟩)) (qs_cases h o w)
  · subst hoe
    have hq : Q o o = 0 := sys_Qdiag h o
    have hs : S o o = 0 := by
      rcases qs_cases h o o with ⟨_, hs⟩ | ⟨hq1, _⟩ | ⟨hq2, _⟩
      · exact hs
      · rw [hq] at hq1; exact absurd hq1 (by decide)
      · rw [hq] at hq2; exact absurd hq2 (by decide)
    rw [hq, hs]
    exact Or.inl (by
      show (Mq o o : Int) * 0 + G o o * 0 = 0
      rw [Int.mul_zero, Int.mul_zero, Int.add_zero])

/-- The mate pair of base c is joined in Π by Q(lo c, hi c) edges:
    PiM (lo c) (hi c) = 2 Q (lo c) (hi c).
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem piM_mate (c : Fin 21) : PiM Q S (lo c) (hi c) = 2 * (Q (lo c) (hi c) : Int) := by
  unfold PiM
  rw [(mate_MqG c).1, (mate_MqG c).2, Int.zero_mul, Int.add_zero]
  rfl

/-- Kind dictionary: Q(lo c, hi c) = 2 (K base) iff the mate pair is a Π-double edge,
    = 1 (kind 0b) iff it is a single Π-edge.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem kind_K_iff (c : Fin 21) : Q (lo c) (hi c) = 2 ↔ PiM Q S (lo c) (hi c) = 4 := by
  rw [piM_mate]
  constructor
  · intro hq; rw [hq]; decide
  · intro h4; omega

theorem kind_0b_iff (c : Fin 21) : Q (lo c) (hi c) = 1 ↔ PiM Q S (lo c) (hi c) = 2 := by
  rw [piM_mate]
  constructor
  · intro hq; rw [hq]; decide
  · intro h2; omega

/-- On a Π-edge between orbits with one common line (Mq = 1) and Q = 1, S o w = G o w
    (the sign is the gauge sign g v o g v w of the common line v).
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem S_on_line_edge (h : QuotientSystem Q S) (o w : Fin 42) (hm : Mq o w = 1)
    (hq : Q o w = 1) (hp : PiM Q S o w = 2) : S o w = G o w := by
  unfold PiM at hp
  rw [hm, hq] at hp
  rcases mg_cases o w with ⟨hm0, _⟩ | ⟨_, hg | hg⟩ | ⟨hm2, _⟩
  · rw [hm] at hm0; exact absurd hm0 (by decide)
  · rw [hg] at hp ⊢
    rcases qs_cases h o w with ⟨hq0, _⟩ | ⟨_, hs | hs⟩ | ⟨hq2, _⟩
    · rw [hq] at hq0; exact absurd hq0 (by decide)
    · exact hs
    · rw [hs] at hp; exact absurd hp (by decide)
    · rw [hq] at hq2; exact absurd hq2 (by decide)
  · rw [hg] at hp ⊢
    rcases qs_cases h o w with ⟨hq0, _⟩ | ⟨_, hs | hs⟩ | ⟨hq2, _⟩
    · rw [hq] at hq0; exact absurd hq0 (by decide)
    · rw [hs] at hp; exact absurd hp (by decide)
    · exact hs
    · rw [hq] at hq2; exact absurd hq2 (by decide)
  · rw [hm] at hm2; exact absurd hm2 (by decide)

/-! ## (U) and (S) at a mate pair (kind 0b) -/

theorem lo_ne_hi (c : Fin 21) : lo c ≠ hi c := by
  intro hc
  have hv := congrArg Fin.val hc
  change 2 * c.val = 2 * c.val + 1 at hv
  omega

/-- (U) at the mate pair: Σ_w Q(o,w) Q(w,o*) = 2 - Q(o,o*).  For kind 0b the sum is 1, so
    o and o* have exactly one common quotient neighbour w0, with Q(o,w0) = Q(w0,o*) = 1.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem mate_U (h : QuotientSystem Q S) (c : Fin 21) :
    sumFin (fun w => Q (lo c) w * Q w (hi c)) + Q (lo c) (hi c) = 2 := by
  have hU := sys_U h (lo c) (hi c)
  rw [if_neg (lo_ne_hi c), (mate_MqG c).1] at hU
  omega

/-- (S) at the mate pair: Σ_w S(o,w) S(w,o*) = -S(o,o*).
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem mate_S (h : QuotientSystem Q S) (c : Fin 21) :
    sumI (fun w => S (lo c) w * S w (hi c)) = - S (lo c) (hi c) := by
  have hS := h.2.2.2.2.2.2.2.2.1 (lo c) (hi c)
  rw [if_neg (lo_ne_hi c), (mate_MqG c).2] at hS
  omega

/-- Support: a nonzero product S(o,w) S(w,o') needs Q(o,w) = Q(w,o') = 1.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem S_prod_support (h : QuotientSystem Q S) (o w o' : Fin 42)
    (hne : S o w * S w o' ≠ 0) : Q o w = 1 ∧ Q w o' = 1 := by
  have h1 : S o w ≠ 0 := fun h0 => hne (by rw [h0, Int.zero_mul])
  have h2 : S w o' ≠ 0 := fun h0 => hne (by rw [h0, Int.mul_zero])
  exact ⟨(sys_link h o w).mpr h1, (sys_link h w o').mpr h2⟩

/-- Kind 0b: the common neighbour count is 1 and the signed count is -S(o,o*) = ±1.
    Hand corollary (with `S_prod_support`): the unique w0 closes an unbalanced triangle
    o, w0, o*: S(o,w0) S(w0,o*) S(o*,o) = -1.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem kind0b_triangle (h : QuotientSystem Q S) (c : Fin 21) (hq : Q (lo c) (hi c) = 1) :
    sumFin (fun w => Q (lo c) w * Q w (hi c)) = 1 ∧
      sumI (fun w => S (lo c) w * S w (hi c)) * S (lo c) (hi c) = -1 := by
  refine ⟨by have := mate_U h c; omega, ?_⟩
  rw [mate_S h c]
  rcases qs_cases h (lo c) (hi c) with ⟨hq0, _⟩ | ⟨_, hs | hs⟩ | ⟨hq2, _⟩
  · rw [hq] at hq0; exact absurd hq0 (by decide)
  · rw [hs]; decide
  · rw [hs]; decide
  · rw [hq] at hq2; exact absurd hq2 (by decide)

end HZ2PointFactor
end Matrix99

#print axioms Matrix99.HZ2PointFactor.eg_cases
#print axioms Matrix99.HZ2PointFactor.e_row
#print axioms Matrix99.HZ2PointFactor.mg_cases
#print axioms Matrix99.HZ2PointFactor.mate_MqG
#print axioms Matrix99.HZ2PointFactor.qs_cases
#print axioms Matrix99.HZ2PointFactor.pt_range
#print axioms Matrix99.HZ2PointFactor.pi_line
#print axioms Matrix99.HZ2PointFactor.pi_line_unique
#print axioms Matrix99.HZ2PointFactor.piM_eq_sum
#print axioms Matrix99.HZ2PointFactor.piM_row
#print axioms Matrix99.HZ2PointFactor.piM_range
#print axioms Matrix99.HZ2PointFactor.piM_mate
#print axioms Matrix99.HZ2PointFactor.kind_K_iff
#print axioms Matrix99.HZ2PointFactor.kind_0b_iff
#print axioms Matrix99.HZ2PointFactor.S_on_line_edge
#print axioms Matrix99.HZ2PointFactor.mate_U
#print axioms Matrix99.HZ2PointFactor.mate_S
#print axioms Matrix99.HZ2PointFactor.S_prod_support
#print axioms Matrix99.HZ2PointFactor.kind0b_triangle
