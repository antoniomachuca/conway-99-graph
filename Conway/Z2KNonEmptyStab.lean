/-
  Conway/Z2KNonEmptyStab.lean

  Soundness of the `Stab(A, η)` canonical-form cut of catalog B (indep_cat_B/step3_enum_catB.cpp,
  `canonicalize_and_stab`).  Each of the 46 listed actions `(perm, eps)` of the 9 cases is realized
  by an explicit `π = piOf p f f0 f0 ∈ S₅ × 2⁵ × 2` (kernel-checked, `stab_ok_c*`), and
  `stab_transform` shows that the relabelled residual `pullX X (rhoP π)` is again in the same case
  with block entries `Q'(Aᵢ, Aⱼ) = Q(A_{perm i}, A_{perm j})`,
  `S'(Aᵢ, Aⱼ) = epsᵢ epsⱼ S(A_{perm i}, A_{perm j})`, i.e. exactly the transformation used by
  `canonicalize_and_stab`.  `stabData_eq` ties the case data to `cases9Data`/`canA9`.
  Audit 2026-11-22 (scratch/kne_audit_20261122/RULES.md).
-/
import Conway.Z2KNonEmptyReduction

namespace Matrix99
namespace Z2KNonEmptyStab
open Z2Quotient Z2KNonEmptyReduction Z2R02Reduction Z2KNonEmptyData Z2Block

def stabData : List (List Nat × List Int × List (List Nat × List Int)) := [
  ([22, 23, 24, 25, 32, 34, 36, 39, 40, 41], [-1, -1, 1, 1, -1, 1, -1, 1, 1, 1], [([0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([3, 2, 1, 0, 6, 7, 4, 5, 9, 8], [-1, -1, -1, -1, 1, 1, 1, 1, 1, 1])]),
  ([22, 23, 24, 25, 32, 34, 36, 39, 40, 41], [-1, 1, -1, 1, 1, 1, 1, 1, -1, -1], [([0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([1, 0, 3, 2, 4, 5, 6, 7, 8, 9], [-1, -1, -1, -1, 1, 1, 1, 1, 1, 1]), ([2, 3, 0, 1, 6, 7, 4, 5, 9, 8], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([3, 2, 1, 0, 6, 7, 4, 5, 9, 8], [-1, -1, -1, -1, 1, 1, 1, 1, 1, 1])]),
  ([22, 23, 24, 26, 30, 34, 36, 38, 40, 41], [-1, -1, 1, 1, -1, 1, -1, 1, -1, 1], [([0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([8, 9, 7, 5, 6, 3, 4, 2, 0, 1], [1, -1, 1, 1, 1, 1, 1, 1, 1, -1])]),
  ([22, 23, 24, 26, 30, 34, 36, 38, 40, 41], [-1, -1, 1, 1, -1, 1, 1, -1, -1, -1], [([0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([8, 9, 6, 3, 7, 5, 2, 4, 0, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1])]),
  ([22, 23, 24, 26, 30, 34, 36, 38, 40, 41], [-1, -1, 1, 1, 1, -1, -1, -1, 1, -1], [([0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([8, 9, 7, 5, 6, 3, 4, 2, 0, 1], [-1, 1, -1, -1, -1, -1, -1, -1, -1, 1])]),
  ([22, 24, 26, 28, 30, 32, 34, 36, 38, 40], [-1, -1, 1, 1, 1, -1, 1, 1, -1, -1], [([0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([1, 0, 3, 2, 4, 8, 7, 6, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([3, 2, 0, 1, 9, 6, 8, 5, 7, 4], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1]), ([2, 3, 1, 0, 9, 7, 5, 8, 6, 4], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1]), ([0, 5, 4, 6, 2, 1, 3, 7, 9, 8], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([3, 6, 9, 8, 0, 2, 1, 5, 4, 7], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1]), ([1, 8, 4, 7, 3, 0, 2, 6, 9, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([2, 7, 9, 5, 1, 3, 0, 8, 4, 6], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1]), ([5, 0, 6, 4, 2, 9, 7, 3, 1, 8], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([6, 3, 8, 9, 0, 4, 5, 1, 2, 7], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1]), ([7, 2, 5, 9, 1, 4, 8, 0, 3, 6], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1]), ([8, 1, 7, 4, 3, 9, 6, 2, 0, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([6, 4, 0, 5, 8, 3, 9, 1, 7, 2], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1]), ([5, 9, 2, 7, 6, 0, 4, 3, 8, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([7, 4, 1, 8, 5, 2, 9, 0, 6, 3], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1]), ([8, 9, 3, 6, 7, 1, 4, 2, 5, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([4, 6, 5, 0, 8, 7, 1, 9, 3, 2], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1]), ([4, 7, 8, 1, 5, 6, 0, 9, 2, 3], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1]), ([9, 5, 7, 2, 6, 8, 3, 4, 0, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([9, 8, 6, 3, 7, 5, 2, 4, 1, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1])]),
  ([22, 24, 26, 28, 30, 32, 34, 36, 39, 41], [-1, -1, 1, 1, 1, -1, 1, -1, 1, 1], [([0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([0, 5, 4, 6, 2, 1, 3, 7, 9, 8], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([7, 1, 4, 8, 2, 5, 9, 0, 3, 6], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([7, 5, 2, 9, 4, 1, 8, 0, 6, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1])]),
  ([22, 24, 26, 28, 30, 32, 34, 36, 39, 41], [-1, -1, 1, 1, 1, 1, -1, -1, 1, -1], [([0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([7, 1, 4, 8, 2, 5, 9, 0, 3, 6], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1])]),
  ([22, 24, 26, 28, 30, 32, 34, 36, 39, 41], [-1, 1, 1, -1, 1, 1, -1, -1, -1, -1], [([0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([0, 2, 1, 3, 5, 4, 6, 7, 9, 8], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([0, 4, 5, 6, 1, 2, 3, 7, 8, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([0, 5, 4, 6, 2, 1, 3, 7, 9, 8], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([7, 1, 4, 8, 2, 5, 9, 0, 3, 6], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([7, 2, 5, 9, 1, 4, 8, 0, 3, 6], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([7, 4, 1, 8, 5, 2, 9, 0, 6, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), ([7, 5, 2, 9, 4, 1, 8, 0, 6, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1])])
]

def stabWit : List (List (Nat × Nat × Nat)) := [
  [(0, 0, 0), (6, 14, 1)],
  [(0, 0, 0), (0, 1, 0), (6, 15, 1), (6, 14, 1)],
  [(0, 0, 0), (119, 0, 0)],
  [(0, 0, 0), (94, 0, 0)],
  [(0, 0, 0), (119, 0, 1)],
  [(0, 0, 0), (7, 0, 0), (22, 0, 1), (17, 0, 1), (26, 0, 0), (97, 0, 1), (52, 0, 0), (75, 0, 1), (37, 0, 0), (102, 0, 1), (84, 0, 1), (67, 0, 0), (44, 0, 1), (82, 0, 0), (62, 0, 1), (112, 0, 0), (35, 0, 1), (57, 0, 1), (93, 0, 0), (119, 0, 0)],
  [(0, 0, 0), (26, 0, 0), (60, 15, 1), (86, 15, 1)],
  [(0, 0, 0), (60, 15, 1)],
  [(0, 0, 0), (2, 0, 0), (24, 0, 0), (26, 0, 0), (60, 15, 1), (84, 15, 1), (62, 15, 1), (86, 15, 1)]
]

def orbN (π : Fin 14 → Fin 14) (o : Nat) : Nat :=
  if h : o < 42 then (actOrb π ⟨o, h⟩).val else 0
def sgnN (π : Fin 14 → Fin 14) (o : Nat) : Int :=
  if h : o < 42 then actSgn π ⟨o, h⟩ else 0

/-- Conditions for `π = piOf p f f0 f0` to realize the action `(perm, eps)` of case `(A, eta)`. -/
def ActOK (A : List Nat) (eta : List Int) (perm : List Nat) (eps : List Int) (p f f0 : Nat) : Prop :=
  A.length = 10 ∧ p < 120 ∧
  actOrb (piOf p f f0 f0) o0 = o0 ∧ actOrb (piOf p f f0 f0) o1 = o1 ∧
  (∀ z : Fin 20, 22 ≤ orbN (piOf p f f0 f0) (22 + z.val) ∧ orbN (piOf p f f0 f0) (22 + z.val) < 42) ∧
  (∀ z : Fin 20, (22 + z.val ∈ A ↔ orbN (piOf p f f0 f0) (22 + z.val) ∈ A)) ∧
  (∀ i : Fin 10, 22 ≤ A.getD i.val 0 ∧ A.getD i.val 0 < 42 ∧ perm.getD i.val 0 < 10) ∧
  (∀ i : Fin 10, orbN (piOf p f f0 f0) (A.getD i.val 0) = A.getD (perm.getD i.val 0) 0) ∧
  (∀ i j : Fin 10, sgnN (piOf p f f0 f0) (A.getD i.val 0) * sgnN (piOf p f f0 f0) (A.getD j.val 0) =
      eps.getD i.val 0 * eps.getD j.val 0) ∧
  (∀ i : Fin 10, sgnN (piOf p f f0 f0) 0 * sgnN (piOf p f f0 f0) (A.getD i.val 0) *
      eta.getD (perm.getD i.val 0) 0 = eta.getD i.val 0)

instance (A : List Nat) (eta : List Int) (perm : List Nat) (eps : List Int) (p f f0 : Nat) :
    Decidable (ActOK A eta perm eps p f f0) := by unfold ActOK; infer_instance

def caseA (c : Nat) : List Nat := (stabData.getD c ([], [], [])).1
def caseEta (c : Nat) : List Int := (stabData.getD c ([], [], [])).2.1
def caseAct (c k : Nat) : List Nat × List Int := ((stabData.getD c ([], [], [])).2.2).getD k ([], [])
def caseWit (c k : Nat) : Nat × Nat × Nat := (stabWit.getD c []).getD k (0, 0, 0)
def nAct (c : Nat) : Nat := ((stabData.getD c ([], [], [])).2.2).length

def CaseOK (c : Nat) : Prop :=
  (stabWit.getD c []).length = nAct c ∧
  ∀ k : Fin 20, k.val < nAct c →
    ActOK (caseA c) (caseEta c) (caseAct c k.val).1 (caseAct c k.val).2
      (caseWit c k.val).1 (caseWit c k.val).2.1 (caseWit c k.val).2.2

instance (c : Nat) : Decidable (CaseOK c) := by unfold CaseOK; infer_instance

theorem stab_ok_c0 : CaseOK 0 := by decide +kernel
theorem stab_ok_c1 : CaseOK 1 := by decide +kernel
theorem stab_ok_c2 : CaseOK 2 := by decide +kernel
theorem stab_ok_c3 : CaseOK 3 := by decide +kernel
theorem stab_ok_c4 : CaseOK 4 := by decide +kernel
theorem stab_ok_c5 : CaseOK 5 := by decide +kernel
theorem stab_ok_c6 : CaseOK 6 := by decide +kernel
theorem stab_ok_c7 : CaseOK 7 := by decide +kernel
theorem stab_ok_c8 : CaseOK 8 := by decide +kernel

/-- The stab table uses exactly the case data of `exists_canonical_case9`, and lists
    `stab_size` actions per case (2, 4, 2, 2, 2, 20, 4, 2, 8).
    PROVED (choice-free) by kernel evaluation. -/
theorem stabData_eq : ∀ c : Fin 9,
    caseA c.val = canA9.getD (cases9Data.getD c.val (0, [])).1 [] ∧
    caseEta c.val = (cases9Data.getD c.val (0, [])).2 := by decide +kernel

theorem nAct_vals : (List.range 9).map nAct = [2, 4, 2, 2, 2, 20, 4, 2, 8] := by decide +kernel

/-! ## Semantic transfer -/

def QN (X : Matrix 84 84) (a b : Nat) : Nat :=
  if h : a < 42 ∧ b < 42 then Z2Quotient.Q X ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
def SN (X : Matrix 84 84) (a b : Nat) : Int :=
  if h : a < 42 ∧ b < 42 then Z2Quotient.Sg X ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

theorem le_one_ne_one {a : Nat} (h1 : a ≤ 1) (h2 : a ≠ 1) : a = 0 := by omega

theorem eq_of_le_one_iff {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (h : a = 1 ↔ b = 1) : a = b :=
  if e : a = 1 then by rw [e, h.mp e]
  else by rw [le_one_ne_one ha e, le_one_ne_one hb (fun e' => e (h.mpr e'))]

theorem fin22 (z : Fin 42) (hz : 22 ≤ z.val) (hb : 22 + (z.val - 22) < 42) :
    (⟨22 + (z.val - 22), hb⟩ : Fin 42) = z :=
  Fin.ext (Nat.add_sub_cancel' hz)

theorem sub22_lt (z : Fin 42) (hz : 22 ≤ z.val) : z.val - 22 < 20 := by
  have := z.isLt; omega

theorem mem_index : ∀ (A : List Nat) (z : Nat), z ∈ A → ∃ i, i < A.length ∧ A.getD i 0 = z
  | [], _, h => nomatch h
  | a :: t, z, h => by
    rcases List.mem_cons.mp h with e | e
    · exact ⟨0, Nat.succ_pos _, e.symm⟩
    · obtain ⟨i, hi, hg⟩ := mem_index t z e
      exact ⟨i + 1, Nat.succ_lt_succ hi, hg⟩

theorem getD_mem : ∀ (A : List Nat) (i : Nat), i < A.length → A.getD i 0 ∈ A
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: t, 0, _ => List.mem_cons_self
  | a :: t, i + 1, h => List.mem_cons_of_mem a (getD_mem t i (Nat.lt_of_succ_lt_succ h))

theorem orbN_val (π : Fin 14 → Fin 14) (o : Fin 42) : orbN π o.val = (actOrb π o).val := by
  unfold orbN; rw [dif_pos o.isLt]

theorem sgnN_val (π : Fin 14 → Fin 14) (o : Fin 42) : sgnN π o.val = actSgn π o := by
  unfold sgnN; rw [dif_pos o.isLt]

/-- Every listed stabilizer action maps a residual of the case to a residual of the same case and
    transforms the `A × A` block as `canonicalize_and_stab` does.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem stab_transform {X : Matrix 84 84} (hC : FlipConway X) (hK : Z2Quotient.Q X o0 o1 = 2)
    {A : List Nat} {eta : List Int} {perm : List Nat} {eps : List Int} {p f f0 : Nat}
    (hok : ActOK A eta perm eps p f f0)
    (hAX : ∀ i : Fin 20, Z2Quotient.Q X o0 ⟨22 + i.val, Nat.add_lt_add_left i.isLt 22⟩ = 1 ↔
      22 + i.val ∈ A)
    (hEX : ∀ i : Fin 10, SN X 0 (A.getD i.val 0) = eta.getD i.val 0) :
    FlipConway (pullX X (rhoP (piOf p f f0 f0))) ∧
    Z2Quotient.Q (pullX X (rhoP (piOf p f f0 f0))) o0 o1 = 2 ∧
    (∀ i : Fin 20, Z2Quotient.Q (pullX X (rhoP (piOf p f f0 f0))) o0
        ⟨22 + i.val, Nat.add_lt_add_left i.isLt 22⟩ = 1 ↔ 22 + i.val ∈ A) ∧
    (∀ i : Fin 10, SN (pullX X (rhoP (piOf p f f0 f0))) 0 (A.getD i.val 0) = eta.getD i.val 0) ∧
    (∀ i j : Fin 10,
      QN (pullX X (rhoP (piOf p f f0 f0))) (A.getD i.val 0) (A.getD j.val 0) =
        QN X (A.getD (perm.getD i.val 0) 0) (A.getD (perm.getD j.val 0) 0) ∧
      SN (pullX X (rhoP (piOf p f f0 f0))) (A.getD i.val 0) (A.getD j.val 0) =
        eps.getD i.val 0 * eps.getD j.val 0 *
          SN X (A.getD (perm.getD i.val 0) 0) (A.getD (perm.getD j.val 0) 0)) := by
  obtain ⟨hlen, hp, h0, h1, hD, hmemA, hAi, horb, hsgn, heta⟩ := hok
  have hl := piOf_left p f f0 f0 hp
  have hr := piOf_right p f f0 f0 hp
  have htw := piOf_tw p f f0 f0
  have hinj : Function.Injective (piOf p f f0 f0) := fun a b e => by
    have := congrArg (piOfInv p f f0 f0) e; rw [hl a, hl b] at this; exact this
  have hQS := quotient_forward hC.1 hC.2
  have hAz : ∀ z : Fin 42, 22 ≤ z.val → (Z2Quotient.Q X o0 z = 1 ↔ z.val ∈ A) := by
    intro z hz
    have e := hAX ⟨z.val - 22, sub22_lt z hz⟩
    rw [fin22 z hz] at e
    have hv : 22 + (z.val - 22) = z.val := Nat.add_sub_cancel' hz
    rw [hv] at e
    exact e
  -- images of the A-orbits
  have hw : ∀ i : Fin 10, actOrb (piOf p f f0 f0) ⟨A.getD i.val 0, (hAi i).2.1⟩ =
      ⟨A.getD (perm.getD i.val 0) 0, (hAi ⟨perm.getD i.val 0, (hAi i).2.2⟩).2.1⟩ := by
    intro i
    apply Fin.ext
    have e := horb i
    rw [← orbN_val]
    exact e
  have hA : ∀ z : Fin 42, 22 ≤ z.val →
      Z2Quotient.Q X o0 (actOrb (piOf p f f0 f0) z) = Z2Quotient.Q X o0 z := by
    intro z hz
    have hDz := hD ⟨z.val - 22, sub22_lt z hz⟩
    have hmz := hmemA ⟨z.val - 22, sub22_lt z hz⟩
    have hv : 22 + (z.val - 22) = z.val := Nat.add_sub_cancel' hz
    dsimp only at hDz hmz
    rw [hv, orbN_val] at hDz hmz
    apply eq_of_le_one_iff (Q01_le_one_D01 hQS hK _ hDz.1).1 (Q01_le_one_D01 hQS hK z hz).1
    exact ⟨fun e => (hAz z hz).mpr (hmz.mpr ((hAz _ hDz.1).mp e)),
           fun e => (hAz _ hDz.1).mpr (hmz.mp ((hAz z hz).mp e))⟩
  have e0 : (⟨0, by decide⟩ : Fin 42) = o0 := rfl
  have hSN : ∀ (Y : Matrix 84 84) (a : Nat) (ha : a < 42),
      SN Y 0 a = Z2Quotient.Sg Y o0 ⟨a, ha⟩ := by
    intro Y a ha; unfold SN; rw [dif_pos ⟨by decide, ha⟩]
  have hEta : ∀ z : Fin 42, 22 ≤ z.val → Z2Quotient.Q X o0 z = 1 →
      actSgn (piOf p f f0 f0) o0 * actSgn (piOf p f f0 f0) z *
        Z2Quotient.Sg X o0 (actOrb (piOf p f f0 f0) z) = Z2Quotient.Sg X o0 z := by
    intro z hz hq
    obtain ⟨i, hi, hgi⟩ := mem_index A z.val ((hAz z hz).mp hq)
    rw [hlen] at hi
    have hzi : z = ⟨A.getD i 0, (hAi ⟨i, hi⟩).2.1⟩ := Fin.ext hgi.symm
    have heta' := heta ⟨i, hi⟩
    have hEi := hEX ⟨i, hi⟩
    have hEp := hEX ⟨perm.getD i 0, (hAi ⟨i, hi⟩).2.2⟩
    dsimp only at heta' hEi hEp
    rw [hzi, hw ⟨i, hi⟩]
    rw [hSN X _ (hAi ⟨i, hi⟩).2.1] at hEi
    rw [hSN X _ (hAi ⟨perm.getD i 0, (hAi ⟨i, hi⟩).2.2⟩).2.1] at hEp
    rw [hEp, hEi]
    have hs0 : sgnN (piOf p f f0 f0) 0 = actSgn (piOf p f f0 f0) o0 := sgnN_val _ o0
    have hsi : sgnN (piOf p f f0 f0) (A.getD i 0) =
        actSgn (piOf p f f0 f0) ⟨A.getD i 0, (hAi ⟨i, hi⟩).2.1⟩ :=
      sgnN_val (piOf p f f0 f0) ⟨A.getD i 0, (hAi ⟨i, hi⟩).2.1⟩
    rw [hs0, hsi] at heta'
    exact heta'
  have hpres := stab_preserves_case hl hr htw hC hK h0 h1 hA hEta
  obtain ⟨hC', _, hK', hA', hE'⟩ := hpres
  refine ⟨hC', hK', ?_, ?_, ?_⟩
  · intro i
    rw [hA' _ (Nat.le_add_right 22 i.val)]
    exact hAX i
  · intro i
    have hq : Z2Quotient.Q X o0 ⟨A.getD i.val 0, (hAi i).2.1⟩ = 1 :=
      (hAz ⟨A.getD i.val 0, (hAi i).2.1⟩ (hAi i).1).mpr
        (getD_mem A i.val (by rw [hlen]; exact i.isLt))
    rw [hSN _ _ (hAi i).2.1, hE' _ (hAi i).1 hq, ← hSN X _ (hAi i).2.1]
    exact hEX i
  · intro i j
    constructor
    · unfold QN
      rw [dif_pos ⟨(hAi i).2.1, (hAi j).2.1⟩,
        dif_pos ⟨(hAi ⟨perm.getD i.val 0, (hAi i).2.2⟩).2.1,
                 (hAi ⟨perm.getD j.val 0, (hAi j).2.2⟩).2.1⟩,
        Q_pullX hinj htw hC.2, hw i, hw j]
    · unfold SN
      rw [dif_pos ⟨(hAi i).2.1, (hAi j).2.1⟩,
        dif_pos ⟨(hAi ⟨perm.getD i.val 0, (hAi i).2.2⟩).2.1,
                 (hAi ⟨perm.getD j.val 0, (hAi j).2.2⟩).2.1⟩,
        Sg_pullX hinj htw hC.2, hw i, hw j]
      have hs := hsgn i j
      have si : sgnN (piOf p f f0 f0) (A.getD i.val 0) =
          actSgn (piOf p f f0 f0) ⟨A.getD i.val 0, (hAi i).2.1⟩ :=
        sgnN_val (piOf p f f0 f0) ⟨A.getD i.val 0, (hAi i).2.1⟩
      have sj : sgnN (piOf p f f0 f0) (A.getD j.val 0) =
          actSgn (piOf p f f0 f0) ⟨A.getD j.val 0, (hAi j).2.1⟩ :=
        sgnN_val (piOf p f f0 f0) ⟨A.getD j.val 0, (hAi j).2.1⟩
      rw [si, sj] at hs
      rw [hs]

#print axioms stab_transform

#print axioms stab_ok_c0
#print axioms stab_ok_c5
#print axioms stabData_eq

end Z2KNonEmptyStab
end Matrix99
