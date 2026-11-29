/-
  Conway/Z2EvenFrame.lean

  Promoted from Batch 5 Direction 18
  (`scratch/r00_batch5_20261129/dir18_rank15_even_frame/Draft.lean`).

  Geometry of the rank-15 even projector `M_sQ = 6I + J - Mq - 2Q` on
  `Matrix99.Z2Quotient.QuotientSystem Q S`: entries and mate collapse,
  line zero-sums, the dual minimum on `Λ_15^*` (Even Theorem B,
  `‖w‖² ≥ 8`), the mate-odd identity `Z_B d = -8d`, the mate-even
  all-Kneser minimum `‖w‖² ≥ 12`, and `M_sQ ≡ 1 - Mq (mod 2)`.

  The 18 theorems named in the `#print axioms` block are PROVED
  (choice-free), each with axiom set `[propext, Quot.sound]`.
  `eRow` is an auxiliary lemma used by `MsQ_line_sum_zero`; it is not
  one of the 18 reported theorems. No `sorry`, no project axiom.
  These theorems do not refute `r00` or `hZ2`; both stay PENDING.
-/
import Conway.Z2CD08
import Conway.Z2MateBase

namespace Matrix99
namespace Z2EvenFrame

open ConwayOrbit Z2Quotient Z2TwinQuotient Z2QuotientSpectrum Z2QuotientMate Z2CD08 Z2MateBase
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_le sumFin_elem_le
  sumFin_eq_single sumFin_split)

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

/-! ## Part 1. Exact entries, mate collapse, and partner norms of `MsQ` -/

theorem MsQ_entry (Q : Fin 42 → Fin 42 → Nat) (o o' : Fin 42) :
    MsQ Q o o' = 6 * (if o = o' then 1 else 0) + 1 - (Mq o o' : Int) - 2 * (Q o o' : Int) := by
  unfold MsQ lc αsQ XQ dl Jm Mi Qi
  rw [sum4]
  change 6 * (if o = o' then 1 else 0) + (1 * 1 + ((-1) * (Mq o o' : Int) + ((-2) * (Q o o' : Int) + 0))) = _
  omega

theorem MsQ_diag (h : QuotientSystem Q S) (o : Fin 42) : MsQ Q o o = 5 := by
  rw [MsQ_entry, if_pos rfl, Mq_diag o, Q_diag h o]
  decide

theorem MsQ_mate (_h : QuotientSystem Q S) (o : Fin 42) :
    MsQ Q o (mate o) = -1 - 2 * (Q o (mate o) : Int) := by
  rw [MsQ_entry, if_neg (Ne.symm (mate_ne o)), Mq_self_mate o]
  omega

theorem MsQ_mate_sum_norm_sq (h : QuotientSystem Q S) (o : Fin 42) :
    MsQ Q o o + MsQ Q (mate o) (mate o) + 2 * MsQ Q o (mate o) =
      8 - 4 * (Q o (mate o) : Int) := by
  rw [MsQ_diag h o, MsQ_diag h (mate o), MsQ_mate h o]
  omega

/-- Choice-free characterization of antipodal collapse at `m = 7`:
    `‖v_O + v_{mate O}‖² = 0 ↔ Q(O, mate O) = 2` (`e ∈ K`). -/
theorem MsQ_k_collapse (h : QuotientSystem Q S) (o : Fin 42) :
    MsQ Q o o + MsQ Q (mate o) (mate o) + 2 * MsQ Q o (mate o) = 0 ↔ Q o (mate o) = 2 := by
  rw [MsQ_mate_sum_norm_sq h o]
  have hle : Q o (mate o) ≤ 2 := Q_le h o (mate o)
  have hcases : Q o (mate o) = 0 ∨ Q o (mate o) = 1 ∨ Q o (mate o) = 2 := by omega
  constructor
  · intro hz
    rcases hcases with h0 | h1 | h2
    · rw [h0] at hz; exact absurd hz (by decide)
    · rw [h1] at hz; exact absurd hz (by decide)
    · exact h2
  · intro h2
    rw [h2]
    decide

/-- Under `r00` (`Q o (mate o) ≠ 2`), there are zero antipodal mate pairs and
    `‖v_O + v_{mate O}‖² ≥ 4`. -/
theorem MsQ_r00_no_antipodal (h : QuotientSystem Q S) (o : Fin 42)
    (hr : Q o (mate o) ≠ 2) :
    MsQ Q o (mate o) ≠ -5 ∧
      4 ≤ MsQ Q o o + MsQ Q (mate o) (mate o) + 2 * MsQ Q o (mate o) := by
  have hle : Q o (mate o) ≤ 2 := Q_le h o (mate o)
  rw [MsQ_mate_sum_norm_sq h o, MsQ_mate h o]
  have h01 : Q o (mate o) = 0 ∨ Q o (mate o) = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0]; exact ⟨by decide, by decide⟩
  · rw [h1]; exact ⟨by decide, by decide⟩

/-- Exact squared norm of a partner sum `v_O + v_p`: equals `2` for star partners
    (`Mq = 1`), `4` for Kneser partners (`Mq = 0`), and `0` for `K`-mates (`Mq = 2`). -/
theorem MsQ_partner_sum_norm_sq (h : QuotientSystem Q S) (o p : Fin 42) (hp : Q o p = 2) :
    MsQ Q o o + MsQ Q p p + 2 * MsQ Q o p = 4 - 2 * (Mq o p : Int) := by
  have hne : o ≠ p := fun e => by
    rw [e, Q_diag h p] at hp
    exact absurd hp (by decide : (0 : Nat) ≠ 2)
  rw [MsQ_diag h o, MsQ_diag h p, MsQ_entry Q o p, if_neg hne, hp]
  omega

/-! ## Part 2. Exact tight-frame line zero-sums (`E * MsQ = 0`) -/

private def eRowCheck (v : Fin 7) : Bool := sumI (fun o : Fin 42 => (E v o : Int)) == 12
private theorem eRow_check : (List.finRange 7).all eRowCheck = true := by decide +kernel
theorem eRow (v : Fin 7) : sumI (fun o : Fin 42 => (E v o : Int)) = 12 :=
  beq_iff_eq.mp (all_of_mem (p := eRowCheck) eRow_check (List.mem_finRange v))

theorem MsQ_line_sum_zero (h : QuotientSystem Q S) (v : Fin 7) (o' : Fin 42) :
    sumI (fun o : Fin 42 => (E v o : Int) * MsQ Q o o') = 0 := by
  have hpt : ∀ o : Fin 42, (E v o : Int) * MsQ Q o o' =
      (6 * (if o = o' then (E v o : Int) else 0) + (E v o : Int)) -
        ((E v o : Int) * Mi o o' + 2 * ((E v o : Int) * (Q o' o : Int))) := by
    intro o
    rw [MsQ_entry Q o o', Q_symm h o o']
    unfold Mi
    if hoo : o = o' then
      rw [if_pos hoo, if_pos hoo, Int.mul_sub, Int.mul_sub, Int.mul_add]
      have e1 : (E v o : Int) * (2 * (Q o' o : Int)) = 2 * ((E v o : Int) * (Q o' o : Int)) := by ac_rfl
      rw [e1]; omega
    else
      rw [if_neg hoo, if_neg hoo, Int.mul_sub, Int.mul_sub, Int.mul_add]
      have e1 : (E v o : Int) * (2 * (Q o' o : Int)) = 2 * ((E v o : Int) * (Q o' o : Int)) := by ac_rfl
      rw [e1]; omega
  rw [sumI_congr hpt, Z2QuotientSpectrum.sumI_sub, sumI_add, sumI_add,
      sumI_mul_left, sumI_mul_left, sumI_pick o' (fun o => (E v o : Int)),
      eRow v, emq v o']
  have hUe : sumI (fun o : Fin 42 => (E v o : Int) * (Q o' o : Int)) =
      4 - 2 * (E v o' : Int) := by
    have hu := sys_Ue h o' v
    have hc : sumI (fun o => (E v o : Int) * (Q o' o : Int)) =
        (sumFin (fun o => E v o * Q o' o) : Int) := (sumI_prod _ _).symm
    rw [hc]; omega
  rw [hUe]
  omega

/-! ## Part 3. Dual lattice `Lambda_15^* = ker_Z(Q + 4I) ∩ ker(E)` and Even Theorem B -/

/-- Dual lattice predicate: integer `(-4)`-eigenvectors of `Q` orthogonal to all 7 lines `E`. -/
def DualEig (Q : Fin 42 → Fin 42 → Nat) (w : Fin 42 → Int) : Prop :=
  (∀ v : Fin 7, sumI (fun o => (E v o : Int) * w o) = 0) ∧
  (∀ o : Fin 42, sumI (fun o' => (Q o o' : Int) * w o') = -4 * w o)

theorem MsQ_dual_sum_zero {w : Fin 42 → Int} (hw : DualEig Q w) : sumI w = 0 := by
  have h1 : sumI (fun v : Fin 7 => sumI (fun o : Fin 42 => (E v o : Int) * w o)) = 0 := by
    rw [sumI_congr (fun v => hw.1 v), sumI_zero]
  rw [sumI_swap] at h1
  have h2 : ∀ o : Fin 42, sumI (fun v : Fin 7 => (E v o : Int) * w o) = 2 * w o := by
    intro o
    rw [sumI_mul_right, eCol o]
  rw [sumI_congr h2, sumI_mul_left] at h1
  omega

theorem MsQ_dual_eig (_h : QuotientSystem Q S) {w : Fin 42 → Int} (hw : DualEig Q w) (o : Fin 42) :
    sumI (fun o' : Fin 42 => MsQ Q o o' * w o') = 14 * w o := by
  have hpt : ∀ o' : Fin 42, MsQ Q o o' * w o' =
      (6 * (if o' = o then w o' else 0) + w o') -
        ((Mq o o' : Int) * w o' + 2 * ((Q o o' : Int) * w o')) := by
    intro o'
    rw [MsQ_entry Q o o']
    if hoo : o' = o then
      rw [if_pos hoo.symm, if_pos hoo, Int.sub_mul, Int.sub_mul, Int.add_mul]
      have e1 : 2 * (Q o o' : Int) * w o' = 2 * ((Q o o' : Int) * w o') := by ac_rfl
      rw [e1]; omega
    else
      rw [if_neg (fun e => hoo e.symm), if_neg hoo, Int.sub_mul, Int.sub_mul, Int.add_mul]
      have e1 : 2 * (Q o o' : Int) * w o' = 2 * ((Q o o' : Int) * w o') := by ac_rfl
      rw [e1]; omega
  rw [sumI_congr hpt, Z2QuotientSpectrum.sumI_sub, sumI_add, sumI_add,
      sumI_mul_left, sumI_mul_left, sumI_pick o w, MsQ_dual_sum_zero hw, hw.2 o]
  have hMq : sumI (fun o' : Fin 42 => (Mq o o' : Int) * w o') = 0 := by
    have e1 : ∀ o', (Mq o o' : Int) * w o' =
        sumI (fun v : Fin 7 => (E v o : Int) * ((E v o' : Int) * w o')) := by
      intro o'
      have hms : (Mq o o' : Int) = sumI (fun v : Fin 7 => (E v o : Int) * E v o') := Mi_sum o o'
      rw [hms, sum_smul]
      exact sumI_congr (fun v => by ac_rfl)
    rw [sumI_congr e1, sumI_swap]
    have e2 : ∀ v : Fin 7, sumI (fun o' => (E v o : Int) * ((E v o' : Int) * w o')) = 0 := by
      intro v
      rw [sumI_mul_left, hw.1 v, Int.mul_zero]
    rw [sumI_congr e2, sumI_zero]
  rw [hMq]
  omega

private theorem list_sum_mod2_eq {α : Type} (l : List α) (f : α → Int) :
    ((l.map (fun x => f x * f x)).sum - (l.map f).sum) % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have hx : (f x * f x - f x) % 2 = 0 := by
      have hm : f x % 2 = 0 ∨ f x % 2 = 1 := by omega
      rcases hm with h0 | h1
      · have hq : f x = 2 * (f x / 2) := by omega
        have e : (2 * (f x / 2)) * (2 * (f x / 2)) = 2 * (2 * ((f x / 2) * (f x / 2))) := by ac_rfl
        rw [hq, e]; omega
      · have hq : f x = 2 * (f x / 2) + 1 := by omega
        have e : (2 * (f x / 2) + 1) * (2 * (f x / 2) + 1) =
            2 * (2 * ((f x / 2) * (f x / 2)) + 2 * (f x / 2)) + 1 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have e1 : 2 * (f x / 2) * (2 * (f x / 2)) = 2 * (2 * ((f x / 2) * (f x / 2))) := by ac_rfl
          rw [e1]; omega
        rw [hq, e]; omega
    omega

theorem MsQ_dual_norm_even {w : Fin 42 → Int} (hw : DualEig Q w) :
    sumI (fun o => w o * w o) % 2 = 0 := by
  have hdiff := list_sum_mod2_eq (List.finRange 42) w
  have hz : sumI w = 0 := MsQ_dual_sum_zero hw
  unfold sumI at hz ⊢
  omega

/-- Coordinate Cauchy-Schwarz bound on `Lambda_15^*`:
    `14 * w(o)^2 ≤ 5 * ‖w‖²` for every orbit `o`. -/
theorem MsQ_dual_coord_bound (h : QuotientSystem Q S) {w : Fin 42 → Int}
    (hw : DualEig Q w) (o : Fin 42) :
    14 * (w o * w o) ≤ 5 * sumI (fun k => w k * w k) := by
  have hnn : 0 ≤ sumI (fun k => (5 * w k - w o * MsQ Q o k) * (5 * w k - w o * MsQ Q o k)) :=
    sumI_nonneg _ (fun k => sq_nonneg' _)
  have hexp : ∀ k, (5 * w k - w o * MsQ Q o k) * (5 * w k - w o * MsQ Q o k) =
      (25 * (w k * w k) + (w o * w o) * (MsQ Q o k * MsQ Q k o)) -
        10 * w o * (MsQ Q o k * w k) := by
    intro k
    rw [symm_sQ h k o]
    have e1 : (5 * w k) * (5 * w k) = 25 * (w k * w k) := by ac_rfl
    have e2 : (w o * MsQ Q o k) * (w o * MsQ Q o k) = (w o * w o) * (MsQ Q o k * MsQ Q o k) := by ac_rfl
    have e3 : (5 * w k) * (w o * MsQ Q o k) = 5 * (w o * (MsQ Q o k * w k)) := by ac_rfl
    have e4 : (w o * MsQ Q o k) * (5 * w k) = 5 * (w o * (MsQ Q o k * w k)) := by ac_rfl
    have e5 : 10 * w o * (MsQ Q o k * w k) = 10 * (w o * (MsQ Q o k * w k)) := by ac_rfl
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, e1, e2, e3, e4, e5]
    omega
  rw [sumI_congr hexp, Z2QuotientSpectrum.sumI_sub, sumI_add,
      sumI_mul_left, sumI_mul_left, sumI_mul_left,
      idem_sQ h o o, MsQ_diag h o, MsQ_dual_eig h hw o] at hnn
  have e5 : 10 * w o * (14 * w o) = 140 * (w o * w o) := by ac_rfl
  rw [e5] at hnn
  omega

/-! ### Helper lemmas for `MsQ_dual_min_ge_8` (100% choice-free) -/

private theorem find_some_of_sumFin_pos {n : Nat} (p : Fin n → Bool)
    (hpos : 0 < sumFin (fun j => if p j = true then 1 else 0)) :
    ∃ a : Fin n, p a = true := by
  cases e : (List.finRange n).find? p with
  | none =>
    exfalso
    have hall := List.find?_eq_none.mp e
    have hz : sumFin (fun j => if p j = true then 1 else 0) = 0 := by
      have h0 : sumFin (fun j => if p j = true then 1 else 0) = sumFin (fun _ : Fin n => 0) := by
        apply sumFin_congr
        intro j
        have hfalse : p j = false := by
          cases hp : p j
          · rfl
          · exact absurd hp (hall j (List.mem_finRange j))
        rw [hfalse]; rfl
      rw [h0]
      unfold sumFin
      induction (List.finRange n) with
      | nil => rfl
      | cons _ xs ih => rw [List.map_cons, List.sum_cons, ih]
    omega
  | some a =>
    exact ⟨a, List.find?_some e⟩

private theorem sumFin_three_le {n : Nat} (f : Fin n → Nat) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c ≤ sumFin f := by
  have hs1 := sumFin_split f (fun j => j = a)
  have h1 : sumFin (fun j => if j = a then f j else 0) = f a := sumFin_eq_single a f
  let g := fun j => if ¬ j = a then f j else 0
  have h2 := two_le_sum g b c hbc
  have gb : g b = f b := if_pos (fun e => hab e.symm)
  have gc : g c = f c := if_pos (fun e => hac e.symm)
  rw [gb, gc] at h2
  dsimp only [g] at h2
  rw [h1] at hs1
  omega

private theorem sumFin_eq_of_le {n : Nat} (f g : Fin n → Nat)
    (hle : ∀ j, f j ≤ g j) (heq : sumFin f = sumFin g) (j : Fin n) : f j = g j := by
  have hsplit := sumFin_split f (fun i => i = j)
  have gsplit := sumFin_split g (fun i => i = j)
  have hf1 : sumFin (fun i => if i = j then f i else 0) = f j := sumFin_eq_single j f
  have hg1 : sumFin (fun i => if i = j then g i else 0) = g j := sumFin_eq_single j g
  have hrest : sumFin (fun i => if ¬ i = j then f i else 0) ≤
      sumFin (fun i => if ¬ i = j then g i else 0) := by
    apply sumFin_le
    intro i
    if hi : ¬ i = j then rw [if_pos hi, if_pos hi]; exact hle i
    else rw [if_neg hi, if_neg hi]; exact Nat.le_refl 0
  have hlj := hle j
  rw [hf1] at hsplit
  rw [hg1] at gsplit
  omega

private theorem unit_of_sq_le_two (x : Int) (h : 14 * (x * x) ≤ 30) :
    x = -1 ∨ x = 0 ∨ x = 1 := by
  if h0 : x = 0 then exact Or.inr (Or.inl h0)
  else if h1 : x = 1 then exact Or.inr (Or.inr h1)
  else if hm1 : x = -1 then exact Or.inl hm1
  else
    exfalso
    have hge2 : 2 ≤ x.natAbs := by omega
    have hsq : 4 ≤ x * x := by
      have : 4 ≤ x.natAbs * x.natAbs := Nat.mul_le_mul hge2 hge2
      have hcast : (4 : Int) ≤ ((x.natAbs * x.natAbs : Nat) : Int) := Int.ofNat_le.mpr this
      rw [Int.natAbs_mul_self] at hcast
      exact hcast
    omega

/-- **Even Theorem B (unconditional, choice-free):**
    Every nonzero integer eigenvector `w ∈ Lambda_15^* = ker_Z(Q + 4I) ∩ ker(E)`
    satisfies `‖w‖² ≥ 8` (equivalently `B_15(w, w) = ‖w‖²/14 ≥ 4/7`). -/
theorem MsQ_dual_min_ge_8 (h : QuotientSystem Q S) {w : Fin 42 → Int}
    (hw : DualEig Q w) (hnz : ∃ o, w o ≠ 0) :
    8 ≤ sumI (fun k => w k * w k) := by
  have heven := MsQ_dual_norm_even hw
  have hpos : 0 < sumI (fun k => w k * w k) := by
    obtain ⟨o0, ho0⟩ := hnz
    have h1 : 0 < w o0 * w o0 := by
      have hna : 0 < o0.val + 1 := Nat.succ_pos _
      have hge1 : 1 ≤ (w o0).natAbs := by omega
      have hsq : 1 ≤ (w o0).natAbs * (w o0).natAbs := Nat.mul_le_mul hge1 hge1
      have hcast : (1 : Int) ≤ (((w o0).natAbs * (w o0).natAbs : Nat) : Int) := Int.ofNat_le.mpr hsq
      rw [Int.natAbs_mul_self] at hcast
      omega
    have hle : w o0 * w o0 ≤ sumI (fun k => w k * w k) := by
      have hdiff : sumI (fun k => (w k * w k) - (if k = o0 then w o0 * w o0 else 0)) ≥ 0 := by
        apply sumI_nonneg
        intro k
        if hk : k = o0 then rw [if_pos hk, hk]; omega
        else rw [if_neg hk]; have := sq_nonneg' (w k); omega
      rw [Z2QuotientSpectrum.sumI_sub, sumI_single] at hdiff
      omega
    omega
  clear hnz
  if hge : 8 ≤ sumI (fun k => w k * w k) then exact hge
  else
    exfalso
    have hNle : sumI (fun k => w k * w k) ≤ 6 := by omega
    have hunit : ∀ o, w o = -1 ∨ w o = 0 ∨ w o = 1 := fun o =>
      unit_of_sq_le_two (w o) (Int.le_trans (MsQ_dual_coord_bound h hw o) (by omega))
    let fPos : Fin 42 → Nat := fun u => if w u = 1 then 1 else 0
    let fNeg : Fin 42 → Nat := fun u => if w u = -1 then 1 else 0
    have hsum_w : sumI w = (sumFin fPos : Int) - (sumFin fNeg : Int) := by
      rw [← Z2Quotient.sumI_sub]
      apply sumI_congr
      intro u
      dsimp only [fPos, fNeg]
      rcases hunit u with h1 | h1 | h1 <;> rw [h1] <;> decide
    have hsum_sq : sumI (fun u => w u * w u) = (sumFin fPos : Int) + (sumFin fNeg : Int) := by
      rw [← sumI_coe, ← sumI_coe, ← sumI_add]
      apply sumI_congr
      intro u
      dsimp only [fPos, fNeg]
      rcases hunit u with h1 | h1 | h1 <;> rw [h1] <;> decide
    have hz := MsQ_dual_sum_zero hw
    rw [hsum_w] at hz
    have hPN : sumFin fPos = sumFin fNeg := by omega
    -- Key row inequality for every a with w a = 1:
    -- 4 ≤ sum_{w u = -1} Q a u ≤ sumFin fNeg + 1.
    have hrow_ge : ∀ a : Fin 42, w a = 1 →
        4 ≤ sumFin (fun u => if w u = -1 then Q a u else 0) := by
      intro a ha
      have hqa := hw.2 a
      rw [ha] at hqa
      have hdecomp : sumI (fun u => (Q a u : Int) * w u) =
          (sumFin (fun u => if w u = 1 then Q a u else 0) : Int) -
            (sumFin (fun u => if w u = -1 then Q a u else 0) : Int) := by
        rw [← Z2Quotient.sumI_sub]
        apply sumI_congr
        intro u
        rcases hunit u with hu | hu | hu
        · rw [hu, if_neg (by decide : ¬ (-1 : Int) = 1), if_pos rfl]; omega
        · rw [hu, if_neg (by decide : ¬ (0 : Int) = 1), if_neg (by decide : ¬ (0 : Int) = -1)]; omega
        · rw [hu, if_pos rfl, if_neg (by decide : ¬ (1 : Int) = -1)]; omega
      rw [hdecomp] at hqa
      omega
    have hrow_ub_pt : ∀ (a u : Fin 42),
        (if w u = -1 then Q a u else 0) ≤
          fNeg u + (if Q a u = 2 then 1 else 0) := by
      intro a u
      have hqle := Q_le h a u
      if hu : w u = -1 then
        have hf : fNeg u = 1 := if_pos hu
        rw [if_pos hu, hf]
        if h2 : Q a u = 2 then rw [if_pos h2, h2]; decide else rw [if_neg h2]; omega
      else
        have hf : fNeg u = 0 := if_neg hu
        rw [if_neg hu, hf]; omega
    have hrow_le : ∀ a : Fin 42,
        sumFin (fun u => if w u = -1 then Q a u else 0) ≤ sumFin fNeg + 1 := by
      intro a
      have h1 := sumFin_le (hrow_ub_pt a)
      rw [sumFin_add, n2_one h a] at h1
      exact h1
    -- Pick a1 with w a1 = 1
    have hpos_p : 0 < sumFin (fun j => if decide (w j = 1) = true then 1 else 0) := by
      have heq : sumFin (fun j => if decide (w j = 1) = true then 1 else 0) = sumFin fPos := by
        apply sumFin_congr; intro j
        if hj : w j = 1 then rw [if_pos (decide_eq_true hj)]; exact (if_pos hj).symm
        else rw [if_neg (fun e => hj (of_decide_eq_true e))]; exact (if_neg hj).symm
      rw [heq]; omega
    obtain ⟨a1, ha1_b⟩ := find_some_of_sumFin_pos (fun j => decide (w j = 1)) hpos_p
    have ha1 : w a1 = 1 := of_decide_eq_true ha1_b
    have hge4 := hrow_ge a1 ha1
    have hle1 := hrow_le a1
    -- This already forces sumFin fNeg ≥ 3, hence sumFin fPos = sumFin fNeg = 3 (‖w‖² = 6)!
    have hN3 : sumFin fNeg = 3 := by omega
    have hP3 : sumFin fPos = 3 := by omega
    -- For ANY a with w a = 1, equality holds in hrow_ub_pt at EVERY u!
    have hrow_eq : ∀ a : Fin 42, w a = 1 → ∀ u : Fin 42,
        (if w u = -1 then Q a u else 0) = fNeg u + (if Q a u = 2 then 1 else 0) := by
      intro a ha u
      have hge_a := hrow_ge a ha
      have hle_a := hrow_le a
      have hsum_eq : sumFin (fun j => if w j = -1 then Q a j else 0) =
          sumFin (fun j => fNeg j + (if Q a j = 2 then 1 else 0)) := by
        rw [sumFin_add, n2_one h a, hN3]
        omega
      exact sumFin_eq_of_le _ _ (hrow_ub_pt a) hsum_eq u
    -- Find a2 ≠ a1 with w a2 = 1
    have hpos_p2 : 0 < sumFin (fun j => if (decide (w j = 1) && decide (j ≠ a1)) = true then 1 else 0) := by
      have hs := sumFin_split fPos (fun j => j = a1)
      have h1 : sumFin (fun j => if j = a1 then fPos j else 0) = 1 := by
        rw [sumFin_eq_single a1 fPos]; exact if_pos ha1
      have h2 : sumFin (fun j => if ¬ j = a1 then fPos j else 0) =
          sumFin (fun j => if (decide (w j = 1) && decide (j ≠ a1)) = true then 1 else 0) := by
        apply sumFin_congr; intro j
        if hj1 : j = a1 then
          rw [if_neg (fun hn => hn hj1), if_neg (by
            intro hb; rw [Bool.and_eq_true_iff] at hb; exact of_decide_eq_true hb.2 hj1)]
        else
          rw [if_pos hj1]
          if hwg : w j = 1 then
            have ht : (decide (w j = 1) && decide (j ≠ a1)) = true := by
              rw [Bool.and_eq_true_iff]; exact ⟨decide_eq_true hwg, decide_eq_true hj1⟩
            rw [if_pos ht]; exact if_pos hwg
          else
            have hf : ¬ (decide (w j = 1) && decide (j ≠ a1)) = true := by
              intro hb; rw [Bool.and_eq_true_iff] at hb; exact hwg (of_decide_eq_true hb.1)
            rw [if_neg hf]; exact if_neg hwg
      rw [h1, h2, hP3] at hs
      omega
    obtain ⟨a2, ha2_b⟩ := find_some_of_sumFin_pos
      (fun j => decide (w j = 1) && decide (j ≠ a1)) hpos_p2
    have ha2_and := Bool.and_eq_true_iff.mp ha2_b
    have ha2 : w a2 = 1 := of_decide_eq_true ha2_and.1
    have ha21 : a2 ≠ a1 := of_decide_eq_true ha2_and.2
    -- Partners b1 of a1 and b2 of a2 both lie in N and are distinct
    obtain ⟨b1, hb1_q, _⟩ := partner h a1
    obtain ⟨b2, hb2_q, _⟩ := partner h a2
    have hb1_w : w b1 = -1 := by
      have heq := hrow_eq a1 ha1 b1
      rw [if_pos hb1_q] at heq
      if hwb : w b1 = -1 then exact hwb
      else
        have hf : fNeg b1 = 0 := if_neg hwb
        rw [if_neg hwb, hf] at heq; omega
    have hb2_w : w b2 = -1 := by
      have heq := hrow_eq a2 ha2 b2
      rw [if_pos hb2_q] at heq
      if hwb : w b2 = -1 then exact hwb
      else
        have hf : fNeg b2 = 0 := if_neg hwb
        rw [if_neg hwb, hf] at heq; omega
    have hb12 : b1 ≠ b2 := fun e => by
      have h1 : Q b1 a1 = 2 := by rw [Q_symm h b1 a1]; exact hb1_q
      have h2 : Q b1 a2 = 2 := by rw [e, Q_symm h b2 a2]; exact hb2_q
      exact ha21 (partner_unique_of h h1 h2).symm
    -- Find b3 ∈ N distinct from b1, b2
    have hpos_n3 : 0 < sumFin (fun j =>
        if (decide (w j = -1) && decide (j ≠ b1) && decide (j ≠ b2)) = true then 1 else 0) := by
      have hs1 := sumFin_split fNeg (fun j => j = b1)
      have hb1s : sumFin (fun j => if j = b1 then fNeg j else 0) = 1 := by
        rw [sumFin_eq_single b1 fNeg]; exact if_pos hb1_w
      let g1 := fun j => if ¬ j = b1 then fNeg j else 0
      have hs2 := sumFin_split g1 (fun j => j = b2)
      have hb2s : sumFin (fun j => if j = b2 then g1 j else 0) = 1 := by
        rw [sumFin_eq_single b2 g1]
        show (if ¬ b2 = b1 then fNeg b2 else 0) = 1
        rw [if_pos (Ne.symm hb12)]; exact if_pos hb2_w
      have hrest : sumFin (fun j => if ¬ j = b2 then g1 j else 0) =
          sumFin (fun j =>
            if (decide (w j = -1) && decide (j ≠ b1) && decide (j ≠ b2)) = true then 1 else 0) := by
        apply sumFin_congr; intro j
        show (if ¬ j = b2 then (if ¬ j = b1 then fNeg j else 0) else 0) = _
        if h2 : j = b2 then
          rw [if_neg (fun hn => hn h2), if_neg (by
            intro hb; rw [Bool.and_eq_true_iff] at hb; exact of_decide_eq_true hb.2 h2)]
        else if h1 : j = b1 then
          rw [if_pos h2, if_neg (fun hn => hn h1), if_neg (by
            intro hb; rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hb
            exact of_decide_eq_true hb.1.2 h1)]
        else
          rw [if_pos h2, if_pos h1]
          if hwm : w j = -1 then
            have ht : (decide (w j = -1) && decide (j ≠ b1) && decide (j ≠ b2)) = true := by
              rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff]
              exact ⟨⟨decide_eq_true hwm, decide_eq_true h1⟩, decide_eq_true h2⟩
            rw [if_pos ht]; exact if_pos hwm
          else
            have hf : ¬ (decide (w j = -1) && decide (j ≠ b1) && decide (j ≠ b2)) = true := by
              intro hb; rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at hb
              exact hwm (of_decide_eq_true hb.1.1)
            rw [if_neg hf]; exact if_neg hwm
      rw [hb1s] at hs1
      rw [hb2s, hrest] at hs2
      dsimp only [g1] at hs2
      rw [hN3] at hs1
      omega
    obtain ⟨b3, hb3_b⟩ := find_some_of_sumFin_pos
      (fun j => decide (w j = -1) && decide (j ≠ b1) && decide (j ≠ b2)) hpos_n3
    have hb3_a1 := Bool.and_eq_true_iff.mp hb3_b
    have hb3_a2 := Bool.and_eq_true_iff.mp hb3_a1.1
    have hb3_w : w b3 = -1 := of_decide_eq_true hb3_a2.1
    have hb31 : b3 ≠ b1 := of_decide_eq_true hb3_a2.2
    have hb32 : b3 ≠ b2 := of_decide_eq_true hb3_a1.2
    -- Every a ∈ P has Q a b ≥ 1 for every b ∈ N
    have hQge1 : ∀ a b : Fin 42, w a = 1 → w b = -1 → 1 ≤ Q a b := by
      intro a b ha hb
      have heq := hrow_eq a ha b
      have hf : fNeg b = 1 := if_pos hb
      rw [if_pos hb, hf] at heq
      omega
    have h12 : 1 ≤ Q a1 b2 := hQge1 a1 b2 ha1 hb2_w
    have h21 : 1 ≤ Q b1 a2 := by rw [Q_symm h b1 a2]; exact hQge1 a2 b1 ha2 hb1_w
    have h13 : 1 ≤ Q a1 b3 := hQge1 a1 b3 ha1 hb3_w
    have h23 : 1 ≤ Q b3 a2 := by rw [Q_symm h b3 a2]; exact hQge1 a2 b3 ha2 hb3_w
    have hb2_q' : Q b2 a2 = 2 := by rw [Q_symm h b2 a2]; exact hb2_q
    -- Lower bound (Q^2)_{a1, a2} ≥ 2*1 + 1*2 + 1*1 = 5
    have h3le := sumFin_three_le (fun u => Q a1 u * Q u a2) b1 b2 b3
      hb12 (Ne.symm hb31) (Ne.symm hb32)
    have ht1 : 2 ≤ Q a1 b1 * Q b1 a2 := by rw [hb1_q]; omega
    have ht2 : 2 ≤ Q a1 b2 * Q b2 a2 := by rw [hb2_q']; omega
    have ht3 : 1 ≤ Q a1 b3 * Q b3 a2 := Nat.mul_le_mul h13 h23
    -- Contradicts (U) at (a1, a2) since a1 ≠ a2 gives (Q^2)_{a1, a2} ≤ 4!
    have hU := U_at h a1 a2
    rw [if_neg (Ne.symm ha21)] at hU
    omega

/-! ## Part 4. Mate-odd eigenvalue sign consistency (`Z_B d = -8 d`, `G_d d = +14 d`) -/

private theorem int_eq_toNat_sub (z : Int) : z = (z.toNat : Int) - ((-z).toNat : Int) := by
  omega

theorem sumI_42_bases (f : Fin 42 → Int) :
    sumI f = sumI (fun c : Fin 21 => f (lift c) + f (mate (lift c))) := by
  have hf : sumI f = (sumFin (fun u => (f u).toNat) : Int) -
      (sumFin (fun u => (-f u).toNat) : Int) := by
    rw [← Z2Quotient.sumI_sub]
    exact sumI_congr (fun u => int_eq_toNat_sub (f u))
  rw [hf, sum42 (fun u => (f u).toNat), sum42 (fun u => (-f u).toNat),
      ← Z2Quotient.sumI_sub]
  apply sumI_congr
  intro c
  have h1 := int_eq_toNat_sub (f (lift c))
  have h2 := int_eq_toNat_sub (f (mate (lift c)))
  rw [Int.natCast_add, Int.natCast_add]
  omega

def mateOddVec (d : Fin 21 → Int) (o : Fin 42) : Int :=
  if lift (base o) = o then d (base o) else -d (base o)

private theorem mateOddVec_lift (d : Fin 21 → Int) (c : Fin 21) :
    mateOddVec d (lift c) = d c := by
  unfold mateOddVec
  rw [base_lift, if_pos rfl]

private theorem mateOddVec_mate_lift (d : Fin 21 → Int) (c : Fin 21) :
    mateOddVec d (mate (lift c)) = -d c := by
  unfold mateOddVec
  rw [base_mate, base_lift, if_neg (Ne.symm (mate_ne (lift c)))]

/-- Mate-odd sign consistency bridged directly to `Z2MateBase.Z_B`:
    if `w = (d, -d)` satisfies `Q w = -4 w`, then `Z_B d = -8 d` (NOT `+8 d`!)
    and `G_d d = (6 I - Z_B) d = +14 d`. -/
theorem mate_odd_ZB_Gd (_h : QuotientSystem Q S) (d : Fin 21 → Int)
    (hw : ∀ o : Fin 42, sumI (fun o' => (Q o o' : Int) * mateOddVec d o') =
      -4 * mateOddVec d o)
    (e : Fin 21) :
    sumI (fun f : Fin 21 => Z_B Q e f * d f) = -8 * d e ∧
    sumI (fun f : Fin 21 => ((if e = f then (6 : Int) else 0) - Z_B Q e f) * d f) = 14 * d e := by
  have hplus := hw (lift e)
  have hminus := hw (mate (lift e))
  rw [mateOddVec_lift] at hplus
  rw [mateOddVec_mate_lift] at hminus
  rw [sumI_42_bases] at hplus hminus
  have hp2 : sumI (fun f : Fin 21 =>
      ((Q (lift e) (lift f) : Int) - (Q (lift e) (mate (lift f)) : Int)) * d f) = -4 * d e := by
    rw [← hplus]
    apply sumI_congr; intro f
    rw [mateOddVec_lift, mateOddVec_mate_lift, Int.sub_mul, Int.mul_neg]
    omega
  have hm2 : sumI (fun f : Fin 21 =>
      ((Q (mate (lift e)) (lift f) : Int) - (Q (mate (lift e)) (mate (lift f)) : Int)) * d f) =
      4 * d e := by
    have h4 : -4 * -d e = 4 * d e := by omega
    rw [← h4, ← hminus]
    apply sumI_congr; intro f
    rw [mateOddVec_lift, mateOddVec_mate_lift, Int.sub_mul, Int.mul_neg]
    omega
  have hZB : sumI (fun f : Fin 21 => Z_B Q e f * d f) = -8 * d e := by
    have hdiff : sumI (fun f : Fin 21 => Z_B Q e f * d f) =
        sumI (fun f : Fin 21 =>
          ((Q (lift e) (lift f) : Int) - (Q (lift e) (mate (lift f)) : Int)) * d f) -
        sumI (fun f : Fin 21 =>
          ((Q (mate (lift e)) (lift f) : Int) - (Q (mate (lift e)) (mate (lift f)) : Int)) * d f) := by
      rw [← Z2QuotientSpectrum.sumI_sub]
      apply sumI_congr; intro f
      unfold Z_B
      rw [← Int.sub_mul]
      congr 1; omega
    rw [hdiff, hp2, hm2]; omega
  refine ⟨hZB, ?_⟩
  have hGd : sumI (fun f : Fin 21 => ((if e = f then (6 : Int) else 0) - Z_B Q e f) * d f) =
      sumI (fun f : Fin 21 => if f = e then 6 * d f else 0) -
      sumI (fun f : Fin 21 => Z_B Q e f * d f) := by
    rw [← Z2QuotientSpectrum.sumI_sub]
    apply sumI_congr; intro f
    rw [Int.sub_mul]
    if hef : f = e then
      rw [if_pos hef.symm, if_pos hef]
    else
      rw [if_neg (fun eq => hef eq.symm), if_neg hef, Int.zero_mul]
  rw [hGd, sumI_pick e (fun f => 6 * d f), hZB]
  omega

/-! ## Part 4b. Sharp Mate-Even All-Kneser Dual Minimum (`‖w‖² ≥ 12`) -/

def AllKneser (Q : Fin 42 → Fin 42 → Nat) : Prop :=
  ∀ o p : Fin 42, Q o p = 2 → Mq o p = 0

def MateEven (w : Fin 42 → Int) : Prop :=
  ∀ o : Fin 42, w (mate o) = w o

private theorem bm_le_one_of_ne (a b : Fin 21) (hne : a ≠ b) : bm a b ≤ 1 := by
  have hle : bm a b ≤ 2 := by
    have hmq := Mq_le_two (lift a) (lift b)
    rw [Mq_base, base_lift, base_lift] at hmq
    exact hmq
  if h2 : bm a b = 2 then exact absurd (bm_two_eq a b h2) hne
  else omega

private theorem sumFin_four_le {n : Nat} (f : Fin n → Nat) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    f a + f b + f c + f d ≤ sumFin f := by
  have hs1 := sumFin_split f (fun j => j = a)
  have h1 : sumFin (fun j => if j = a then f j else 0) = f a := sumFin_eq_single a f
  let g := fun j => if ¬ j = a then f j else 0
  have h3 := sumFin_three_le g b c d hbc hbd hcd
  have gb : g b = f b := if_pos (fun e => hab e.symm)
  have gc : g c = f c := if_pos (fun e => hac e.symm)
  have gd : g d = f d := if_pos (fun e => had e.symm)
  rw [gb, gc, gd] at h3
  dsimp only [g] at h3
  rw [h1] at hs1
  omega

/-- **Mate-Even All-Kneser Dual Minimum (PROVED, choice-free):**
    In an all-Kneser `QuotientSystem`, every nonzero mate-even eigenvector
    `w ∈ Lambda_15^*` (`w(mate o) = w(o)`) satisfies `‖w‖² ≥ 12` (and `4 ∣ ‖w‖²`). -/
theorem MsQ_mate_even_all_kneser_min_ge_12 (h : QuotientSystem Q S) {w : Fin 42 → Int}
    (hw : DualEig Q w) (hme : MateEven w) (hak : AllKneser Q) (hnz : ∃ o, w o ≠ 0) :
    12 ≤ sumI (fun k => w k * w k) := by
  have hge8 := MsQ_dual_min_ge_8 h hw hnz
  clear hnz
  -- First show 4 | ‖w‖²
  have hsum21 : sumI (fun c : Fin 21 => w (lift c)) = 0 := by
    have hz := MsQ_dual_sum_zero hw
    rw [sumI_42_bases] at hz
    have he : sumI (fun c : Fin 21 => w (lift c) + w (mate (lift c))) =
        2 * sumI (fun c : Fin 21 => w (lift c)) := by
      rw [← sumI_mul_left]
      exact sumI_congr (fun c => by rw [hme (lift c)]; omega)
    rw [he] at hz; omega
  have hsq_eq : sumI (fun k => w k * w k) = 2 * sumI (fun c : Fin 21 => w (lift c) * w (lift c)) := by
    rw [sumI_42_bases, ← sumI_mul_left]
    exact sumI_congr (fun c => by rw [hme (lift c)]; omega)
  have hmod2 : sumI (fun c : Fin 21 => w (lift c) * w (lift c)) % 2 = 0 := by
    have hd := list_sum_mod2_eq (List.finRange 21) (fun c => w (lift c))
    unfold sumI at hsum21 ⊢
    omega
  if hge12 : 12 ≤ sumI (fun k => w k * w k) then exact hge12
  else
    exfalso
    have hN8 : sumI (fun k => w k * w k) = 8 := by omega
    have hN21 : sumI (fun c : Fin 21 => w (lift c) * w (lift c)) = 4 := by omega
    -- Bound coordinates: 14 * w(o)^2 ≤ 5 * 8 = 40 => w(o) ∈ {-1, 0, 1}
    have hunit : ∀ o, w o = -1 ∨ w o = 0 ∨ w o = 1 := by
      intro o
      have hcb := MsQ_dual_coord_bound h hw o
      rw [hN8] at hcb
      if h0 : w o = 0 then exact Or.inr (Or.inl h0)
      else if h1 : w o = 1 then exact Or.inr (Or.inr h1)
      else if hm1 : w o = -1 then exact Or.inl hm1
      else
        exfalso
        have hge2 : 2 ≤ (w o).natAbs := by omega
        have hsq : 4 ≤ (w o).natAbs * (w o).natAbs := Nat.mul_le_mul hge2 hge2
        have hcast : (4 : Int) ≤ (((w o).natAbs * (w o).natAbs : Nat) : Int) := Int.ofNat_le.mpr hsq
        rw [Int.natAbs_mul_self] at hcast
        omega
    let cPos : Fin 21 → Nat := fun c => if w (lift c) = 1 then 1 else 0
    let cNeg : Fin 21 → Nat := fun c => if w (lift c) = -1 then 1 else 0
    have hcpn : sumFin cPos = 2 ∧ sumFin cNeg = 2 := by
      have hs1 : sumI (fun c : Fin 21 => w (lift c)) = (sumFin cPos : Int) - (sumFin cNeg : Int) := by
        rw [← Z2Quotient.sumI_sub]
        apply sumI_congr; intro c
        dsimp only [cPos, cNeg]
        rcases hunit (lift c) with h1 | h1 | h1 <;> rw [h1] <;> decide
      have hs2 : sumI (fun c : Fin 21 => w (lift c) * w (lift c)) =
          (sumFin cPos : Int) + (sumFin cNeg : Int) := by
        rw [← sumI_coe, ← sumI_coe, ← sumI_add]
        apply sumI_congr; intro c
        dsimp only [cPos, cNeg]
        rcases hunit (lift c) with h1 | h1 | h1 <;> rw [h1] <;> decide
      have hp_int : (sumFin cPos : Int) = 2 := by omega
      have hn_int : (sumFin cNeg : Int) = 2 := by omega
      exact ⟨Int.ofNat.inj hp_int, Int.ofNat.inj hn_int⟩
    -- Find e1 ≠ e2 with cPos = 1 and f1 ≠ f2 with cNeg = 1
    have hp1 : 0 < sumFin (fun c => if decide (w (lift c) = 1) = true then 1 else 0) := by
      have heq : sumFin (fun c => if decide (w (lift c) = 1) = true then 1 else 0) = sumFin cPos := by
        apply sumFin_congr; intro c
        if hc : w (lift c) = 1 then rw [if_pos (decide_eq_true hc)]; exact (if_pos hc).symm
        else rw [if_neg (fun e => hc (of_decide_eq_true e))]; exact (if_neg hc).symm
      rw [heq, hcpn.1]; decide
    obtain ⟨e1, he1b⟩ := find_some_of_sumFin_pos (fun c => decide (w (lift c) = 1)) hp1
    have he1 : w (lift e1) = 1 := of_decide_eq_true he1b
    have hp2 : 0 < sumFin (fun c => if (decide (w (lift c) = 1) && decide (c ≠ e1)) = true then 1 else 0) := by
      have hs := sumFin_split cPos (fun c => c = e1)
      have h1 : sumFin (fun c => if c = e1 then cPos c else 0) = 1 := by
        rw [sumFin_eq_single e1 cPos]; exact if_pos he1
      have h2 : sumFin (fun c => if ¬ c = e1 then cPos c else 0) =
          sumFin (fun c => if (decide (w (lift c) = 1) && decide (c ≠ e1)) = true then 1 else 0) := by
        apply sumFin_congr; intro c
        if hc1 : c = e1 then
          rw [if_neg (fun hn => hn hc1), if_neg (by
            intro hb; rw [Bool.and_eq_true_iff] at hb; exact of_decide_eq_true hb.2 hc1)]
        else
          rw [if_pos hc1]
          if hwg : w (lift c) = 1 then
            have ht : (decide (w (lift c) = 1) && decide (c ≠ e1)) = true := by
              rw [Bool.and_eq_true_iff]; exact ⟨decide_eq_true hwg, decide_eq_true hc1⟩
            rw [if_pos ht]; exact if_pos hwg
          else
            have hf : ¬ (decide (w (lift c) = 1) && decide (c ≠ e1)) = true := by
              intro hb; rw [Bool.and_eq_true_iff] at hb; exact hwg (of_decide_eq_true hb.1)
            rw [if_neg hf]; exact if_neg hwg
      rw [h1, h2, hcpn.1] at hs; omega
    obtain ⟨e2, he2b⟩ := find_some_of_sumFin_pos (fun c => decide (w (lift c) = 1) && decide (c ≠ e1)) hp2
    have he2a := Bool.and_eq_true_iff.mp he2b
    have he2 : w (lift e2) = 1 := of_decide_eq_true he2a.1
    have he21 : e2 ≠ e1 := of_decide_eq_true he2a.2
    have hn1 : 0 < sumFin (fun c => if decide (w (lift c) = -1) = true then 1 else 0) := by
      have heq : sumFin (fun c => if decide (w (lift c) = -1) = true then 1 else 0) = sumFin cNeg := by
        apply sumFin_congr; intro c
        if hc : w (lift c) = -1 then rw [if_pos (decide_eq_true hc)]; exact (if_pos hc).symm
        else rw [if_neg (fun e => hc (of_decide_eq_true e))]; exact (if_neg hc).symm
      rw [heq, hcpn.2]; decide
    obtain ⟨f1, hf1b⟩ := find_some_of_sumFin_pos (fun c => decide (w (lift c) = -1)) hn1
    have hf1 : w (lift f1) = -1 := of_decide_eq_true hf1b
    have hn2 : 0 < sumFin (fun c => if (decide (w (lift c) = -1) && decide (c ≠ f1)) = true then 1 else 0) := by
      have hs := sumFin_split cNeg (fun c => c = f1)
      have h1 : sumFin (fun c => if c = f1 then cNeg c else 0) = 1 := by
        rw [sumFin_eq_single f1 cNeg]; exact if_pos hf1
      have h2 : sumFin (fun c => if ¬ c = f1 then cNeg c else 0) =
          sumFin (fun c => if (decide (w (lift c) = -1) && decide (c ≠ f1)) = true then 1 else 0) := by
        apply sumFin_congr; intro c
        if hc1 : c = f1 then
          rw [if_neg (fun hn => hn hc1), if_neg (by
            intro hb; rw [Bool.and_eq_true_iff] at hb; exact of_decide_eq_true hb.2 hc1)]
        else
          rw [if_pos hc1]
          if hwg : w (lift c) = -1 then
            have ht : (decide (w (lift c) = -1) && decide (c ≠ f1)) = true := by
              rw [Bool.and_eq_true_iff]; exact ⟨decide_eq_true hwg, decide_eq_true hc1⟩
            rw [if_pos ht]; exact if_pos hwg
          else
            have hf : ¬ (decide (w (lift c) = -1) && decide (c ≠ f1)) = true := by
              intro hb; rw [Bool.and_eq_true_iff] at hb; exact hwg (of_decide_eq_true hb.1)
            rw [if_neg hf]; exact if_neg hwg
      rw [h1, h2, hcpn.2] at hs; omega
    obtain ⟨f2, hf2b⟩ := find_some_of_sumFin_pos (fun c => decide (w (lift c) = -1) && decide (c ≠ f1)) hn2
    have hf2a := Bool.and_eq_true_iff.mp hf2b
    have hf2 : w (lift f2) = -1 := of_decide_eq_true hf2a.1
    have hf21 : f2 ≠ f1 := of_decide_eq_true hf2a.2
    -- Every other base c has w (lift c) = 0
    have hpos_only : ∀ c : Fin 21, w (lift c) = 1 → c = e1 ∨ c = e2 := by
      intro c hc
      if h1 : c = e1 then exact Or.inl h1
      else if h2 : c = e2 then exact Or.inr h2
      else
        exfalso
        have h3 := sumFin_three_le cPos c e1 e2 h1 h2 (Ne.symm he21)
        have hc1 : cPos c = 1 := if_pos hc
        have he1c : cPos e1 = 1 := if_pos he1
        have he2c : cPos e2 = 1 := if_pos he2
        rw [hc1, he1c, he2c, hcpn.1] at h3; omega
    have hneg_only : ∀ c : Fin 21, w (lift c) = -1 → c = f1 ∨ c = f2 := by
      intro c hc
      if h1 : c = f1 then exact Or.inl h1
      else if h2 : c = f2 then exact Or.inr h2
      else
        exfalso
        have h3 := sumFin_three_le cNeg c f1 f2 h1 h2 (Ne.symm hf21)
        have hc1 : cNeg c = 1 := if_pos hc
        have hf1c : cNeg f1 = 1 := if_pos hf1
        have hf2c : cNeg f2 = 1 := if_pos hf2
        rw [hc1, hf1c, hf2c, hcpn.2] at h3; omega
    -- From E w = 0: for every v : Fin 7, bE v e1 + bE v e2 = bE v f1 + bE v f2
    have hline_eq : ∀ v : Fin 7, bE v e1 + bE v e2 = bE v f1 + bE v f2 := by
      intro v
      have hv := hw.1 v
      rw [sumI_42_bases] at hv
      have h21 : sumI (fun c : Fin 21 =>
          (E v (lift c) : Int) * w (lift c) + (E v (mate (lift c)) : Int) * w (mate (lift c))) =
          2 * sumI (fun c : Fin 21 => (bE v c : Int) * w (lift c)) := by
        rw [← sumI_mul_left]
        apply sumI_congr; intro c
        rw [E_mate, hme (lift c), E_base, base_lift]; omega
      rw [h21] at hv
      have hz21 : sumI (fun c : Fin 21 => (bE v c : Int) * w (lift c)) = 0 := by omega
      have hcollapse : sumI (fun c : Fin 21 => (bE v c : Int) * w (lift c)) =
          ((bE v e1 : Int) + (bE v e2 : Int)) - ((bE v f1 : Int) + (bE v f2 : Int)) := by
        have hpt : ∀ c : Fin 21, (bE v c : Int) * w (lift c) =
            ((if c = e1 then (bE v c : Int) else 0) + (if c = e2 then (bE v c : Int) else 0)) -
            ((if c = f1 then (bE v c : Int) else 0) + (if c = f2 then (bE v c : Int) else 0)) := by
          intro c
          rcases hunit (lift c) with hneg | h0 | hpos
          · have hcf := hneg_only c hneg
            have hne1 : c ≠ e1 := fun eq => by rw [eq, he1] at hneg; exact absurd hneg (by decide)
            have hne2 : c ≠ e2 := fun eq => by rw [eq, he2] at hneg; exact absurd hneg (by decide)
            rw [hneg, if_neg hne1, if_neg hne2]
            rcases hcf with rfl | rfl
            · rw [if_pos rfl, if_neg (Ne.symm hf21)]; omega
            · rw [if_neg hf21, if_pos rfl]; omega
          · have hne1 : c ≠ e1 := fun eq => by rw [eq, he1] at h0; exact absurd h0 (by decide)
            have hne2 : c ≠ e2 := fun eq => by rw [eq, he2] at h0; exact absurd h0 (by decide)
            have hnf1 : c ≠ f1 := fun eq => by rw [eq, hf1] at h0; exact absurd h0 (by decide)
            have hnf2 : c ≠ f2 := fun eq => by rw [eq, hf2] at h0; exact absurd h0 (by decide)
            rw [h0, if_neg hne1, if_neg hne2, if_neg hnf1, if_neg hnf2]; omega
          · have hce := hpos_only c hpos
            have hnf1 : c ≠ f1 := fun eq => by rw [eq, hf1] at hpos; exact absurd hpos (by decide)
            have hnf2 : c ≠ f2 := fun eq => by rw [eq, hf2] at hpos; exact absurd hpos (by decide)
            rw [hpos, if_neg hnf1, if_neg hnf2]
            rcases hce with rfl | rfl
            · rw [if_pos rfl, if_neg (Ne.symm he21)]; omega
            · rw [if_neg he21, if_pos rfl]; omega
        rw [sumI_congr hpt, Z2QuotientSpectrum.sumI_sub, sumI_add, sumI_add,
            sumI_pick e1 (fun c => (bE v c : Int)), sumI_pick e2 (fun c => (bE v c : Int)),
            sumI_pick f1 (fun c => (bE v c : Int)), sumI_pick f2 (fun c => (bE v c : Int))]
      rw [hcollapse] at hz21
      have h_int : ((bE v e1 + bE v e2 : Nat) : Int) = ((bE v f1 + bE v f2 : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_add]; omega
      exact Int.ofNat.inj h_int
    -- Deduce bm e1 f1 = 1 and bm e1 f2 = 1!
    have hbm_sum : bm e1 f1 + bm e1 f2 = 2 + bm e1 e2 := by
      unfold bm
      rw [← sumFin_add, ← bm_diag e1]
      unfold bm
      rw [← sumFin_add]
      apply sumFin_congr; intro v
      rw [← Nat.mul_add, ← Nat.mul_add, hline_eq v]
    have he1f1 : e1 ≠ f1 := fun eq => by rw [eq, hf1] at he1; exact absurd he1 (by decide)
    have he1f2 : e1 ≠ f2 := fun eq => by rw [eq, hf2] at he1; exact absurd he1 (by decide)
    have hbm1 : bm e1 f1 = 1 := by
      have h1 := bm_le_one_of_ne e1 f1 he1f1
      have h2 := bm_le_one_of_ne e1 f2 he1f2
      omega
    have hbm2 : bm e1 f2 = 1 := by
      have h1 := bm_le_one_of_ne e1 f1 he1f1
      have h2 := bm_le_one_of_ne e1 f2 he1f2
      omega
    -- Under AllKneser, Q a b ≤ 1 for a ∈ {lift e1, mate (lift e1)} and b ∈ {lift f1, mate (lift f1), lift f2, mate (lift f2)}
    have hQ_le1 : ∀ a b : Fin 42, base a = e1 → (base b = f1 ∨ base b = f2) → Q a b ≤ 1 := by
      intro a b ha hb
      have hqle := Q_le h a b
      if h2 : Q a b = 2 then
        exfalso
        have hmq0 := hak a b h2
        rw [Mq_base, ha] at hmq0
        rcases hb with hbf | hbf <;> rw [hbf] at hmq0 <;> omega
      else omega
    -- For any a with base a = e1, row equation forces Q a b = 1 for all 4 orbits b over f1, f2!
    let b1 := lift f1
    let b2 := mate (lift f1)
    let b3 := lift f2
    let b4 := mate (lift f2)
    have hQ_eq1 : ∀ a : Fin 42, base a = e1 →
        Q a b1 = 1 ∧ Q a b2 = 1 ∧ Q a b3 = 1 ∧ Q a b4 = 1 := by
      intro a ha
      have hwa : w a = 1 := by
        rcases lift_base a with e | e
        · rw [← e, ha]; exact he1
        · rw [← mate_mate a, ← e, hme, ha]; exact he1
      have hqa := hw.2 a
      rw [hwa, sumI_42_bases] at hqa
      have hsplit : sumI (fun c : Fin 21 =>
          (Q a (lift c) : Int) * w (lift c) + (Q a (mate (lift c)) : Int) * w (mate (lift c))) =
          ((Q a (lift e1) : Int) + Q a (mate (lift e1)) + Q a (lift e2) + Q a (mate (lift e2))) -
          ((Q a b1 : Int) + Q a b2 + Q a b3 + Q a b4) := by
        have hpt : ∀ c : Fin 21,
            (Q a (lift c) : Int) * w (lift c) + (Q a (mate (lift c)) : Int) * w (mate (lift c)) =
            ((if c = e1 then (Q a (lift c) : Int) + Q a (mate (lift c)) else 0) +
             (if c = e2 then (Q a (lift c) : Int) + Q a (mate (lift c)) else 0)) -
            ((if c = f1 then (Q a (lift c) : Int) + Q a (mate (lift c)) else 0) +
             (if c = f2 then (Q a (lift c) : Int) + Q a (mate (lift c)) else 0)) := by
          intro c
          rw [hme (lift c)]
          rcases hunit (lift c) with hneg | h0 | hpos
          · have hcf := hneg_only c hneg
            have hne1 : c ≠ e1 := fun eq => by rw [eq, he1] at hneg; exact absurd hneg (by decide)
            have hne2 : c ≠ e2 := fun eq => by rw [eq, he2] at hneg; exact absurd hneg (by decide)
            rw [hneg, if_neg hne1, if_neg hne2]
            rcases hcf with rfl | rfl
            · rw [if_pos rfl, if_neg (Ne.symm hf21)]; omega
            · rw [if_neg hf21, if_pos rfl]; omega
          · have hne1 : c ≠ e1 := fun eq => by rw [eq, he1] at h0; exact absurd h0 (by decide)
            have hne2 : c ≠ e2 := fun eq => by rw [eq, he2] at h0; exact absurd h0 (by decide)
            have hnf1 : c ≠ f1 := fun eq => by rw [eq, hf1] at h0; exact absurd h0 (by decide)
            have hnf2 : c ≠ f2 := fun eq => by rw [eq, hf2] at h0; exact absurd h0 (by decide)
            rw [h0, if_neg hne1, if_neg hne2, if_neg hnf1, if_neg hnf2]; omega
          · have hce := hpos_only c hpos
            have hnf1 : c ≠ f1 := fun eq => by rw [eq, hf1] at hpos; exact absurd hpos (by decide)
            have hnf2 : c ≠ f2 := fun eq => by rw [eq, hf2] at hpos; exact absurd hpos (by decide)
            rw [hpos, if_neg hnf1, if_neg hnf2]
            rcases hce with rfl | rfl
            · rw [if_pos rfl, if_neg (Ne.symm he21)]; omega
            · rw [if_neg he21, if_pos rfl]; omega
        rw [sumI_congr hpt, Z2QuotientSpectrum.sumI_sub, sumI_add, sumI_add,
            sumI_pick e1 (fun c => (Q a (lift c) : Int) + Q a (mate (lift c))),
            sumI_pick e2 (fun c => (Q a (lift c) : Int) + Q a (mate (lift c))),
            sumI_pick f1 (fun c => (Q a (lift c) : Int) + Q a (mate (lift c))),
            sumI_pick f2 (fun c => (Q a (lift c) : Int) + Q a (mate (lift c)))]
        dsimp only [b1, b2, b3, b4]
        omega
      rw [hsplit] at hqa
      have hb1l : (Q a b1 : Int) ≤ 1 := Int.ofNat_le.mpr (hQ_le1 a b1 ha (Or.inl (base_lift f1)))
      have hb2l : (Q a b2 : Int) ≤ 1 := Int.ofNat_le.mpr (hQ_le1 a b2 ha (Or.inl (by rw [base_mate, base_lift])))
      have hb3l : (Q a b3 : Int) ≤ 1 := Int.ofNat_le.mpr (hQ_le1 a b3 ha (Or.inr (base_lift f2)))
      have hb4l : (Q a b4 : Int) ≤ 1 := Int.ofNat_le.mpr (hQ_le1 a b4 ha (Or.inr (by rw [base_mate, base_lift])))
      have hq1 : (Q a b1 : Int) = (1 : Nat) := by omega
      have hq2 : (Q a b2 : Int) = (1 : Nat) := by omega
      have hq3 : (Q a b3 : Int) = (1 : Nat) := by omega
      have hq4 : (Q a b4 : Int) = (1 : Nat) := by omega
      exact ⟨Int.ofNat.inj hq1, Int.ofNat.inj hq2, Int.ofNat.inj hq3, Int.ofNat.inj hq4⟩
    -- Now (Q^2)_{lift e1, mate (lift e1)} ≥ 4, plus Mq = 2 gives 6 ≤ 4, contradiction!
    have h1 := hQ_eq1 (lift e1) (base_lift e1)
    have h2 := hQ_eq1 (mate (lift e1)) (by rw [base_mate, base_lift])
    have hb12 : b1 ≠ b2 := (mate_ne (lift f1)).symm
    have hb34 : b3 ≠ b4 := (mate_ne (lift f2)).symm
    have hb13 : b1 ≠ b3 := fun eq => hf21 (lift_inj f1 f2 eq).symm
    have hb14 : b1 ≠ b4 := fun eq => by
      have := congrArg base eq; rw [base_lift, base_mate, base_lift] at this; exact hf21 this.symm
    have hb23 : b2 ≠ b3 := fun eq => by
      have := congrArg base eq; rw [base_mate, base_lift, base_lift] at this; exact hf21 this.symm
    have hb24 : b2 ≠ b4 := fun eq => by
      have := congrArg base eq; rw [base_mate, base_lift, base_mate, base_lift] at this; exact hf21 this.symm
    have h4le := sumFin_four_le (fun u => Q (lift e1) u * Q u (mate (lift e1))) b1 b2 b3 b4
      hb12 hb13 hb14 hb23 hb24 hb34
    rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
        Q_symm h b1 (mate (lift e1)), Q_symm h b2 (mate (lift e1)),
        Q_symm h b3 (mate (lift e1)), Q_symm h b4 (mate (lift e1)),
        h2.1, h2.2.1, h2.2.2.1, h2.2.2.2] at h4le
    have hU := U_at h (lift e1) (mate (lift e1))
    rw [if_neg (Ne.symm (mate_ne (lift e1))), Mq_self_mate (lift e1)] at hU
    omega

/-! ## Part 5. Mod-2 independence of `Q` and explicit invertible 7×7 principal minor -/

theorem MsQ_mod2_indep_Q (Q : Fin 42 → Fin 42 → Nat) (o o' : Fin 42) :
    (MsQ Q o o' - (1 - (Mq o o' : Int))) % 2 = 0 := by
  rw [MsQ_entry]
  if hoo : o = o' then rw [if_pos hoo]; omega
  else rw [if_neg hoo]; omega

/-- Explicit 7×7 principal minor on lifted bases `0..6` (the 6 star edges `{0,1}..{0,6}`
    plus triangle edge `{1,2}`): `(1 - Mq)|_{I_7}` is invertible over `F_2`. -/
def I7 : Fin 7 → Fin 42 := fun i => lift ⟨i.val, by have := i.isLt; omega⟩

def inv7Tab : List (List Nat) :=
  [[1, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 1, 1, 1],
   [0, 0, 1, 0, 1, 1, 1],
   [0, 0, 1, 1, 0, 1, 1],
   [0, 0, 1, 1, 1, 0, 1],
   [0, 0, 1, 1, 1, 1, 1]]

def inv7 (i j : Fin 7) : Nat := (inv7Tab.getD i.val []).getD j.val 0

def mod2MinorCheck (i j : Fin 7) : Bool :=
  (sumFin (fun k : Fin 7 => ((1 + Mq (I7 i) (I7 k)) % 2) * inv7 k j) % 2) ==
    (if i == j then 1 else 0)

theorem mod2_minor7_inv :
    (List.finRange 7).all (fun i => (List.finRange 7).all (mod2MinorCheck i)) = true := by
  decide +kernel

end Z2EvenFrame
end Matrix99

#print axioms Matrix99.Z2EvenFrame.MsQ_entry
#print axioms Matrix99.Z2EvenFrame.MsQ_diag
#print axioms Matrix99.Z2EvenFrame.MsQ_mate
#print axioms Matrix99.Z2EvenFrame.MsQ_mate_sum_norm_sq
#print axioms Matrix99.Z2EvenFrame.MsQ_k_collapse
#print axioms Matrix99.Z2EvenFrame.MsQ_r00_no_antipodal
#print axioms Matrix99.Z2EvenFrame.MsQ_partner_sum_norm_sq
#print axioms Matrix99.Z2EvenFrame.MsQ_line_sum_zero
#print axioms Matrix99.Z2EvenFrame.MsQ_dual_sum_zero
#print axioms Matrix99.Z2EvenFrame.MsQ_dual_eig
#print axioms Matrix99.Z2EvenFrame.MsQ_dual_norm_even
#print axioms Matrix99.Z2EvenFrame.MsQ_dual_coord_bound
#print axioms Matrix99.Z2EvenFrame.MsQ_dual_min_ge_8
#print axioms Matrix99.Z2EvenFrame.sumI_42_bases
#print axioms Matrix99.Z2EvenFrame.mate_odd_ZB_Gd
#print axioms Matrix99.Z2EvenFrame.MsQ_mate_even_all_kneser_min_ge_12
#print axioms Matrix99.Z2EvenFrame.MsQ_mod2_indep_Q
#print axioms Matrix99.Z2EvenFrame.mod2_minor7_inv
