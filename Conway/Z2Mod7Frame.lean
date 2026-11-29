/-
  Conway/Z2Mod7Frame.lean

  Promoted from Batch 5 Direction 19
  (`scratch/r00_batch5_20261129/dir19_f7_code_even_q/Draft.lean`).

  Choice-free arithmetic on `Matrix99.Z2Quotient.QuotientSystem Q S`:
  the identity `M_sS = S(S - 3I)`, the mod-7 Schur congruence of the
  49×49 frame `U (3I - C) Uᵀ`, symmetric bordering modulo `p`, the
  mate-sum of `M_sQ`, the mod-49 identity for `T_Q = Q - 3I` on `W_35`,
  the coupling `S ∘ S = 2Q - Q ∘ Q`, and `126 - ∑ S ≡ 2 (mod 8)`.

  All 65 theorems are PROVED (choice-free). Every `#print axioms` line is
  a subset of `[propext, Quot.sound]` (some theorems use no axioms).
  There is no `sorry` and no project axiom. These identities do not refute
  `r00` or `hZ2`; both stay PENDING.
-/
import Conway.Z2CD08
import Conway.Z2QuotientMod7
import Conway.Z2MateBase

namespace Matrix99
namespace Z2Mod7Frame

open Z2Quotient
open Z2QuotientSpectrum
open Z2CD08
open Z2TwinQuotient
open Z2MateBase
open Z2QuotientMate

/-! ## Arithmetic helpers (choice-free, no `omega` on an `↔`) -/

theorem nat_consec_even (n : Nat) : ∃ t : Nat, n * (n + 1) = 2 * t := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
    exact ⟨q * (n + 1), by rw [hq, Nat.mul_assoc]⟩
  · generalize hq : n / 2 = q
    have hdiv : 2 * q + n % 2 = n := by
      rw [← hq]
      exact Nat.div_add_mod n 2
    rw [h1] at hdiv
    have hn : n = 2 * q + 1 := hdiv.symm
    have hnp : n + 1 = 2 * (q + 1) := by
      calc n + 1 = (2 * q + 1) + 1 := by rw [hn]
        _ = 2 * q + 2 := by rw [Nat.add_assoc]
        _ = 2 * q + 2 * 1 := by rw [Nat.mul_one]
        _ = 2 * (q + 1) := (Nat.mul_add 2 q 1).symm
    exact ⟨n * (q + 1), by rw [hnp]; exact Nat.mul_left_comm n 2 (q + 1)⟩

theorem int_two_dvd_mul_pred (k : Int) : ∃ t : Int, k * (k - 1) = 2 * t := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact ⟨0, by decide⟩
    | succ n =>
      obtain ⟨t, ht⟩ := nat_consec_even n
      refine ⟨(t : Int), ?_⟩
      have hsub : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by
        rw [Int.natCast_add]
        change (n : Int) + 1 - 1 = (n : Int)
        exact Int.add_sub_cancel _ _
      show ((n + 1 : Nat) : Int) * (((n + 1 : Nat) : Int) - 1) = 2 * (t : Int)
      rw [hsub, ← Int.natCast_mul, Nat.mul_comm, ht, Int.natCast_mul]
      rfl
  | negSucc n =>
    obtain ⟨t, ht⟩ := nat_consec_even (n + 1)
    refine ⟨(t : Int), ?_⟩
    have h1 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    have h2 : -((n + 1 : Nat) : Int) - 1 = -((n + 2 : Nat) : Int) := by
      rw [Int.sub_eq_add_neg, ← Int.neg_add, Int.natCast_add]
      rfl
    rw [h1, h2, Int.neg_mul_neg, ← Int.natCast_mul, ht, Int.natCast_mul]
    rfl

theorem two_mul_two (k : Int) : (2 : Int) * 2 * (k * k) = 4 * (k * k) := by
  rw [show (2 : Int) * 2 = 4 by decide]

theorem expand_even_square (k t : Int) (ht : k * (k - 1) = 2 * t) :
    (2 * k) * (2 * k) - 2 * (2 * k) = 8 * t := by
  have h4 : (2 * k) * (2 * k) = 4 * (k * k) := by
    calc (2 * k) * (2 * k) = 2 * (k * (2 * k)) := Int.mul_assoc 2 k (2 * k)
      _ = 2 * (2 * (k * k)) := by rw [Int.mul_left_comm k 2 k]
      _ = (2 * 2) * (k * k) := (Int.mul_assoc 2 2 (k * k)).symm
      _ = 4 * (k * k) := by rw [show (2 : Int) * 2 = 4 by decide]
  have h2 : 2 * (2 * k) = 4 * k := by
    rw [← Int.mul_assoc, show (2 : Int) * 2 = 4 by decide]
  have hsub : k * k - k = k * (k - 1) := by
    have hmul := (Int.mul_sub k k (1 : Int)).symm
    rw [Int.mul_one] at hmul
    exact hmul
  have hkk : 4 * (k * k) - 4 * k = 4 * (k * (k - 1)) := by
    rw [(Int.mul_sub 4 (k * k) k).symm, hsub]
  rw [h4, h2, hkk, ht, ← Int.mul_assoc, show (4 : Int) * 2 = 8 by decide]

theorem eight_dvd_even_sq (s : Int) (hs : (2 : Int) ∣ s) :
    (8 : Int) ∣ s * s - 2 * s := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨t, ht⟩ := int_two_dvd_mul_pred k
  refine ⟨t, ?_⟩
  rw [hk]
  exact expand_even_square k t ht

theorem mul_two_seven (x y : Int) : (2 : Int) * x * (7 * y) = 14 * (x * y) := by
  rw [Int.mul_assoc, Int.mul_left_comm x 7 y, ← Int.mul_assoc]
  have h : (2 : Int) * 7 = 14 := by decide
  rw [h]

theorem mul_neg_two (x y : Int) : (-x) * (2 * y) = -2 * (x * y) := by
  rw [Int.neg_mul, Int.mul_left_comm x 2 y, ← Int.neg_mul]

theorem sum2 (f : Fin 2 → Int) : sumI f = f 0 + (f 1 + 0) := rfl

theorem fin2_eq (a : Fin 2) : a = 0 ∨ a = 1 := by
  match a with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

theorem one_ne_zero_fin2 : (1 : Fin 2) ≠ 0 := by decide

theorem fin1_zero (a : Fin 1) : a = 0 := by
  apply Fin.ext
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)

theorem sumI_last {n : Nat} (f : Fin (n + 1) → Int) :
    sumI f = sumI (fun j : Fin n => f j.castSucc) + f (Fin.last n) := by
  unfold sumI
  rw [List.finRange_succ_last, List.map_append, List.sum_append_int, List.map_map,
    List.map_singleton, List.sum_cons, List.sum_nil, Int.add_zero]
  rfl

theorem sumI_indicator {n : Nat} (i : Fin n) (z : Int) :
    sumI (fun a => if a = i then z else 0) = z :=
  sumI_single i z

theorem gram_basis {n : Nat} (B : Fin (n + 1) → Fin (n + 1) → Int) (i j : Fin (n + 1)) :
    sumI (fun a => sumI (fun b =>
      (if a = i then (1 : Int) else 0) * B a b * (if b = j then 1 else 0))) = B i j := by
  have hinner : ∀ a, sumI (fun b =>
      (if a = i then (1 : Int) else 0) * B a b * (if b = j then 1 else 0)) =
      (if a = i then (1 : Int) else 0) * B a j := by
    intro a
    have hc : ∀ b, (if a = i then (1 : Int) else 0) * B a b * (if b = j then 1 else 0) =
        if b = j then (if a = i then (1 : Int) else 0) * B a j else 0 := by
      intro b
      if hb : b = j then
        rw [hb, if_pos rfl, if_pos rfl, Int.mul_one]
      else
        rw [if_neg hb, if_neg hb, Int.mul_zero]
    rw [sumI_congr hc, sumI_indicator]
  rw [sumI_congr hinner]
  have hc : ∀ a, (if a = i then (1 : Int) else 0) * B a j =
      if a = i then B i j else 0 := by
    intro a
    if ha : a = i then
      rw [if_pos ha, if_pos ha, ha, Int.one_mul]
    else
      rw [if_neg ha, if_neg ha, Int.zero_mul]
  rw [sumI_congr hc, sumI_indicator]

theorem dvd_self_sub (p z : Int) : p ∣ z - z := by
  rw [Int.sub_self]
  exact ⟨0, (Int.mul_zero p).symm⟩

/-! ## 1. `M_sS = S (S - 3I)` -/

theorem MsS_entry (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    MsS S o o' = 12 * dl o o' - Gm o o' - 4 * S o o' := by
  unfold MsS lc
  rw [sum3]
  change 12 * dl o o' + (-1 * Gm o o' + (-4 * S o o' + 0)) = _
  omega

/-- `M_sS(o,o') = Σ_w S(o,w) (S - 3I)(w,o')`. -/
theorem MsS_eq_S_mul_Sm {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    MsS S o o' = sumI (fun w => S o w * Z2QuotientMod7.Sm S w o') := by
  rw [MsS_entry]
  have hSm : ∀ w, Z2QuotientMod7.Sm S w o' = S w o' + (-3) * dl w o' := by
    intro w
    unfold Z2QuotientMod7.Sm Z2QuotientMod7.shift Z2QuotientMod7.δ
    rfl
  have hprod : ∀ w, S o w * Z2QuotientMod7.Sm S w o' =
      S o w * S w o' + (-3) * (S o w * dl w o') := by
    intro w
    rw [hSm, Int.mul_add, Int.mul_left_comm (S o w) (-3) (dl w o')]
  rw [sumI_congr hprod, sumI_add, sumI_mul_left, mul_dl]
  have hss := p_SS h o o'
  rw [hss]
  omega

/-! ## 2. Block form of `U · Mp · Uᵀ` -/

abbrev Ix := Fin 7 ⊕ Fin 42

def sumIx (f : Ix → Int) : Int :=
  sumI (fun i : Fin 7 => f (.inl i)) + sumI (fun o : Fin 42 => f (.inr o))

def Mp_block (S : Fin 42 → Fin 42 → Int) : Ix → Ix → Int
  | .inl i, .inl j => if i = j then 4 else 0
  | .inl i, .inr o => -g i o
  | .inr o, .inl i => -g i o
  | .inr o, .inr o' => 3 * dl o o' - S o o'

def Ublk : Ix → Ix → Int
  | .inl i, .inl j => if i = j then 1 else 0
  | .inl _, .inr _ => 0
  | .inr o, .inl i => 2 * g i o
  | .inr o, .inr o' => dl o o'

def Utr : Ix → Ix → Int
  | .inl i, .inl j => if i = j then 1 else 0
  | .inl i, .inr o => 2 * g i o
  | .inr _, .inl _ => 0
  | .inr o, .inr o' => dl o o'

def mulIx (A B : Ix → Ix → Int) (x y : Ix) : Int :=
  sumIx (fun z => A x z * B z y)

def Pblk (S : Fin 42 → Fin 42 → Int) : Ix → Ix → Int :=
  mulIx (Mp_block S) Utr

theorem sum_if7 (i : Fin 7) (z : Int) :
    sumI (fun j : Fin 7 => if j = i then z else 0) = z :=
  sumI_single i z

theorem Pblk_inl_inl (S : Fin 42 → Fin 42 → Int) (i j : Fin 7) :
    Pblk S (.inl i) (.inl j) = if i = j then 4 else 0 := by
  unfold Pblk mulIx sumIx
  have hL : sumI (fun k : Fin 7 => Mp_block S (.inl i) (.inl k) * Utr (.inl k) (.inl j)) =
      if i = j then 4 else 0 := by
    have hc : ∀ k, Mp_block S (.inl i) (.inl k) * Utr (.inl k) (.inl j) =
        if k = i then (if i = j then 4 else 0) else 0 := by
      intro k
      have hM : Mp_block S (.inl i) (.inl k) = if i = k then 4 else 0 := rfl
      have hU : Utr (.inl k) (.inl j) = if k = j then 1 else 0 := rfl
      rw [hM, hU]
      if hk : k = i then
        rw [hk]
        rw [if_pos rfl]
        if hij : i = j then
          rw [hij]
          rw [if_pos rfl, if_pos rfl, Int.mul_one, if_pos rfl]
        else
          rw [if_neg hij, if_neg hij, Int.mul_zero, if_pos rfl]
      else
        rw [if_neg (Ne.symm hk), Int.zero_mul, if_neg hk]
    rw [sumI_congr hc, sum_if7]
  have hR : sumI (fun w : Fin 42 => Mp_block S (.inl i) (.inr w) * Utr (.inr w) (.inl j)) = 0 := by
    have hc : ∀ w, Mp_block S (.inl i) (.inr w) * Utr (.inr w) (.inl j) = 0 := by
      intro w
      have hU : Utr (.inr w) (.inl j) = 0 := rfl
      rw [hU, Int.mul_zero]
    rw [sumI_congr hc, sumI_zero]
  rw [hL, hR, Int.add_zero]

theorem Pblk_inl_inr (S : Fin 42 → Fin 42 → Int) (i : Fin 7) (o : Fin 42) :
    Pblk S (.inl i) (.inr o) = 7 * g i o := by
  unfold Pblk mulIx sumIx
  have hL : sumI (fun k : Fin 7 => Mp_block S (.inl i) (.inl k) * Utr (.inl k) (.inr o)) =
      8 * g i o := by
    have hc : ∀ k, Mp_block S (.inl i) (.inl k) * Utr (.inl k) (.inr o) =
        if k = i then 8 * g i o else 0 := by
      intro k
      have hM : Mp_block S (.inl i) (.inl k) = if i = k then 4 else 0 := rfl
      have hU : Utr (.inl k) (.inr o) = 2 * g k o := rfl
      rw [hM, hU]
      if hk : k = i then
        rw [hk]
        rw [if_pos rfl, ← Int.mul_assoc, show (4 : Int) * 2 = 8 by decide, if_pos rfl]
      else
        rw [if_neg (Ne.symm hk), Int.zero_mul, if_neg hk]
    rw [sumI_congr hc, sum_if7]
  have hR : sumI (fun w : Fin 42 => Mp_block S (.inl i) (.inr w) * Utr (.inr w) (.inr o)) =
      -g i o := by
    have hc : ∀ w, Mp_block S (.inl i) (.inr w) * Utr (.inr w) (.inr o) =
        (-g i w) * dl w o := by
      intro w
      have hM : Mp_block S (.inl i) (.inr w) = -g i w := rfl
      have hU : Utr (.inr w) (.inr o) = dl w o := rfl
      rw [hM, hU]
    rw [sumI_congr hc]
    exact mul_dl (fun _ w => -g i w) o o
  rw [hL, hR]
  omega

theorem Pblk_inr_inl (S : Fin 42 → Fin 42 → Int) (o : Fin 42) (i : Fin 7) :
    Pblk S (.inr o) (.inl i) = -g i o := by
  unfold Pblk mulIx sumIx
  have hL : sumI (fun k : Fin 7 => Mp_block S (.inr o) (.inl k) * Utr (.inl k) (.inl i)) =
      -g i o := by
    have hc : ∀ k, Mp_block S (.inr o) (.inl k) * Utr (.inl k) (.inl i) =
        if k = i then -g i o else 0 := by
      intro k
      have hM : Mp_block S (.inr o) (.inl k) = -g k o := rfl
      have hU : Utr (.inl k) (.inl i) = if k = i then 1 else 0 := rfl
      rw [hM, hU]
      if hk : k = i then
        rw [hk]
        rw [if_pos rfl, if_pos rfl, Int.mul_one]
      else
        rw [if_neg hk, Int.mul_zero, if_neg hk]
    rw [sumI_congr hc, sum_if7]
  have hR : sumI (fun w : Fin 42 => Mp_block S (.inr o) (.inr w) * Utr (.inr w) (.inl i)) = 0 := by
    have hc : ∀ w, Mp_block S (.inr o) (.inr w) * Utr (.inr w) (.inl i) = 0 := by
      intro w
      have hU : Utr (.inr w) (.inl i) = 0 := rfl
      rw [hU, Int.mul_zero]
    rw [sumI_congr hc, sumI_zero]
  rw [hL, hR, Int.add_zero]

theorem Pblk_inr_inr (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    Pblk S (.inr o) (.inr o') = -2 * G o o' + 3 * dl o o' - S o o' := by
  unfold Pblk mulIx sumIx
  have hL : sumI (fun k : Fin 7 => Mp_block S (.inr o) (.inl k) * Utr (.inl k) (.inr o')) =
      -2 * G o o' := by
    have hc : ∀ k, Mp_block S (.inr o) (.inl k) * Utr (.inl k) (.inr o') =
        -2 * (g k o * g k o') := by
      intro k
      have hM : Mp_block S (.inr o) (.inl k) = -g k o := rfl
      have hU : Utr (.inl k) (.inr o') = 2 * g k o' := rfl
      rw [hM, hU]
      exact mul_neg_two (g k o) (g k o')
    rw [sumI_congr hc, sumI_mul_left]
    rfl
  have hR : sumI (fun w : Fin 42 => Mp_block S (.inr o) (.inr w) * Utr (.inr w) (.inr o')) =
      3 * dl o o' - S o o' := by
    have hc : ∀ w, Mp_block S (.inr o) (.inr w) * Utr (.inr w) (.inr o') =
        (3 * dl o w - S o w) * dl w o' := by
      intro w
      have hM : Mp_block S (.inr o) (.inr w) = 3 * dl o w - S o w := rfl
      have hU : Utr (.inr w) (.inr o') = dl w o' := rfl
      rw [hM, hU]
    rw [sumI_congr hc, sumI_congr (fun w => Int.sub_mul (3 * dl o w) (S o w) (dl w o')),
      Z2QuotientSpectrum.sumI_sub, sumI_congr (fun w => by
        rw [Int.mul_assoc]),
      sumI_mul_left, dl_mul, mul_dl]
  rw [hL, hR]
  omega

theorem Mp_schur_inl_inl (S : Fin 42 → Fin 42 → Int) (i j : Fin 7) :
    mulIx Ublk (Pblk S) (.inl i) (.inl j) = if i = j then 4 else 0 := by
  unfold mulIx sumIx
  have hL : sumI (fun k : Fin 7 => Ublk (.inl i) (.inl k) * Pblk S (.inl k) (.inl j)) =
      Pblk S (.inl i) (.inl j) := by
    have hc : ∀ k, Ublk (.inl i) (.inl k) * Pblk S (.inl k) (.inl j) =
        if k = i then Pblk S (.inl i) (.inl j) else 0 := by
      intro k
      have hU : Ublk (.inl i) (.inl k) = if i = k then 1 else 0 := rfl
      if hk : k = i then
        rw [hk] at hU ⊢
        rw [hU, if_pos rfl, Int.one_mul, if_pos rfl]
      else
        rw [hU, if_neg (Ne.symm hk), Int.zero_mul, if_neg hk]
    rw [sumI_congr hc, sum_if7]
  have hR : sumI (fun w : Fin 42 => Ublk (.inl i) (.inr w) * Pblk S (.inr w) (.inl j)) = 0 := by
    have hc0 : ∀ w, Ublk (.inl i) (.inr w) * Pblk S (.inr w) (.inl j) = 0 := by
      intro w
      have hU : Ublk (.inl i) (.inr w) = 0 := rfl
      rw [hU, Int.zero_mul]
    rw [sumI_congr hc0, sumI_zero]
  rw [hL, hR, Int.add_zero, Pblk_inl_inl]

theorem Mp_schur_inl_inr (S : Fin 42 → Fin 42 → Int) (i : Fin 7) (o : Fin 42) :
    mulIx Ublk (Pblk S) (.inl i) (.inr o) = 7 * g i o := by
  unfold mulIx sumIx
  have hL : sumI (fun k : Fin 7 => Ublk (.inl i) (.inl k) * Pblk S (.inl k) (.inr o)) =
      Pblk S (.inl i) (.inr o) := by
    have hc : ∀ k, Ublk (.inl i) (.inl k) * Pblk S (.inl k) (.inr o) =
        if k = i then Pblk S (.inl i) (.inr o) else 0 := by
      intro k
      have hU : Ublk (.inl i) (.inl k) = if i = k then 1 else 0 := rfl
      if hk : k = i then
        rw [hk] at hU ⊢
        rw [hU, if_pos rfl, Int.one_mul, if_pos rfl]
      else
        rw [hU, if_neg (Ne.symm hk), Int.zero_mul, if_neg hk]
    rw [sumI_congr hc, sum_if7]
  have hR : sumI (fun w => Ublk (.inl i) (.inr w) * Pblk S (.inr w) (.inr o)) = 0 := by
    have hc0 : ∀ w, Ublk (.inl i) (.inr w) * Pblk S (.inr w) (.inr o) = 0 := by
      intro w
      have hU : Ublk (.inl i) (.inr w) = 0 := rfl
      rw [hU, Int.zero_mul]
    rw [sumI_congr hc0, sumI_zero]
  rw [hL, hR, Int.add_zero, Pblk_inl_inr]

theorem Mp_schur_inr_inl (S : Fin 42 → Fin 42 → Int) (o : Fin 42) (i : Fin 7) :
    mulIx Ublk (Pblk S) (.inr o) (.inl i) = 7 * g i o := by
  unfold mulIx sumIx
  have hL : sumI (fun k : Fin 7 => Ublk (.inr o) (.inl k) * Pblk S (.inl k) (.inl i)) =
      8 * g i o := by
    have hc : ∀ k, Ublk (.inr o) (.inl k) * Pblk S (.inl k) (.inl i) =
        if k = i then 8 * g i o else 0 := by
      intro k
      have hU : Ublk (.inr o) (.inl k) = 2 * g k o := rfl
      rw [hU, Pblk_inl_inl]
      if hk : k = i then
        rw [hk]
        rw [if_pos rfl, Int.mul_assoc, Int.mul_comm (g i o) 4, ← Int.mul_assoc,
          show (2 : Int) * 4 = 8 by decide, if_pos rfl]
      else
        rw [if_neg hk, Int.mul_zero, if_neg hk]
    rw [sumI_congr hc, sum_if7]
  have hR : sumI (fun w : Fin 42 => Ublk (.inr o) (.inr w) * Pblk S (.inr w) (.inl i)) =
      Pblk S (.inr o) (.inl i) := by
    have hc : ∀ w, Ublk (.inr o) (.inr w) * Pblk S (.inr w) (.inl i) =
        if w = o then Pblk S (.inr o) (.inl i) else 0 := by
      intro w
      have hU : Ublk (.inr o) (.inr w) = dl o w := rfl
      rw [hU]
      if hw : w = o then
        rw [hw]
        rw [show dl o o = (1 : Int) by unfold dl; rw [if_pos rfl], Int.one_mul, if_pos rfl]
      else
        rw [show dl o w = (0 : Int) by unfold dl; rw [if_neg (Ne.symm hw)], Int.zero_mul,
          if_neg hw]
    rw [sumI_congr hc, sumI_single]
  rw [hL, hR, Pblk_inr_inl]
  omega

theorem schur_BB_expanded (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    mulIx Ublk (Pblk S) (.inr o) (.inr o') = 12 * G o o' + 3 * dl o o' - S o o' := by
  unfold mulIx sumIx
  have hL : sumI (fun k : Fin 7 => Ublk (.inr o) (.inl k) * Pblk S (.inl k) (.inr o')) =
      14 * G o o' := by
    have hc : ∀ k, Ublk (.inr o) (.inl k) * Pblk S (.inl k) (.inr o') =
        14 * (g k o * g k o') := by
      intro k
      have hU : Ublk (.inr o) (.inl k) = 2 * g k o := rfl
      rw [hU, Pblk_inl_inr, mul_two_seven]
    rw [sumI_congr hc, sumI_mul_left]
    rfl
  have hR : sumI (fun w : Fin 42 => Ublk (.inr o) (.inr w) * Pblk S (.inr w) (.inr o')) =
      Pblk S (.inr o) (.inr o') := by
    have hc : ∀ w, Ublk (.inr o) (.inr w) * Pblk S (.inr w) (.inr o') =
        if w = o then Pblk S (.inr o) (.inr o') else 0 := by
      intro w
      have hU : Ublk (.inr o) (.inr w) = dl o w := rfl
      rw [hU]
      if hw : w = o then
        rw [hw]
        rw [show dl o o = (1 : Int) by unfold dl; rw [if_pos rfl], Int.one_mul, if_pos rfl]
      else
        rw [show dl o w = (0 : Int) by unfold dl; rw [if_neg (Ne.symm hw)], Int.zero_mul,
          if_neg hw]
    rw [sumI_congr hc, sumI_single]
  rw [hL, hR, Pblk_inr_inr]
  omega

theorem MsS_combo (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    2 * MsS S o o' + 7 * (2 * G o o' - 3 * dl o o' + S o o') =
      12 * G o o' + 3 * dl o o' - S o o' := by
  rw [MsS_entry]
  unfold Gm
  omega

theorem Mp_schur_inr_inr (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    mulIx Ublk (Pblk S) (.inr o) (.inr o') =
      2 * MsS S o o' + 7 * (2 * G o o' - 3 * dl o o' + S o o') := by
  rw [schur_BB_expanded, MsS_combo]

theorem Mp_schur_inl_inr_dvd (S : Fin 42 → Fin 42 → Int) (i : Fin 7) (o : Fin 42) :
    (7 : Int) ∣ mulIx Ublk (Pblk S) (.inl i) (.inr o) := by
  rw [Mp_schur_inl_inr]
  exact ⟨g i o, rfl⟩

theorem Mp_schur_inr_inl_dvd (S : Fin 42 → Fin 42 → Int) (o : Fin 42) (i : Fin 7) :
    (7 : Int) ∣ mulIx Ublk (Pblk S) (.inr o) (.inl i) := by
  rw [Mp_schur_inr_inl]
  exact ⟨g i o, rfl⟩

theorem Mp_schur_inr_inr_dvd (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    (7 : Int) ∣ mulIx Ublk (Pblk S) (.inr o) (.inr o') - 2 * MsS S o o' := by
  rw [Mp_schur_inr_inr]
  exact ⟨2 * G o o' - 3 * dl o o' + S o o', by omega⟩

/-! ## 3. `M_sS` kills every row of `g` -/

theorem MsS_mul_g_zero {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (i : Fin 7) (o : Fin 42) :
    sumI (fun w => MsS S o w * g i w) = 0 := by
  have hE : ∀ w, MsS S o w = 12 * dl o w + (-Gm o w) + (-4) * S o w := by
    intro w
    have h0 := MsS_entry S o w
    omega
  rw [sumI_congr (fun w => by rw [hE w, Int.add_mul, Int.add_mul])]
  rw [sumI_add, sumI_add]
  have hδ : sumI (fun w => 12 * dl o w * g i w) = 12 * g i o := by
    have hre : ∀ w, 12 * dl o w * g i w = dl o w * (12 * g i w) := by
      intro w
      rw [Int.mul_assoc, Int.mul_left_comm 12 (dl o w) (g i w)]
    rw [sumI_congr hre]
    exact dl_mul (fun w _ => 12 * g i w) o o
  have hG : sumI (fun w => (-Gm o w) * g i w) = -(12 * g i o) := by
    rw [sumI_congr (fun w => by rw [Int.neg_mul, Gm]), sumI_neg, G_on_g]
  have hS : sumI (fun w => (-4) * S o w * g i w) = 0 := by
    rw [sumI_congr (fun w => by
      rw [Int.mul_assoc, Int.mul_comm (S o w) (g i w)]), sumI_mul_left, sys_So h o i, Int.mul_zero]
  rw [hδ, hG, hS]
  omega

/-! ## 4. Symmetric bordering modulo `p` -/

def qvec {r : Nat} (W : Mat r) (c : Fin r → Int) (i : Fin r) : Int :=
  sumI (fun k => W i k * c k)

def sschur {r : Nat} (W : Mat r) (c : Fin r → Int) (d : Int) : Int :=
  d - sumI (fun k => c k * qvec W c k)

def sumR2 {r : Nat} (f : Fin r ⊕ Fin 2 → Int) : Int :=
  sumI (fun i => f (.inl i)) + sumI (fun a : Fin 2 => f (.inr a))

def mulR2 {r : Nat} (A B : (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Int)
    (x y : Fin r ⊕ Fin 2) : Int :=
  sumR2 (fun z => A x z * B z y)

def δR2 {r : Nat} : (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Int
  | .inl i, .inl j => if i = j then 1 else 0
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr a, .inr b => if a = b then 1 else 0

def M2 {r : Nat} (A : Mat r) (c : Fin r → Int) (α d : Int) :
    (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Int
  | .inl i, .inl j => A i j
  | .inl i, .inr a => if a = 0 then 0 else c i
  | .inr a, .inl j => if a = 0 then 0 else c j
  | .inr a, .inr b =>
      if a = 0 then (if b = 0 then 0 else α) else (if b = 0 then α else d)

def W2 {r : Nat} (W : Mat r) (q : Fin r → Int) (β s : Int) :
    (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Int
  | .inl i, .inl j => W i j
  | .inl i, .inr a => if a = 0 then -β * q i else 0
  | .inr a, .inl j => if a = 0 then -β * q j else 0
  | .inr a, .inr b =>
      if a = 0 then (if b = 0 then -β * β * s else β) else (if b = 0 then β else 0)

theorem q_contract {r : Nat} (A W : Mat r) (c : Fin r → Int) (i : Fin r) :
    sumI (fun k => A i k * qvec W c k) =
      sumI (fun t => sumI (fun k => A i k * W k t) * c t) := by
  unfold qvec
  have h : ∀ k, A i k * sumI (fun t => W k t * c t) =
      sumI (fun t => A i k * (W k t * c t)) := fun k =>
    (sumI_mul_left (A i k) (fun t => W k t * c t)).symm
  rw [sumI_congr h, sumI_swap]
  apply sumI_congr
  intro t
  rw [sumI_congr (fun k => (Int.mul_assoc (A i k) (W k t) (c t)).symm), sumI_mul_right]

theorem mulR2_eval {r : Nat}
    (A B : (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Int) (x y : Fin r ⊕ Fin 2) :
    mulR2 A B x y =
      sumI (fun k => A x (.inl k) * B (.inl k) y) +
        A x (.inr 0) * B (.inr 0) y +
        A x (.inr 1) * B (.inr 1) y := by
  unfold mulR2 sumR2
  rw [sum2, Int.add_zero, ← Int.add_assoc]

theorem dvd_mul_any_right {p a b : Int} (h : p ∣ a) : p ∣ a * b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k * b, by rw [hk, Int.mul_assoc]⟩

theorem dvd_mul_any_left {p a b : Int} (h : p ∣ b) : p ∣ a * b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨a * k, by rw [hk, Int.mul_left_comm a p k]⟩

theorem symm_border_rank_jump_inv {r : Nat} (p : Int) (A W : Mat r)
    (hA : Symm A) (hW : Symm W)
    (hAW : ∀ i j, p ∣ sumI (fun k => A i k * W k j) - (if i = j then 1 else 0))
    (c : Fin r → Int) (d α β : Int) (hαβ : p ∣ α * β - 1) (x y : Fin r ⊕ Fin 2) :
    p ∣ mulR2 (M2 A c α d) (W2 W (qvec W c) β (sschur W c d)) x y - δR2 x y := by
  have hA0 := hA
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      rw [mulR2_eval]
      have h0 : M2 A c α d (.inl i) (.inr 0) = 0 := rfl
      have h1z : W2 W (qvec W c) β (sschur W c d) (.inr 1) (.inl j) = 0 := rfl
      rw [h0, Int.zero_mul, h1z, Int.mul_zero, Int.add_zero, Int.add_zero]
      have hbody : ∀ k, M2 A c α d (.inl i) (.inl k) *
          W2 W (qvec W c) β (sschur W c d) (.inl k) (.inl j) = A i k * W k j := by
        intro k
        have hM : M2 A c α d (.inl i) (.inl k) = A i k := rfl
        have hW0 : W2 W (qvec W c) β (sschur W c d) (.inl k) (.inl j) = W k j := rfl
        rw [hM, hW0]
      rw [sumI_congr hbody]
      have hδ : δR2 (.inl i) (.inl j) = if i = j then 1 else 0 := rfl
      rw [hδ]
      exact hAW i j
    | inr a =>
      rcases fin2_eq a with rfl | rfl
      · rw [mulR2_eval]
        have h0 : M2 A c α d (.inl i) (.inr 0) = 0 := rfl
        have h1 : M2 A c α d (.inl i) (.inr 1) = c i := rfl
        have hWb : W2 W (qvec W c) β (sschur W c d) (.inr 1) (.inr 0) = β := rfl
        rw [h0, Int.zero_mul, Int.add_zero, h1, hWb]
        have hbody : ∀ k, M2 A c α d (.inl i) (.inl k) *
            W2 W (qvec W c) β (sschur W c d) (.inl k) (.inr 0) =
            -β * (A i k * qvec W c k) := by
          intro k
          have hM : M2 A c α d (.inl i) (.inl k) = A i k := rfl
          have hW0 : W2 W (qvec W c) β (sschur W c d) (.inl k) (.inr 0) =
              -β * qvec W c k := rfl
          rw [hM, hW0, Int.mul_left_comm (A i k) (-β) (qvec W c k)]
        rw [sumI_congr hbody, sumI_mul_left]
        have hAq : sumI (fun k => A i k * qvec W c k) =
            c i + sumI (fun t =>
              (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t) := by
          rw [q_contract]
          have hdec : ∀ t, sumI (fun k => A i k * W k t) * c t =
              ((if i = t then 1 else 0) +
                (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0))) * c t := by
            intro t
            have hsum : sumI (fun k => A i k * W k t) =
                (if i = t then 1 else 0) +
                  (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) := by
              rw [Int.add_comm, Int.sub_add_cancel]
            exact congrArg (fun z => z * c t) hsum
          rw [sumI_congr hdec, sumI_congr (fun t => Int.add_mul _ _ (c t)), sumI_add]
          have hpick : sumI (fun t => (if i = t then (1 : Int) else 0) * c t) = c i := by
            have hc : ∀ t, (if i = t then (1 : Int) else 0) * c t =
                if t = i then c i else 0 := by
              intro t
              if ht : i = t then
                rw [ht, if_pos rfl, if_pos rfl, Int.one_mul]
              else
                rw [if_neg ht, if_neg (Ne.symm ht), Int.zero_mul]
            rw [sumI_congr hc, sumI_single]
          rw [hpick]
        have hcancel : -β * (c i + sumI (fun t =>
              (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t)) + c i * β =
            -β * sumI (fun t =>
              (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t) := by
          generalize hE : sumI (fun t =>
            (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t) = E
          rw [Int.mul_add, Int.add_assoc,
            Int.add_left_comm ((-β) * c i) ((-β) * E) (c i * β),
            Int.mul_comm (c i) β]
          have h0 : (-β) * c i + β * c i = 0 := by
            rw [Int.neg_mul, Int.add_left_neg]
          rw [h0, Int.add_zero]
        rw [hAq, hcancel]
        have hδ : δR2 (.inl i) (.inr 0) = 0 := rfl
        rw [hδ, Int.sub_zero]
        apply dvd_mul_any_left
        apply Z2QuotientMod7.sumI_dvd
        intro t
        exact dvd_mul_any_right (hAW i t)
      · rw [mulR2_eval]
        have hW1 : ∀ k, W2 W (qvec W c) β (sschur W c d) (.inl k) (.inr 1) = 0 :=
          fun _ => rfl
        have h0 : M2 A c α d (.inl i) (.inr 0) = 0 := rfl
        have hZ : W2 W (qvec W c) β (sschur W c d) (.inr 1) (.inr 1) = 0 := rfl
        rw [sumI_congr (fun k => by rw [hW1 k, Int.mul_zero]), sumI_zero,
          h0, Int.zero_mul, hZ, Int.mul_zero, Int.add_zero, Int.add_zero]
        have hδ : δR2 (.inl i) (.inr 1) = 0 := rfl
        rw [hδ, Int.sub_self]
        exact ⟨0, (Int.mul_zero p).symm⟩
  | inr a =>
    cases y with
    | inl j =>
      rcases fin2_eq a with rfl | rfl
      · rw [mulR2_eval]
        have hM : ∀ k, M2 A c α d (.inr 0) (.inl k) = 0 := fun _ => rfl
        have h0 : M2 A c α d (.inr 0) (.inr 0) = 0 := rfl
        have hZ : W2 W (qvec W c) β (sschur W c d) (.inr 1) (.inl j) = 0 := rfl
        rw [sumI_congr (fun k => by rw [hM k, Int.zero_mul]), sumI_zero,
          h0, Int.zero_mul, hZ, Int.mul_zero, Int.add_zero, Int.add_zero]
        have hδ : δR2 (.inr 0) (.inl j) = 0 := rfl
        rw [hδ, Int.sub_self]
        exact ⟨0, (Int.mul_zero p).symm⟩
      · rw [mulR2_eval]
        have hM : ∀ k, M2 A c α d (.inr 1) (.inl k) = c k := fun _ => rfl
        have hα : M2 A c α d (.inr 1) (.inr 0) = α := rfl
        have hW0 : W2 W (qvec W c) β (sschur W c d) (.inr 0) (.inl j) =
            -β * qvec W c j := rfl
        have hd : M2 A c α d (.inr 1) (.inr 1) = d := rfl
        have hZ : W2 W (qvec W c) β (sschur W c d) (.inr 1) (.inl j) = 0 := rfl
        rw [sumI_congr (fun k => by
          have hWk : W2 W (qvec W c) β (sschur W c d) (.inl k) (.inl j) = W k j := rfl
          rw [hM k, hWk]), hα, hW0, hd, hZ, Int.mul_zero, Int.add_zero]
        have hq : sumI (fun k => c k * W k j) = qvec W c j := by
          unfold qvec
          apply sumI_congr
          intro k
          rw [hW k j, Int.mul_comm]
        rw [hq]
        have hδ : δR2 (.inr 1) (.inl j) = 0 := rfl
        rw [hδ, Int.sub_zero]
        have hlin : qvec W c j + α * (-β * qvec W c j) =
            qvec W c j * -(α * β - 1) := by
          have hneg : α * (-β * qvec W c j) = -(α * β) * qvec W c j := by
            rw [Int.mul_left_comm α (-β) (qvec W c j), Int.neg_mul, ← Int.mul_assoc,
              Int.mul_comm β α, ← Int.neg_mul]
          rw [hneg, Int.neg_mul, ← Int.sub_eq_add_neg]
          rw (config := {occs := .pos [1]}) [← Int.one_mul (qvec W c j)]
          rw [← Int.sub_mul, ← Int.neg_sub (α * β) 1, Int.mul_comm]
        rw [hlin]
        exact dvd_mul_any_left (Int.dvd_neg.mpr hαβ)
    | inr b =>
      rcases fin2_eq a with rfl | rfl
      · rcases fin2_eq b with rfl | rfl
        · rw [mulR2_eval]
          have hM : ∀ k, M2 A c α d (.inr 0) (.inl k) = 0 := fun _ => rfl
          have h00 : M2 A c α d (.inr 0) (.inr 0) = 0 := rfl
          have h01 : M2 A c α d (.inr 0) (.inr 1) = α := rfl
          have h10 : W2 W (qvec W c) β (sschur W c d) (.inr 1) (.inr 0) = β := rfl
          rw [sumI_congr (fun k => by rw [hM k, Int.zero_mul]), sumI_zero,
            h00, Int.zero_mul, Int.add_zero, h01, h10, Int.zero_add]
          have hδ : δR2 (r := r) (.inr 0) (.inr 0) = 1 := rfl
          rw [hδ]
          exact hαβ
        · rw [mulR2_eval]
          have hM : ∀ k, M2 A c α d (.inr 0) (.inl k) = 0 := fun _ => rfl
          have h00 : M2 A c α d (.inr 0) (.inr 0) = 0 := rfl
          have hZ : W2 W (qvec W c) β (sschur W c d) (.inr 1) (.inr 1) = 0 := rfl
          rw [sumI_congr (fun k => by rw [hM k, Int.zero_mul]), sumI_zero,
            h00, Int.zero_mul, hZ, Int.mul_zero, Int.add_zero, Int.add_zero]
          have hδ : δR2 (r := r) (.inr 0) (.inr 1) = 0 := rfl
          rw [hδ, Int.sub_self]
          exact ⟨0, (Int.mul_zero p).symm⟩
      · rcases fin2_eq b with rfl | rfl
        · rw [mulR2_eval]
          have hM : ∀ k, M2 A c α d (.inr 1) (.inl k) = c k := fun _ => rfl
          have hW0 : ∀ k, W2 W (qvec W c) β (sschur W c d) (.inl k) (.inr 0) =
              -β * qvec W c k := fun _ => rfl
          have hα : M2 A c α d (.inr 1) (.inr 0) = α := rfl
          have hS : W2 W (qvec W c) β (sschur W c d) (.inr 0) (.inr 0) =
              -β * β * sschur W c d := rfl
          have hd : M2 A c α d (.inr 1) (.inr 1) = d := rfl
          have hβ : W2 W (qvec W c) β (sschur W c d) (.inr 1) (.inr 0) = β := rfl
          rw [sumI_congr (fun k => by rw [hM k, hW0 k, Int.mul_left_comm (c k) (-β) (qvec W c k)]),
            sumI_mul_left, hα, hS, hd, hβ]
          have hcs : sumI (fun k => c k * qvec W c k) =
              d - sschur W c d := by
            unfold sschur
            rw [Int.sub_sub_self]
          rw [hcs]
          have hδ : δR2 (r := r) (.inr 1) (.inr 0) = 0 := rfl
          rw [hδ, Int.sub_zero]
          have hlin : -β * (d - sschur W c d) + α * (-β * β * sschur W c d) + d * β =
              (-(β * sschur W c d)) * (α * β - 1) := by
            generalize hs : sschur W c d = s
            rw [Int.mul_sub, Int.neg_mul, Int.sub_eq_add_neg]
            rw [show -(-β * s) = β * s by rw [Int.neg_mul, Int.neg_neg]]
            have hkill : -(β * d) + d * β = 0 := by
              rw [Int.mul_comm d β, Int.add_left_neg]
            have hαs : α * (-β * β * s) = -((α * β) * (β * s)) := by
              rw [Int.mul_assoc, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc]
            rw [hαs]
            have hmove : -(β * d) + β * s + -((α * β) * (β * s)) + d * β =
                (β * s + -((α * β) * (β * s))) + (-(β * d) + d * β) := by
              calc -(β * d) + β * s + -((α * β) * (β * s)) + d * β
                  = -(β * d) + β * s + (-((α * β) * (β * s)) + d * β) := by rw [Int.add_assoc]
                _ = -(β * d) + β * s + (d * β + -((α * β) * (β * s))) := by
                    rw [Int.add_comm (-((α * β) * (β * s))) (d * β)]
                _ = -(β * d) + (β * s + (d * β + -((α * β) * (β * s)))) := by rw [Int.add_assoc]
                _ = -(β * d) + (d * β + (β * s + -((α * β) * (β * s)))) := by
                    rw [Int.add_left_comm (β * s) (d * β) (-((α * β) * (β * s)))]
                _ = -(β * d) + d * β + (β * s + -((α * β) * (β * s))) := by rw [← Int.add_assoc]
                _ = (β * s + -((α * β) * (β * s))) + (-(β * d) + d * β) := by rw [Int.add_comm]
            rw [hmove, hkill, Int.add_zero, ← Int.sub_eq_add_neg]
            rw (config := {occs := .pos [1]}) [← Int.one_mul (β * s)]
            rw [← Int.sub_mul, ← Int.neg_sub (α * β) 1, Int.mul_comm, Int.mul_neg, ← Int.neg_mul]
          rw [hlin]
          exact dvd_mul_any_left hαβ
        · rw [mulR2_eval]
          have hW1 : ∀ k, W2 W (qvec W c) β (sschur W c d) (.inl k) (.inr 1) = 0 :=
            fun _ => rfl
          have hα : M2 A c α d (.inr 1) (.inr 0) = α := rfl
          have hβ : W2 W (qvec W c) β (sschur W c d) (.inr 0) (.inr 1) = β := rfl
          have hd : M2 A c α d (.inr 1) (.inr 1) = d := rfl
          have hZ : W2 W (qvec W c) β (sschur W c d) (.inr 1) (.inr 1) = 0 := rfl
          rw [sumI_congr (fun k => by rw [hW1 k, Int.mul_zero]), sumI_zero,
            hα, hβ, hd, hZ, Int.mul_zero, Int.add_zero, Int.zero_add]
          have hδ : δR2 (r := r) (.inr 1) (.inr 1) = 1 := rfl
          rw [hδ]
          exact hαβ

def sumR1 {r : Nat} (f : Fin r ⊕ Fin 1 → Int) : Int :=
  sumI (fun i => f (.inl i)) + f (.inr 0)

def mulR1 {r : Nat} (A B : (Fin r ⊕ Fin 1) → (Fin r ⊕ Fin 1) → Int)
    (x y : Fin r ⊕ Fin 1) : Int :=
  sumR1 (fun z => A x z * B z y)

def δR1 {r : Nat} : (Fin r ⊕ Fin 1) → (Fin r ⊕ Fin 1) → Int
  | .inl i, .inl j => if i = j then 1 else 0
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr _, .inr _ => 1

def M1 {r : Nat} (A : Mat r) (c : Fin r → Int) (d : Int) :
    (Fin r ⊕ Fin 1) → (Fin r ⊕ Fin 1) → Int
  | .inl i, .inl j => A i j
  | .inl i, .inr _ => c i
  | .inr _, .inl j => c j
  | .inr _, .inr _ => d

def W1 {r : Nat} (W : Mat r) (q : Fin r → Int) (γ : Int) :
    (Fin r ⊕ Fin 1) → (Fin r ⊕ Fin 1) → Int
  | .inl i, .inl j => W i j + γ * q i * q j
  | .inl i, .inr _ => -γ * q i
  | .inr _, .inl j => -γ * q j
  | .inr _, .inr _ => γ

theorem mulR1_eval {r : Nat}
    (A B : (Fin r ⊕ Fin 1) → (Fin r ⊕ Fin 1) → Int) (x y : Fin r ⊕ Fin 1) :
    mulR1 A B x y =
      sumI (fun k => A x (.inl k) * B (.inl k) y) +
        A x (.inr 0) * B (.inr 0) y := by
  unfold mulR1 sumR1
  rfl

theorem symm_border_schur_inv {r : Nat} (p : Int) (A W : Mat r)
    (hA : Symm A) (hW : Symm W)
    (hAW : ∀ i j, p ∣ sumI (fun k => A i k * W k j) - (if i = j then 1 else 0))
    (c : Fin r → Int) (d γ : Int)
    (hγ : p ∣ sschur W c d * γ - 1) (x y : Fin r ⊕ Fin 1) :
    p ∣ mulR1 (M1 A c d) (W1 W (qvec W c) γ) x y - δR1 x y := by
  have hA0 := hA
  have hsplit : ∀ i, sumI (fun k => A i k * qvec W c k) =
      c i + sumI (fun t =>
        (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t) := by
    intro i
    rw [q_contract]
    have hdec : ∀ t, sumI (fun k => A i k * W k t) * c t =
        ((if i = t then 1 else 0) +
          (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0))) * c t := by
      intro t
      have hsum : sumI (fun k => A i k * W k t) =
          (if i = t then 1 else 0) +
            (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) := by
        rw [Int.add_comm, Int.sub_add_cancel]
      exact congrArg (fun z => z * c t) hsum
    rw [sumI_congr hdec, sumI_congr (fun t => Int.add_mul _ _ (c t)), sumI_add]
    have hpick : sumI (fun t => (if i = t then (1 : Int) else 0) * c t) = c i := by
      have hc : ∀ t, (if i = t then (1 : Int) else 0) * c t =
          if t = i then c i else 0 := by
        intro t
        if ht : i = t then
          rw [ht, if_pos rfl, if_pos rfl, Int.one_mul]
        else
          rw [if_neg ht, if_neg (Ne.symm ht), Int.zero_mul]
      rw [sumI_congr hc, sumI_single]
    rw [hpick]
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      rw [mulR1_eval]
      have hC : M1 A c d (.inl i) (.inr 0) = c i := rfl
      have hG : W1 W (qvec W c) γ (.inr 0) (.inl j) = -γ * qvec W c j := rfl
      rw [hC, hG]
      have hbody : ∀ k, M1 A c d (.inl i) (.inl k) *
          W1 W (qvec W c) γ (.inl k) (.inl j) =
          A i k * W k j + (γ * qvec W c j) * (A i k * qvec W c k) := by
        intro k
        have hM : M1 A c d (.inl i) (.inl k) = A i k := rfl
        have hW0 : W1 W (qvec W c) γ (.inl k) (.inl j) =
            W k j + γ * qvec W c k * qvec W c j := rfl
        rw [hM, hW0, Int.mul_add]
        have hre : A i k * (γ * qvec W c k * qvec W c j) =
            (γ * qvec W c j) * (A i k * qvec W c k) := by
          have hcomm : γ * qvec W c k * qvec W c j =
              (γ * qvec W c j) * qvec W c k := by
            rw [Int.mul_assoc, Int.mul_comm (qvec W c k) (qvec W c j), ← Int.mul_assoc]
          rw [hcomm, Int.mul_left_comm (A i k) (γ * qvec W c j) (qvec W c k)]
        rw [hre]
      rw [sumI_congr hbody, sumI_add, sumI_mul_left, hsplit]
      have hcorner : c i * (-γ * qvec W c j) =
          -((γ * qvec W c j) * c i) := by
        rw [Int.mul_left_comm (c i) (-γ) (qvec W c j), Int.neg_mul,
          Int.mul_comm (c i) (qvec W c j), ← Int.mul_assoc]
      rw [hcorner, Int.mul_add]
      have hcancel : sumI (fun k => A i k * W k j) +
          ((γ * qvec W c j) * c i +
            γ * qvec W c j * sumI (fun t =>
              ((sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t))) +
          -((γ * qvec W c j) * c i) =
          sumI (fun k => A i k * W k j) +
            γ * qvec W c j * sumI (fun t =>
              ((sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t)) := by
        generalize hE : sumI (fun t =>
          ((sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t)) = E
        generalize hS : sumI (fun k => A i k * W k j) = S
        calc S + ((γ * qvec W c j) * c i + γ * qvec W c j * E) + -((γ * qvec W c j) * c i)
            = S + ((γ * qvec W c j) * c i + γ * qvec W c j * E + -((γ * qvec W c j) * c i)) := by
              rw [Int.add_assoc]
          _ = S + ((γ * qvec W c j) * c i + (-((γ * qvec W c j) * c i) + γ * qvec W c j * E)) := by
              rw [Int.add_assoc, Int.add_comm (γ * qvec W c j * E) (-((γ * qvec W c j) * c i))]
          _ = S + (((γ * qvec W c j) * c i + -((γ * qvec W c j) * c i)) + γ * qvec W c j * E) := by
              rw (config := {occs := .pos [2]}) [← Int.add_assoc]
          _ = S + (0 + γ * qvec W c j * E) := by rw [Int.add_right_neg]
          _ = S + γ * qvec W c j * E := by rw [Int.zero_add]
      rw [hcancel]
      have hδ : δR1 (.inl i) (.inl j) = if i = j then 1 else 0 := rfl
      rw [hδ, Int.add_sub_assoc, Int.sub_eq_add_neg]
      have hre : sumI (fun k => A i k * W k j) +
          ((γ * qvec W c j) * sumI (fun t =>
            ((sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t)) +
            -(if i = j then 1 else 0)) =
          (sumI (fun k => A i k * W k j) + -(if i = j then 1 else 0)) +
            (γ * qvec W c j) * sumI (fun t =>
              ((sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t)) := by
        generalize hS : sumI (fun k => A i k * W k j) = S
        generalize hT : (γ * qvec W c j) * sumI (fun t =>
          ((sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t)) = T
        calc S + (T + -(if i = j then (1 : Int) else 0))
            = S + (-(if i = j then (1 : Int) else 0) + T) := by
              rw [Int.add_comm T (-(if i = j then (1 : Int) else 0))]
          _ = (S + -(if i = j then (1 : Int) else 0)) + T := by rw [← Int.add_assoc]
      rw [hre, ← Int.sub_eq_add_neg]
      have herr : p ∣ sumI (fun k => A i k * W k j) - (if i = j then 1 else 0) := hAW i j
      have hE : p ∣ sumI (fun t =>
          (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t) := by
        apply Z2QuotientMod7.sumI_dvd
        intro t
        exact dvd_mul_any_right (hAW i t)
      have htail : p ∣ (γ * qvec W c j) * sumI (fun t =>
          (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t) :=
        dvd_mul_any_left hE
      -- sum of two multiples
      obtain ⟨a, ha⟩ := herr
      obtain ⟨b, hb⟩ := htail
      refine ⟨a + b, ?_⟩
      rw [ha, hb, ← Int.mul_add]
    | inr a =>
      have ha0 : a = 0 := fin1_zero a
      rw [ha0]
      rw [mulR1_eval]
      have hC : M1 A c d (.inl i) (.inr 0) = c i := rfl
      have hG : W1 W (qvec W c) γ (.inr 0) (.inr 0) = γ := rfl
      rw [hC, hG]
      have hbody : ∀ k, M1 A c d (.inl i) (.inl k) *
          W1 W (qvec W c) γ (.inl k) (.inr 0) =
          -γ * (A i k * qvec W c k) := by
        intro k
        have hM : M1 A c d (.inl i) (.inl k) = A i k := rfl
        have hW0 : W1 W (qvec W c) γ (.inl k) (.inr 0) = -γ * qvec W c k := rfl
        rw [hM, hW0, Int.mul_left_comm (A i k) (-γ) (qvec W c k)]
      rw [sumI_congr hbody, sumI_mul_left, hsplit, Int.mul_add]
      have hδ : δR1 (.inl i) (.inr 0) = 0 := rfl
      rw [hδ, Int.sub_zero]
      have hcancel : (-γ) * c i +
          (-γ) * sumI (fun t =>
            (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t) + c i * γ =
          (-γ) * sumI (fun t =>
            (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t) := by
        generalize hE : sumI (fun t =>
          (sumI (fun k => A i k * W k t) - (if i = t then 1 else 0)) * c t) = E
        calc (-γ) * c i + (-γ) * E + c i * γ
            = (-γ) * c i + ((-γ) * E + c i * γ) := by rw [Int.add_assoc]
          _ = (-γ) * c i + (c i * γ + (-γ) * E) := by rw [Int.add_comm ((-γ) * E) (c i * γ)]
          _ = ((-γ) * c i + c i * γ) + (-γ) * E := by rw [← Int.add_assoc]
          _ = 0 + (-γ) * E := by
              rw [show (-γ) * c i + c i * γ = 0 by
                rw [Int.mul_comm (c i) γ, Int.neg_mul, Int.add_left_neg]]
          _ = (-γ) * E := by rw [Int.zero_add]
      rw [hcancel]
      apply dvd_mul_any_left
      apply Z2QuotientMod7.sumI_dvd
      intro t
      exact dvd_mul_any_right (hAW i t)
  | inr a =>
    have ha0 : a = 0 := fin1_zero a
    rw [ha0]
    cases y with
    | inl j =>
      rw [mulR1_eval]
      have hM : ∀ k, M1 A c d (.inr 0) (.inl k) = c k := fun _ => rfl
      have hD : M1 A c d (.inr 0) (.inr 0) = d := rfl
      have hG : W1 W (qvec W c) γ (.inr 0) (.inl j) = -γ * qvec W c j := rfl
      rw [sumI_congr (fun k => by
        have hW0 : W1 W (qvec W c) γ (.inl k) (.inl j) =
            W k j + γ * qvec W c k * qvec W c j := rfl
        rw [hM k, hW0, Int.mul_add]), sumI_add, hD, hG]
      have hq : sumI (fun k => c k * W k j) = qvec W c j := by
        unfold qvec
        apply sumI_congr
        intro k
        rw [hW k j, Int.mul_comm]
      have hcq : sumI (fun k => c k * (γ * qvec W c k * qvec W c j)) =
          (γ * qvec W c j) * sumI (fun k => c k * qvec W c k) := by
        have hre : ∀ k, c k * (γ * qvec W c k * qvec W c j) =
            (γ * qvec W c j) * (c k * qvec W c k) := by
          intro k
          have hcomm : γ * qvec W c k * qvec W c j =
              (γ * qvec W c j) * qvec W c k := by
            rw [Int.mul_assoc, Int.mul_comm (qvec W c k) (qvec W c j), ← Int.mul_assoc]
          rw [hcomm, Int.mul_left_comm (c k) (γ * qvec W c j) (qvec W c k)]
        rw [sumI_congr hre, sumI_mul_left]
      rw [hq, hcq]
      have hcs : sumI (fun k => c k * qvec W c k) = d - sschur W c d := by
        unfold sschur
        rw [Int.sub_sub_self]
      rw [hcs]
      have hδ : δR1 (.inr 0) (.inl j) = 0 := rfl
      rw [hδ, Int.sub_zero]
      have hlin : qvec W c j + (γ * qvec W c j) * (d - sschur W c d) +
          d * (-γ * qvec W c j) =
          qvec W c j * -(sschur W c d * γ - 1) := by
        generalize hq : qvec W c j = q
        generalize hs : sschur W c d = s
        have h1 : (γ * q) * (d - s) = (γ * q) * d - (γ * q) * s := by rw [Int.mul_sub]
        have h2 : d * (-γ * q) = -((γ * q) * d) := by
          rw [Int.mul_left_comm d (-γ) q, Int.neg_mul, Int.mul_comm d q, Int.mul_assoc]
        rw [h1, h2, Int.sub_eq_add_neg]
        have hcan : q + ((γ * q) * d + -((γ * q) * s)) + -((γ * q) * d) =
            q + -((γ * q) * s) := by
          calc q + ((γ * q) * d + -((γ * q) * s)) + -((γ * q) * d)
              = q + ((γ * q) * d + -((γ * q) * s) + -((γ * q) * d)) := by rw [Int.add_assoc]
            _ = q + ((γ * q) * d + (-((γ * q) * d) + -((γ * q) * s))) := by
                rw [Int.add_assoc, Int.add_comm (-((γ * q) * s)) (-((γ * q) * d))]
            _ = q + (((γ * q) * d + -((γ * q) * d)) + -((γ * q) * s)) := by
                rw (config := {occs := .pos [2]}) [← Int.add_assoc]
            _ = q + (0 + -((γ * q) * s)) := by rw [Int.add_right_neg]
            _ = q + -((γ * q) * s) := by rw [Int.zero_add]
        rw [hcan, ← Int.sub_eq_add_neg]
        have h : (γ * q) * s = q * (s * γ) := by
          rw [Int.mul_assoc, Int.mul_comm q s, ← Int.mul_assoc, Int.mul_comm γ s, Int.mul_comm]
        rw [h]
        rw (config := {occs := .pos [1]}) [← Int.one_mul q]
        rw [Int.mul_comm q (s * γ), ← Int.sub_mul, ← Int.neg_sub (s * γ) 1, Int.mul_comm]
      rw [hlin]
      exact dvd_mul_any_left (Int.dvd_neg.mpr hγ)
    | inr b =>
      have hb0 : b = 0 := fin1_zero b
      rw [hb0]
      rw [mulR1_eval]
      have hM : ∀ k, M1 A c d (.inr 0) (.inl k) = c k := fun _ => rfl
      have hW0 : ∀ k, W1 W (qvec W c) γ (.inl k) (.inr 0) = -γ * qvec W c k := fun _ => rfl
      have hD : M1 A c d (.inr 0) (.inr 0) = d := rfl
      have hG : W1 W (qvec W c) γ (.inr 0) (.inr 0) = γ := rfl
      rw [sumI_congr (fun k => by rw [hM k, hW0 k, Int.mul_left_comm (c k) (-γ) (qvec W c k)]),
        sumI_mul_left, hD, hG]
      have hcs : sumI (fun k => c k * qvec W c k) = d - sschur W c d := by
        unfold sschur
        rw [Int.sub_sub_self]
      rw [hcs]
      have hδ : δR1 (r := r) (.inr 0) (.inr 0) = 1 := rfl
      rw [hδ]
      have hlin : -γ * (d - sschur W c d) + d * γ = sschur W c d * γ := by
        generalize hs : sschur W c d = s
        rw [Int.mul_sub, Int.neg_mul, Int.sub_eq_add_neg]
        rw [show -(-γ * s) = γ * s by rw [Int.neg_mul, Int.neg_neg]]
        calc -(γ * d) + γ * s + d * γ
            = -(γ * d) + (γ * s + d * γ) := by rw [Int.add_assoc]
          _ = -(γ * d) + (d * γ + γ * s) := by rw [Int.add_comm (γ * s) (d * γ)]
          _ = (-(γ * d) + d * γ) + γ * s := by rw [← Int.add_assoc]
          _ = (-(γ * d) + γ * d) + γ * s := by rw [Int.mul_comm d γ]
          _ = 0 + γ * s := by rw [Int.add_left_neg]
          _ = γ * s := by rw [Int.zero_add]
          _ = s * γ := by rw [Int.mul_comm]
      rw [hlin]
      exact hγ

def eCast {n : Nat} (j : Fin n) (i : Fin (n + 1)) : Int :=
  if i = j.castSucc then 1 else 0

def padU {n : Nat} (u : Fin n → Int) (i : Fin (n + 1)) : Int :=
  if h : i.1 < n then u ⟨i.1, h⟩ else 0

def eLastN {n : Nat} (i : Fin (n + 1)) : Int :=
  if i = Fin.last n then 1 else 0

def Tcol {n r : Nat} (P : Fin r → Fin n) (u : Fin n → Int) (i : Fin (n + 1)) :
    Fin r ⊕ Fin 2 → Int
  | .inl a => eCast (P a) i
  | .inr a => if a = 0 then padU u i else eLastN i

def gramB {n r : Nat} (B : Mat (n + 1)) (P : Fin r → Fin n) (u : Fin n → Int)
    (x y : Fin r ⊕ Fin 2) : Int :=
  sumI (fun a : Fin (n + 1) => sumI (fun b : Fin (n + 1) =>
    Tcol P u a x * B a b * Tcol P u b y))

theorem padU_cast {n : Nat} (u : Fin n → Int) (j : Fin n) : padU u j.castSucc = u j := by
  have hlt : j.castSucc.1 < n := by rw [Fin.val_castSucc]; exact j.isLt
  unfold padU
  rw [dif_pos hlt]
  congr 1

theorem padU_last {n : Nat} (u : Fin n → Int) : padU u (Fin.last n) = 0 := by
  unfold padU
  rw [dif_neg]
  intro h
  rw [Fin.val_last] at h
  exact Nat.lt_irrefl n h

theorem eLast_last {n : Nat} : eLastN (Fin.last n) = 1 := by
  unfold eLastN
  rw [if_pos rfl]

theorem eLast_cast {n : Nat} (j : Fin n) : eLastN j.castSucc = 0 := by
  unfold eLastN
  rw [if_neg (by
    intro h
    have hlt := Fin.castSucc_lt_last j
    rw [h] at hlt
    exact Nat.lt_irrefl _ hlt)]

theorem eCast_self {n : Nat} (j : Fin n) : eCast j j.castSucc = 1 := by
  unfold eCast
  rw [if_pos rfl]

theorem gram_cast {n : Nat} (B : Mat (n + 1)) (i j : Fin n) :
    sumI (fun a => sumI (fun b => eCast i a * B a b * eCast j b)) =
      B i.castSucc j.castSucc := by
  have hc : ∀ a, eCast i a = if a = i.castSucc then 1 else 0 := fun _ => rfl
  have hd : ∀ b, eCast j b = if b = j.castSucc then 1 else 0 := fun _ => rfl
  rw [sumI_congr (fun a => sumI_congr (fun b => by rw [hc a, hd b]))]
  exact gram_basis B i.castSucc j.castSucc

theorem border_cong_M2 {n r : Nat} (p : Int) (A : Mat n) (B : Mat (n + 1))
    (c : Fin n → Int) (d : Int) (P : Fin r → Fin n) (u : Fin n → Int)
    (hA : Symm A) (hB : Symm B)
    (hBorder : ∀ i j : Fin n, B i.castSucc j.castSucc = A i j)
    (hSide : ∀ i : Fin n, B i.castSucc (Fin.last n) = c i)
    (hCorner : B (Fin.last n) (Fin.last n) = d)
    (hker : ∀ i : Fin n, p ∣ sumI (fun j => A i j * u j))
    (x y : Fin r ⊕ Fin 2) :
    p ∣ gramB B P u x y -
      M2 (fun a b => A (P a) (P b)) (fun a => c (P a)) (sumI (fun j => u j * c j)) d x y := by
  have hSideR : ∀ i : Fin n, B (Fin.last n) i.castSucc = c i := by
    intro i
    exact (hB (Fin.last n) i.castSucc).trans (hSide i)
  have tInl (i : Fin (n + 1)) (a : Fin r) : Tcol P u i (.inl a) = eCast (P a) i := rfl
  have t0 (i : Fin (n + 1)) : Tcol P u i (.inr 0) = padU u i := rfl
  have t1 (i : Fin (n + 1)) : Tcol P u i (.inr 1) = eLastN i := rfl
  have pickE (j : Fin n) (f : Fin (n + 1) → Int) :
      sumI (fun i => eCast j i * f i) = f j.castSucc := by
    have hc : ∀ i, eCast j i * f i = if i = j.castSucc then f j.castSucc else 0 := by
      intro i
      if hi : i = j.castSucc then
        rw [hi, eCast_self, Int.one_mul, if_pos rfl]
      else
        unfold eCast
        rw [if_neg hi, Int.zero_mul, if_neg hi]
    rw [sumI_congr hc, sumI_indicator]
  have pickR (i : Fin (n + 1)) (j : Fin n) :
      sumI (fun b => B i b * eCast j b) = B i j.castSucc := by
    have hc : ∀ b, B i b * eCast j b = if b = j.castSucc then B i j.castSucc else 0 := by
      intro b
      if hb : b = j.castSucc then
        rw [hb, eCast_self, Int.mul_one, if_pos rfl]
      else
        unfold eCast
        rw [if_neg hb, Int.mul_zero, if_neg hb]
    rw [sumI_congr hc, sumI_indicator]
  have sumPad (f : Fin (n + 1) → Int) :
      sumI (fun i => padU u i * f i) = sumI (fun t : Fin n => u t * f t.castSucc) := by
    rw [sumI_last, padU_last, Int.zero_mul, Int.add_zero]
    apply sumI_congr
    intro t
    rw [padU_cast]
  have rowU (i : Fin (n + 1)) :
      sumI (fun b => B i b * padU u b) = sumI (fun t : Fin n => B i t.castSucc * u t) := by
    rw [sumI_last, padU_last, Int.mul_zero, Int.add_zero]
    apply sumI_congr
    intro t
    rw [padU_cast]
  have rowLast (i : Fin (n + 1)) :
      sumI (fun b => B i b * eLastN b) = B i (Fin.last n) := by
    rw [sumI_last, eLast_last, Int.mul_one]
    have hz : ∀ t : Fin n, B i t.castSucc * eLastN t.castSucc = 0 := by
      intro t
      rw [eLast_cast, Int.mul_zero]
    rw [sumI_congr hz, sumI_const (n := n) 0, Int.mul_zero, Int.zero_add]
  have pickLast (f : Fin (n + 1) → Int) :
      sumI (fun i => eLastN i * f i) = f (Fin.last n) := by
    rw [sumI_last, eLast_last, Int.one_mul]
    have hz : ∀ t : Fin n, eLastN t.castSucc * f t.castSucc = 0 := by
      intro t
      rw [eLast_cast, Int.zero_mul]
    rw [sumI_congr hz, sumI_const (n := n) 0, Int.mul_zero, Int.zero_add]
  have gramII (a b : Fin r) : gramB B P u (.inl a) (.inl b) = A (P a) (P b) := by
    unfold gramB
    have hrew : ∀ i, sumI (fun j => Tcol P u i (.inl a) * B i j * Tcol P u j (.inl b)) =
        sumI (fun j => eCast (P a) i * B i j * eCast (P b) j) := by
      intro i
      apply sumI_congr
      intro j
      rw [tInl i a, tInl j b]
    rw [sumI_congr hrew, gram_cast, hBorder]
  have gramI0 (a : Fin r) :
      gramB B P u (.inl a) (.inr 0) = sumI (fun t => A (P a) t * u t) := by
    unfold gramB
    have hrew : ∀ i, sumI (fun j => Tcol P u i (.inl a) * B i j * Tcol P u j (.inr 0)) =
        eCast (P a) i * sumI (fun j => B i j * padU u j) := by
      intro i
      rw [sumI_congr (fun j => by rw [tInl i a, t0 j, Int.mul_assoc]), sumI_mul_left]
    rw [sumI_congr hrew, sumI_congr (fun i => by rw [rowU i])]
    rw [pickE (P a) (fun i => sumI (fun t => B i t.castSucc * u t))]
    apply sumI_congr
    intro t
    rw [hBorder]
  have gramI1 (a : Fin r) : gramB B P u (.inl a) (.inr 1) = c (P a) := by
    unfold gramB
    have hrew : ∀ i, sumI (fun j => Tcol P u i (.inl a) * B i j * Tcol P u j (.inr 1)) =
        eCast (P a) i * sumI (fun j => B i j * eLastN j) := by
      intro i
      rw [sumI_congr (fun j => by rw [tInl i a, t1 j, Int.mul_assoc]), sumI_mul_left]
    rw [sumI_congr hrew, sumI_congr (fun i => by rw [rowLast i]),
      pickE (P a) (fun i => B i (Fin.last n)), hSide]
  have gram0I (b : Fin r) :
      gramB B P u (.inr 0) (.inl b) = sumI (fun t => A (P b) t * u t) := by
    unfold gramB
    have hrew : ∀ i, sumI (fun j => Tcol P u i (.inr 0) * B i j * Tcol P u j (.inl b)) =
        padU u i * sumI (fun j => B i j * eCast (P b) j) := by
      intro i
      rw [sumI_congr (fun j => by rw [t0 i, tInl j b, Int.mul_assoc]), sumI_mul_left]
    rw [sumI_congr hrew, sumI_congr (fun i => by rw [pickR i (P b)]), sumPad]
    apply sumI_congr
    intro t
    rw [hBorder, hA t (P b), Int.mul_comm]
  have gram00 : gramB B P u (.inr 0) (.inr 0) =
      sumI (fun s : Fin n => u s * sumI (fun t => A s t * u t)) := by
    unfold gramB
    have hrew : ∀ i, sumI (fun j => Tcol P u i (.inr 0) * B i j * Tcol P u j (.inr 0)) =
        padU u i * sumI (fun j => B i j * padU u j) := by
      intro i
      rw [sumI_congr (fun j => by rw [t0 i, t0 j, Int.mul_assoc]), sumI_mul_left]
    rw [sumI_congr hrew, sumI_congr (fun i => by rw [rowU i]), sumPad]
    apply sumI_congr
    intro s
    rw [sumI_congr (fun t => by rw [hBorder s t])]
  have gram01 : gramB B P u (.inr 0) (.inr 1) = sumI (fun j => u j * c j) := by
    unfold gramB
    have hrew : ∀ i, sumI (fun j => Tcol P u i (.inr 0) * B i j * Tcol P u j (.inr 1)) =
        padU u i * sumI (fun j => B i j * eLastN j) := by
      intro i
      rw [sumI_congr (fun j => by rw [t0 i, t1 j, Int.mul_assoc]), sumI_mul_left]
    rw [sumI_congr hrew, sumI_congr (fun i => by rw [rowLast i]), sumPad]
    apply sumI_congr
    intro t
    rw [hSide]
  have gram10 (b : Fin r) : gramB B P u (.inr 1) (.inl b) = c (P b) := by
    unfold gramB
    have hrew : ∀ i, sumI (fun j => Tcol P u i (.inr 1) * B i j * Tcol P u j (.inl b)) =
        eLastN i * sumI (fun j => B i j * eCast (P b) j) := by
      intro i
      rw [sumI_congr (fun j => by rw [t1 i, tInl j b, Int.mul_assoc]), sumI_mul_left]
    rw [sumI_congr hrew, sumI_congr (fun i => by rw [pickR i (P b)]),
      pickLast (fun i => B i (P b).castSucc), hSideR]
  have gram11 : gramB B P u (.inr 1) (.inr 0) = sumI (fun j => u j * c j) := by
    unfold gramB
    have hrew : ∀ i, sumI (fun j => Tcol P u i (.inr 1) * B i j * Tcol P u j (.inr 0)) =
        eLastN i * sumI (fun j => B i j * padU u j) := by
      intro i
      rw [sumI_congr (fun j => by rw [t1 i, t0 j, Int.mul_assoc]), sumI_mul_left]
    rw [sumI_congr hrew, sumI_congr (fun i => by rw [rowU i]),
      pickLast (fun i => sumI (fun t => B i t.castSucc * u t))]
    apply sumI_congr
    intro t
    rw [hSideR, Int.mul_comm]
  have gram1d : gramB B P u (.inr 1) (.inr 1) = d := by
    unfold gramB
    have hrew : ∀ i, sumI (fun j => Tcol P u i (.inr 1) * B i j * Tcol P u j (.inr 1)) =
        eLastN i * sumI (fun j => B i j * eLastN j) := by
      intro i
      rw [sumI_congr (fun j => by rw [t1 i, t1 j, Int.mul_assoc]), sumI_mul_left]
    rw [sumI_congr hrew, sumI_congr (fun i => by rw [rowLast i]),
      pickLast (fun i => B i (Fin.last n)), hCorner]
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      rw [gramII a b]
      exact dvd_self_sub p _
    | inr b =>
      rcases fin2_eq b with rfl | rfl
      · rw [gramI0 a]
        have hM : M2 (fun a b => A (P a) (P b)) (fun a => c (P a))
            (sumI (fun j => u j * c j)) d (.inl a) (.inr 0) = 0 := rfl
        rw [hM, Int.sub_zero]
        exact hker (P a)
      · rw [gramI1 a]
        exact dvd_self_sub p _
  | inr a =>
    rcases fin2_eq a with rfl | rfl
    · cases y with
      | inl b =>
        rw [gram0I b]
        have hM : M2 (fun a b => A (P a) (P b)) (fun a => c (P a))
            (sumI (fun j => u j * c j)) d (.inr 0) (.inl b) = 0 := rfl
        rw [hM, Int.sub_zero]
        exact hker (P b)
      | inr b =>
        rcases fin2_eq b with rfl | rfl
        · rw [gram00]
          have hM : M2 (fun a b => A (P a) (P b)) (fun a => c (P a))
              (sumI (fun j => u j * c j)) d (.inr 0) (.inr 0) = 0 := rfl
          rw [hM, Int.sub_zero]
          apply Z2QuotientMod7.sumI_dvd
          intro s
          exact dvd_mul_any_left (hker s)
        · rw [gram01]
          exact dvd_self_sub p _
    · cases y with
      | inl b =>
        rw [gram10 b]
        exact dvd_self_sub p _
      | inr b =>
        rcases fin2_eq b with rfl | rfl
        · rw [gram11]
          exact dvd_self_sub p _
        · rw [gram1d]
          exact dvd_self_sub p _

/-! ## 5. Mate-sum of `M_sQ` -/

theorem MsQ_entry (Q : Fin 42 → Fin 42 → Nat) (o o' : Fin 42) :
    MsQ Q o o' = 6 * dl o o' + Jm o o' - Mi o o' - 2 * Qi Q o o' := by
  unfold MsQ lc
  rw [sum4]
  change 6 * dl o o' + (1 * Jm o o' + (-1 * Mi o o' + (-2 * Qi Q o o' + 0))) = _
  omega

theorem MsQ_mate_sum_diag {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (e : Fin 21) :
    MsQ Q (lift e) (lift e) + MsQ Q (lift e) (mate (lift e)) =
      4 - 2 * (kappa Q e : Int) := by
  have ho : dl (lift e) (lift e) = 1 := by unfold dl; rw [if_pos rfl]
  have hm : dl (lift e) (mate (lift e)) = 0 := by
    unfold dl
    rw [if_neg (Ne.symm (mate_ne (lift e)))]
  rw [MsQ_entry, MsQ_entry, ho, hm]
  have hMq : Mi (lift e) (lift e) = 2 := by
    unfold Mi
    rw [Mq_diag]
    rfl
  have hMqm : Mi (lift e) (mate (lift e)) = 2 := by
    unfold Mi
    rw [Mq_mate_r, Mq_diag]
    rfl
  have hQ0 : Qi Q (lift e) (lift e) = 0 := by
    unfold Qi
    rw [Q_diag h]
    rfl
  have hQk : Qi Q (lift e) (mate (lift e)) = (kappa Q e : Int) := by
    unfold Qi kappa
    rfl
  unfold Jm
  rw [hMq, hMqm, hQ0, hQk]
  omega

theorem MsQ_mate_sum_mod7_iff_K {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (e : Fin 21) :
    ((7 : Int) ∣ MsQ Q (lift e) (lift e) + MsQ Q (lift e) (mate (lift e))) ↔
      kappa Q e = 2 := by
  rw [MsQ_mate_sum_diag h]
  have hle : kappa Q e ≤ 2 := Q_le h (lift e) (mate (lift e))
  have hc : kappa Q e = 0 ∨ kappa Q e = 1 ∨ kappa Q e = 2 := by omega
  rcases hc with hk | hk | hk
  · rw [hk]
    constructor
    · intro hd
      exact absurd (Int.emod_eq_zero_of_dvd hd) (by decide : ¬ ((4 : Int) % 7 = 0))
    · intro h2
      exact absurd h2 (by decide)
  · rw [hk]
    constructor
    · intro hd
      exact absurd (Int.emod_eq_zero_of_dvd hd) (by decide : ¬ ((2 : Int) % 7 = 0))
    · intro h2
      exact absurd h2 (by decide)
  · rw [hk]
    constructor
    · intro _
      rfl
    · intro _
      rw [show (4 : Int) - 2 * ((2 : Nat) : Int) = 0 by decide]
      exact ⟨0, (Int.mul_zero (7 : Int)).symm⟩

theorem MsQ_r00_no_mate_sum_ker {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (hk : ∀ e : Fin 21, kappa Q e ≠ 2) (e : Fin 21) :
    ¬ ((7 : Int) ∣ MsQ Q (lift e) (lift e) + MsQ Q (lift e) (mate (lift e))) := by
  intro hd
  exact hk e ((MsQ_mate_sum_mod7_iff_K h e).mp hd)

/-! ## 6. `T_Q² + 7 T_Q = 4J - Mq`, and the form on `W_35` -/

def TQ (Q : Fin 42 → Fin 42 → Nat) (o o' : Fin 42) : Int :=
  (Q o o' : Int) - 3 * dl o o'

theorem TQ_symm {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) : TQ Q o o' = TQ Q o' o := by
  unfold TQ
  rw [sys_Qsym h o o', dl_symm o o']

theorem TQ_sq_add_7TQ {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    sumI (fun w => TQ Q o w * TQ Q w o') + 7 * TQ Q o o' = 4 * Jm o o' - Mi o o' := by
  have hprod : ∀ w, TQ Q o w * TQ Q w o' =
      Qi Q o w * Qi Q w o' + (-3) * (Qi Q o w * dl w o') +
        (-3) * (dl o w * Qi Q w o') + 9 * (dl o w * dl w o') := by
    intro w
    unfold TQ
    calc ((Q o w : Int) - 3 * dl o w) * ((Q w o' : Int) - 3 * dl w o')
        = ((Q o w : Int) - 3 * dl o w) * (Q w o' : Int) -
            ((Q o w : Int) - 3 * dl o w) * (3 * dl w o') := by rw [Int.mul_sub]
      _ = (Q o w : Int) * (Q w o' : Int) - 3 * dl o w * (Q w o' : Int) -
            ((Q o w : Int) - 3 * dl o w) * (3 * dl w o') := by rw [Int.sub_mul]
      _ = (Q o w : Int) * (Q w o' : Int) - 3 * dl o w * (Q w o' : Int) -
            ((Q o w : Int) * (3 * dl w o') - 3 * dl o w * (3 * dl w o')) := by rw [Int.sub_mul]
      _ = (Q o w : Int) * (Q w o' : Int) - 3 * dl o w * (Q w o' : Int) -
            (3 * ((Q o w : Int) * dl w o') - 3 * dl o w * (3 * dl w o')) := by
          rw [Int.mul_assoc, Int.mul_left_comm (Q o w : Int) 3 (dl w o')]
      _ = Qi Q o w * Qi Q w o' + (-3) * (Qi Q o w * dl w o') +
            (-3) * (dl o w * Qi Q w o') + 9 * (dl o w * dl w o') := by
          have hb : 3 * dl o w * (Q w o' : Int) = 3 * (dl o w * (Q w o' : Int)) := by
            rw [Int.mul_assoc]
          have h9 : 3 * dl o w * (3 * dl w o') = 9 * (dl o w * dl w o') := by
            rw [Int.mul_assoc, Int.mul_left_comm (dl o w) 3 (dl w o'), ← Int.mul_assoc]
            have h33 : (3 : Int) * 3 = 9 := by decide
            rw [h33]
          have hQi (a b : Fin 42) : Qi Q a b = (Q a b : Int) := rfl
          rw [hb, h9, hQi o w, hQi w o']
          omega
  rw [sumI_congr hprod]
  rw [sumI_congr (fun w => by rw [Int.add_assoc, Int.add_assoc]), sumI_add, sumI_add, sumI_add]
  rw [p_QQ h, sumI_mul_left, mul_dl, sumI_mul_left, dl_mul, sumI_mul_left, dl_mul]
  unfold TQ
  have hQi (a b : Fin 42) : Qi Q a b = (Q a b : Int) := rfl
  rw [hQi o o']
  omega

theorem W35_sum_zero (u : Fin 42 → Int)
    (hu : ∀ i : Fin 7, sumI (fun o => (E i o : Int) * u o) = 0) : sumI u = 0 := by
  have hswap : sumI (fun i : Fin 7 => sumI (fun o => (E i o : Int) * u o)) =
      sumI (fun o => sumI (fun i : Fin 7 => (E i o : Int) * u o)) :=
    sumI_swap _
  have hzero : sumI (fun i : Fin 7 => sumI (fun o => (E i o : Int) * u o)) = 0 := by
    rw [sumI_congr hu, sumI_zero]
  have hfac : sumI (fun o => sumI (fun i : Fin 7 => (E i o : Int) * u o)) =
      sumI (fun o => (2 : Int) * u o) := by
    apply sumI_congr
    intro o
    rw [sumI_mul_right, eCol]
  have h2 : sumI (fun o => (2 : Int) * u o) = 0 := by
    rw [← hfac, ← hswap]
    exact hzero
  have hmul : (2 : Int) * sumI u = 0 := by
    rw [← sumI_mul_left]
    exact h2
  rcases (Int.mul_eq_zero).mp hmul with h | h
  · exact absurd h (by decide : (2 : Int) ≠ 0)
  · exact h

theorem TQ_sq_on_W35 {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (u : Fin 42 → Int)
    (hu : ∀ i : Fin 7, sumI (fun o => (E i o : Int) * u o) = 0) :
    sumI u = 0 ∧
      (∀ o, Z2QuotientMod7.mulV (TQ Q) (Z2QuotientMod7.mulV (TQ Q) u) o =
        -7 * Z2QuotientMod7.mulV (TQ Q) u o) ∧
      (∀ o, (7 : Int) ∣ Z2QuotientMod7.mulV (TQ Q) (Z2QuotientMod7.mulV (TQ Q) u) o) := by
  have hsum := W35_sum_zero u hu
  have hsq : ∀ o, Z2QuotientMod7.mulV (TQ Q) (Z2QuotientMod7.mulV (TQ Q) u) o =
      -7 * Z2QuotientMod7.mulV (TQ Q) u o := by
    intro o
    have hid := TQ_sq_add_7TQ h o
    have hswap : Z2QuotientMod7.mulV (TQ Q) (Z2QuotientMod7.mulV (TQ Q) u) o =
        sumI (fun o' => sumI (fun w => TQ Q o w * TQ Q w o') * u o') := by
      unfold Z2QuotientMod7.mulV
      rw [sumI_congr (fun w => (sumI_mul_left (TQ Q o w) (fun o' => TQ Q w o' * u o')).symm),
        sumI_swap]
      apply sumI_congr
      intro o'
      rw [sumI_congr (fun w => by rw [← Int.mul_assoc]), sumI_mul_right]
    rw [hswap]
    have happ : sumI (fun o' => sumI (fun w => TQ Q o w * TQ Q w o') * u o') =
        sumI (fun o' => (4 * Jm o o' - Mi o o' - 7 * TQ Q o o') * u o') := by
      apply sumI_congr
      intro o'
      have heq : sumI (fun w => TQ Q o w * TQ Q w o') =
          (4 * Jm o o' - Mi o o') - 7 * TQ Q o o' := by
        have h7 := hid o'
        calc sumI (fun w => TQ Q o w * TQ Q w o')
            = sumI (fun w => TQ Q o w * TQ Q w o') + 7 * TQ Q o o' - 7 * TQ Q o o' := by
              rw [Int.add_sub_cancel]
          _ = (4 * Jm o o' - Mi o o') - 7 * TQ Q o o' := by rw [h7]
      rw [heq]
    rw [happ, sumI_congr (fun o' => Int.sub_mul _ _ (u o')), Z2QuotientSpectrum.sumI_sub]
    have h4 : sumI (fun o' => (4 * Jm o o' - Mi o o') * u o') = 0 := by
      rw [sumI_congr (fun o' => Int.sub_mul (4 * Jm o o') (Mi o o') (u o')),
        Z2QuotientSpectrum.sumI_sub]
      have hJ : sumI (fun o' => 4 * Jm o o' * u o') = 4 * sumI u := by
        unfold Jm
        rw [sumI_congr (fun o' => by rw [Int.mul_one]), sumI_mul_left]
      have hM : sumI (fun o' => Mi o o' * u o') = 0 := by
        have hMi : ∀ o', Mi o o' =
            sumI (fun v : Fin 7 => (E v o : Int) * (E v o' : Int)) := by
          intro o'
          rw [Mi_sum]
        rw [sumI_congr (fun o' => by rw [hMi o', (sumI_mul_right
          (fun v => (E v o : Int) * (E v o' : Int)) (u o')).symm])]
        rw [sumI_swap]
        have hinner : ∀ v : Fin 7, sumI (fun a =>
            (E v o : Int) * (E v a : Int) * u a) = 0 := by
          intro v
          rw [sumI_congr (fun a => Int.mul_assoc ((E v o : Int)) ((E v a : Int)) (u a)),
            sumI_mul_left, hu v, Int.mul_zero]
        rw [sumI_congr hinner, sumI_zero]
      rw [hJ, hM, W35_sum_zero u hu, Int.mul_zero, Int.sub_zero]
    rw [h4, Int.zero_sub]
    rw [sumI_congr (fun o' => Int.mul_assoc 7 (TQ Q o o') (u o')), sumI_mul_left]
    unfold Z2QuotientMod7.mulV
    rw [← Int.neg_mul]
  refine ⟨hsum, hsq, ?_⟩
  intro o
  rw [hsq o]
  exact ⟨-(Z2QuotientMod7.mulV (TQ Q) u o), by rw [Int.neg_mul, ← Int.mul_neg]⟩

theorem TQ_bockstein_dvd {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (u v : Fin 42 → Int)
    (hu : ∀ o, (7 : Int) ∣ Z2QuotientMod7.mulV (TQ Q) u o)
    (hv : ∀ o, (7 : Int) ∣ Z2QuotientMod7.mulV (TQ Q) v o) :
    (7 : Int) ∣ sumI (fun o => u o * Z2QuotientMod7.mulV (TQ Q) v o) := by
  have _hv := hv
  have hmove : sumI (fun o => u o * Z2QuotientMod7.mulV (TQ Q) v o) =
      sumI (fun o => Z2QuotientMod7.mulV (TQ Q) u o * v o) := by
    unfold Z2QuotientMod7.mulV
    rw [sumI_congr (fun o => (sumI_mul_left (u o) (fun w => TQ Q o w * v w)).symm), sumI_swap]
    apply sumI_congr
    intro w
    rw [sumI_congr (fun o => by
      rw [TQ_symm h o w, ← Int.mul_assoc, Int.mul_comm (u o) (TQ Q w o)]), sumI_mul_right]
  rw [hmove]
  apply Z2QuotientMod7.sumI_dvd
  intro o
  exact dvd_mul_any_right (hu o)

theorem TQ_bockstein_rad {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (u v : Fin 42 → Int)
    (hu : ∀ o, Z2QuotientMod7.mulV (TQ Q) u o = 0) :
    sumI (fun o => u o * Z2QuotientMod7.mulV (TQ Q) v o) = 0 := by
  have hmove : sumI (fun o => u o * Z2QuotientMod7.mulV (TQ Q) v o) =
      sumI (fun o => Z2QuotientMod7.mulV (TQ Q) u o * v o) := by
    unfold Z2QuotientMod7.mulV
    rw [sumI_congr (fun o => (sumI_mul_left (u o) (fun w => TQ Q o w * v w)).symm), sumI_swap]
    apply sumI_congr
    intro w
    rw [sumI_congr (fun o => by
      rw [TQ_symm h o w, ← Int.mul_assoc, Int.mul_comm (u o) (TQ Q w o)]), sumI_mul_right]
  rw [hmove, sumI_congr (fun o => by rw [hu o, Int.zero_mul]), sumI_zero]

/-! ## 7. Entrywise coupling of `Q` and `S` -/

theorem coupled_QS_sq {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    S o o' * S o o' = 2 * (Q o o' : Int) - (Q o o' : Int) * (Q o o' : Int) := by
  have hle : Q o o' ≤ 2 := Q_le h o o'
  have hc : Q o o' = 0 ∨ Q o o' = 1 ∨ Q o o' = 2 := by omega
  rcases hc with h0 | h1 | h2
  · rcases sys_Srange h o o' with hs | hs | hs
    · have hq := (sys_link h o o').mpr (by rw [hs]; decide)
      rw [h0] at hq
      exact absurd hq (by decide)
    · rw [hs, h0]
      decide
    · have hq := (sys_link h o o').mpr (by rw [hs]; decide)
      rw [h0] at hq
      exact absurd hq (by decide)
  · rcases sys_Srange h o o' with hs | hs | hs
    · rw [hs, h1]
      decide
    · have hne := (sys_link h o o').mp h1
      rw [hs] at hne
      exact absurd hne (by decide)
    · rw [hs, h1]
      decide
  · rcases sys_Srange h o o' with hs | hs | hs
    · have hq := (sys_link h o o').mpr (by rw [hs]; decide)
      rw [h2] at hq
      exact absurd hq (by decide)
    · rw [hs, h2]
      decide
    · have hq := (sys_link h o o').mpr (by rw [hs]; decide)
      rw [h2] at hq
      exact absurd hq (by decide)

/-! ## 8. Characteristic norm modulo 8, and the oddity cut -/

def gamma8 : Bool :=
  (sumI (fun i : Fin 7 =>
    sumI (fun o : Fin 42 => g i o) * sumI (fun o : Fin 42 => g i o))) % 8 == 4

theorem gamma8_ok : gamma8 = true := by
  decide +kernel

theorem sumG_eq_sq :
    sumI (fun o : Fin 42 => sumI (fun o' => G o o')) =
      sumI (fun i : Fin 7 => sumI (fun o => g i o) * sumI (fun o => g i o)) := by
  have h1 : sumI (fun o => sumI (fun o' => G o o')) =
      sumI (fun o => sumI (fun o' => sumI (fun i : Fin 7 => g i o * g i o'))) := by
    apply sumI_congr
    intro o
    apply sumI_congr
    intro o'
    rfl
  rw [h1, sumI_congr (fun o => sumI_swap (fun o' i => g i o * g i o')), sumI_swap]
  apply sumI_congr
  intro i
  have hfac : ∀ o, sumI (fun o' => g i o * g i o') = g i o * sumI (fun o' => g i o') := by
    intro o
    rw [sumI_mul_left]
  rw [sumI_congr hfac, sumI_mul_right]

theorem sumG_mod8 : (sumI (fun o : Fin 42 => sumI (fun o' => G o o'))) % 8 = 4 := by
  rw [sumG_eq_sq]
  have h := gamma8_ok
  unfold gamma8 at h
  exact beq_iff_eq.mp h

theorem row_sum_even {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) : (2 : Int) ∣ sumI (fun w => S o w) := by
  have hent : ∀ w, (2 : Int) ∣ S o w * S o w - S o w := by
    intro w
    rcases sys_Srange h o w with hs | hs | hs
    · rw [hs]; exact ⟨1, by decide⟩
    · rw [hs]; exact ⟨0, by decide⟩
    · rw [hs]; exact ⟨0, by decide⟩
  have hsum := Z2QuotientMod7.sumI_dvd 2 hent
  have hsub := sumI_sub (fun w => S o w * S o w) (fun w => S o w)
  have h10 : sumI (fun w => S o w * S o w) = 10 := row_square h o
  obtain ⟨t, ht⟩ := hsum
  have hdiff : sumI (fun w => S o w * S o w) - sumI (fun w => S o w) = 2 * t := by
    rw [← hsub, ht]
  rw [h10] at hdiff
  refine ⟨5 - t, ?_⟩
  have hten : (10 : Int) = 2 * 5 := by decide
  rw [hten] at hdiff
  omega

def rowSumS (S : Fin 42 → Fin 42 → Int) (o : Fin 42) : Int :=
  sumI (fun o' => S o o')

theorem sum_S_balance {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) :
    sumI (fun o => rowSumS S o * rowSumS S o) + sumI (rowSumS S) =
      504 - sumI (fun o => sumI (fun o' => G o o')) := by
  have hreorder : sumI (fun o => sumI (fun o' => sumI (fun w => S o w * S w o'))) =
      sumI (fun w => rowSumS S w * rowSumS S w) := by
    rw [sumI_congr (fun o => sumI_swap (fun o' w => S o w * S w o')), sumI_swap]
    apply sumI_congr
    intro w
    have hfac : ∀ o, sumI (fun o' => S o w * S w o') = S o w * rowSumS S w := by
      intro o
      unfold rowSumS
      rw [sumI_mul_left]
    rw [sumI_congr hfac]
    have hsym : ∀ o, S o w = S w o := fun o => sys_Ssym h o w
    rw [sumI_congr (fun o => by rw [hsym o]), sumI_mul_right]
    rfl
  have hdiag : sumI (fun o : Fin 42 => sumI (fun o' : Fin 42 =>
      if o = o' then (12 : Int) else 0)) = 504 := by
    have hone : ∀ o : Fin 42, sumI (fun o' : Fin 42 => if o = o' then (12 : Int) else 0) = 12 := by
      intro o
      have hc : ∀ o', (if o = o' then (12 : Int) else 0) = if o' = o then 12 else 0 := by
        intro o'
        if ho : o = o' then
          rw [if_pos ho, if_pos ho.symm]
        else
          rw [if_neg ho, if_neg (Ne.symm ho)]
      rw [sumI_congr hc, sumI_single]
    rw [sumI_congr hone, sumI_const (n := 42)]
    decide
  have happ : sumI (fun o => sumI (fun o' =>
      sumI (fun w => S o w * S w o') + S o o')) =
      sumI (fun o => sumI (fun o' => (if o = o' then (12 : Int) else 0) - G o o')) := by
    apply sumI_congr
    intro o
    apply sumI_congr
    intro o'
    exact system_S h o o'
  rw [sumI_congr (fun o => sumI_add _ _), sumI_add] at happ
  rw [hreorder] at happ
  have hSsum : sumI (fun o => sumI (fun o' => S o o')) = sumI (rowSumS S) := rfl
  rw [hSsum] at happ
  have hR : sumI (fun o => sumI (fun o' => (if o = o' then (12 : Int) else 0) - G o o')) =
      504 - sumI (fun o => sumI (fun o' => G o o')) := by
    rw [sumI_congr (fun o => Z2QuotientSpectrum.sumI_sub _ _), Z2QuotientSpectrum.sumI_sub, hdiag]
  rw [hR] at happ
  exact happ

theorem char_norm_sys_mod8_cf {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) :
    (126 - sumI (fun o => sumI (fun o' => S o o'))) % 8 = 2 := by
  have hSigma : sumI (fun o => sumI (fun o' => S o o')) = sumI (rowSumS S) := rfl
  have h8each : ∀ o, (8 : Int) ∣ rowSumS S o * rowSumS S o - 2 * rowSumS S o := by
    intro o
    exact eight_dvd_even_sq (rowSumS S o) (by
      unfold rowSumS
      exact row_sum_even h o)
  have h8sum := Z2QuotientMod7.sumI_dvd 8 h8each
  have hsub := sumI_sub (fun o => rowSumS S o * rowSumS S o) (fun o => 2 * rowSumS S o)
  obtain ⟨t1, ht1⟩ := h8sum
  have hsq : sumI (fun o => rowSumS S o * rowSumS S o) - 2 * sumI (rowSumS S) = 8 * t1 := by
    have h2 : sumI (fun o => 2 * rowSumS S o) = 2 * sumI (rowSumS S) := sumI_mul_left 2 _
    rw [← h2, ← hsub, ht1]
  have hbal := sum_S_balance h
  have h3 : 3 * sumI (rowSumS S) = 504 - sumI (fun o => sumI (fun o' => G o o')) - 8 * t1 := by
    omega
  have hGdvd : (8 : Int) ∣ sumI (fun o => sumI (fun o' => G o o')) - 4 := by
    have hmod := sumG_mod8
    have hrepr : sumI (fun o => sumI (fun o' => G o o')) =
        8 * (sumI (fun o => sumI (fun o' => G o o')) / 8) +
          sumI (fun o => sumI (fun o' => G o o')) % 8 :=
      (Int.mul_ediv_add_emod _ 8).symm
    rw [hmod] at hrepr
    refine ⟨sumI (fun o => sumI (fun o' => G o o')) / 8, ?_⟩
    omega
  obtain ⟨t2, ht2⟩ := hGdvd
  have h504 : (504 : Int) = 8 * 63 := by decide
  have hlin : 3 * sumI (rowSumS S) - 4 = 8 * (62 - t2 - t1) := by
    have hGeq : sumI (fun o => sumI (fun o' => G o o')) = 8 * t2 + 4 := by
      have h := ht2
      omega
    rw [h3, h504, hGeq]
    have hstep : (8 : Int) * 63 - (8 * t2 + 4) - 8 * t1 - 4 =
        (8 : Int) * 63 - 8 * t2 - 8 * t1 - 8 := by omega
    rw [hstep]
    have hfac : (8 : Int) * 63 - 8 * t2 - 8 * t1 - 8 = 8 * (63 - t2 - t1 - 1) := by omega
    rw [hfac]
    have h62 : (63 : Int) - t2 - t1 - 1 = 62 - t2 - t1 := by omega
    rw [h62]
  have hnine : 3 * (3 * sumI (rowSumS S) - 4) = 9 * sumI (rowSumS S) - 12 := by
    omega
  have hnine' : 9 * sumI (rowSumS S) - 12 =
      (sumI (rowSumS S) - 4) + 8 * (sumI (rowSumS S) - 1) := by
    omega
  have hdiv : (8 : Int) ∣ sumI (rowSumS S) - 4 := by
    have hmul := hnine
    rw [hlin, hnine'] at hmul
    refine ⟨3 * (62 - t2 - t1) - (sumI (rowSumS S) - 1), ?_⟩
    omega
  obtain ⟨r, hr⟩ := hdiv
  have hr' : sumI (rowSumS S) = 8 * r + 4 := by
    have h := hr
    omega
  rw [hSigma, hr']
  have h122 : (126 : Int) - (8 * r + 4) = 8 * (15 - r) + 2 := by
    have h : (126 : Int) - (8 * r + 4) = 122 - 8 * r := by omega
    rw [h]
    have h2 : (122 : Int) - 8 * r = 8 * (15 - r) + 2 := by omega
    rw [h2]
  rw [h122, Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by decide) (by decide)]

theorem oddity_N_rank_le_13 :
    ∀ kN : Fin 16, ∀ eps : Bool,
      ((if kN.val = 0 then (22 : Int) else
          22 + 6 * (kN.val : Int) + (if eps then 0 else 4)) % 8 = 2) ↔
        (kN.val % 2 = 0 ∧ 2 ≤ kN.val ∧ (eps = true ↔ kN.val % 4 = 2)) := by
  decide

theorem oddity_r_le_13 (kN : Fin 16) (eps : Bool)
    (hmod : (if kN.val = 0 then (22 : Int) else
        22 + 6 * (kN.val : Int) + (if eps then 0 else 4)) % 8 = 2) :
    let r := 15 - kN.val
    r % 2 = 1 ∧ r ≤ 13 ∧ (r = 13 → eps = true) := by
  intro r
  have hiff := (oddity_N_rank_le_13 kN eps).mp hmod
  rcases hiff with ⟨hev, hge, heps⟩
  refine ⟨?_, ?_, ?_⟩
  · have hclear : kN.val % 2 = 0 := hev
    clear heps
    omega
  · clear heps
    omega
  · intro hr
    have hk : kN.val = 2 := by
      clear heps
      omega
    rw [hk] at heps
    exact heps.mpr (by decide)

end Z2Mod7Frame
end Matrix99

#print axioms Matrix99.Z2Mod7Frame.nat_consec_even
#print axioms Matrix99.Z2Mod7Frame.int_two_dvd_mul_pred
#print axioms Matrix99.Z2Mod7Frame.two_mul_two
#print axioms Matrix99.Z2Mod7Frame.expand_even_square
#print axioms Matrix99.Z2Mod7Frame.eight_dvd_even_sq
#print axioms Matrix99.Z2Mod7Frame.mul_two_seven
#print axioms Matrix99.Z2Mod7Frame.mul_neg_two
#print axioms Matrix99.Z2Mod7Frame.sum2
#print axioms Matrix99.Z2Mod7Frame.fin2_eq
#print axioms Matrix99.Z2Mod7Frame.one_ne_zero_fin2
#print axioms Matrix99.Z2Mod7Frame.fin1_zero
#print axioms Matrix99.Z2Mod7Frame.sumI_last
#print axioms Matrix99.Z2Mod7Frame.sumI_indicator
#print axioms Matrix99.Z2Mod7Frame.gram_basis
#print axioms Matrix99.Z2Mod7Frame.dvd_self_sub
#print axioms Matrix99.Z2Mod7Frame.MsS_entry
#print axioms Matrix99.Z2Mod7Frame.MsS_eq_S_mul_Sm
#print axioms Matrix99.Z2Mod7Frame.sum_if7
#print axioms Matrix99.Z2Mod7Frame.Pblk_inl_inl
#print axioms Matrix99.Z2Mod7Frame.Pblk_inl_inr
#print axioms Matrix99.Z2Mod7Frame.Pblk_inr_inl
#print axioms Matrix99.Z2Mod7Frame.Pblk_inr_inr
#print axioms Matrix99.Z2Mod7Frame.Mp_schur_inl_inl
#print axioms Matrix99.Z2Mod7Frame.Mp_schur_inl_inr
#print axioms Matrix99.Z2Mod7Frame.Mp_schur_inr_inl
#print axioms Matrix99.Z2Mod7Frame.schur_BB_expanded
#print axioms Matrix99.Z2Mod7Frame.MsS_combo
#print axioms Matrix99.Z2Mod7Frame.Mp_schur_inr_inr
#print axioms Matrix99.Z2Mod7Frame.Mp_schur_inl_inr_dvd
#print axioms Matrix99.Z2Mod7Frame.Mp_schur_inr_inl_dvd
#print axioms Matrix99.Z2Mod7Frame.Mp_schur_inr_inr_dvd
#print axioms Matrix99.Z2Mod7Frame.MsS_mul_g_zero
#print axioms Matrix99.Z2Mod7Frame.q_contract
#print axioms Matrix99.Z2Mod7Frame.mulR2_eval
#print axioms Matrix99.Z2Mod7Frame.dvd_mul_any_right
#print axioms Matrix99.Z2Mod7Frame.dvd_mul_any_left
#print axioms Matrix99.Z2Mod7Frame.symm_border_rank_jump_inv
#print axioms Matrix99.Z2Mod7Frame.mulR1_eval
#print axioms Matrix99.Z2Mod7Frame.symm_border_schur_inv
#print axioms Matrix99.Z2Mod7Frame.padU_cast
#print axioms Matrix99.Z2Mod7Frame.padU_last
#print axioms Matrix99.Z2Mod7Frame.eLast_last
#print axioms Matrix99.Z2Mod7Frame.eLast_cast
#print axioms Matrix99.Z2Mod7Frame.eCast_self
#print axioms Matrix99.Z2Mod7Frame.gram_cast
#print axioms Matrix99.Z2Mod7Frame.border_cong_M2
#print axioms Matrix99.Z2Mod7Frame.MsQ_entry
#print axioms Matrix99.Z2Mod7Frame.MsQ_mate_sum_diag
#print axioms Matrix99.Z2Mod7Frame.MsQ_mate_sum_mod7_iff_K
#print axioms Matrix99.Z2Mod7Frame.MsQ_r00_no_mate_sum_ker
#print axioms Matrix99.Z2Mod7Frame.TQ_symm
#print axioms Matrix99.Z2Mod7Frame.TQ_sq_add_7TQ
#print axioms Matrix99.Z2Mod7Frame.W35_sum_zero
#print axioms Matrix99.Z2Mod7Frame.TQ_sq_on_W35
#print axioms Matrix99.Z2Mod7Frame.TQ_bockstein_dvd
#print axioms Matrix99.Z2Mod7Frame.TQ_bockstein_rad
#print axioms Matrix99.Z2Mod7Frame.coupled_QS_sq
#print axioms Matrix99.Z2Mod7Frame.gamma8_ok
#print axioms Matrix99.Z2Mod7Frame.sumG_eq_sq
#print axioms Matrix99.Z2Mod7Frame.sumG_mod8
#print axioms Matrix99.Z2Mod7Frame.row_sum_even
#print axioms Matrix99.Z2Mod7Frame.sum_S_balance
#print axioms Matrix99.Z2Mod7Frame.char_norm_sys_mod8_cf
#print axioms Matrix99.Z2Mod7Frame.oddity_N_rank_le_13
#print axioms Matrix99.Z2Mod7Frame.oddity_r_le_13
