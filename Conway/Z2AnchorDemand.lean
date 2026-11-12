/-
  Module: `Conway/Z2AnchorDemand.lean` (task X1 of the audit of 2026-11-11)

  A non-definitional extraction of the 420-row bucket system of `Conway/Z2ExtractSys.lean`
  from a `QuotientSystem Q S`.

  `ExtractSys.h_rows` holds by unfolding, because `ExtractSys.sysB S i` is *defined* as
  `Σ_e (sysAu i e · u_e + sysAv i e · v_e)` with `u = extractU S pairO1 pairO2`,
  `v = extractV S pairO1 pairO2` (audit fact F1).  Here the right-hand side is a demand
  `anchorB Q S i` computed from data other than the Kneser variables:

  * `anchorCount Q S i`: for the row orbit `o = rowOrbit i`, the external line
    `k = rowLine i` and the side `s = rowSide i`, the sum over the non-Kneser orbits `w`
    (`Mq o w ≠ 0`) with `E k w = 1` of `(Q o w + g k w · S o w) / 2` (side 0) or
    `(Q o w - g k w · S o w) / 2` (side 1), written without division as
    `cU · xU + cV · xV`;
  * `partnerCount Q i`: the number of Kneser orbits `w` (`Mq o w = 0`) with `E k w = 1` and
    `Q o w = 2`, i.e. 1 if the partner orbit of `o` is Kneser to `o` and lies on line `k`,
    else 0;
  * `anchorB Q S i = 2 - anchorCount Q S i - partnerCount Q i`.

  This is `d_± = 2 - τ - (s⁺ ± s⁻)/2` of note 65 §2.2, with `τ = partnerCount`.
  Partner pairs (audit fact F9): in Lean a Kneser partner pair has `Q = 2`, `S = 0`, so
  `u = v = 0` there; its contribution 1 to the bucket moves into `anchorB` through
  `partnerCount`.

  Status (read from the `#print axioms` lines at the end of the file, 2026-11-11, Lean 4.33.1,
  `lake env lean -M2048 -j1` under scratch/lead_bounded_20261007.py): every theorem listed below
  is PROVED (choice-free) with axioms [propext, Quot.sound]; the bridges are PROVED
  (choice-free) as implications.  `pt_plus`, `pt_minus`, `pt_kneser` use no axioms;
  `E_le_one`, `extLine_external` (kernel tables): [propext].  0 `sorry`.

  Main results:
  * `anchor_rows`: for every `QuotientSystem Q S` and every row `i`,
    `Σ_e (sysAu i e · u_e + sysAv i e · v_e) = anchorB Q S i`.  The proof uses (Ue) and (So)
    through `kneserDemandPlus_eq` / `kneserDemandMinus_eq`, the entry constraints of `S`
    and the link `Q = 1 ↔ S ≠ 0`, the symmetry of `S`, and a reindexing of the 420 pairs
    `kneserPairs` incident to `o` as the 20 Kneser orbits `w` of `o` (`kneser_reindex`).
  * `anchor_count_sum`: `kneserLHS + anchorCount + partnerCount = 2`, hence
    `anchorCount + partnerCount ≤ 2` (no truncation in `anchorB`) and `anchorB ≤ 2`.
  * `anchorB_local`: `anchorB Q S i` depends only on the non-Kneser entries of row
    `rowOrbit i` of `(Q, S)` and on which Kneser entries of that row equal 2.
  * `anchor_farkas_impossible`, `no_quotient_system_of_anchor_farkas`,
    `no_quotient_system_of_demand_cover`, `no_quotient_system_of_certificate_list`.

  What this does NOT give.  `anchorSys_satisfied` shows that `(extractU, extractV)` satisfies
  `⟨sysAu, sysAv, anchorB Q S⟩` for every quotient system, so `anchorB Q S` is always of the
  form `A · x` with binary `x`, `u + v ≤ 1`.  A Farkas certificate against `anchorB Q S`
  therefore never exists for an actual quotient system, and every bridge below is an
  implication whose hypotheses together are equivalent to `¬ ∃ Q S, QuotientSystem Q S`.
  The gain over `ExtractSys.h_rows` is only that the demand is now a function of the
  anchor data and the partner orbit, so a refutation can be split into (i) proven
  constraints on `anchorB Q S` (a set `𝓑` containing every realizable anchor demand) and
  (ii) Farkas certificates for every `b ∈ 𝓑`.  Finding such a `𝓑` (task X2) is PENDING.
  Nothing here proves hZ2.
-/
import Conway.Z2ExtractSys

namespace Conway99.AnchorDemand
open Matrix99
open ConwayOrbit
open Matrix99.Z2Quotient
open Conway99.Z2QuotientBridge (sumRange BucketSystem420 SatisfiesBucketSystem
  kneserDemandPlus kneserDemandMinus anchorDemandPlus anchorDemandMinus
  kneserDemandPlus_eq kneserDemandMinus_eq sumI_natCast no_quotient_system_of_farkas_conflict)
open Conway99.Z2K5Propagator (sumRangeI pairCapZ dualCuZ dualCvZ totalDualDemandZ
  global_farkas_integer_conflict)
open Conway99.ExtractSys (sysAu sysAv pairO1 pairO2 kneserPairs kneserPairs_len rowOrbit
  rowLine rowSide rowLineIdx extLine g_spec verifyFarkasBool verifyFarkasBool_sound
  bilinear_dual_transpose_eq extract_uv_binary)

/-! ## Part 1: finite sums -/

/-- PROVED (choice-free). -/
theorem sumRange_succ_left (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun e => f (e + 1)) := by
  induction n with
  | zero => show 0 + f 0 = f 0 + 0; rw [Nat.zero_add, Nat.add_zero]
  | succ m ih =>
    rw [show sumRange (m + 1 + 1) f = sumRange (m + 1) f + f (m + 1) from rfl, ih,
      show sumRange (m + 1) (fun e => f (e + 1)) =
        sumRange m (fun e => f (e + 1)) + f (m + 1) from rfl, Nat.add_assoc]

/-- `sumRange` over the indices of a list is the sum of the mapped list.
    PROVED (choice-free). -/
theorem sumRange_getD {α : Type} (L : List α) (f : α → Nat) (d : α) :
    sumRange L.length (fun e => f (L.getD e d)) = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.length_cons, sumRange_succ_left, List.map_cons, List.sum_cons]
    show f a + sumRange t.length (fun e => f (t.getD e d)) = _
    rw [ih]

/-- PROVED (choice-free). -/
theorem sum_map_flatMap {α β : Type} (L : List α) (h : α → List β) (F : β → Nat) :
    ((L.flatMap h).map F).sum = (L.map (fun a => ((h a).map F).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- PROVED (choice-free). -/
theorem sum_map_filterMap {β γ : Type} (L : List β) (f : β → Option γ) (F : γ → Nat) :
    ((L.filterMap f).map F).sum = (L.map (fun b => (f b).elim 0 F)).sum := by
  induction L with
  | nil => rfl
  | cons b t ih =>
    cases hf : f b with
    | none =>
      rw [List.filterMap_cons_none hf, ih, List.map_cons, List.sum_cons, hf]
      show _ = 0 + _
      rw [Nat.zero_add]
    | some c =>
      rw [List.filterMap_cons_some hf, List.map_cons, List.sum_cons, ih, List.map_cons,
        List.sum_cons, hf]
      rfl

/-- PROVED (choice-free). -/
theorem sumFin_congr' {n : Nat} {f h : Fin n → Nat} (H : ∀ w, f w = h w) :
    sumFin f = sumFin h :=
  congrArg sumFin (funext H)

/-- PROVED (choice-free). -/
theorem list_sum_add' {α : Type} (L : List α) (f h : α → Nat) :
    (L.map (fun x => f x + h x)).sum = (L.map f).sum + (L.map h).sum := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, ih]
    omega

/-- PROVED (choice-free). -/
theorem sumFin_add' {n : Nat} (f h : Fin n → Nat) :
    sumFin (fun w => f w + h w) = sumFin f + sumFin h :=
  list_sum_add' (List.finRange n) f h

/-- PROVED (choice-free). -/
theorem list_sum_mul2 {α : Type} (L : List α) (f : α → Nat) :
    (L.map (fun x => 2 * f x)).sum = 2 * (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Nat.mul_add]

/-- PROVED (choice-free). -/
theorem sumFin_mul2 {n : Nat} (f : Fin n → Nat) :
    sumFin (fun w => 2 * f w) = 2 * sumFin f :=
  list_sum_mul2 (List.finRange n) f

/-- PROVED (choice-free). -/
theorem list_sum_zero {α : Type} (L : List α) : (L.map (fun _ => (0 : Nat))).sum = 0 := by
  induction L with
  | nil => rfl
  | cons x t ih => rw [List.map_cons, List.sum_cons, ih]

/-- PROVED (choice-free). -/
theorem sum_delta_not_mem {α : Type} [DecidableEq α] (L : List α) (o : α) (C : Nat)
    (h : o ∉ L) : (L.map (fun a => if a = o then C else 0)).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons]
    have hao : a ≠ o := fun e => h (e ▸ List.mem_cons_self)
    have ht : o ∉ t := fun m => h (List.mem_cons_of_mem a m)
    rw [if_neg hao, ih ht]

/-- PROVED (choice-free). -/
theorem sum_delta {α : Type} [DecidableEq α] (L : List α) (o : α) (C : Nat)
    (hn : L.Nodup) (h : o ∈ L) : (L.map (fun a => if a = o then C else 0)).sum = C := by
  induction L with
  | nil => exact absurd h List.not_mem_nil
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hn
    if hao : a = o then
      subst hao
      rw [if_pos rfl, sum_delta_not_mem t a C hn.1, Nat.add_zero]
    else
      have ht : o ∈ t := by
        rcases List.mem_cons.mp h with e | m
        · exact absurd e.symm hao
        · exact m
      rw [if_neg hao, ih hn.2 ht, Nat.zero_add]

/-- PROVED (choice-free). -/
theorem sumFin_delta {n : Nat} (o : Fin n) (C : Nat) :
    sumFin (fun a : Fin n => if a = o then C else 0) = C :=
  sum_delta (List.finRange n) o C (List.nodup_finRange n) (List.mem_finRange o)

/-- PROVED (choice-free). -/
theorem sumFin_ite_const {n : Nat} (c : Prop) [Decidable c] (G : Fin n → Nat) :
    sumFin (fun b => if c then G b else 0) = if c then sumFin G else 0 := by
  if hc : c then
    rw [if_pos hc]
    exact sumFin_congr' (fun b => if_pos hc)
  else
    rw [if_neg hc]
    rw [sumFin_congr' (fun b => (if_neg hc : (if c then G b else 0) = 0))]
    exact list_sum_zero (List.finRange n)

/-! ## Part 2: reindexing the Kneser pairs incident to an orbit -/

/-- Mq is symmetric.  PROVED (choice-free). -/
theorem Mq_symm' (a b : Fin 42) : Mq a b = Mq b a := by
  unfold Mq
  exact sumFin_congr' (fun v => Nat.mul_comm _ _)

/-- The Kneser test used by `kneserPairs`. -/
def kn (a b : Fin 42) : Bool := decide (a.val < b.val) && (Mq a b == 0)

/-- The 420-term sum over `kneserPairs` as a double sum over `Fin 42 × Fin 42`.
    PROVED (choice-free). -/
theorem kneserPairs_sum (F : Fin 42 → Fin 42 → Nat) :
    sumRange 420 (fun e => F (pairO1 e) (pairO2 e)) =
      sumFin (fun a => sumFin (fun b => if kn a b then F a b else 0)) := by
  have h1 := sumRange_getD kneserPairs (fun p => F p.1 p.2) (⟨0, by decide⟩, ⟨0, by decide⟩)
  rw [kneserPairs_len] at h1
  have h1' : sumRange 420 (fun e => F (pairO1 e) (pairO2 e)) =
      (kneserPairs.map (fun p => F p.1 p.2)).sum := h1
  rw [h1']
  unfold kneserPairs
  rw [sum_map_flatMap]
  unfold sumFin
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [sum_map_filterMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  show Option.elim (if kn a b = true then some (a, b) else none) 0 (fun p => F p.1 p.2) = _
  cases kn a b <;> rfl

/-- The pair term of row orbit `o`: nonzero only on pairs meeting `o`, evaluated at the other
    orbit `w` and the pair entry of `S`. -/
def pairTerm (o : Fin 42) (H : Fin 42 → Int → Nat) (S : Fin 42 → Fin 42 → Int)
    (a b : Fin 42) : Nat :=
  if (a == o || b == o) then H (if a == o then b else a) (S a b) else 0

/-- PROVED (choice-free). -/
theorem beq_false_of_ne' {a o : Fin 42} (h : a ≠ o) : (a == o) = false := by
  cases hb : (a == o) with
  | false => rfl
  | true => exact absurd (beq_iff_eq.mp hb) h

/-- Pointwise split of a pair term into the two orientations.  PROVED (choice-free). -/
theorem pairTerm_split (o : Fin 42) (H : Fin 42 → Int → Nat) (S : Fin 42 → Fin 42 → Int)
    (a b : Fin 42) :
    (if kn a b then pairTerm o H S a b else 0) =
      (if a = o then (if kn o b then H b (S o b) else 0) else 0) +
      (if b = o then (if kn a o then H a (S a o) else 0) else 0) := by
  unfold pairTerm
  if ha : a = o then
    subst ha
    have hself : (a == a) = true := beq_iff_eq.mpr rfl
    rw [hself, Bool.true_or, if_pos rfl, if_pos rfl]
    if hb : b = a then
      subst hb
      have hk : kn b b = false := by
        unfold kn
        rw [decide_eq_false (Nat.lt_irrefl b.val), Bool.false_and]
      rw [hk, if_pos rfl]
      rfl
    else
      rw [if_neg hb, Nat.add_zero, if_pos (rfl : a = a)]
  else
    have hao : (a == o) = false := beq_false_of_ne' ha
    rw [hao, Bool.false_or, if_neg ha, Nat.zero_add]
    if hb : b = o then
      subst hb
      have hself : (b == b) = true := beq_iff_eq.mpr rfl
      rw [hself, if_pos rfl, if_pos rfl]
      rfl
    else
      have hbo : (b == o) = false := beq_false_of_ne' hb
      rw [hbo, if_neg hb]
      cases kn a b <;> rfl

/-- Two orientations recombine into the Kneser neighbourhood of `o`.  PROVED (choice-free). -/
theorem orient_merge (o w : Fin 42) (H : Fin 42 → Int → Nat) (S : Fin 42 → Fin 42 → Int)
    (hS : S w o = S o w) :
    (if kn o w then H w (S o w) else 0) + (if kn w o then H w (S w o) else 0) =
      (if Mq o w = 0 then H w (S o w) else 0) := by
  rw [hS]
  unfold kn
  rw [Mq_symm' w o]
  if hm : Mq o w = 0 then
    have hb : (Mq o w == 0) = true := beq_iff_eq.mpr hm
    rw [hb, Bool.and_true, Bool.and_true, if_pos hm]
    have hne : o.val ≠ w.val := by
      intro e
      have hoo : o = w := Fin.ext e
      rw [← hoo, Mq_diag o] at hm
      exact absurd hm (by decide)
    if hlt : o.val < w.val then
      have hgt : ¬ (w.val < o.val) := Nat.lt_asymm hlt
      rw [decide_eq_true hlt, decide_eq_false hgt, if_pos rfl]
      rfl
    else
      have hgt : w.val < o.val := by omega
      rw [decide_eq_false hlt, decide_eq_true hgt, if_pos rfl]
      show 0 + _ = _
      rw [Nat.zero_add]
  else
    have hb : (Mq o w == 0) = false := by
      cases h : (Mq o w == 0) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp h) hm
    rw [hb, Bool.and_false, Bool.and_false, if_neg hm]
    rfl

/-- **Reindexing.** For symmetric `S`, the sum over the 420 Kneser pairs of the pair term of
    `o` equals the sum over the orbits `w` with `Mq o w = 0` (the 20 Kneser orbits of `o`).
    PROVED (choice-free). -/
theorem kneser_reindex (o : Fin 42) (H : Fin 42 → Int → Nat) (S : Fin 42 → Fin 42 → Int)
    (hS : ∀ a b, S a b = S b a) :
    sumRange 420 (fun e => pairTerm o H S (pairO1 e) (pairO2 e)) =
      sumFin (fun w => if Mq o w = 0 then H w (S o w) else 0) := by
  rw [kneserPairs_sum (pairTerm o H S)]
  rw [sumFin_congr' (fun a => sumFin_congr' (fun b => pairTerm_split o H S a b))]
  rw [sumFin_congr' (fun a => sumFin_add' _ _)]
  rw [sumFin_add']
  -- first orientation: a = o
  rw [sumFin_congr' (fun a => sumFin_ite_const (a = o)
      (fun b => if kn o b then H b (S o b) else 0))]
  rw [sumFin_delta o]
  -- second orientation: b = o
  have h2 : ∀ a : Fin 42,
      sumFin (fun b => if b = o then (if kn a o then H a (S a o) else 0) else 0) =
        (if kn a o then H a (S a o) else 0) :=
    fun a => sumFin_delta o _
  rw [sumFin_congr' h2]
  rw [← sumFin_add']
  exact sumFin_congr' (fun w => orient_merge o w H S (hS w o))

/-! ## Part 3: row data and the per-entry identities -/

/-- Coefficient of `u` (the `S = +1` indicator) in a bucket of side `s` on a line through `w`:
    the body of `sysAu`. -/
def cUv (s e : Nat) (gg : Int) : Nat :=
  if e == 1 then (if s == 0 then (if gg == 1 then 1 else 0) else (if gg == -1 then 1 else 0))
  else 0

/-- Coefficient of `v` (the `S = -1` indicator): the body of `sysAv`. -/
def cVv (s e : Nat) (gg : Int) : Nat :=
  if e == 1 then (if s == 0 then (if gg == -1 then 1 else 0) else (if gg == 1 then 1 else 0))
  else 0

/-- `Z2QuotientBridge.extractU` on entry values: 1 on a partner entry or on `S = +1`. -/
def xUv (q : Nat) (σ : Int) : Nat := if q = 2 then 1 else if q = 1 ∧ σ = 1 then 1 else 0

/-- `Z2QuotientBridge.extractV` on entry values: 1 on a partner entry or on `S = -1`. -/
def xVv (q : Nat) (σ : Int) : Nat := if q = 2 then 1 else if q = 1 ∧ σ = -1 then 1 else 0

/-- `ExtractSys.extractU` on an entry value. -/
def kUv (σ : Int) : Nat := if σ = 1 then 1 else 0

/-- `ExtractSys.extractV` on an entry value. -/
def kVv (σ : Int) : Nat := if σ = -1 then 1 else 0

/-- Admissible (E, g) values. -/
def EgOK (e : Nat) (gg : Int) : Prop := e = 0 ∧ gg = 0 ∨ e = 1 ∧ (gg = 1 ∨ gg = -1)

/-- Admissible (Q, S) entry values. -/
def QSOK (q : Nat) (σ : Int) : Prop :=
  q = 0 ∧ σ = 0 ∨ q = 1 ∧ (σ = 1 ∨ σ = -1) ∨ q = 2 ∧ σ = 0

/-- Plus-gauge entry identity.  PROVED (choice-free). -/
theorem pt_plus (e q : Nat) (gg σ : Int) (he : EgOK e gg) (hq : QSOK q σ) :
    ((e * q : Nat) : Int) + gg * σ = 2 * ((cUv 0 e gg * xUv q σ + cVv 0 e gg * xVv q σ : Nat) : Int) := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Minus-gauge entry identity.  PROVED (choice-free). -/
theorem pt_minus (e q : Nat) (gg σ : Int) (he : EgOK e gg) (hq : QSOK q σ) :
    ((e * q : Nat) : Int) - gg * σ = 2 * ((cUv 1 e gg * xUv q σ + cVv 1 e gg * xVv q σ : Nat) : Int) := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- On a Kneser entry, the bridge value (partner counted 1) is the `ExtractSys` value plus
    the partner indicator.  PROVED (choice-free). -/
theorem pt_kneser (s e q : Nat) (gg σ : Int) (hs : s = 0 ∨ s = 1) (he : EgOK e gg)
    (hq : QSOK q σ) :
    cUv s e gg * xUv q σ + cVv s e gg * xVv q σ =
      cUv s e gg * kUv σ + cVv s e gg * kVv σ + (if e = 1 then (if q = 2 then 1 else 0) else 0) := by
  rcases hs with rfl | rfl <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- PROVED (choice-free). -/
theorem E_le_one : ∀ (v : Fin 7) (o : Fin 42), E v o ≤ 1 := by
  decide +kernel

/-- PROVED (choice-free). -/
theorem extLine_external : ∀ (o : Fin 42) (m : Fin 5), E (extLine o m) o = 0 := by
  decide +kernel

/-- PROVED (choice-free). -/
theorem nat_le_one_cases (n : Nat) (h : n ≤ 1) : n = 0 ∨ n = 1 := by omega

/-- PROVED (choice-free). -/
theorem nat_le_two_cases (n : Nat) (h : n ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 := by omega

/-- PROVED (choice-free). -/
theorem egOK_of (k : Fin 7) (w : Fin 42) : EgOK (E k w) (g k w) := by
  rcases nat_le_one_cases (E k w) (E_le_one k w) with h | h
  · exact Or.inl ⟨h, (g_spec k w).2 h⟩
  · exact Or.inr ⟨h, (g_spec k w).1 h⟩

/-- PROVED (choice-free). -/
theorem qsOK_of {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQS : QuotientSystem Q S) (o w : Fin 42) : QSOK (Q o w) (S o w) := by
  have hle : Q o w ≤ 2 := hQS.1 o w
  have hS : S o w = -1 ∨ S o w = 0 ∨ S o w = 1 := hQS.2.2.2.2.2.2.1 o w
  have hlink : Q o w = 1 ↔ S o w ≠ 0 := hQS.2.2.2.2.2.2.2.2.2.2 o w
  rcases hS with hm | hz | hp
  · exact Or.inr (Or.inl ⟨hlink.mpr (by rw [hm]; decide), Or.inr hm⟩)
  · rcases nat_le_two_cases (Q o w) hle with h0 | h1 | h2
    · exact Or.inl ⟨h0, hz⟩
    · exact absurd hz (hlink.mp h1)
    · exact Or.inr (Or.inr ⟨h2, hz⟩)
  · exact Or.inr (Or.inl ⟨hlink.mpr (by rw [hp]; decide), Or.inl hp⟩)

/-- PROVED (choice-free). -/
theorem rowSide_cases (i : Nat) : rowSide i = 0 ∨ rowSide i = 1 := by
  have h : (i % 10) % 2 < 2 := Nat.mod_lt _ (by decide)
  have h' : rowSide i < 2 := h
  omega

/-- The row line is external to the row orbit.  PROVED (choice-free). -/
theorem rowLine_external (i : Nat) : E (rowLine i) (rowOrbit i) = 0 :=
  extLine_external (rowOrbit i) (rowLineIdx i)

/-! ## Part 4: the anchor demand -/

/-- Coefficient of `u_e` in row `i` for the other orbit `w`. -/
def cU (i : Nat) (w : Fin 42) : Nat := cUv (rowSide i) (E (rowLine i) w) (g (rowLine i) w)

/-- Coefficient of `v_e` in row `i` for the other orbit `w`. -/
def cV (i : Nat) (w : Fin 42) : Nat := cVv (rowSide i) (E (rowLine i) w) (g (rowLine i) w)

/-- The Kneser variable part of row `i`, summed over the Kneser orbits of `rowOrbit i`. -/
def kneserLHS (S : Fin 42 → Fin 42 → Int) (i : Nat) : Nat :=
  sumFin (fun w => if Mq (rowOrbit i) w = 0 then
    cU i w * kUv (S (rowOrbit i) w) + cV i w * kVv (S (rowOrbit i) w) else 0)

/-- Anchor count of row `i`: over the non-Kneser orbits `w` of `o = rowOrbit i` on the line
    `rowLine i`, the half-contribution `(Q o w ± g · S o w) / 2`. -/
def anchorCount (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) (i : Nat) : Nat :=
  sumFin (fun w => if Mq (rowOrbit i) w = 0 then 0 else
    cU i w * xUv (Q (rowOrbit i) w) (S (rowOrbit i) w) +
    cV i w * xVv (Q (rowOrbit i) w) (S (rowOrbit i) w))

/-- Partner count of row `i`: Kneser orbits `w` of `rowOrbit i` on `rowLine i` with
    `Q (rowOrbit i) w = 2`. -/
def partnerCount (Q : Fin 42 → Fin 42 → Nat) (i : Nat) : Nat :=
  sumFin (fun w => if Mq (rowOrbit i) w = 0 then
    (if E (rowLine i) w = 1 then (if Q (rowOrbit i) w = 2 then 1 else 0) else 0) else 0)

/-- The anchor demand `d = 2 - (s⁺ ± s⁻)/2 - τ` of row `i`. -/
def anchorB (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) (i : Nat) : Nat :=
  2 - anchorCount Q S i - partnerCount Q i

/-- `sysAu` in terms of `cU`.  PROVED (choice-free). -/
theorem sysAu_eq (i e : Nat) :
    sysAu i e = if (pairO1 e == rowOrbit i || pairO2 e == rowOrbit i) then
      cU i (if pairO1 e == rowOrbit i then pairO2 e else pairO1 e) else 0 := rfl

/-- `sysAv` in terms of `cV`.  PROVED (choice-free). -/
theorem sysAv_eq (i e : Nat) :
    sysAv i e = if (pairO1 e == rowOrbit i || pairO2 e == rowOrbit i) then
      cV i (if pairO1 e == rowOrbit i then pairO2 e else pairO1 e) else 0 := rfl

/-- The row-`i` summand of `ExtractSys` as a pair term.  PROVED (choice-free). -/
theorem row_term_eq (S : Fin 42 → Fin 42 → Int) (i e : Nat) :
    sysAu i e * ExtractSys.extractU S pairO1 pairO2 e +
      sysAv i e * ExtractSys.extractV S pairO1 pairO2 e =
    pairTerm (rowOrbit i) (fun w σ => cU i w * kUv σ + cV i w * kVv σ) S (pairO1 e) (pairO2 e) := by
  rw [sysAu_eq, sysAv_eq]
  unfold pairTerm
  cases (pairO1 e == rowOrbit i || pairO2 e == rowOrbit i) with
  | true => rfl
  | false =>
    show 0 * _ + 0 * _ = 0
    rw [Nat.zero_mul, Nat.zero_mul]

/-- **Reindexed row.** The `ExtractSys` row sum equals `kneserLHS`.  Uses only the symmetry
    of `S`.  PROVED (choice-free). -/
theorem row_lhs_eq (S : Fin 42 → Fin 42 → Int) (hS : ∀ a b, S a b = S b a) (i : Nat) :
    sumRange 420 (fun e => sysAu i e * ExtractSys.extractU S pairO1 pairO2 e +
      sysAv i e * ExtractSys.extractV S pairO1 pairO2 e) = kneserLHS S i := by
  have h := kneser_reindex (rowOrbit i) (fun w σ => cU i w * kUv σ + cV i w * kVv σ) S hS
  have hc : (fun e => sysAu i e * ExtractSys.extractU S pairO1 pairO2 e +
      sysAv i e * ExtractSys.extractV S pairO1 pairO2 e) =
      (fun e => pairTerm (rowOrbit i) (fun w σ => cU i w * kUv σ + cV i w * kVv σ) S
        (pairO1 e) (pairO2 e)) := funext (row_term_eq S i)
  rw [hc, h]
  rfl

/-! ## Part 5: the bucket equations from (Ue) and (So) -/

/-- PROVED (choice-free). -/
theorem pos_iff_ne' (n : Nat) (h : ¬ n = 0) : n > 0 := Nat.pos_of_ne_zero h

/-- Kneser part of the plus bucket.  PROVED (choice-free). -/
theorem kneserDemandPlus_val {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQS : QuotientSystem Q S) (i : Nat) (hs : rowSide i = 0) :
    kneserDemandPlus Q S (rowOrbit i) (rowLine i) =
      ((2 * (kneserLHS S i + partnerCount Q i) : Nat) : Int) := by
  unfold kneserDemandPlus kneserLHS partnerCount
  rw [← sumFin_add', ← sumFin_mul2, ← sumI_natCast]
  apply sumI_congr
  intro w
  if hm : Mq (rowOrbit i) w = 0 then
    rw [if_pos hm, if_pos hm, if_pos hm]
    have hp := pt_plus _ _ _ _ (egOK_of (rowLine i) w) (qsOK_of hQS (rowOrbit i) w)
    have hk := pt_kneser 0 _ _ _ _ (Or.inl rfl) (egOK_of (rowLine i) w) (qsOK_of hQS (rowOrbit i) w)
    rw [hp, hk]
    unfold cU cV
    rw [hs]
    exact (Int.natCast_mul 2 _).symm
  else
    rw [if_neg hm, if_neg hm, if_neg hm]
    rfl

/-- Kneser part of the minus bucket.  PROVED (choice-free). -/
theorem kneserDemandMinus_val {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQS : QuotientSystem Q S) (i : Nat) (hs : rowSide i = 1) :
    kneserDemandMinus Q S (rowOrbit i) (rowLine i) =
      ((2 * (kneserLHS S i + partnerCount Q i) : Nat) : Int) := by
  unfold kneserDemandMinus kneserLHS partnerCount
  rw [← sumFin_add', ← sumFin_mul2, ← sumI_natCast]
  apply sumI_congr
  intro w
  if hm : Mq (rowOrbit i) w = 0 then
    rw [if_pos hm, if_pos hm, if_pos hm]
    have hp := pt_minus _ _ _ _ (egOK_of (rowLine i) w) (qsOK_of hQS (rowOrbit i) w)
    have hk := pt_kneser 1 _ _ _ _ (Or.inr rfl) (egOK_of (rowLine i) w) (qsOK_of hQS (rowOrbit i) w)
    rw [hp, hk]
    unfold cU cV
    rw [hs]
    exact (Int.natCast_mul 2 _).symm
  else
    rw [if_neg hm, if_neg hm, if_neg hm]
    rfl

/-- Anchor part of the plus bucket.  PROVED (choice-free). -/
theorem anchorDemandPlus_val {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQS : QuotientSystem Q S) (i : Nat) (hs : rowSide i = 0) :
    anchorDemandPlus Q S (rowOrbit i) (rowLine i) = ((2 * anchorCount Q S i : Nat) : Int) := by
  unfold anchorDemandPlus anchorCount
  rw [← sumFin_mul2, ← sumI_natCast]
  apply sumI_congr
  intro w
  if hm : Mq (rowOrbit i) w = 0 then
    have hn : ¬ (Mq (rowOrbit i) w > 0) := by rw [hm]; exact Nat.lt_irrefl 0
    rw [if_neg hn, if_pos hm]
    rfl
  else
    rw [if_pos (pos_iff_ne' _ hm), if_neg hm]
    rw [pt_plus _ _ _ _ (egOK_of (rowLine i) w) (qsOK_of hQS (rowOrbit i) w)]
    unfold cU cV
    rw [hs]
    exact (Int.natCast_mul 2 _).symm

/-- Anchor part of the minus bucket.  PROVED (choice-free). -/
theorem anchorDemandMinus_val {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQS : QuotientSystem Q S) (i : Nat) (hs : rowSide i = 1) :
    anchorDemandMinus Q S (rowOrbit i) (rowLine i) = ((2 * anchorCount Q S i : Nat) : Int) := by
  unfold anchorDemandMinus anchorCount
  rw [← sumFin_mul2, ← sumI_natCast]
  apply sumI_congr
  intro w
  if hm : Mq (rowOrbit i) w = 0 then
    have hn : ¬ (Mq (rowOrbit i) w > 0) := by rw [hm]; exact Nat.lt_irrefl 0
    rw [if_neg hn, if_pos hm]
    rfl
  else
    rw [if_pos (pos_iff_ne' _ hm), if_neg hm]
    rw [pt_minus _ _ _ _ (egOK_of (rowLine i) w) (qsOK_of hQS (rowOrbit i) w)]
    unfold cU cV
    rw [hs]
    exact (Int.natCast_mul 2 _).symm

/-- PROVED (choice-free). -/
theorem halve_bucket (a b c : Nat)
    (h : ((2 * (a + b) : Nat) : Int) = 4 - ((2 * c : Nat) : Int)) : a + b + c = 2 := by
  omega

/-- **Row balance.** For every quotient system and every row `i`:
    `kneserLHS S i + partnerCount Q i + anchorCount Q S i = 2`.
    From (Ue) and (So) on the external line `rowLine i` of `rowOrbit i`.
    PROVED (choice-free). -/
theorem anchor_count_sum {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQS : QuotientSystem Q S) (i : Nat) :
    kneserLHS S i + partnerCount Q i + anchorCount Q S i = 2 := by
  have hext := rowLine_external i
  rcases rowSide_cases i with hs | hs
  · have h := kneserDemandPlus_eq Q S hQS (rowOrbit i) (rowLine i) hext
    rw [kneserDemandPlus_val hQS i hs, anchorDemandPlus_val hQS i hs] at h
    exact halve_bucket _ _ _ h
  · have h := kneserDemandMinus_eq Q S hQS (rowOrbit i) (rowLine i) hext
    rw [kneserDemandMinus_val hQS i hs, anchorDemandMinus_val hQS i hs] at h
    exact halve_bucket _ _ _ h

/-- PROVED (choice-free). -/
theorem sub_of_sum (x p a : Nat) (h : x + p + a = 2) : x = 2 - a - p := by omega

/-- **(R) Non-definitional row equations.** For every quotient system and every row `i`
    (in particular every `i < 420`), the `ExtractSys` row sum of the Kneser variables equals
    the anchor demand `anchorB Q S i`.  PROVED (choice-free). -/
theorem anchor_rows {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQS : QuotientSystem Q S) (i : Nat) :
    sumRange 420 (fun e => sysAu i e * ExtractSys.extractU S pairO1 pairO2 e +
      sysAv i e * ExtractSys.extractV S pairO1 pairO2 e) = anchorB Q S i := by
  rw [row_lhs_eq S (fun a b => hQS.2.2.2.2.2.2.2.1 a b) i]
  exact sub_of_sum _ _ _ (anchor_count_sum hQS i)

/-- **(B)** `anchorB ≤ 2`, and the subtraction in `anchorB` does not truncate:
    `anchorCount + partnerCount ≤ 2`.  PROVED (choice-free). -/
theorem anchorB_le_two {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQS : QuotientSystem Q S) (i : Nat) :
    anchorB Q S i ≤ 2 ∧ anchorCount Q S i + partnerCount Q i ≤ 2 ∧
      anchorB Q S i + anchorCount Q S i + partnerCount Q i = 2 := by
  have h := anchor_count_sum hQS i
  have h1 : anchorCount Q S i + partnerCount Q i ≤ 2 := by omega
  have h2 : 2 - anchorCount Q S i - partnerCount Q i ≤ 2 := by omega
  have h3 : 2 - anchorCount Q S i - partnerCount Q i + anchorCount Q S i + partnerCount Q i = 2 := by
    omega
  exact ⟨h2, h1, h3⟩

/-! ## Part 6: locality of the anchor demand -/

/-- **Locality.** `anchorB Q S i` depends only on the non-Kneser entries of row `rowOrbit i`
    of `(Q, S)` and on which Kneser entries of that row equal 2 (the partner orbit).  In
    particular it does not depend on any Kneser entry of `S`.  PROVED (choice-free). -/
theorem anchorB_local (Q Q' : Fin 42 → Fin 42 → Nat) (S S' : Fin 42 → Fin 42 → Int) (i : Nat)
    (hanc : ∀ w, ¬ Mq (rowOrbit i) w = 0 →
      Q (rowOrbit i) w = Q' (rowOrbit i) w ∧ S (rowOrbit i) w = S' (rowOrbit i) w)
    (hpar : ∀ w, Mq (rowOrbit i) w = 0 →
      (Q (rowOrbit i) w = 2 ↔ Q' (rowOrbit i) w = 2)) :
    anchorB Q S i = anchorB Q' S' i := by
  have hA : anchorCount Q S i = anchorCount Q' S' i := by
    unfold anchorCount
    apply sumFin_congr'
    intro w
    if hm : Mq (rowOrbit i) w = 0 then
      rw [if_pos hm, if_pos hm]
    else
      rw [if_neg hm, if_neg hm, (hanc w hm).1, (hanc w hm).2]
  have hP : partnerCount Q i = partnerCount Q' i := by
    unfold partnerCount
    apply sumFin_congr'
    intro w
    if hm : Mq (rowOrbit i) w = 0 then
      rw [if_pos hm, if_pos hm]
      have hiff := hpar w hm
      if h2 : Q (rowOrbit i) w = 2 then
        rw [if_pos h2, if_pos (hiff.mp h2)]
      else
        rw [if_neg h2, if_neg (fun h' => h2 (hiff.mpr h'))]
    else
      rw [if_neg hm, if_neg hm]
  unfold anchorB
  rw [hA, hP]

/-! ## Part 7: honest Farkas bridges -/

/-- The bucket system with the anchor demand. -/
def anchorSys (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) : BucketSystem420 :=
  { Au := sysAu, Av := sysAv, b := anchorB Q S }

/-- The bucket system with an arbitrary demand vector `b`. -/
def demandSys (b : Nat → Nat) : BucketSystem420 := { Au := sysAu, Av := sysAv, b := b }

/-- For every quotient system, `(extractU, extractV)` satisfies the anchor system.  So
    `anchorB Q S` is always realizable as `A · x` (binary, `u + v ≤ 1`).
    PROVED (choice-free). -/
theorem anchorSys_satisfied {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQS : QuotientSystem Q S) :
    SatisfiesBucketSystem (anchorSys Q S) (ExtractSys.extractU S pairO1 pairO2)
      (ExtractSys.extractV S pairO1 pairO2) :=
  ⟨extract_uv_binary S pairO1 pairO2, fun i _ => anchor_rows hQS i⟩

/-- A demand vector that agrees with `anchorB Q S` on the 420 rows is satisfied by the
    extracted assignment.  PROVED (choice-free). -/
theorem demandSys_satisfied {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQS : QuotientSystem Q S) (b : Nat → Nat) (hb : ∀ i, i < 420 → anchorB Q S i = b i) :
    SatisfiesBucketSystem (demandSys b) (ExtractSys.extractU S pairO1 pairO2)
      (ExtractSys.extractV S pairO1 pairO2) :=
  ⟨extract_uv_binary S pairO1 pairO2, fun i hi => (anchor_rows hQS i).trans (hb i hi)⟩

/-- A Farkas certificate against a demand vector realized by a quotient system cannot
    exist.  PROVED (choice-free). -/
theorem demand_farkas_impossible {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQS : QuotientSystem Q S) (b : Nat → Nat) (hb : ∀ i, i < 420 → anchorB Q S i = b i)
    (y : Nat → Int) (h : verifyFarkasBool (demandSys b) y = true) : False :=
  global_farkas_integer_conflict (dualCuZ (demandSys b) y) (dualCvZ (demandSys b) y)
    (totalDualDemandZ (demandSys b) y) (verifyFarkasBool_sound (demandSys b) y h)
    ⟨ExtractSys.extractU S pairO1 pairO2, ExtractSys.extractV S pairO1 pairO2,
      extract_uv_binary S pairO1 pairO2,
      bilinear_dual_transpose_eq (demandSys b) _ _ y (demandSys_satisfied hQS b hb)⟩

/-- For every quotient system and every `y`, `verifyFarkasBool (anchorSys Q S) y` is not true.
    PROVED (choice-free). -/
theorem anchor_farkas_impossible {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (hQS : QuotientSystem Q S) (y : Nat → Int)
    (h : verifyFarkasBool (anchorSys Q S) y = true) : False :=
  demand_farkas_impossible hQS (anchorB Q S) (fun _ _ => rfl) y h

/-- Farkas bridge with the anchor demand.  PROVED (choice-free) as an implication.
    The hypothesis is equivalent to `¬ ∃ Q S, QuotientSystem Q S` (by
    `anchor_farkas_impossible`); it is stated for the anchor demand rather than for the
    definitional `ExtractSys.sysB`, and reduces nothing by itself. -/
theorem no_quotient_system_of_anchor_farkas
    (yOf : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → (Nat → Int))
    (h : ∀ Q S, QuotientSystem Q S → verifyFarkasBool (anchorSys Q S) (yOf Q S) = true) :
    ¬ ∃ Q S, QuotientSystem Q S :=
  fun ⟨Q, S, hQS⟩ => anchor_farkas_impossible hQS (yOf Q S) (h Q S hQS)

/-- **Demand cover.** Let `𝓑` be a set of demand vectors such that (i) every `b ∈ 𝓑` is
    Farkas-refuted against `⟨sysAu, sysAv, b⟩`, and (ii) for every quotient system the anchor
    demand agrees on the 420 rows with some `b ∈ 𝓑`.  Then no quotient system exists.
    PROVED (choice-free) as an implication.

    Non-vacuity.  Every anchor demand is realizable (`anchorSys_satisfied`), and a refuted
    `b` is not, so (i) and (ii) together are equivalent to `¬ ∃ Q S, QuotientSystem Q S`;
    this cannot be avoided by any Farkas route.  The content must come from proving (ii)
    from constraints on the anchor data alone.  In particular `𝓑` must exclude every
    realizable `b`: `b = 0` is satisfied by `u = v = 0` (audit fact F5), and so is every
    `b = A · x` with binary `x`, `u + v ≤ 1`.  Characterizing a set `𝓑` that contains all
    anchor demands of quotient systems and no realizable vector is task X2: PENDING. -/
theorem no_quotient_system_of_demand_cover (𝓑 : (Nat → Nat) → Prop)
    (h_ref : ∀ b, 𝓑 b → ∃ y, verifyFarkasBool (demandSys b) y = true)
    (h_cover : ∀ Q S, QuotientSystem Q S →
      ∃ b, 𝓑 b ∧ ∀ i, i < 420 → anchorB Q S i = b i) :
    ¬ ∃ Q S, QuotientSystem Q S := by
  intro ⟨Q, S, hQS⟩
  obtain ⟨b, hbB, hb⟩ := h_cover Q S hQS
  obtain ⟨y, hy⟩ := h_ref b hbB
  exact demand_farkas_impossible hQS b hb y hy

/-- Finite-family form of `no_quotient_system_of_demand_cover`: a list of pairs
    (demand vector, Farkas multiplier), each verified, covering every anchor demand.
    PROVED (choice-free) as an implication; same caveats as the predicate form. -/
theorem no_quotient_system_of_certificate_list (cert : List ((Nat → Nat) × (Nat → Int)))
    (h_ref : ∀ c, c ∈ cert → verifyFarkasBool (demandSys c.1) c.2 = true)
    (h_cover : ∀ Q S, QuotientSystem Q S →
      ∃ c, c ∈ cert ∧ ∀ i, i < 420 → anchorB Q S i = c.1 i) :
    ¬ ∃ Q S, QuotientSystem Q S := by
  intro ⟨Q, S, hQS⟩
  obtain ⟨c, hc, hb⟩ := h_cover Q S hQS
  exact demand_farkas_impossible hQS c.1 hb c.2 (h_ref c hc)

#print axioms kneser_reindex
#print axioms row_lhs_eq
#print axioms pt_plus
#print axioms pt_minus
#print axioms pt_kneser
#print axioms E_le_one
#print axioms extLine_external
#print axioms kneserDemandPlus_val
#print axioms kneserDemandMinus_val
#print axioms anchorDemandPlus_val
#print axioms anchorDemandMinus_val
#print axioms anchor_count_sum
#print axioms anchor_rows
#print axioms anchorB_le_two
#print axioms anchorB_local
#print axioms anchorSys_satisfied
#print axioms demand_farkas_impossible
#print axioms anchor_farkas_impossible
#print axioms no_quotient_system_of_anchor_farkas
#print axioms no_quotient_system_of_demand_cover
#print axioms no_quotient_system_of_certificate_list

end Conway99.AnchorDemand
