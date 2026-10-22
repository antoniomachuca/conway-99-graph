/-
  Conway/Z2QuotientSpectrum.lean

  Spectra forced by a `QuotientSystem`, read off the matrix equations of
  docs/hZ2_block_analysis.md §4.  Nothing here is a closure of hZ2.

  Proved (choice-free), for an arbitrary system:
  * `(S - 3I)(S + 4I) = -G`, `S g_i = 0`, and `S(S - 3I)(S + 4I) = 0`.
  * The Gram matrix `Σ_o (g i o)(g j o) = 12 δ_ij` (a 7×7 kernel check).
    `G g_j = 12 g_j`. The `g_i` are linearly independent over `ℤ`, which is
    the integer form of independence over `ℚ` (a rational relation clears
    denominators). Core `Rat` lemmas pull `Classical.choice`, so `ℚ` is not
    used as a type.
  * `tr S = 0`, `G` has diagonal 2, `tr G = 84`, `tr(S²) = 420`.
  * An integer kernel vector satisfies `12 v = Σ_i (g_i · v) g_i`, and every
    integer combination of the `g_i` lies in the kernel. With independence,
    that is the rational span of those seven vectors.
  * An eigenvector in `ker G` has eigenvalue `3` or `-4`. An eigenvector in
    the integer span of the `g_i` has eigenvalue `0`.
  * The only solution in `Nat` of `7 + b + c = 42` and `3 b = 4 c` is
    `b = 20`, `c = 15`. Those are the multiplicities of `0`, `3`, `-4` only
    after a direct-sum decomposition of ranks 7, b, c. The geometric
    multiplicities of `3` and `-4` are not identified here.
  * For `Q`: the all-ones vector is a 12-eigenvector. The six vectors
    `e_i - e_6` (`i < 6`) are independent `-2`-eigenvectors. It is not proved
    that these are the full eigenspaces, nor that `3` and `-4` split `ker Mq`
    as 20 and 15. The spectrum of `12 I + 4 J - Mq` is not given as
    eigenspace dimensions.

  Status of each theorem is the `#print axioms` line at the end of the file.
-/
import Conway.Z2Quotient

namespace Matrix99
namespace Z2QuotientSpectrum
open Z2Quotient
open ConwayOrbit

/-! ## Integer sums -/

theorem list_sum_zero {α : Type} (l : List α) :
    (l.map (fun _ : α => (0 : Int))).sum = 0 := by
  induction l with
  | nil => rw [List.map_nil, List.sum_nil]
  | cons _ xs ih => rw [List.map_cons, List.sum_cons, ih, Int.zero_add]

theorem list_sum_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, List.sum_nil, Int.mul_zero]
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Int.mul_add]

theorem list_sum_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, List.sum_nil, Int.zero_mul]
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Int.add_mul]

theorem list_sum_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, List.map_nil, List.sum_nil, Int.zero_add]
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, ih]
    omega

theorem list_sum_sub {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, List.map_nil, List.sum_nil, Int.sub_zero]
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, ih]
    omega

theorem list_sum_neg {α : Type} (l : List α) (f : α → Int) :
    (l.map (fun x => -f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, List.sum_nil, Int.neg_zero]
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Int.neg_add]

theorem list_sum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    (l₁.map (fun a => (l₂.map (fun b => f a b)).sum)).sum =
      (l₂.map (fun b => (l₁.map (fun a => f a b)).sum)).sum := by
  induction l₁ with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    have hmap : l₂.map (fun b => (([] : List α).map (fun a => f a b)).sum) =
        l₂.map (fun _ => (0 : Int)) := by
      apply List.map_congr_left
      intro _ _
      rw [List.map_nil, List.sum_nil]
    rw [hmap, list_sum_zero]
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hrhs : l₂.map (fun b => ((a :: as).map (fun x => f x b)).sum) =
        l₂.map (fun b => f a b + (as.map (fun x => f x b)).sum) := by
      apply List.map_congr_left
      intro _ _
      rw [List.map_cons, List.sum_cons]
    rw [hrhs]
    exact (list_sum_add l₂ (fun b => f a b)
      (fun b => (as.map (fun x => f x b)).sum)).symm

theorem list_sum_coe {α : Type} (l : List α) (f : α → Nat) :
    (l.map (fun x => (f x : Int))).sum = ((l.map f).sum : Int) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.map_nil, List.sum_nil, List.sum_nil, ← Int.natCast_zero]
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Int.natCast_add]

theorem sumI_add {n : Nat} (f g : Fin n → Int) :
    sumI (fun j => f j + g j) = sumI f + sumI g :=
  list_sum_add (List.finRange n) f g

theorem sumI_sub {n : Nat} (f g : Fin n → Int) :
    sumI (fun j => f j - g j) = sumI f - sumI g :=
  list_sum_sub (List.finRange n) f g

theorem sumI_neg {n : Nat} (f : Fin n → Int) : sumI (fun j => -f j) = -sumI f :=
  list_sum_neg (List.finRange n) f

theorem sumI_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumI (fun j => c * f j) = c * sumI f :=
  list_sum_mul_left (List.finRange n) c f

theorem sumI_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumI (fun j => f j * c) = sumI f * c :=
  list_sum_mul_right (List.finRange n) f c

theorem sumI_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumI (fun a => sumI (fun b => f a b)) = sumI (fun b => sumI (fun a => f a b)) :=
  list_sum_swap (List.finRange m) (List.finRange n) f

theorem sumI_zero {n : Nat} : sumI (fun _ : Fin n => (0 : Int)) = 0 :=
  list_sum_zero (List.finRange n)

theorem sumI_coe {n : Nat} (f : Fin n → Nat) :
    sumI (fun j => (f j : Int)) = (sumFin f : Int) :=
  list_sum_coe (List.finRange n) f

theorem sumI_prod {n : Nat} (f g : Fin n → Nat) :
    (sumFin (fun j => f j * g j) : Int) = sumI (fun j => (f j : Int) * g j) := by
  rw [← sumI_coe (fun j => f j * g j)]
  exact sumI_congr (fun j => (Int.natCast_mul (f j) (g j)).symm)

/-- PROVED (choice-free): axioms in the `#print axioms` block. -/
theorem sumI_single {n : Nat} (i : Fin n) (z : Int) :
    sumI (fun j => if j = i then z else 0) = z := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have htail : ((List.finRange n).map Fin.succ).map (fun j => if j = i then z else 0) =
        (List.finRange n).map (fun j => if Fin.succ j = i then z else 0) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro _ _
      rfl
    have hsplit : sumI (fun j : Fin (n + 1) => if j = i then z else 0) =
        (if (0 : Fin (n + 1)) = i then z else 0) +
          sumI (fun j : Fin n => if Fin.succ j = i then z else 0) := by
      unfold sumI
      rw [List.finRange_succ, List.map_cons, List.sum_cons, htail]
    cases i using Fin.cases with
    | zero =>
      rw [hsplit, if_pos rfl]
      rw [sumI_congr (fun j => if_neg (Fin.succ_ne_zero j)), sumI_zero, Int.add_zero]
    | succ i =>
      rw [hsplit, if_neg (Ne.symm (Fin.succ_ne_zero i)), Int.zero_add]
      have hfun : sumI (fun j : Fin n => if Fin.succ j = Fin.succ i then z else 0) =
          sumI (fun j : Fin n => if j = i then z else 0) := by
        apply sumI_congr
        intro j
        if hj : j = i then
          rw [if_pos hj, if_pos (congrArg Fin.succ hj)]
        else
          rw [if_neg hj, if_neg (fun h => hj (Fin.succ_inj.mp h))]
      rw [hfun, ih]

theorem sumI_const {n : Nat} (c : Int) : sumI (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero =>
    unfold sumI
    rw [List.finRange_zero, List.map_nil, List.sum_nil, Int.natCast_zero, Int.zero_mul]
  | succ n ih =>
    have hmap : ((List.finRange n).map Fin.succ).map (fun _ : Fin (n + 1) => c) =
        (List.finRange n).map (fun _ : Fin n => c) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro _ _
      rfl
    have hsplit : sumI (fun _ : Fin (n + 1) => c) = c + sumI (fun _ : Fin n => c) := by
      unfold sumI
      rw [List.finRange_succ, List.map_cons, List.sum_cons, hmap]
    rw [hsplit, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumI_pick {n : Nat} (i : Fin n) (f : Fin n → Int) :
    sumI (fun j => if j = i then f j else 0) = f i := by
  have hfun : sumI (fun j => if j = i then f j else 0) =
      sumI (fun j => if j = i then f i else 0) := by
    apply sumI_congr
    intro j
    if hj : j = i then
      rw [if_pos hj, if_pos hj, hj]
    else
      rw [if_neg hj, if_neg hj]
  rw [hfun, sumI_single]

/-! ## Conjuncts of `QuotientSystem` -/

theorem sys_Qdiag {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) : Q o o = 0 := h.2.1 o

theorem sys_Qsym {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) : Q o o' = Q o' o := h.2.2.1 o o'

theorem sys_row {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) : sumFin (fun w => Q o w) = 12 := h.2.2.2.1 o

theorem sys_U {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    sumFin (fun w => Q o w * Q w o') + Q o o' + Mq o o' =
      (if o = o' then 12 else 0) + 4 := h.2.2.2.2.1 o o'

theorem sys_Ue {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) (v : Fin 7) :
    sumFin (fun w => E v w * Q o w) + 2 * E v o = 4 := h.2.2.2.2.2.1 o v

theorem sys_Srange {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    S o o' = -1 ∨ S o o' = 0 ∨ S o o' = 1 := h.2.2.2.2.2.2.1 o o'

theorem sys_Ssym {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) : S o o' = S o' o := h.2.2.2.2.2.2.2.1 o o'

theorem sys_So {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) (i : Fin 7) :
    sumI (fun w => g i w * S o w) = 0 := h.2.2.2.2.2.2.2.2.2.1 o i

theorem sys_link {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) : Q o o' = 1 ↔ S o o' ≠ 0 :=
  h.2.2.2.2.2.2.2.2.2.2 o o'

/-- The (S) conjunct of a quotient system: S² + S = 12 I - G.
    PROVED (choice-free): axioms in the `#print axioms` line below. -/
theorem system_S {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    sumI (fun w => S o w * S w o') + S o o' = (if o = o' then 12 else 0) - G o o' :=
  h.2.2.2.2.2.2.2.2.1 o o'

theorem S_diag_zero {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) : S o o = 0 := by
  rcases sys_Srange h o o with hs | hs | hs
  · have hne : S o o ≠ 0 := by rw [hs]; decide
    have hq := (sys_link h o o).mpr hne
    rw [sys_Qdiag h o] at hq
    exact absurd hq (by decide : (0 : Nat) ≠ 1)
  · exact hs
  · have hne : S o o ≠ 0 := by rw [hs]; decide
    have hq := (sys_link h o o).mpr hne
    rw [sys_Qdiag h o] at hq
    exact absurd hq (by decide : (0 : Nat) ≠ 1)

/-- PROVED (choice-free). -/
theorem trace_S {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) : sumI (fun o : Fin 42 => S o o) = 0 := by
  rw [sumI_congr (fun o => S_diag_zero h o), sumI_zero]

/-! ## Gram matrix of the `g_i` -/

def gramCheck (i j : Fin 7) : Bool :=
  sumI (fun o : Fin 42 => g i o * g j o) == (if i == j then 12 else 0)

/-- Kernel check of `Σ_o (g i o)(g j o) = 12 δ_ij`. Not `kg_check`.
    PROVED (choice-free): axioms [propext], if the kernel accepts the decision. -/
theorem gram_check :
    (List.finRange 7).all (fun i => (List.finRange 7).all (gramCheck i)) = true := by
  decide +kernel

/-- PROVED (choice-free). -/
theorem gram (i j : Fin 7) :
    sumI (fun o : Fin 42 => g i o * g j o) = if i = j then 12 else 0 := by
  have h0 := all_of_mem (p := fun c => (List.finRange 7).all (gramCheck c)) gram_check
    (List.mem_finRange i)
  have h : gramCheck i j = true := all_of_mem (p := gramCheck i) h0 (List.mem_finRange j)
  unfold gramCheck at h
  have hb : (if (i == j) = true then (12 : Int) else 0) = if i = j then 12 else 0 := by
    if hh : i = j then rw [if_pos (beq_iff_eq.mpr hh), if_pos hh]
    else rw [if_neg (fun e => hh (beq_iff_eq.mp e)), if_neg hh]
  rw [← hb]
  exact beq_iff_eq.mp h

def gDiagCheck (o : Fin 42) : Bool := G o o == 2

theorem gDiag_check : (List.finRange 42).all gDiagCheck = true := by
  decide +kernel

/-- PROVED (choice-free): each diagonal entry of `G` is 2. -/
theorem G_diag (o : Fin 42) : G o o = 2 := by
  have h : gDiagCheck o = true := all_of_mem gDiag_check (List.mem_finRange o)
  unfold gDiagCheck at h
  exact beq_iff_eq.mp h

/-- PROVED (choice-free): `tr G = 84`. -/
theorem trace_G : sumI (fun o : Fin 42 => G o o) = 84 := by
  rw [sumI_congr (fun o => G_diag o), sumI_const]
  decide

/-- PROVED (choice-free): `G g_j = 12 g_j`. -/
theorem G_on_g (j : Fin 7) (o : Fin 42) :
    sumI (fun o' => G o o' * g j o') = 12 * g j o := by
  have h1 : sumI (fun o' => G o o' * g j o') =
      sumI (fun o' => sumI (fun i => (g i o * g i o') * g j o')) := by
    apply sumI_congr
    intro o'
    rw [show G o o' = sumI (fun i => g i o * g i o') from rfl,
      (sumI_mul_right (fun i => g i o * g i o') (g j o')).symm]
  rw [h1, sumI_swap]
  have h2 : ∀ i, sumI (fun o' => (g i o * g i o') * g j o') =
      g i o * sumI (fun o' => g i o' * g j o') := by
    intro i
    rw [sumI_congr (fun o' => Int.mul_assoc (g i o) (g i o') (g j o'))]
    exact sumI_mul_left (g i o) (fun o' => g i o' * g j o')
  rw [sumI_congr h2, sumI_congr (fun i => by rw [gram i j])]
  have hp : sumI (fun i => g i o * (if i = j then 12 else 0)) =
      sumI (fun i => if i = j then g j o * 12 else 0) := by
    apply sumI_congr
    intro i
    if hij : i = j then
      rw [if_pos hij, if_pos hij, hij]
    else
      rw [if_neg hij, if_neg hij, Int.mul_zero]
  rw [hp, sumI_single j (g j o * 12), Int.mul_comm]

/-- The `g_i` are linearly independent over `ℤ`. A rational linear relation
    clears denominators to an integer relation, so this is independence over `ℚ`.
    PROVED (choice-free). -/
theorem g_independent (a : Fin 7 → Int)
    (h : ∀ o, sumI (fun i => a i * g i o) = 0) (j : Fin 7) : a j = 0 := by
  have hdot : sumI (fun o => g j o * sumI (fun i => a i * g i o)) = 0 := by
    rw [sumI_congr (fun o => by rw [h o, Int.mul_zero]), sumI_zero]
  have hswap : sumI (fun o => g j o * sumI (fun i => a i * g i o)) =
      sumI (fun i => a i * sumI (fun o => g i o * g j o)) := by
    rw [sumI_congr (fun o => (sumI_mul_left (g j o) (fun i => a i * g i o)).symm), sumI_swap]
    apply sumI_congr
    intro i
    have hp : ∀ o, g j o * (a i * g i o) = a i * (g i o * g j o) := by
      intro o
      rw [← Int.mul_assoc, Int.mul_comm (g j o) (a i), Int.mul_assoc,
        Int.mul_comm (g j o) (g i o)]
    rw [sumI_congr hp]
    exact sumI_mul_left (a i) (fun o => g i o * g j o)
  rw [hswap] at hdot
  have hpick : a j * 12 = 0 := by
    rw [← hdot]
    have : sumI (fun i => a i * sumI (fun o => g i o * g j o)) =
        sumI (fun i => if i = j then a j * 12 else 0) := by
      apply sumI_congr
      intro i
      rw [gram i j]
      if hij : i = j then
        rw [if_pos hij, if_pos hij, hij]
      else
        rw [if_neg hij, if_neg hij, Int.mul_zero]
    rw [this, sumI_single]
  rcases Int.mul_eq_zero.mp hpick with hz | hz
  · exact hz
  · exact absurd hz (by decide : (12 : Int) ≠ 0)

/-! ## The polynomial of `S` -/

theorem shift_expand (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    sumI (fun w => (S o w - (if o = w then (3 : Int) else 0)) *
        (S w o' + (if w = o' then (4 : Int) else 0))) =
      sumI (fun w => S o w * S w o') + S o o' - (if o = o' then (12 : Int) else 0) := by
  have hpt : ∀ w, (S o w - (if o = w then (3 : Int) else 0)) *
      (S w o' + (if w = o' then (4 : Int) else 0)) =
      ((S o w * S w o' + S o w * (if w = o' then 4 else 0)) -
          (if o = w then 3 else 0) * S w o') -
        (if o = w then 3 else 0) * (if w = o' then 4 else 0) := by
    intro w
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    omega
  rw [sumI_congr hpt, sumI_sub, sumI_sub, sumI_add]
  have hB : sumI (fun w => S o w * (if w = o' then 4 else 0)) = S o o' * 4 := by
    have hfun : sumI (fun w => S o w * (if w = o' then 4 else 0)) =
        sumI (fun w => if w = o' then S o o' * 4 else 0) := by
      apply sumI_congr
      intro w
      if hw : w = o' then
        rw [if_pos hw, if_pos hw, hw]
      else
        rw [if_neg hw, Int.mul_zero, if_neg hw]
    rw [hfun, sumI_single]
  have hC : sumI (fun w => (if o = w then 3 else 0) * S w o') = 3 * S o o' := by
    have hfun : sumI (fun w => (if o = w then 3 else 0) * S w o') =
        sumI (fun w => if w = o then 3 * S o o' else 0) := by
      apply sumI_congr
      intro w
      if hw : o = w then
        rw [if_pos hw, if_pos hw.symm, hw]
      else
        rw [if_neg hw, Int.zero_mul, if_neg (Ne.symm hw)]
    rw [hfun, sumI_single]
  have hD : sumI (fun w => (if o = w then (3 : Int) else 0) * (if w = o' then 4 else 0)) =
      if o = o' then 12 else 0 := by
    have hfun : sumI (fun w => (if o = w then (3 : Int) else 0) * (if w = o' then 4 else 0)) =
        sumI (fun w => if w = o then 3 * (if o = o' then 4 else 0) else 0) := by
      apply sumI_congr
      intro w
      if hw : o = w then
        rw [if_pos hw, if_pos hw.symm, hw]
      else
        rw [if_neg hw, Int.zero_mul, if_neg (Ne.symm hw)]
    rw [hfun, sumI_single]
    if ho : o = o' then
      rw [if_pos ho, if_pos ho]
      decide
    else
      rw [if_neg ho, if_neg ho, Int.mul_zero]
  rw [hB, hC, hD]
  omega

/-- `(S - 3I)(S + 4I) = -G`. PROVED (choice-free). -/
theorem S_factor {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    sumI (fun w => (S o w - (if o = w then (3 : Int) else 0)) *
        (S w o' + (if w = o' then (4 : Int) else 0))) = -G o o' := by
  rw [shift_expand]
  have hs := system_S h o o'
  if ho : o = o' then
    rw [if_pos ho] at hs
    rw [if_pos ho]
    omega
  else
    rw [if_neg ho] at hs
    rw [if_neg ho]
    omega

/-- `(SG) = 0`, from `(So)` and `G = Σ_i g_i g_iᵀ`. PROVED (choice-free). -/
theorem SG_zero {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    sumI (fun w => S o w * G w o') = 0 := by
  have h1 : sumI (fun w => S o w * G w o') =
      sumI (fun w => sumI (fun i => S o w * (g i w * g i o'))) := by
    apply sumI_congr
    intro w
    rw [show G w o' = sumI (fun i => g i w * g i o') from rfl,
      (sumI_mul_left (S o w) (fun i => g i w * g i o')).symm]
  rw [h1, sumI_swap]
  have h2 : sumI (fun i => sumI (fun w => S o w * (g i w * g i o'))) =
      sumI (fun i => g i o' * sumI (fun w => g i w * S o w)) := by
    apply sumI_congr
    intro i
    have hp : ∀ w, S o w * (g i w * g i o') = g i o' * (g i w * S o w) := by
      intro w
      rw [Int.mul_comm (g i w) (g i o'), Int.mul_left_comm (S o w) (g i o') (g i w),
        Int.mul_comm (S o w) (g i w)]
    rw [sumI_congr hp]
    exact sumI_mul_left (g i o') (fun w => g i w * S o w)
  rw [h2, sumI_congr (fun i => by rw [sys_So h o i, Int.mul_zero]), sumI_zero]

/-- `S(S - 3I)(S + 4I) = 0`. PROVED (choice-free). -/
theorem S_cubic {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    sumI (fun u => S o u * sumI (fun w => (S u w - (if u = w then (3 : Int) else 0)) *
        (S w o' + (if w = o' then (4 : Int) else 0)))) = 0 := by
  rw [sumI_congr (fun u => by rw [S_factor h u o', Int.mul_neg])]
  rw [sumI_neg, SG_zero h o o', Int.neg_zero]

/-- The diagonal of `(S)`: `Σ_w (S o w)² = 10`. PROVED (choice-free). -/
theorem row_square {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) :
    sumI (fun w => S o w * S o w) = 10 := by
  have hs := system_S h o o
  rw [S_diag_zero h o, G_diag o] at hs
  have hsym : sumI (fun w => S o w * S w o) = sumI (fun w => S o w * S o w) := by
    apply sumI_congr
    intro w
    rw [sys_Ssym h o w]
  rw [hsym] at hs
  omega

/-- `tr(S²) = 420`. PROVED (choice-free). -/
theorem trace_S_sq {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) :
    sumI (fun o => sumI (fun w => S o w * S o w)) = 420 := by
  rw [sumI_congr (fun o => row_square h o), sumI_const]
  decide

def sMul (S : Fin 42 → Fin 42 → Int) (v : Fin 42 → Int) (o : Fin 42) : Int :=
  sumI (fun w => S o w * v w)

def gMul (v : Fin 42 → Int) (o : Fin 42) : Int :=
  sumI (fun w => G o w * v w)

theorem right_on (S : Fin 42 → Fin 42 → Int) (v : Fin 42 → Int) (u : Fin 42) :
    sumI (fun w => (S u w + (if u = w then (4 : Int) else 0)) * v w) =
      sMul S v u + 4 * v u := by
  unfold sMul
  rw [sumI_congr (fun w => Int.add_mul (S u w) _ (v w)), sumI_add]
  have : sumI (fun w => (if u = w then (4 : Int) else 0) * v w) = 4 * v u := by
    have hfun : sumI (fun w => (if u = w then (4 : Int) else 0) * v w) =
        sumI (fun w => if w = u then 4 * v u else 0) := by
      apply sumI_congr
      intro w
      if hw : u = w then
        rw [if_pos hw, if_pos hw.symm, hw]
      else
        rw [if_neg hw, if_neg (Ne.symm hw), Int.zero_mul]
    rw [hfun, sumI_single]
  rw [this]

theorem left_on (S : Fin 42 → Fin 42 → Int) (z : Fin 42 → Int) (o : Fin 42) :
    sumI (fun u => (S o u - (if o = u then (3 : Int) else 0)) * z u) =
      sMul S z o - 3 * z o := by
  unfold sMul
  rw [sumI_congr (fun u => Int.sub_mul (S o u) _ (z u)), sumI_sub]
  have : sumI (fun u => (if o = u then (3 : Int) else 0) * z u) = 3 * z o := by
    have hfun : sumI (fun u => (if o = u then (3 : Int) else 0) * z u) =
        sumI (fun u => if u = o then 3 * z o else 0) := by
      apply sumI_congr
      intro u
      if hu : o = u then
        rw [if_pos hu, if_pos hu.symm, hu]
      else
        rw [if_neg hu, if_neg (Ne.symm hu), Int.zero_mul]
    rw [hfun, sumI_single]
  rw [this]

theorem factor_on {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (v : Fin 42 → Int) (o : Fin 42) :
    sumI (fun u => (S o u - (if o = u then (3 : Int) else 0)) *
        sumI (fun w => (S u w + (if u = w then (4 : Int) else 0)) * v w)) =
      -gMul v o := by
  have hswap : sumI (fun u => (S o u - (if o = u then (3 : Int) else 0)) *
        sumI (fun w => (S u w + (if u = w then (4 : Int) else 0)) * v w)) =
      sumI (fun w => sumI (fun u => (S o u - (if o = u then (3 : Int) else 0)) *
        ((S u w + (if u = w then (4 : Int) else 0)) * v w)) ) := by
    rw [sumI_congr (fun u => (sumI_mul_left (S o u - (if o = u then (3 : Int) else 0))
      (fun w => (S u w + (if u = w then (4 : Int) else 0)) * v w)).symm)]
    exact sumI_swap (fun u w => (S o u - (if o = u then (3 : Int) else 0)) *
      ((S u w + (if u = w then (4 : Int) else 0)) * v w))
  rw [hswap]
  have hpt : sumI (fun w => sumI (fun u => (S o u - (if o = u then (3 : Int) else 0)) *
      ((S u w + (if u = w then (4 : Int) else 0)) * v w))) =
      sumI (fun w => (sumI (fun u => (S o u - (if o = u then (3 : Int) else 0)) *
        (S u w + (if u = w then (4 : Int) else 0)))) * v w) := by
    apply sumI_congr
    intro w
    rw [sumI_congr (fun u => (Int.mul_assoc (S o u - (if o = u then (3 : Int) else 0))
      (S u w + (if u = w then (4 : Int) else 0)) (v w)).symm)]
    exact sumI_mul_right (fun u => (S o u - (if o = u then (3 : Int) else 0)) *
      (S u w + (if u = w then (4 : Int) else 0))) (v w)
  rw [hpt, sumI_congr (fun w => by rw [S_factor h o w, Int.neg_mul]), sumI_neg]
  rfl

/-- An eigenvector of `S` that lies in `ker G` has eigenvalue `3` or `-4`.
    PROVED (choice-free). -/
theorem eigen_kerG {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (v : Fin 42 → Int) (lam : Int)
    (hv : ∀ o, sMul S v o = lam * v o) (hG : ∀ o, gMul v o = 0)
    (hne : ∃ o, v o ≠ 0) : lam = 3 ∨ lam = -4 := by
  rcases hne with ⟨o, ho⟩
  have hfac := factor_on h v o
  rw [hG o, Int.neg_zero] at hfac
  have hR : ∀ u, sumI (fun w => (S u w + (if u = w then (4 : Int) else 0)) * v w) =
      (lam + 4) * v u := by
    intro u
    rw [right_on, hv u, ← Int.add_mul]
  rw [sumI_congr (fun u => by rw [hR u]), left_on] at hfac
  have hlin : sMul S (fun u => (lam + 4) * v u) o = (lam + 4) * sMul S v o := by
    unfold sMul
    rw [sumI_congr (fun w => Int.mul_left_comm (S o w) (lam + 4) (v w))]
    exact sumI_mul_left (lam + 4) (fun w => S o w * v w)
  rw [hlin, hv o] at hfac
  have hfac0 : (lam - 3) * (lam + 4) * v o = 0 := by
    clear ho
    have hraw : (lam + 4) * (lam * v o) - 3 * ((lam + 4) * v o) = 0 := hfac
    have hassoc : (lam + 4) * (lam - 3) * v o =
        (lam + 4) * (lam * v o) - 3 * ((lam + 4) * v o) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm (lam + 4) 3, Int.mul_assoc]
    rw [Int.mul_comm (lam - 3) (lam + 4), hassoc, hraw]
  have hz : (lam - 3) * (lam + 4) = 0 ∨ v o = 0 := Int.mul_eq_zero.mp hfac0
  rcases hz with hz | hz
  · rcases Int.mul_eq_zero.mp hz with h3 | h4
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · exact absurd hz ho

theorem row_closed {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    sumI (fun w => S o w * S w o') + S o o' + G o o' = if o = o' then 12 else 0 := by
  rw [system_S h o o', Int.sub_add_cancel]

/-- An integer kernel vector satisfies `12 v = Σ_i (g_i · v) g_i`.
    PROVED (choice-free). -/
theorem ker_twelve {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (v : Fin 42 → Int) (hv : ∀ o, sMul S v o = 0) (o : Fin 42) :
    12 * v o = sumI (fun i : Fin 7 => sumI (fun w => g i w * v w) * g i o) := by
  have hsum : sumI (fun o' => (sumI (fun w => S o w * S w o') + S o o' + G o o') * v o') =
      sumI (fun o' => (if o = o' then (12 : Int) else 0) * v o') := by
    apply sumI_congr
    intro o'
    rw [row_closed h o o']
  have hdist : sumI (fun o' => (sumI (fun w => S o w * S w o') + S o o' + G o o') * v o') =
      sumI (fun o' => sumI (fun w => S o w * S w o' * v o')) + sMul S v o + gMul v o := by
    have hp : ∀ o', (sumI (fun w => S o w * S w o') + S o o' + G o o') * v o' =
        sumI (fun w => S o w * S w o' * v o') + S o o' * v o' + G o o' * v o' := by
      intro o'
      rw [Int.add_mul, Int.add_mul,
        (sumI_mul_right (fun w => S o w * S w o') (v o')).symm]
    rw [sumI_congr hp, sumI_add, sumI_add]
    unfold sMul gMul
    rfl
  rw [hdist, hv o, Int.add_zero] at hsum
  have hsq : sumI (fun o' => sumI (fun w => S o w * S w o' * v o')) = 0 := by
    rw [sumI_swap]
    have : sumI (fun w => sumI (fun o' => S o w * S w o' * v o')) =
        sumI (fun w => S o w * sMul S v w) := by
      apply sumI_congr
      intro w
      rw [sumI_congr (fun o' => Int.mul_assoc (S o w) (S w o') (v o'))]
      unfold sMul
      exact sumI_mul_left (S o w) (fun o' => S w o' * v o')
    rw [this, sumI_congr (fun w => by rw [hv w, Int.mul_zero]), sumI_zero]
  rw [hsq, Int.zero_add] at hsum
  have h12 : gMul v o = 12 * v o := by
    have hr : sumI (fun o' => (if o = o' then (12 : Int) else 0) * v o') = 12 * v o := by
      have hfun : sumI (fun o' => (if o = o' then (12 : Int) else 0) * v o') =
          sumI (fun o' => if o' = o then 12 * v o else 0) := by
        apply sumI_congr
        intro o'
        if he : o = o' then
          rw [if_pos he, if_pos he.symm, he]
        else
          rw [if_neg he, if_neg (Ne.symm he), Int.zero_mul]
      rw [hfun, sumI_single]
    rw [hsum, hr]
  rw [← h12]
  unfold gMul
  have hex : sumI (fun o' => G o o' * v o') =
      sumI (fun o' => sumI (fun i => (g i o * g i o') * v o')) := by
    apply sumI_congr
    intro o'
    rw [show G o o' = sumI (fun i => g i o * g i o') from rfl,
      (sumI_mul_right (fun i => g i o * g i o') (v o')).symm]
  rw [hex, sumI_swap]
  apply sumI_congr
  intro i
  rw [sumI_congr (fun o' => by
    rw [Int.mul_assoc, Int.mul_comm (g i o') (v o'), Int.mul_comm (g i o) (v o' * g i o'),
      Int.mul_comm (v o') (g i o')])]
  exact sumI_mul_right (fun o' => g i o' * v o') (g i o)

/-- Every integer combination of the `g_i` is a kernel vector. PROVED (choice-free). -/
theorem span_in_kernel {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (c : Fin 7 → Int) (o : Fin 42) :
    sMul S (fun w => sumI (fun i => c i * g i w)) o = 0 := by
  unfold sMul
  change sumI (fun w => S o w * sumI (fun i => c i * g i w)) = 0
  rw [sumI_congr (fun w => (sumI_mul_left (S o w) (fun i => c i * g i w)).symm), sumI_swap]
  have : sumI (fun i => sumI (fun w => S o w * (c i * g i w))) =
      sumI (fun i => c i * sumI (fun w => g i w * S o w)) := by
    apply sumI_congr
    intro i
    have hp : ∀ w, S o w * (c i * g i w) = c i * (g i w * S o w) := by
      intro w
      rw [← Int.mul_assoc, Int.mul_comm (S o w) (c i), Int.mul_assoc,
        Int.mul_comm (S o w) (g i w)]
    rw [sumI_congr hp]
    exact sumI_mul_left (c i) (fun w => g i w * S o w)
  rw [this, sumI_congr (fun i => by rw [sys_So h o i, Int.mul_zero]), sumI_zero]

/-- An eigenvector in the integer span of the `g_i` has eigenvalue `0`.
    PROVED (choice-free). -/
theorem eigen_on_span {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (c : Fin 7 → Int) (lam : Int)
    (hv : ∀ o, sMul S (fun w => sumI (fun i => c i * g i w)) o =
      lam * sumI (fun i => c i * g i o))
    (hne : ∃ o, sumI (fun i => c i * g i o) ≠ 0) : lam = 0 := by
  rcases hne with ⟨o, ho⟩
  have h0 := span_in_kernel h c o
  have : lam * sumI (fun i => c i * g i o) = 0 := by rw [← hv o, h0]
  rcases Int.mul_eq_zero.mp this with hz | hz
  · exact hz
  · exact absurd hz ho

/-- The unique solution of the counting equations `7 + b + c = 42` and `3 b = 4 c`.
    These become the multiplicities of eigenvalues `0`, `3`, `-4` only after a
    direct-sum decomposition of those ranks is known. That rank split is not
    proved in this file: the missing count is the geometric multiplicity.
    PROVED (choice-free). -/
theorem count_b (b c : Nat) (hdim : 7 + b + c = 42) (htr : 3 * b = 4 * c) : b = 20 := by
  omega

/-- See `count_b`. PROVED (choice-free). -/
theorem count_c (b c : Nat) (hdim : 7 + b + c = 42) (htr : 3 * b = 4 * c) : c = 15 := by
  omega

/-! ## Even quotient `Q` -/

def qMul (Q : Fin 42 → Fin 42 → Nat) (v : Fin 42 → Int) (o : Fin 42) : Int :=
  sumI (fun w => (Q o w : Int) * v w)

def mMul (v : Fin 42 → Int) (o : Fin 42) : Int :=
  sumI (fun w => (Mq o w : Int) * v w)

def edgeDot (i : Fin 7) (v : Fin 42 → Int) : Int :=
  sumI (fun o => (E i o : Int) * v o)

def six : Fin 7 := ⟨6, by decide⟩

def emb6 (i : Fin 6) : Fin 7 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

def eRowCheck (o : Fin 42) : Bool := sumFin (fun v : Fin 7 => E v o) == 2

theorem e_row_check : (List.finRange 42).all eRowCheck = true := by
  decide +kernel

/-- Each orbit meets two matching edges. PROVED (choice-free). -/
theorem e_row (o : Fin 42) : sumFin (fun v : Fin 7 => E v o) = 2 := by
  have h : eRowCheck o = true := all_of_mem e_row_check (List.mem_finRange o)
  unfold eRowCheck at h
  exact beq_iff_eq.mp h

def eBitCheck (v : Fin 7) (o : Fin 42) : Bool := E v o * E v o == E v o

theorem e_bit_check :
    (List.finRange 7).all (fun v => (List.finRange 42).all (eBitCheck v)) = true := by
  decide +kernel

theorem E_sq (v : Fin 7) (o : Fin 42) : E v o * E v o = E v o := by
  have h0 := all_of_mem (p := fun c => (List.finRange 42).all (eBitCheck c)) e_bit_check
    (List.mem_finRange v)
  have h : eBitCheck v o = true := all_of_mem (p := eBitCheck v) h0 (List.mem_finRange o)
  unfold eBitCheck at h
  exact beq_iff_eq.mp h

def eGramCheck (i j : Fin 7) : Bool :=
  sumFin (fun o : Fin 42 => E i o * E j o) == (if i == j then 12 else 2)

theorem e_gram_check :
    (List.finRange 7).all (fun i => (List.finRange 7).all (eGramCheck i)) = true := by
  decide +kernel

/-- `Eᵀ E = 10 I + 2 J` on the seven edges: diagonal 12, off-diagonal 2.
    PROVED (choice-free). -/
theorem e_gram (i j : Fin 7) :
    sumFin (fun o : Fin 42 => E i o * E j o) = if i = j then 12 else 2 := by
  have h0 := all_of_mem (p := fun c => (List.finRange 7).all (eGramCheck c)) e_gram_check
    (List.mem_finRange i)
  have h : eGramCheck i j = true := all_of_mem (p := eGramCheck i) h0 (List.mem_finRange j)
  unfold eGramCheck at h
  have hb : (if (i == j) = true then 12 else 2) = if i = j then 12 else 2 := by
    if hh : i = j then rw [if_pos (beq_iff_eq.mpr hh), if_pos hh]
    else rw [if_neg (fun e => hh (beq_iff_eq.mp e)), if_neg hh]
  rw [← hb]
  exact beq_iff_eq.mp h

/-- Each matching edge lies on 12 orbits. PROVED (choice-free). -/
theorem edge_support (v : Fin 7) : sumFin (fun o : Fin 42 => E v o) = 12 := by
  have hsq : sumFin (fun o => E v o * E v o) = sumFin (fun o => E v o) :=
    Z3FpfOrbitMatrix.sumFin_congr (fun o => E_sq v o)
  rw [← hsq, e_gram v v, if_pos rfl]

/-- The seven edge vectors are linearly independent over `ℤ`. PROVED (choice-free). -/
theorem e_independent (c : Fin 7 → Int)
    (h : ∀ o, sumI (fun i => c i * (E i o : Int)) = 0) (j : Fin 7) : c j = 0 := by
  have hdot : ∀ j, sumI (fun o => (E j o : Int) * sumI (fun i => c i * (E i o : Int))) = 0 := by
    intro j
    rw [sumI_congr (fun o => by rw [h o, Int.mul_zero]), sumI_zero]
  have hgram : ∀ j, 10 * c j + 2 * sumI c = 0 := by
    intro j
    have hex : sumI (fun o => (E j o : Int) * sumI (fun i => c i * (E i o : Int))) =
        sumI (fun i => c i * ((if i = j then 12 else 2 : Nat) : Int)) := by
      rw [sumI_congr (fun o => (sumI_mul_left ((E j o : Int))
        (fun i => c i * (E i o : Int))).symm), sumI_swap]
      apply sumI_congr
      intro i
      have hp : ∀ o, (E j o : Int) * (c i * (E i o : Int)) =
          c i * ((E i o : Int) * (E j o : Int)) := by
        intro o
        rw [← Int.mul_assoc, Int.mul_comm ((E j o : Int)) (c i), Int.mul_assoc,
          Int.mul_comm ((E j o : Int)) ((E i o : Int))]
      rw [sumI_congr hp, sumI_mul_left, ← sumI_prod (fun o => E i o) (fun o => E j o),
        e_gram i j]
    have hdj := hdot j
    rw [hex] at hdj
    have h10 : 10 * c j + 2 * sumI (fun i => c i) = 0 := by
      have hs : sumI (fun i => c i * ((if i = j then 12 else 2 : Nat) : Int)) =
          12 * c j + 2 * sumI (fun i => if i = j then 0 else c i) := by
        have hsplit : sumI (fun i => c i * ((if i = j then 12 else 2 : Nat) : Int)) =
            sumI (fun i => if i = j then c j * 12 else c i * 2) := by
          apply sumI_congr
          intro i
          if hij : i = j then
            rw [if_pos hij, if_pos hij, hij]
            have h12c : ((12 : Nat) : Int) = 12 := by decide
            rw [h12c]
          else
            rw [if_neg hij, if_neg hij]
            have h2c : ((2 : Nat) : Int) = 2 := by decide
            rw [h2c]
        rw [hsplit]
        have hsum : sumI (fun i => if i = j then c j * 12 else c i * 2) =
            c j * 12 + sumI (fun i => if i = j then 0 else c i * 2) := by
          have : (fun i => if i = j then c j * 12 else c i * 2) =
              fun i => (if i = j then c j * 12 else 0) + (if i = j then 0 else c i * 2) := by
            funext i
            if hij : i = j then
              rw [if_pos hij, if_pos hij, if_pos hij, Int.add_zero]
            else
              rw [if_neg hij, if_neg hij, if_neg hij, Int.zero_add]
          rw [sumI_congr (fun i => congrFun this i), sumI_add, sumI_single]
        rw [hsum, Int.mul_comm (c j) 12]
        have hpt : sumI (fun i => if i = j then 0 else c i * 2) =
            sumI (fun i => 2 * (if i = j then 0 else c i)) := by
          apply sumI_congr
          intro i
          if hij : i = j then
            rw [if_pos hij, if_pos hij, Int.mul_zero]
          else
            rw [if_neg hij, if_neg hij, Int.mul_comm]
        rw [hpt, sumI_mul_left]
      have htail : sumI c = c j + sumI (fun i => if i = j then 0 else c i) := by
        have : (fun i => c i) = fun i =>
            (if i = j then c j else 0) + (if i = j then 0 else c i) := by
          funext i
          if hij : i = j then
            rw [if_pos hij, if_pos hij, hij, Int.add_zero]
          else
            rw [if_neg hij, if_neg hij, Int.zero_add]
        rw [sumI_congr (fun i => congrFun this i), sumI_add, sumI_single]
      rw [← hdj, hs, htail]
      omega
    exact h10
  have heq : ∀ j k, c j = c k := by
    intro j k
    have hj := hgram j
    have hk := hgram k
    have : 10 * c j = 10 * c k := by omega
    exact Int.eq_of_mul_eq_mul_left (by decide : (10 : Int) ≠ 0) this
  have h0 := hgram 0
  rw [sumI_congr (fun j => heq j 0), sumI_const] at h0
  have hz : c 0 = 0 := by
    have h24 : ((10 + 2 * 7 : Nat) : Int) * c 0 = 0 := by
      rw [Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_assoc]
      exact h0
    have hdec : ((10 + 2 * 7 : Nat) : Int) = 24 := by decide
    rw [hdec] at h24
    rcases Int.mul_eq_zero.mp h24 with hz | hz
    · exact absurd hz (by decide : (24 : Int) ≠ 0)
    · exact hz
  rw [heq j 0, hz]

/-- `(Ue)`: `Q e_i = 4·1 - 2 e_i`. PROVED (choice-free). -/
theorem q_on_edge {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (i : Fin 7) (o : Fin 42) :
    qMul Q (fun w => (E i w : Int)) o = 4 - 2 * (E i o : Int) := by
  have hUe := sys_Ue h o i
  have hcomm : sumFin (fun w => Q o w * E i w) = sumFin (fun w => E i w * Q o w) :=
    Z3FpfOrbitMatrix.sumFin_congr (fun w => Nat.mul_comm _ _)
  have hNat : sumFin (fun w => Q o w * E i w) = 4 - 2 * E i o := by
    rw [hcomm]
    omega
  have hle : 2 * E i o ≤ 4 := by omega
  unfold qMul
  change sumI (fun w => (Q o w : Int) * (E i w : Int)) = 4 - 2 * (E i o : Int)
  rw [(sumI_prod (fun w => Q o w) (fun w => E i w)).symm, hNat, Int.ofNat_sub hle,
    Int.natCast_mul]
  have h4 : ((4 : Nat) : Int) = 4 := by decide
  have h2 : ((2 : Nat) : Int) = 2 := by decide
  rw [h4, h2]

/-- The all-ones vector is a `12`-eigenvector of `Q`. PROVED (choice-free). -/
theorem q_on_ones {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) : qMul Q (fun _ => 1) o = 12 := by
  unfold qMul
  rw [sumI_congr (fun w => Int.mul_one _), sumI_coe, sys_row h o]
  rfl

theorem qMul_sub (Q : Fin 42 → Fin 42 → Nat) (v w : Fin 42 → Int) (o : Fin 42) :
    qMul Q (fun t => v t - w t) o = qMul Q v o - qMul Q w o := by
  unfold qMul
  rw [sumI_congr (fun t => Int.mul_sub ((Q o t : Int)) (v t) (w t)), sumI_sub]

/-- `e_i - e_6` is a `-2`-eigenvector, for `i < 6`. PROVED (choice-free). -/
theorem q_on_diff {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (i : Fin 6) (o : Fin 42) :
    qMul Q (fun w => (E (emb6 i) w : Int) - (E six w : Int)) o =
      -2 * ((E (emb6 i) o : Int) - (E six o : Int)) := by
  rw [qMul_sub, q_on_edge h (emb6 i), q_on_edge h six]
  omega

theorem emb6_inj (i k : Fin 6) (h : emb6 i = emb6 k) : i = k := by
  apply Fin.ext
  have := congrArg Fin.val h
  exact this

theorem emb6_ne_six (i : Fin 6) : emb6 i ≠ six := by
  intro h
  have hv : i.val = 6 := by
    have hval := congrArg Fin.val h
    rw [show (emb6 i).val = i.val from rfl, show six.val = 6 from rfl] at hval
    exact hval
  have hi := i.isLt
  rw [hv] at hi
  exact Nat.lt_irrefl 6 hi

/-- The six vectors `e_i - e_6` are linearly independent. Dotting the relation
    with `e_k` isolates `10 a_k`, because `Γ(e_i, e_k) - Γ(e_6, e_k)` is `10 δ_ik`.
    PROVED (choice-free). -/
theorem diff_independent (a : Fin 6 → Int)
    (h : ∀ o, sumI (fun i : Fin 6 => a i * ((E (emb6 i) o : Int) - (E six o : Int))) = 0)
    (k : Fin 6) : a k = 0 := by
  have hdot : sumI (fun o => (E (emb6 k) o : Int) *
      sumI (fun i : Fin 6 => a i * ((E (emb6 i) o : Int) - (E six o : Int)))) = 0 := by
    rw [sumI_congr (fun o => by rw [h o, Int.mul_zero]), sumI_zero]
  have hex : sumI (fun o => (E (emb6 k) o : Int) *
      sumI (fun i : Fin 6 => a i * ((E (emb6 i) o : Int) - (E six o : Int)))) =
      sumI (fun i : Fin 6 => a i *
        (((if emb6 i = emb6 k then 12 else 2 : Nat) : Int) -
          ((2 : Nat) : Int))) := by
    rw [sumI_congr (fun o => (sumI_mul_left ((E (emb6 k) o : Int))
      (fun i => a i * ((E (emb6 i) o : Int) - (E six o : Int)))).symm), sumI_swap]
    apply sumI_congr
    intro i
    have hp : ∀ o, (E (emb6 k) o : Int) *
        (a i * ((E (emb6 i) o : Int) - (E six o : Int))) =
        a i * ((E (emb6 i) o : Int) * (E (emb6 k) o : Int) -
          (E six o : Int) * (E (emb6 k) o : Int)) := by
      intro o
      rw [← Int.mul_assoc, Int.mul_comm ((E (emb6 k) o : Int)) (a i), Int.mul_assoc, Int.mul_sub,
        Int.mul_comm ((E (emb6 k) o : Int)) ((E (emb6 i) o : Int)),
        Int.mul_comm ((E (emb6 k) o : Int)) ((E six o : Int))]
    rw [sumI_congr hp, sumI_mul_left, sumI_sub,
      ← sumI_prod (fun o => E (emb6 i) o) (fun o => E (emb6 k) o),
      ← sumI_prod (fun o => E six o) (fun o => E (emb6 k) o),
      e_gram (emb6 i) (emb6 k), e_gram six (emb6 k), if_neg (Ne.symm (emb6_ne_six k))]
  rw [hex] at hdot
  have h10 : sumI (fun i : Fin 6 => a i *
      (((if emb6 i = emb6 k then 12 else 2 : Nat) : Int) - ((2 : Nat) : Int))) = a k * 10 := by
    have hp : sumI (fun i : Fin 6 => a i *
        (((if emb6 i = emb6 k then 12 else 2 : Nat) : Int) - ((2 : Nat) : Int))) =
        sumI (fun i : Fin 6 => if i = k then a k * 10 else 0) := by
      apply sumI_congr
      intro i
      if hik : i = k then
        rw [if_pos hik, if_pos (congrArg emb6 hik), hik]
        omega
      else
        have hne : emb6 i ≠ emb6 k := fun h => hik (emb6_inj i k h)
        rw [if_neg hik, if_neg hne]
        omega
    rw [hp, sumI_single]
  rw [h10] at hdot
  rcases Int.mul_eq_zero.mp hdot with hz | hz
  · exact hz
  · exact absurd hz (by decide : (10 : Int) ≠ 0)

#print axioms list_sum_zero
#print axioms list_sum_mul_left
#print axioms list_sum_mul_right
#print axioms list_sum_add
#print axioms list_sum_sub
#print axioms list_sum_neg
#print axioms list_sum_swap
#print axioms list_sum_coe
#print axioms sumI_add
#print axioms sumI_sub
#print axioms sumI_neg
#print axioms sumI_mul_left
#print axioms sumI_mul_right
#print axioms sumI_swap
#print axioms sumI_zero
#print axioms sumI_coe
#print axioms sumI_prod
#print axioms sumI_single
#print axioms sumI_const
#print axioms sumI_pick
#print axioms sys_Qdiag
#print axioms sys_Qsym
#print axioms sys_row
#print axioms sys_U
#print axioms sys_Ue
#print axioms sys_Srange
#print axioms sys_Ssym
#print axioms sys_So
#print axioms sys_link
#print axioms system_S
#print axioms S_diag_zero
#print axioms trace_S
#print axioms gram_check
#print axioms gram
#print axioms gDiag_check
#print axioms G_diag
#print axioms trace_G
#print axioms G_on_g
#print axioms g_independent
#print axioms shift_expand
#print axioms S_factor
#print axioms SG_zero
#print axioms S_cubic
#print axioms row_square
#print axioms trace_S_sq
#print axioms right_on
#print axioms left_on
#print axioms factor_on
#print axioms eigen_kerG
#print axioms row_closed
#print axioms ker_twelve
#print axioms span_in_kernel
#print axioms eigen_on_span
#print axioms count_b
#print axioms count_c
#print axioms e_row_check
#print axioms e_row
#print axioms e_bit_check
#print axioms E_sq
#print axioms e_gram_check
#print axioms e_gram
#print axioms edge_support
#print axioms e_independent
#print axioms q_on_edge
#print axioms q_on_ones
#print axioms qMul_sub
#print axioms q_on_diff
#print axioms emb6_inj
#print axioms emb6_ne_six
#print axioms diff_independent

end Z2QuotientSpectrum
end Matrix99
