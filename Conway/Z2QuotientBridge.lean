import Conway.Z2Quotient

namespace Conway99.Z2QuotientBridge
open Matrix99
open ConwayOrbit
open Matrix99.Z2Quotient

/-- Sum of `f i` for `0 ≤ i < n` in pure Lean 4 core. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0     => 0
  | m + 1 => sumRange m f + f m

/-- For a single Kneser pair `e < 420` with binary variables `u_e + v_e ≤ 1` and non-negative
    aggregated weights `cu, cv : Nat`, `cu * u_e + cv * v_e ≤ Nat.max cu cv`. -/
theorem pair_capacity_duality (u v cu cv : Nat) (h_bin : u + v ≤ 1) :
    cu * u + cv * v ≤ Nat.max cu cv := by
  unfold Nat.max
  rw [Nat.max_def]
  cases u with
  | zero =>
    cases v with
    | zero => split <;> omega
    | succ v' =>
      cases v' with
      | zero => split <;> omega
      | succ v'' => omega
  | succ u' =>
    cases u' with
    | zero =>
      cases v with
      | zero => split <;> omega
      | succ v' => omega
    | succ u'' => omega

/-- Global 420-pair summation of the dual upper bound: -/
theorem global_420_pair_duality (n : Nat) (u v cu cv : Nat → Nat)
    (h_bin : ∀ e, u e + v e ≤ 1) :
    sumRange n (fun e => cu e * u e + cv e * v e) ≤
    sumRange n (fun e => Nat.max (cu e) (cv e)) := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumRange]
    have hm := pair_capacity_duality (u m) (v m) (cu m) (cv m) (h_bin m)
    omega

/-- **Universal Global Duality Obstruction (`global_farkas_starvation_conflict`)**:
    If a skeleton's aggregated bucket demand `TotalDemand` strictly exceeds the
    420-pair capacity bound `sumRange 420 (fun e => Nat.max (cu e) (cv e))`, then NO valid
    840-variable Kneser assignment `(u, v)` exists! -/
theorem global_farkas_starvation_conflict
    (cu cv : Nat → Nat) (TotalDemand : Nat)
    (h_deficit : sumRange 420 (fun e => Nat.max (cu e) (cv e)) < TotalDemand) :
    ¬ ∃ (u v : Nat → Nat),
        (∀ e, u e + v e ≤ 1) ∧
        sumRange 420 (fun e => cu e * u e + cv e * v e) = TotalDemand := by
  rintro ⟨u, v, h_bin, h_eq⟩
  have h_le := global_420_pair_duality 420 u v cu cv h_bin
  omega

/-! ## Bridge Theorem: Universal Refutation of QuotientSystem -/

/-- **Constructive Bridge Theorem (`no_quotient_system_of_farkas_conflict`)**:
    Any universal refutation of `QuotientSystem Q S` implies the nonexistence of a
    quotient system: `¬ ∃ Q S, QuotientSystem Q S`.
    Proved purely constructively by existential introduction/elimination.
    PROVED (choice-free): axioms [propext]. -/
theorem no_quotient_system_of_farkas_conflict
    (h : ∀ Q S, QuotientSystem Q S → False) :
    ¬ ∃ Q S, QuotientSystem Q S :=
  fun ⟨Q, S, hQS⟩ => h Q S hQS

/-- Combined bridge to hypothesis `hZ2`: a universal refutation of `QuotientSystem Q S`
    refutes the existence of an involution with exactly one fixed point.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem no_involution_of_farkas_conflict
    (h : ∀ Q S, QuotientSystem Q S → False) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_noQuotient (no_quotient_system_of_farkas_conflict h)

/-! ## Division-Free Binary Variable Extraction -/

/-- Extracted `u` bit for an orbit pair `(o, w)`:
    takes value 1 if Q o w = 2 (partner orbit) or if (Q o w = 1 and S o w = 1), else 0.
    Constructive, division-free definition. -/
def extractU (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) (o w : Fin 42) : Nat :=
  if Q o w = 2 then 1 else if Q o w = 1 ∧ S o w = 1 then 1 else 0

/-- Extracted `v` bit for an orbit pair `(o, w)`:
    takes value 1 if Q o w = 2 (partner orbit) or if (Q o w = 1 and S o w = -1), else 0.
    Constructive, division-free definition. -/
def extractV (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) (o w : Fin 42) : Nat :=
  if Q o w = 2 then 1 else if Q o w = 1 ∧ S o w = -1 then 1 else 0

/-- Range bound: `extractU Q S o w ≤ 1`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem extractU_le_one (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) (o w : Fin 42) :
    extractU Q S o w ≤ 1 := by
  unfold extractU
  split <;> try omega
  split <;> omega

/-- Range bound: `extractV Q S o w ≤ 1`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem extractV_le_one (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) (o w : Fin 42) :
    extractV Q S o w ≤ 1 := by
  unfold extractV
  split <;> try omega
  split <;> omega

/-- Single-pair binary packaging: whenever `Q o w ≤ 1`,
    `extractU Q S o w + extractV Q S o w ≤ 1`.
    Holds for any `Q, S` purely from `1 ≠ -1`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem extract_binary_of_le_one (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (o w : Fin 42) (h_le : Q o w ≤ 1) :
    extractU Q S o w + extractV Q S o w ≤ 1 := by
  unfold extractU extractV
  have h2 : ¬ (Q o w = 2) := by omega
  rw [if_neg h2, if_neg h2]
  split
  · rename_i hu
    split
    · rename_i hv
      have h_s1 := hu.2
      have h_sm1 := hv.2
      omega
    · omega
  · split <;> omega


/-- Exact algebraic evaluation of `extractU` and `extractV` for any valid `QuotientSystem`:
    - `Q o w + S o w = 2 * extractU`
    - `Q o w - S o w = 2 * extractV`
    - `extractU + extractV = Q o w`
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem extract_eval (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) (o w : Fin 42) :
    ((Q o w : Int) + S o w = 2 * (extractU Q S o w : Int)) ∧
    ((Q o w : Int) - S o w = 2 * (extractV Q S o w : Int)) ∧
    (extractU Q S o w + extractV Q S o w = Q o w) := by
  have h_le : Q o w ≤ 2 := hQS.1 o w
  have h_S : S o w = -1 ∨ S o w = 0 ∨ S o w = 1 := hQS.2.2.2.2.2.2.1 o w
  have h_link : Q o w = 1 ↔ S o w ≠ 0 := hQS.2.2.2.2.2.2.2.2.2.2 o w
  unfold extractU extractV
  if eq0 : Q o w = 0 then
    have hs0 : S o w = 0 := by
      rcases h_S with hm | hz | hp
      · have : S o w ≠ 0 := by rw [hm]; decide
        have h1 := h_link.mpr this
        omega
      · exact hz
      · have : S o w ≠ 0 := by rw [hp]; decide
        have h1 := h_link.mpr this
        omega
    rw [eq0, hs0]
    have n2 : ¬ (0 = 2) := by decide
    have n1 : ¬ (0 = 1 ∧ (0 : Int) = 1) := by decide
    have nm1 : ¬ (0 = 1 ∧ (0 : Int) = -1) := by decide
    rw [if_neg n2, if_neg n1, if_neg nm1]
    refine ⟨by decide, by decide, by decide⟩
  else if eq1 : Q o w = 1 then
    have hs : S o w = -1 ∨ S o w = 1 := by
      rcases h_S with hm | hz | hp
      · exact Or.inl hm
      · have : Q o w = 1 := eq1
        rw [h_link] at this
        contradiction
      · exact Or.inr hp
    have n2 : ¬ (1 = 2) := by decide
    rw [eq1, if_neg n2]
    rcases hs with hm | hp
    · rw [hm]
      have n_pos : ¬ (1 = 1 ∧ (-1 : Int) = 1) := by decide
      have y_neg : (1 = 1 ∧ (-1 : Int) = -1) := by decide
      rw [if_neg n_pos, if_pos y_neg]
      refine ⟨by decide, by decide, by decide⟩
    · rw [hp]
      have y_pos : (1 = 1 ∧ (1 : Int) = 1) := by decide
      have n_neg : ¬ (1 = 1 ∧ (1 : Int) = -1) := by decide
      rw [if_pos y_pos, if_neg n_neg]
      refine ⟨by decide, by decide, by decide⟩
  else
    have eq2 : Q o w = 2 := by omega
    have hs0 : S o w = 0 := by
      rcases h_S with hm | hz | hp
      · have : S o w ≠ 0 := by rw [hm]; decide
        have h1 := h_link.mpr this
        omega
      · exact hz
      · have : S o w ≠ 0 := by rw [hp]; decide
        have h1 := h_link.mpr this
        omega
    rw [eq2, hs0]
    have y2 : 2 = 2 := rfl
    rw [if_pos y2]
    refine ⟨by decide, by decide, by decide⟩

/-- Binary packaging under `QuotientSystem`: for any pair where `Q o w ≤ 1`,
    `extractU Q S o w + extractV Q S o w ≤ 1`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem extract_binary_of_system (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) (o w : Fin 42) (h_le : Q o w ≤ 1) :
    extractU Q S o w + extractV Q S o w ≤ 1 := by
  have ⟨_, _, h_sum⟩ := extract_eval Q S hQS o w
  omega

/-! ## Projection of Orbit Equations onto External Lines -/

/-- For an orbit `o` and an external line `k` (where `E k o = 0`),
    the total incidence of `Q o w` over lines `k` is 4.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem external_line_demand_Ue (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) (o : Fin 42) (k : Fin 7) (hext : E k o = 0) :
    sumFin (fun w => E k w * Q o w) = 4 := by
  have h := hQS.2.2.2.2.2.1 o k
  omega

/-- For any orbit `o` and any line `k`, the signed incidence sum is 0.
    PROVED (choice-free): axioms [propext]. -/
theorem external_line_demand_So (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) (o : Fin 42) (k : Fin 7) :
    sumI (fun w => g k w * S o w) = 0 :=
  hQS.2.2.2.2.2.2.2.2.2.1 o k

/-- Sum of list of integer sums distributes over addition.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem list_sum_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, ih]
    omega

/-- `sumI` distributes over addition.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumI_add {n : Nat} (f g : Fin n → Int) :
    sumI (fun j => f j + g j) = sumI f + sumI g :=
  list_sum_add (List.finRange n) f g

/-- Sum of list of integer differences distributes over subtraction.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem list_sum_subI {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, ih]
    omega

/-- `sumI` distributes over subtraction.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumI_subI {n : Nat} (f g : Fin n → Int) :
    sumI (fun j => f j - g j) = sumI f - sumI g :=
  list_sum_subI (List.finRange n) f g

/-- Integer cast commutes with list summation.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem list_sum_natCast {α : Type} (l : List α) (f : α → Nat) :
    (l.map (fun x => (f x : Int))).sum = ((l.map f).sum : Int) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Int.natCast_add]

/-- `sumI` of a cast `Nat → Int` equals `sumFin` cast to `Int`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem sumI_natCast {n : Nat} (f : Fin n → Nat) :
    sumI (fun j => (f j : Int)) = (sumFin f : Int) :=
  list_sum_natCast (List.finRange n) f

/-- The unscaled plus-gauge demand sum for orbit `o` and external line `k`. -/
def rawBucketPlus (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (o : Fin 42) (k : Fin 7) : Int :=
  sumI (fun w => ((E k w * Q o w : Nat) : Int) + g k w * S o w)

/-- The unscaled minus-gauge demand sum for orbit `o` and external line `k`. -/
def rawBucketMinus (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (o : Fin 42) (k : Fin 7) : Int :=
  sumI (fun w => ((E k w * Q o w : Nat) : Int) - g k w * S o w)

/-- Unscaled plus-gauge demand on any external line `k` is identically 4.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem rawBucketPlus_demand (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) (o : Fin 42) (k : Fin 7) (hext : E k o = 0) :
    rawBucketPlus Q S o k = 4 := by
  unfold rawBucketPlus
  rw [sumI_add, sumI_natCast (fun w => E k w * Q o w)]
  have hUe := external_line_demand_Ue Q S hQS o k hext
  have hSo := external_line_demand_So Q S hQS o k
  rw [hUe, hSo]
  rfl

/-- Unscaled minus-gauge demand on any external line `k` is identically 4.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem rawBucketMinus_demand (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) (o : Fin 42) (k : Fin 7) (hext : E k o = 0) :
    rawBucketMinus Q S o k = 4 := by
  unfold rawBucketMinus
  rw [sumI_subI, sumI_natCast (fun w => E k w * Q o w)]
  have hUe := external_line_demand_Ue Q S hQS o k hext
  have hSo := external_line_demand_So Q S hQS o k
  rw [hUe, hSo]
  rfl

/-- Total plus-gauge anchor contribution for orbit `o` on external line `k`. -/
def anchorDemandPlus (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (o : Fin 42) (k : Fin 7) : Int :=
  sumI (fun w => if Mq o w > 0 then ((E k w * Q o w : Nat) : Int) + g k w * S o w else 0)

/-- Total minus-gauge anchor contribution for orbit `o` on external line `k`. -/
def anchorDemandMinus (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (o : Fin 42) (k : Fin 7) : Int :=
  sumI (fun w => if Mq o w > 0 then ((E k w * Q o w : Nat) : Int) - g k w * S o w else 0)

/-- Free Kneser plus-gauge contribution for orbit `o` on external line `k`. -/
def kneserDemandPlus (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (o : Fin 42) (k : Fin 7) : Int :=
  sumI (fun w => if Mq o w = 0 then ((E k w * Q o w : Nat) : Int) + g k w * S o w else 0)

/-- Free Kneser minus-gauge contribution for orbit `o` on external line `k`. -/
def kneserDemandMinus (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (o : Fin 42) (k : Fin 7) : Int :=
  sumI (fun w => if Mq o w = 0 then ((E k w * Q o w : Nat) : Int) - g k w * S o w else 0)

/-- Splitting of plus-gauge bucket into anchor and free Kneser sums.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem rawBucketPlus_split (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (o : Fin 42) (k : Fin 7) :
    rawBucketPlus Q S o k = anchorDemandPlus Q S o k + kneserDemandPlus Q S o k := by
  unfold rawBucketPlus anchorDemandPlus kneserDemandPlus
  rw [← sumI_add]
  apply congrArg sumI
  funext w
  if h : Mq o w = 0 then
    have hgt : ¬ (Mq o w > 0) := by omega
    rw [if_pos h, if_neg hgt, Int.zero_add]
  else
    have hgt : Mq o w > 0 := by omega
    rw [if_neg h, if_pos hgt, Int.add_zero]

/-- Splitting of minus-gauge bucket into anchor and free Kneser sums.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem rawBucketMinus_split (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (o : Fin 42) (k : Fin 7) :
    rawBucketMinus Q S o k = anchorDemandMinus Q S o k + kneserDemandMinus Q S o k := by
  unfold rawBucketMinus anchorDemandMinus kneserDemandMinus
  rw [← sumI_add]
  apply congrArg sumI
  funext w
  if h : Mq o w = 0 then
    have hgt : ¬ (Mq o w > 0) := by omega
    rw [if_pos h, if_neg hgt, Int.zero_add]
  else
    have hgt : Mq o w > 0 := by omega
    rw [if_neg h, if_pos hgt, Int.add_zero]

/-- The free Kneser plus-demand is complementary to the anchor demand:
    `kneserDemandPlus = 4 - anchorDemandPlus`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem kneserDemandPlus_eq (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) (o : Fin 42) (k : Fin 7) (hext : E k o = 0) :
    kneserDemandPlus Q S o k = 4 - anchorDemandPlus Q S o k := by
  have h_tot := rawBucketPlus_demand Q S hQS o k hext
  have h_spl := rawBucketPlus_split Q S o k
  omega

/-- The free Kneser minus-demand is complementary to the anchor demand:
    `kneserDemandMinus = 4 - anchorDemandMinus`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem kneserDemandMinus_eq (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) (o : Fin 42) (k : Fin 7) (hext : E k o = 0) :
    kneserDemandMinus Q S o k = 4 - anchorDemandMinus Q S o k := by
  have h_tot := rawBucketMinus_demand Q S hQS o k hext
  have h_spl := rawBucketMinus_split Q S o k
  omega

/-! ## The 420-Equation Farkas System Template -/

/-- A 420-bucket linear system over 420 Kneser pairs with demand vector `b`.
    For each equation `i < 420`, `Au i e` and `Av i e` are binary incidence coefficients
    of `u e` and `v e`, and `b i` is the target demand. -/
structure BucketSystem420 where
  Au : Nat → Nat → Nat
  Av : Nat → Nat → Nat
  b  : Nat → Nat

/-- An assignment `(u, v)` satisfies the 420-bucket system if variables are binary
    (`u e + v e ≤ 1`) and all 420 equations are satisfied. -/
def SatisfiesBucketSystem (sys : BucketSystem420) (u v : Nat → Nat) : Prop :=
  (∀ e, u e + v e ≤ 1) ∧
  (∀ i, i < 420 → sumRange 420 (fun e => sys.Au i e * u e + sys.Av i e * v e) = sys.b i)

/-- Dual aggregation weights for variable `u e` under dual weights `y : Nat → Nat`. -/
def dualCu (sys : BucketSystem420) (y : Nat → Nat) (e : Nat) : Nat :=
  sumRange 420 (fun i => y i * sys.Au i e)

/-- Dual aggregation weights for variable `v e` under dual weights `y : Nat → Nat`. -/
def dualCv (sys : BucketSystem420) (y : Nat → Nat) (e : Nat) : Nat :=
  sumRange 420 (fun i => y i * sys.Av i e)

/-- Total aggregated demand under dual weights `y`. -/
def totalDualDemand (sys : BucketSystem420) (y : Nat → Nat) : Nat :=
  sumRange 420 (fun i => y i * sys.b i)

/-- **Universal Reduction of QuotientSystem via 420-Bucket Farkas Conflict**:
    If any `QuotientSystem Q S` yields a satisfied 420-bucket system `sys` admitting
    a Farkas starvation certificate `(y, h_deficit)`, then no `QuotientSystem` exists.
    PROVED (choice-free): axioms [propext, Quot.sound].
    Caveat: the hypothesis `extract_sys` is equivalent to `¬ ∃ Q S, QuotientSystem Q S`
    (F3), so this theorem reduces nothing. -/
theorem no_quotient_system_of_bucket_farkas
    (extract_sys : ∀ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int),
      QuotientSystem Q S → ∃ (sys : BucketSystem420) (u v : Nat → Nat),
        SatisfiesBucketSystem sys u v ∧
        ∃ (y : Nat → Nat),
          sumRange 420 (fun e => dualCu sys y e * u e + dualCv sys y e * v e) = totalDualDemand sys y ∧
          sumRange 420 (fun e => Nat.max (dualCu sys y e) (dualCv sys y e)) < totalDualDemand sys y) :
    ¬ ∃ Q S, QuotientSystem Q S := by
  apply no_quotient_system_of_farkas_conflict
  intro Q S hQS
  rcases extract_sys Q S hQS with ⟨sys, u, v, ⟨h_bin, _⟩, y, h_eq, h_def⟩
  exact global_farkas_starvation_conflict (dualCu sys y) (dualCv sys y) (totalDualDemand sys y)
    h_def ⟨u, v, h_bin, h_eq⟩

#print axioms pair_capacity_duality
#print axioms global_420_pair_duality
#print axioms global_farkas_starvation_conflict
#print axioms no_quotient_system_of_farkas_conflict
#print axioms no_involution_of_farkas_conflict
#print axioms extractU_le_one
#print axioms extractV_le_one
#print axioms extract_binary_of_le_one
#print axioms extract_eval
#print axioms extract_binary_of_system
#print axioms external_line_demand_Ue
#print axioms external_line_demand_So
#print axioms rawBucketPlus_demand
#print axioms rawBucketMinus_demand
#print axioms rawBucketPlus_split
#print axioms rawBucketMinus_split
#print axioms kneserDemandPlus_eq
#print axioms kneserDemandMinus_eq
#print axioms no_quotient_system_of_bucket_farkas

end Conway99.Z2QuotientBridge
