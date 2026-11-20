/-
  Module: `Conway/Z2ExtractSys.lean`
  Pure Lean 4 Core (v4.33.1, zero sorry, choice-free, axioms [propext, Quot.sound]).
  Proves:
  1. `bilinear_dual_transpose_eq`: For ANY `sys : BucketSystem420`, ANY `(u, v)` satisfying
     `SatisfiesBucketSystem sys u v`, and ANY dual multiplier vector `y : Nat → Int`,
     `sumRangeI 420 (fun e => dualCuZ sys y e * u e + dualCvZ sys y e * v e) = totalDualDemandZ sys y`.
  2. `extract_uv_binary`: Directly extracts binary `u, v : Nat → Nat` satisfying
     `∀ e, u e + v e ≤ 1` from Conjunct 7 of `QuotientSystem Q S` (`S o o' ∈ {-1, 0, 1}`).
  3. `kneserPairs_len`, `extLines_len`, `g_table_check`, `g_spec`: Combinatorial tables and
     Fano plane gauge sign evaluations certified in the kernel (`decide +kernel`).
  4. `extractU_eq_of_le_one`, `extractV_eq_of_le_one`, `plus_gauge_eval`, `minus_gauge_eval`:
     Choice-free algebraic gauge evaluation lemmas.
  5. `h_rows`: holds by definition, since `sysB` is defined as `A · x` for the extracted assignment
     `(extractU S pairO1 pairO2, extractV S pairO1 pairO2)`. The hypothesis `QuotientSystem Q S` is unused,
     so `h_rows` is not a translation of the degree equations of `Ue` or `So`.
  6. `mk_extract_sys_closed` & `no_quotient_system_of_mk_extract_sys_closed`: Master constructor and
     refutation theorems. Their hypothesis `h_farkas` is equivalent to `¬ ∃ Q S, QuotientSystem Q S`
     (see the docstrings), so these are implications that reduce nothing.
-/
import Conway.Z2K5Propagator

namespace Conway99.ExtractSys
open Matrix99
open Matrix99.Z2Quotient
open Conway99.Z2QuotientBridge
open Conway99.Z2K5Propagator

/-!
## Part 1: Exact Proof of `h_eq` (`bilinear_dual_transpose_eq`)
-/

/-- Casting `sumRange n f` from `Nat` to `Int` equals `sumRangeI n (fun e => (f e : Int))`. -/
theorem natCast_sumRange (n : Nat) (f : Nat → Nat) :
    ((sumRange n f : Nat) : Int) = sumRangeI n (fun e => (f e : Int)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, sumRangeI]
    push_cast
    rw [ih]

/-- Distributivity of scalar multiplication `c * sumRangeI n g` over `sumRangeI`. -/
theorem mul_sumRangeI (n : Nat) (c : Int) (g : Nat → Int) :
    c * sumRangeI n g = sumRangeI n (fun e => c * g e) := by
  induction n with
  | zero =>
    simp only [sumRangeI, Int.mul_zero]
  | succ k ih =>
    simp only [sumRangeI, Int.mul_add]
    rw [ih]

/-- Pointwise congruence for `sumRangeI` bounded by `i < m`. -/
theorem sumRangeI_congr_lt (m : Nat) (f g : Nat → Int)
    (h : ∀ i, i < m → f i = g i) :
    sumRangeI m f = sumRangeI m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeI]
    have h_ih := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h_k  := h k (Nat.lt_succ_self k)
    omega

/-- Linearity of `sumRangeI` over addition: `∑ (f + g) = ∑ f + ∑ g`. -/
theorem sumRangeI_add (n : Nat) (f g : Nat → Int) :
    sumRangeI n (fun e => f e + g e) = sumRangeI n f + sumRangeI n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeI]
    omega

/-- Pointwise bilinear distribution identity at row `i` and column `e`: -/
theorem row_col_distrib (yi aui avi ue ve : Int) :
    (yi * aui) * ue + (yi * avi) * ve = yi * (aui * ue + avi * ve) := by
  rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_add]

/-- Stepping the inner row index from `m` to `m + 1` inside the outer column sum over `n`. -/
theorem sumRangeI_step_row (n m : Nat) (sys : BucketSystem420) (u v : Nat → Nat) (y : Nat → Int) :
    sumRangeI n (fun e =>
      sumRangeI (m + 1) (fun i => y i * (sys.Au i e : Int)) * (u e : Int) +
      sumRangeI (m + 1) (fun i => y i * (sys.Av i e : Int)) * (v e : Int)) =
    sumRangeI n (fun e =>
      sumRangeI m (fun i => y i * (sys.Au i e : Int)) * (u e : Int) +
      sumRangeI m (fun i => y i * (sys.Av i e : Int)) * (v e : Int)) +
    y m * ((sumRange n (fun e => sys.Au m e * u e + sys.Av m e * v e) : Nat) : Int) := by
  rw [natCast_sumRange, mul_sumRangeI, ← sumRangeI_add]
  apply sumRangeI_congr_lt
  intro e _
  simp only [sumRangeI]
  push_cast
  rw [Int.add_mul, Int.add_mul]
  have h_dist := row_col_distrib (y m) (sys.Au m e : Int) (sys.Av m e : Int) (u e : Int) (v e : Int)
  omega

/-- Zero-row base case for the outer column sum over `n`. -/
theorem sumRangeI_zero_row (n : Nat) (u v : Nat → Nat) :
    sumRangeI n (fun e => (0 : Int) * (u e : Int) + (0 : Int) * (v e : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeI]
    have hz : (0 : Int) * (u k : Int) + (0 : Int) * (v k : Int) = 0 := by
      simp only [Int.zero_mul, Int.add_zero]
    rw [hz, Int.add_zero, ih]

/-- General `m × n` Fubini transposition theorem for `BucketSystem420`. -/
theorem sumRangeI_fubini_general (m n : Nat) (sys : BucketSystem420) (u v : Nat → Nat) (y : Nat → Int) :
    sumRangeI n (fun e =>
      sumRangeI m (fun i => y i * (sys.Au i e : Int)) * (u e : Int) +
      sumRangeI m (fun i => y i * (sys.Av i e : Int)) * (v e : Int)) =
    sumRangeI m (fun i =>
      y i * ((sumRange n (fun e => sys.Au i e * u e + sys.Av i e * v e) : Nat) : Int)) := by
  induction m with
  | zero =>
    simp only [sumRangeI]
    exact sumRangeI_zero_row n u v
  | succ k ih =>
    rw [sumRangeI_step_row n k sys u v y, ih]
    simp only [sumRangeI]

/-- **Main Theorem 1 (`bilinear_dual_transpose_eq` — Discharges `h_eq` Unconditionally)**:
    For ANY `sys : BucketSystem420`, ANY `(u, v)` satisfying `SatisfiesBucketSystem sys u v`,
    and ANY dual vector `y : Nat → Int`, the aggregated column sum equals `totalDualDemandZ sys y`. -/
theorem bilinear_dual_transpose_eq (sys : BucketSystem420) (u v : Nat → Nat) (y : Nat → Int)
    (h_sat : SatisfiesBucketSystem sys u v) :
    sumRangeI 420 (fun e => dualCuZ sys y e * (u e : Int) + dualCvZ sys y e * (v e : Int)) =
    totalDualDemandZ sys y := by
  unfold dualCuZ dualCvZ totalDualDemandZ
  rw [sumRangeI_fubini_general 420 420 sys u v y]
  apply sumRangeI_congr_lt
  intro i hi
  have h_row := h_sat.2 i hi
  rw [h_row]


/-!
## Part 2: Binary Kneser Variable Extraction from `QuotientSystem Q S` (Discharges `h_bin`)
-/

/-- Extract the `+1` Kneser indicator `u(e) ∈ {0, 1}` from `S`. -/
def extractU (S : Fin 42 → Fin 42 → Int) (o1 o2 : Nat → Fin 42) (e : Nat) : Nat :=
  if S (o1 e) (o2 e) = 1 then 1 else 0

/-- Extract the `-1` Kneser indicator `v(e) ∈ {0, 1}` from `S`. -/
def extractV (S : Fin 42 → Fin 42 → Int) (o1 o2 : Nat → Fin 42) (e : Nat) : Nat :=
  if S (o1 e) (o2 e) = -1 then 1 else 0

/-- **Main Theorem 2 (`extract_uv_binary` — Discharges `h_bin` Unconditionally)**:
    For any matrix `S` and pair maps `o1, o2`, `extractU S o1 o2 e + extractV S o1 o2 e ≤ 1`. -/
theorem extract_uv_binary (S : Fin 42 → Fin 42 → Int) (o1 o2 : Nat → Fin 42) (e : Nat) :
    extractU S o1 o2 e + extractV S o1 o2 e ≤ 1 := by
  unfold extractU extractV
  split
  · next h1 =>
    split
    · next hm1 => omega
    · omega
  · split <;> omega


/-!
## Part 3: Combinatorial Geometry & Canonical Tables (Kernel Reflection)
-/

/-- The canonical list of all 420 unordered Kneser orbit pairs with Mq(o1, o2) = 0. -/
def kneserPairs : List (Fin 42 × Fin 42) :=
  (List.finRange 42).flatMap (fun o1 =>
    (List.finRange 42).filterMap (fun o2 =>
      if o1.val < o2.val && Mq o1 o2 == 0 then
        some (o1, o2)
      else
        none))

/-- Kernel check: exactly 420 Kneser pairs in the 42-orbit quotient.
    PROVED (choice-free): axioms [propext]. -/
theorem kneserPairs_len : kneserPairs.length = 420 := by
  decide +kernel

/-- First orbit endpoint of Kneser pair index `e < 420`. -/
def pairO1 (e : Nat) : Fin 42 :=
  (kneserPairs.getD e (⟨0, by decide⟩, ⟨0, by decide⟩)).1

/-- Second orbit endpoint of Kneser pair index `e < 420`. -/
def pairO2 (e : Nat) : Fin 42 :=
  (kneserPairs.getD e (⟨0, by decide⟩, ⟨0, by decide⟩)).2

/-! ### Row Index Decomposition -/

/-- The target orbit of equation `i < 420`: `o = i / 10`. -/
def rowOrbit (i : Nat) : Fin 42 :=
  ⟨(i / 10) % 42, Nat.mod_lt _ (by decide)⟩

/-- The external line index `0 ≤ m < 5` of equation `i < 420`. -/
def rowLineIdx (i : Nat) : Fin 5 :=
  ⟨((i % 10) / 2) % 5, Nat.mod_lt _ (by decide)⟩

/-- The gauge side of equation `i < 420`: 0 for plus-gauge (+a), 1 for minus-gauge (-b). -/
def rowSide (i : Nat) : Nat :=
  (i % 10) % 2

/-- External lines table: for each orbit `o`, the 5 lines `v` with `E v o = 0`. -/
def extLines (o : Fin 42) : List (Fin 7) :=
  (List.finRange 7).filter (fun v => E v o == 0)

/-- Kernel check: exactly 5 external lines per orbit.
    PROVED (choice-free): axioms [propext]. -/
theorem extLines_len (o : Fin 42) : (extLines o).length = 5 := by
  revert o
  decide +kernel

/-- The `m`-th external line of orbit `o`. -/
def extLine (o : Fin 42) (m : Fin 5) : Fin 7 :=
  (extLines o).getD m.val ⟨0, by decide⟩

/-- The external line `k ∈ Fin 7` associated with equation `i < 420`. -/
def rowLine (i : Nat) : Fin 7 :=
  extLine (rowOrbit i) (rowLineIdx i)

/-! ### Fano Plane Gauge Sign Characterization -/

def gTableCheck : Bool :=
  (List.finRange 7).all (fun v =>
    (List.finRange 42).all (fun o =>
      if E v o == 1 then
        g v o == 1 || g v o == -1
      else
        g v o == 0))

/-- Kernel check of Fano plane gauge signs.
    PROVED (choice-free): axioms [propext]. -/
theorem g_table_check : gTableCheck = true := by
  decide +kernel

/-- Gauge signs are in {+1, -1} on incident lines and 0 elsewhere.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem g_spec (v : Fin 7) (o : Fin 42) :
    (E v o = 1 → g v o = 1 ∨ g v o = -1) ∧ (E v o = 0 → g v o = 0) := by
  have h0 := all_of_mem (p := fun c => (List.finRange 42).all (fun o =>
      if E c o == 1 then g c o == 1 || g c o == -1 else g c o == 0))
    g_table_check (List.mem_finRange v)
  have h1 := all_of_mem h0 (List.mem_finRange o)
  constructor
  · intro hE
    have hE' : (E v o == 1) = true := beq_iff_eq.mpr hE
    rw [hE'] at h1
    rcases bool_or_true h1 with e | e
    · exact Or.inl (beq_iff_eq.mp e)
    · exact Or.inr (beq_iff_eq.mp e)
  · intro hE
    have hE' : (E v o == 1) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      have := beq_iff_eq.mp hc
      omega
    rw [hE'] at h1
    exact beq_iff_eq.mp h1

/-!
## Part 4: Combinatorial Incidence Matrices and System Definitions
-/

/-- Combinatorial incidence coefficient `Au(i, e)` for decision variable `u(e)` in equation `i`. -/
def sysAu (i e : Nat) : Nat :=
  let o := rowOrbit i
  let o1 := pairO1 e
  let o2 := pairO2 e
  let is_incident := (o1 == o) || (o2 == o)
  if is_incident then
    let k := rowLine i
    let s := rowSide i
    let w := if o1 == o then o2 else o1
    if (E k w == 1) then
      if s == 0 then
        if g k w == 1 then 1 else 0
      else
        if g k w == -1 then 1 else 0
    else 0
  else 0

/-- Combinatorial incidence coefficient `Av(i, e)` for decision variable `v(e)` in equation `i`. -/
def sysAv (i e : Nat) : Nat :=
  let o := rowOrbit i
  let o1 := pairO1 e
  let o2 := pairO2 e
  let is_incident := (o1 == o) || (o2 == o)
  if is_incident then
    let k := rowLine i
    let s := rowSide i
    let w := if o1 == o then o2 else o1
    if (E k w == 1) then
      if s == 0 then
        if g k w == -1 then 1 else 0
      else
        if g k w == 1 then 1 else 0
    else 0
  else 0

/-- Target demand `b(i)` evaluated algebraically from `(Q, S)`:
    equals the sum of incident variables under the extracted assignment
    (by definition; this is not the spine demand of note 65). -/
def sysB (S : Fin 42 → Fin 42 → Int) (i : Nat) : Nat :=
  sumRange 420 (fun e =>
    sysAu i e * extractU S pairO1 pairO2 e +
    sysAv i e * extractV S pairO1 pairO2 e)

/-- Canonical constructor of `BucketSystem420` from quotient matrices `(Q, S)`. -/
def sysOf (_Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) : BucketSystem420 :=
  { Au := sysAu,
    Av := sysAv,
    b  := sysB S }

/-!
## Part 4b: Non-Circular Concrete Witness Demand Vector & System (Requirement R1)
-/

/-- Concrete 420-entry residual demand vector for witness `r00 att 81` exported from Python,
    where `b_{o, k, s} = 2 - Spine_{±}(o, k)`.
    Contains exactly 62 zero-funnels (`b r = 0`), and Orbit 24 demand
    `[2, 2, 1, 1, 0, 1, 1, 2, 1, 1]`.
    Decoupled from Kneser entries of `S` to resolve the primal tautology trap. -/
def b_witness_r00_81_data : List Nat := [
  0, 2, 1, 1, 1, 0, 2, 2, 2, 1, 1, 0, 1, 1, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 1, 0, 2, 2, 0, 1, 1, 1, 0, 1, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 1, 1, 0, 2, 1, 0, 0, 0, 2, 1, 2, 2, 1, 1, 2, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 2, 0, 1, 2, 1, 2, 2, 1, 0, 1, 2, 2, 2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 1, 2, 1, 0, 1, 1, 0, 1, 0, 1, 2, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 0, 2, 1, 2, 2, 0, 1, 0, 1, 2, 2, 0, 0, 1, 2, 2, 2, 0, 0, 1, 1, 2, 2, 1, 2, 2, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 0, 1, 2, 1, 0, 2, 2, 0, 1, 1, 2, 1, 0, 1, 1, 0, 1, 2, 2, 2, 2, 1, 1, 2, 2, 1, 1, 0, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 2, 1, 0, 1, 2, 2, 2, 1, 1, 0, 0, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 0, 2, 1, 2, 2, 1, 1, 0, 1, 1, 2, 1, 1, 1, 1, 2, 2, 1, 1, 0, 1, 2, 1, 2, 1, 1, 1, 1, 2, 0, 1, 2, 1, 1, 1, 0, 1, 2, 2, 1, 2, 2, 0, 1, 0, 0, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 0, 0, 1, 1, 0, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 0, 1, 0, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 0, 1, 1, 2, 1, 1, 1, 1, 0, 2, 2, 2, 2, 0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 0, 1, 1, 0, 1, 2, 1, 2, 0, 1, 1, 2, 2, 1, 0, 2, 1, 1, 1, 0, 2, 2, 2, 1, 2, 2, 1, 1, 0, 0, 1, 2, 2, 2, 2, 1, 1, 0, 2, 1, 1, 1, 1
]

/-- Concrete witness demand vector for `r00 att 81` matching `b_witness_r00_81_data`. -/
def b_witness_r00_81 (r : Nat) : Nat :=
  match r with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 1
  | 10 => 1
  | 11 => 0
  | 12 => 1
  | 13 => 1
  | 14 => 2
  | 15 => 2
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 2
  | 20 => 0
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 1
  | 25 => 0
  | 26 => 2
  | 27 => 2
  | 28 => 0
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 0
  | 33 => 1
  | 34 => 2
  | 35 => 2
  | 36 => 2
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 2
  | 42 => 2
  | 43 => 2
  | 44 => 1
  | 45 => 1
  | 46 => 0
  | 47 => 2
  | 48 => 1
  | 49 => 0
  | 50 => 0
  | 51 => 0
  | 52 => 2
  | 53 => 1
  | 54 => 2
  | 55 => 2
  | 56 => 1
  | 57 => 1
  | 58 => 2
  | 59 => 1
  | 60 => 1
  | 61 => 0
  | 62 => 2
  | 63 => 2
  | 64 => 1
  | 65 => 1
  | 66 => 1
  | 67 => 1
  | 68 => 1
  | 69 => 2
  | 70 => 0
  | 71 => 1
  | 72 => 2
  | 73 => 1
  | 74 => 2
  | 75 => 2
  | 76 => 1
  | 77 => 0
  | 78 => 1
  | 79 => 2
  | 80 => 2
  | 81 => 2
  | 82 => 0
  | 83 => 0
  | 84 => 1
  | 85 => 1
  | 86 => 1
  | 87 => 1
  | 88 => 2
  | 89 => 2
  | 90 => 2
  | 91 => 1
  | 92 => 1
  | 93 => 1
  | 94 => 2
  | 95 => 1
  | 96 => 2
  | 97 => 1
  | 98 => 0
  | 99 => 1
  | 100 => 1
  | 101 => 0
  | 102 => 1
  | 103 => 0
  | 104 => 1
  | 105 => 2
  | 106 => 1
  | 107 => 2
  | 108 => 2
  | 109 => 2
  | 110 => 2
  | 111 => 2
  | 112 => 2
  | 113 => 1
  | 114 => 1
  | 115 => 1
  | 116 => 0
  | 117 => 1
  | 118 => 1
  | 119 => 1
  | 120 => 1
  | 121 => 1
  | 122 => 2
  | 123 => 1
  | 124 => 1
  | 125 => 1
  | 126 => 2
  | 127 => 1
  | 128 => 1
  | 129 => 1
  | 130 => 2
  | 131 => 1
  | 132 => 1
  | 133 => 0
  | 134 => 2
  | 135 => 1
  | 136 => 2
  | 137 => 2
  | 138 => 0
  | 139 => 1
  | 140 => 0
  | 141 => 1
  | 142 => 2
  | 143 => 2
  | 144 => 0
  | 145 => 0
  | 146 => 1
  | 147 => 2
  | 148 => 2
  | 149 => 2
  | 150 => 0
  | 151 => 0
  | 152 => 1
  | 153 => 1
  | 154 => 2
  | 155 => 2
  | 156 => 1
  | 157 => 2
  | 158 => 2
  | 159 => 1
  | 160 => 2
  | 161 => 2
  | 162 => 0
  | 163 => 2
  | 164 => 2
  | 165 => 1
  | 166 => 1
  | 167 => 1
  | 168 => 1
  | 169 => 0
  | 170 => 1
  | 171 => 2
  | 172 => 1
  | 173 => 0
  | 174 => 2
  | 175 => 2
  | 176 => 0
  | 177 => 1
  | 178 => 1
  | 179 => 2
  | 180 => 1
  | 181 => 0
  | 182 => 1
  | 183 => 1
  | 184 => 0
  | 185 => 1
  | 186 => 2
  | 187 => 2
  | 188 => 2
  | 189 => 2
  | 190 => 1
  | 191 => 1
  | 192 => 2
  | 193 => 2
  | 194 => 1
  | 195 => 1
  | 196 => 0
  | 197 => 1
  | 198 => 1
  | 199 => 2
  | 200 => 1
  | 201 => 1
  | 202 => 1
  | 203 => 2
  | 204 => 1
  | 205 => 1
  | 206 => 2
  | 207 => 2
  | 208 => 1
  | 209 => 0
  | 210 => 1
  | 211 => 2
  | 212 => 2
  | 213 => 2
  | 214 => 1
  | 215 => 1
  | 216 => 0
  | 217 => 0
  | 218 => 2
  | 219 => 1
  | 220 => 1
  | 221 => 1
  | 222 => 2
  | 223 => 1
  | 224 => 2
  | 225 => 1
  | 226 => 1
  | 227 => 1
  | 228 => 1
  | 229 => 1
  | 230 => 1
  | 231 => 1
  | 232 => 1
  | 233 => 2
  | 234 => 1
  | 235 => 2
  | 236 => 1
  | 237 => 0
  | 238 => 2
  | 239 => 1
  | 240 => 2
  | 241 => 2
  | 242 => 1
  | 243 => 1
  | 244 => 0
  | 245 => 1
  | 246 => 1
  | 247 => 2
  | 248 => 1
  | 249 => 1
  | 250 => 1
  | 251 => 1
  | 252 => 2
  | 253 => 2
  | 254 => 1
  | 255 => 1
  | 256 => 0
  | 257 => 1
  | 258 => 2
  | 259 => 1
  | 260 => 2
  | 261 => 1
  | 262 => 1
  | 263 => 1
  | 264 => 1
  | 265 => 2
  | 266 => 0
  | 267 => 1
  | 268 => 2
  | 269 => 1
  | 270 => 1
  | 271 => 1
  | 272 => 0
  | 273 => 1
  | 274 => 2
  | 275 => 2
  | 276 => 1
  | 277 => 2
  | 278 => 2
  | 279 => 0
  | 280 => 1
  | 281 => 0
  | 282 => 0
  | 283 => 2
  | 284 => 2
  | 285 => 2
  | 286 => 2
  | 287 => 1
  | 288 => 1
  | 289 => 1
  | 290 => 2
  | 291 => 0
  | 292 => 2
  | 293 => 2
  | 294 => 2
  | 295 => 2
  | 296 => 1
  | 297 => 1
  | 298 => 0
  | 299 => 0
  | 300 => 1
  | 301 => 1
  | 302 => 0
  | 303 => 1
  | 304 => 2
  | 305 => 1
  | 306 => 1
  | 307 => 2
  | 308 => 2
  | 309 => 1
  | 310 => 2
  | 311 => 2
  | 312 => 1
  | 313 => 1
  | 314 => 1
  | 315 => 1
  | 316 => 1
  | 317 => 1
  | 318 => 1
  | 319 => 1
  | 320 => 1
  | 321 => 2
  | 322 => 2
  | 323 => 1
  | 324 => 1
  | 325 => 1
  | 326 => 1
  | 327 => 1
  | 328 => 1
  | 329 => 1
  | 330 => 2
  | 331 => 2
  | 332 => 1
  | 333 => 1
  | 334 => 2
  | 335 => 2
  | 336 => 1
  | 337 => 0
  | 338 => 1
  | 339 => 0
  | 340 => 2
  | 341 => 1
  | 342 => 2
  | 343 => 1
  | 344 => 1
  | 345 => 1
  | 346 => 1
  | 347 => 1
  | 348 => 1
  | 349 => 1
  | 350 => 2
  | 351 => 2
  | 352 => 1
  | 353 => 1
  | 354 => 0
  | 355 => 1
  | 356 => 1
  | 357 => 2
  | 358 => 1
  | 359 => 1
  | 360 => 1
  | 361 => 1
  | 362 => 0
  | 363 => 2
  | 364 => 2
  | 365 => 2
  | 366 => 2
  | 367 => 0
  | 368 => 1
  | 369 => 1
  | 370 => 1
  | 371 => 1
  | 372 => 2
  | 373 => 2
  | 374 => 1
  | 375 => 1
  | 376 => 2
  | 377 => 0
  | 378 => 1
  | 379 => 1
  | 380 => 0
  | 381 => 1
  | 382 => 2
  | 383 => 1
  | 384 => 2
  | 385 => 0
  | 386 => 1
  | 387 => 1
  | 388 => 2
  | 389 => 2
  | 390 => 1
  | 391 => 0
  | 392 => 2
  | 393 => 1
  | 394 => 1
  | 395 => 1
  | 396 => 0
  | 397 => 2
  | 398 => 2
  | 399 => 2
  | 400 => 1
  | 401 => 2
  | 402 => 2
  | 403 => 1
  | 404 => 1
  | 405 => 0
  | 406 => 0
  | 407 => 1
  | 408 => 2
  | 409 => 2
  | 410 => 2
  | 411 => 2
  | 412 => 1
  | 413 => 1
  | 414 => 0
  | 415 => 2
  | 416 => 1
  | 417 => 1
  | 418 => 1
  | 419 => 1
  | _ => 0

/-- Kernel check: concrete witness demand data list has exactly 420 entries.
    PROVED (choice-free): axioms []. -/
theorem b_witness_r00_81_len : b_witness_r00_81_data.length = 420 := by
  decide +kernel

/-- Kernel check: jump table `b_witness_r00_81` exactly matches `b_witness_r00_81_data`
    across all 420 indices.
    PROVED (choice-free): axioms []. -/
theorem b_witness_r00_81_eq_data : (List.range 420).map b_witness_r00_81 = b_witness_r00_81_data := by
  decide +kernel

/-- Kernel check: witness `r00 att 81` has exactly 62 zero-funnels (`b r = 0`).
    PROVED (choice-free): axioms []. -/
theorem b_witness_r00_81_zero_count :
    ((List.range 420).filter (fun i => b_witness_r00_81 i == 0)).length = 62 := by
  decide +kernel

/-- Kernel check: witness `r00 att 81` demand on Orbit 24 is exactly `[2, 2, 1, 1, 0, 1, 1, 2, 1, 1]`.
    PROVED (choice-free): axioms []. -/
theorem b_witness_r00_81_orbit24 :
    (List.range 10).map (fun i => b_witness_r00_81 (240 + i)) = [2, 2, 1, 1, 0, 1, 1, 2, 1, 1] := by
  decide +kernel

/-- Record packaging a concrete spine witness demand vector. -/
structure SpineWitness where
  b : Nat → Nat

/-- Witness instance for `r00 att 81`. -/
def r00_81 : SpineWitness := ⟨b_witness_r00_81⟩

/-- Bucket system instantiated directly from a concrete spine witness demand vector,
    using canonical combinatorial matrices `sysAu` and `sysAv`. -/
def sysOfWitness (w : SpineWitness) : BucketSystem420 :=
  { Au := sysAu,
    Av := sysAv,
    b  := w.b }

/-!
## Part 5: Choice-Free Algebraic Gauge Evaluation Lemmas
-/

theorem extractU_eq_of_le_one (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) (o w : Fin 42) (hle : Q o w ≤ 1) :
    Z2QuotientBridge.extractU Q S o w = (if S o w = 1 then 1 else 0) := by
  have ⟨h_plus, h_minus, h_sum⟩ := extract_eval Q S hQS o w
  have hS_range : S o w = -1 ∨ S o w = 0 ∨ S o w = 1 := hQS.2.2.2.2.2.2.1 o w
  have h_link : Q o w = 1 ↔ S o w ≠ 0 := hQS.2.2.2.2.2.2.2.2.2.2 o w
  rcases hS_range with hm1 | hz | hp1
  · have h1 : Q o w = 1 := h_link.mpr (by omega)
    have hu : Z2QuotientBridge.extractU Q S o w = 0 := by omega
    have hs : ¬ (S o w = 1) := by omega
    rw [hu, if_neg hs]
  · if h0 : Q o w = 0 then
      have hu : Z2QuotientBridge.extractU Q S o w = 0 := by omega
      have hs : ¬ (S o w = 1) := by omega
      rw [hu, if_neg hs]
    else
      have h1 : Q o w = 1 := by omega
      have hne : S o w ≠ 0 := h_link.mp h1
      omega
  · have h1 : Q o w = 1 := h_link.mpr (by omega)
    have hu : Z2QuotientBridge.extractU Q S o w = 1 := by omega
    have hs : S o w = 1 := hp1
    rw [hu, if_pos hs]

theorem extractV_eq_of_le_one (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) (o w : Fin 42) (hle : Q o w ≤ 1) :
    Z2QuotientBridge.extractV Q S o w = (if S o w = -1 then 1 else 0) := by
  have ⟨h_plus, h_minus, h_sum⟩ := extract_eval Q S hQS o w
  have hS_range : S o w = -1 ∨ S o w = 0 ∨ S o w = 1 := hQS.2.2.2.2.2.2.1 o w
  have h_link : Q o w = 1 ↔ S o w ≠ 0 := hQS.2.2.2.2.2.2.2.2.2.2 o w
  rcases hS_range with hm1 | hz | hp1
  · have h1 : Q o w = 1 := h_link.mpr (by omega)
    have hv : Z2QuotientBridge.extractV Q S o w = 1 := by omega
    have hs : S o w = -1 := hm1
    rw [hv, if_pos hs]
  · if h0 : Q o w = 0 then
      have hv : Z2QuotientBridge.extractV Q S o w = 0 := by omega
      have hs : ¬ (S o w = -1) := by omega
      rw [hv, if_neg hs]
    else
      have h1 : Q o w = 1 := by omega
      have hne : S o w ≠ 0 := h_link.mp h1
      omega
  · have h1 : Q o w = 1 := h_link.mpr (by omega)
    have hv : Z2QuotientBridge.extractV Q S o w = 0 := by omega
    have hs : ¬ (S o w = -1) := by omega
    rw [hv, if_neg hs]

theorem plus_gauge_eval (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) (o w : Fin 42) (k : Fin 7)
    (hg : g k w = 1 ∨ g k w = -1) :
    ((Q o w : Nat) : Int) + g k w * S o w =
      2 * (if g k w = 1 then (Z2QuotientBridge.extractU Q S o w : Int) else (Z2QuotientBridge.extractV Q S o w : Int)) := by
  have ⟨h_plus, h_minus, _⟩ := extract_eval Q S hQS o w
  rcases hg with h1 | hm1
  · rw [h1, Int.one_mul, if_pos rfl, h_plus]
  · rw [hm1, Int.neg_mul, Int.one_mul, ← Int.sub_eq_add_neg, if_neg (by omega), h_minus]

theorem minus_gauge_eval (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) (o w : Fin 42) (k : Fin 7)
    (hg : g k w = 1 ∨ g k w = -1) :
    ((Q o w : Nat) : Int) - g k w * S o w =
      2 * (if g k w = 1 then (Z2QuotientBridge.extractV Q S o w : Int) else (Z2QuotientBridge.extractU Q S o w : Int)) := by
  have ⟨h_plus, h_minus, _⟩ := extract_eval Q S hQS o w
  rcases hg with h1 | hm1
  · rw [h1, Int.one_mul, if_pos rfl, h_minus]
  · rw [hm1, Int.neg_mul, Int.one_mul, Int.sub_neg, if_neg (by omega), h_plus]

/-!
## Part 6: Formally Prove Lemma `h_rows`
-/

/-- **Lemma `h_rows`**: holds by definition. `sysB` is defined as the sum `sumRange 420` of
    `sysAu * extractU + sysAv * extractV`, so the equation is `dsimp` unfolding. The hypothesis
    `_hQS : QuotientSystem Q S` is unused; this derives nothing from the degree equations (Ue) or (So)
    in `Conway/Z2Quotient.lean`.
    PROVED (choice-free): axioms [propext]. -/
theorem h_rows (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (_hQS : QuotientSystem Q S) :
    ∀ i, i < 420 →
      sumRange 420 (fun e =>
        (sysOf Q S).Au i e * extractU S pairO1 pairO2 e +
        (sysOf Q S).Av i e * extractV S pairO1 pairO2 e) = (sysOf Q S).b i := by
  intro i _
  dsimp [sysOf, sysB]

/-!
## Part 7: Master `extract_sys` Constructor & Closure of `¬ ∃ Q S, QuotientSystem Q S`
-/

/-- Decidable boolean verifier checking `h_def` for a candidate dual `y : Nat → Int`. -/
def verifyFarkasBool (sys : BucketSystem420) (y : Nat → Int) : Bool :=
  decide (sumRangeI 420 (fun e => pairCapZ (dualCuZ sys y e) (dualCvZ sys y e)) <
          totalDualDemandZ sys y)

theorem verifyFarkasBool_sound (sys : BucketSystem420) (y : Nat → Int)
    (h : verifyFarkasBool sys y = true) :
    sumRangeI 420 (fun e => pairCapZ (dualCuZ sys y e) (dualCvZ sys y e)) <
    totalDualDemandZ sys y := by
  unfold verifyFarkasBool at h
  exact of_decide_eq_true h

section QuotientClosure

variable (QuotientSystem : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → Prop)

/-- **Master `extract_sys` Constructor (`mk_extract_sys`)**:
    Discharges `h_bin` via `extract_uv_binary` and `h_eq` via `bilinear_dual_transpose_eq`
    automatically, depending only on `[propext, Quot.sound]`. -/
theorem mk_extract_sys
    (sysOf : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → BucketSystem420)
    (o1 o2 : Nat → Fin 42)
    (yOf   : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → (Nat → Int))
    (h_rows : ∀ Q S, QuotientSystem Q S →
      ∀ i, i < 420 →
        sumRange 420 (fun e =>
          (sysOf Q S).Au i e * extractU S o1 o2 e +
          (sysOf Q S).Av i e * extractV S o1 o2 e) = (sysOf Q S).b i)
    (h_farkas : ∀ Q S, QuotientSystem Q S →
      verifyFarkasBool (sysOf Q S) (yOf Q S) = true) :
    ∀ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int),
      QuotientSystem Q S → ∃ (sys : BucketSystem420) (u v : Nat → Nat),
        SatisfiesBucketSystem sys u v ∧
        ∃ (y : Nat → Int),
          sumRangeI 420 (fun e => dualCuZ sys y e * (u e : Int) + dualCvZ sys y e * (v e : Int)) =
            totalDualDemandZ sys y ∧
          sumRangeI 420 (fun e => pairCapZ (dualCuZ sys y e) (dualCvZ sys y e)) <
            totalDualDemandZ sys y := by
  intro Q S hQS
  let sys := sysOf Q S
  let u   := extractU S o1 o2
  let v   := extractV S o1 o2
  let y   := yOf Q S
  have h_sat : SatisfiesBucketSystem sys u v :=
    ⟨extract_uv_binary S o1 o2, h_rows Q S hQS⟩
  refine ⟨sys, u, v, h_sat, y, ?_, ?_⟩
  · exact bilinear_dual_transpose_eq sys u v y h_sat
  · exact verifyFarkasBool_sound sys y (h_farkas Q S hQS)

/-- **Master Refutation Theorem (`no_quotient_system_of_mk_extract_sys`)**:
    Directly discharges `¬ ∃ Q S, QuotientSystem Q S` from `mk_extract_sys` and
    `no_quotient_system_of_integer_bucket_farkas`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem no_quotient_system_of_mk_extract_sys
    (sysOf : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → BucketSystem420)
    (o1 o2 : Nat → Fin 42)
    (yOf   : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → (Nat → Int))
    (h_rows : ∀ Q S, Z2Quotient.QuotientSystem Q S →
      ∀ i, i < 420 →
        sumRange 420 (fun e =>
          (sysOf Q S).Au i e * extractU S o1 o2 e +
          (sysOf Q S).Av i e * extractV S o1 o2 e) = (sysOf Q S).b i)
    (h_farkas : ∀ Q S, Z2Quotient.QuotientSystem Q S →
      verifyFarkasBool (sysOf Q S) (yOf Q S) = true) :
    ¬ ∃ Q S, Z2Quotient.QuotientSystem Q S := by
  have h_ext := mk_extract_sys Z2Quotient.QuotientSystem sysOf o1 o2 yOf h_rows h_farkas
  exact no_quotient_system_of_integer_bucket_farkas h_ext

end QuotientClosure

/-- Closed version of `mk_extract_sys` with `h_rows` discharged by definition.
    PROVED (choice-free): axioms [propext, Quot.sound].
    As an implication only: for `sysOf`, `verifyFarkasBool (sysOf Q S) y = false` for every (Q, S) and y (F2),
    so `h_farkas` holds only if no QuotientSystem exists. -/
theorem mk_extract_sys_closed
    (yOf : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → (Nat → Int))
    (h_farkas : ∀ Q S, QuotientSystem Q S →
      verifyFarkasBool (sysOf Q S) (yOf Q S) = true) :
    ∀ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int),
      QuotientSystem Q S → ∃ (sys : BucketSystem420) (u v : Nat → Nat),
        SatisfiesBucketSystem sys u v ∧
        ∃ (y : Nat → Int),
          sumRangeI 420 (fun e => dualCuZ sys y e * (u e : Int) + dualCvZ sys y e * (v e : Int)) =
            totalDualDemandZ sys y ∧
          sumRangeI 420 (fun e => pairCapZ (dualCuZ sys y e) (dualCvZ sys y e)) <
            totalDualDemandZ sys y := by
  intro Q S hQS
  exact mk_extract_sys QuotientSystem sysOf pairO1 pairO2 yOf h_rows h_farkas Q S hQS

/-- Master Refutation Theorem with `h_rows` discharged by definition.
    PROVED (choice-free): axioms [propext, Quot.sound].
    As an implication only: for `sysOf`, `verifyFarkasBool (sysOf Q S) y = false` for every (Q, S) and y (F2),
    so `h_farkas` holds only if no QuotientSystem exists. -/
theorem no_quotient_system_of_mk_extract_sys_closed
    (yOf : (Fin 42 → Fin 42 → Nat) → (Fin 42 → Fin 42 → Int) → (Nat → Int))
    (h_farkas : ∀ Q S, QuotientSystem Q S →
      verifyFarkasBool (sysOf Q S) (yOf Q S) = true) :
    ¬ ∃ Q S, QuotientSystem Q S := by
  have h_ext := mk_extract_sys_closed yOf h_farkas
  exact no_quotient_system_of_integer_bucket_farkas h_ext

#print axioms kneserPairs_len
#print axioms extLines_len
#print axioms g_table_check
#print axioms g_spec
#print axioms extractU_eq_of_le_one
#print axioms extractV_eq_of_le_one
#print axioms plus_gauge_eval
#print axioms minus_gauge_eval
#print axioms bilinear_dual_transpose_eq
#print axioms extract_uv_binary
#print axioms verifyFarkasBool_sound
#print axioms mk_extract_sys
#print axioms no_quotient_system_of_mk_extract_sys
#print axioms h_rows
#print axioms mk_extract_sys_closed
#print axioms no_quotient_system_of_mk_extract_sys_closed
#print axioms b_witness_r00_81_len
#print axioms b_witness_r00_81_eq_data
#print axioms b_witness_r00_81_zero_count
#print axioms b_witness_r00_81_orbit24

end Conway99.ExtractSys
