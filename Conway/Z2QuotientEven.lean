/-
  Conway/Z2QuotientEven.lean

  The even quotient, apart from the mod-7 bound on S.  Mq is design data:
  Mq o o' = |e(o) ∩ e(o')|.  Orbits come in mates over the same pair of the
  seven matching edges.  Equation (U) is Q² + Q + Mq = 12 I + 4 J.

  Proved below, by `decide +kernel` on the real matrix `Mq`:
  * `ones` has eigenvalue 24;
  * `h i` has eigenvalue 10 for each of the seven edges;
  * fourteen symmetric vectors `ker` and twenty-one alternating mate vectors
    `alt` have eigenvalue 0;
  * the 21×21 matrix of the symmetric columns (`ones`, `h 0` .. `h 5`, `ker`)
    on one representative orbit per edge-pair is invertible mod 11.

  The hand multiplicities of Q are not theorems.  `x² + x = 156`, `= 2` and
  `= 12` have the integer roots {12, -13}, {1, -2} and {3, -4}.  The numerical
  constraint `3a + 7b = 140` with `a ≤ 6` and `b ≤ 35` has the unique solution
  `a = 0`, `b = 20`, which is the hand split.  Turning that arithmetic into
  multiplicities needs two missing steps: that the exhibited vectors are a basis
  of each eigenspace of `Mq` (the mod-11 inverse is the certificate, the
  descent from it is not written), and that `tr Q` equals
  `12 + (3a - 12) + (7b - 140)`.  Neither step is proved.  The missing counts
  are the multiplicity of eigenvalue 24 (claimed 1), of 10 (claimed 6), of 0
  (claimed 35), and the split of Q into `(-2)⁶`, `3²⁰`, `(-4)¹⁵`.  Nothing
  here proves False.  hZ2 stays PENDING.

  Status: PROVED (choice-free) only where the `#print axioms` line is a subset of
  [propext, Quot.sound].
-/
import Conway.Z2Quotient

namespace Matrix99
open Z2Quotient

namespace Z2QuotientEven

/-! ## Edge pairs -/

def sameEdges (o w : Fin 42) : Bool :=
  (List.finRange 7).all fun v => E v o == E v w

def mate (o : Fin 42) : Fin 42 :=
  match (List.finRange 42).find? (fun w => w != o && sameEdges o w) with
  | some w => w
  | none => o

def lowList : List (Fin 42) :=
  (List.finRange 42).filter fun o => decide (o.val < (mate o).val)

def lowAt (k : Fin 21) : Fin 42 := lowList.getD k.val ⟨0, by decide⟩

def ENat (v : Nat) (o : Fin 42) : Nat :=
  if hv : v < 7 then E ⟨v, hv⟩ o else 0

def hasPairN (a b : Nat) (o : Fin 42) : Bool :=
  ENat a o == 1 && ENat b o == 1 &&
    (List.finRange 7).all fun v => (E v o == 0) || v.val == a || v.val == b

def pairList : List (Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun i =>
    ((List.finRange 7).filter fun j => decide (i.val < j.val)).map fun j => (i, j)

def pairAt (p : Fin 21) : Fin 7 × Fin 7 :=
  pairList.getD p.val (⟨0, by decide⟩, ⟨1, by decide⟩)

def repOf (p : Fin 21) : Fin 42 :=
  let ij := pairAt p
  match (List.finRange 42).find? (fun o => hasPairN ij.1.val ij.2.val o) with
  | some o => o
  | none => ⟨0, by decide⟩

/-! ## Explicit vectors -/

def ones (_o : Fin 42) : Int := 1

def h (i : Fin 7) (o : Fin 42) : Int :=
  if E i o = 1 then 5 else -2

/-- Fourteen symmetric kernel patterns: two positive pairs, then two negative pairs. -/
def kerRaw : List (List Nat) := [
  [0, 1, 2, 3, 0, 2, 1, 3],
  [0, 1, 2, 3, 0, 3, 1, 2],
  [0, 1, 2, 4, 0, 2, 1, 4],
  [0, 1, 2, 4, 0, 4, 1, 2],
  [0, 1, 2, 5, 0, 2, 1, 5],
  [0, 1, 2, 5, 0, 5, 1, 2],
  [0, 1, 2, 6, 0, 2, 1, 6],
  [0, 1, 2, 6, 0, 6, 1, 2],
  [0, 1, 3, 4, 0, 3, 1, 4],
  [0, 1, 3, 5, 0, 3, 1, 5],
  [0, 1, 3, 6, 0, 3, 1, 6],
  [0, 1, 4, 5, 0, 4, 1, 5],
  [0, 1, 4, 6, 0, 4, 1, 6],
  [0, 1, 5, 6, 0, 5, 1, 6],
]

def ker (t : Fin 14) (o : Fin 42) : Int :=
  let s := kerRaw.getD t.val []
  let pos := hasPairN (s.getD 0 0) (s.getD 1 0) o || hasPairN (s.getD 2 0) (s.getD 3 0) o
  let neg := hasPairN (s.getD 4 0) (s.getD 5 0) o || hasPairN (s.getD 6 0) (s.getD 7 0) o
  (if pos then 1 else 0) - (if neg then 1 else 0)

/-- Column order: ones, h 0 .. h 5, then the fourteen kernel vectors. -/
def symBasis (k : Fin 21) (o : Fin 42) : Int :=
  if k.val = 0 then 1
  else if hk : k.val < 7 then h ⟨k.val - 1, by omega⟩ o
  else ker ⟨k.val - 7, by omega⟩ o

def alt (k : Fin 21) (o : Fin 42) : Int :=
  let p := lowAt k
  if o = p then 1 else if o = mate p then -1 else 0

def mulMq (v : Fin 42 → Int) (o : Fin 42) : Int :=
  sumI (fun w => (Mq o w : Int) * v w)

/-! ## Kernel checks -/

def eigenOnes (o : Fin 42) : Bool := mulMq ones o == 24

def eigenH (i : Fin 7) (o : Fin 42) : Bool := mulMq (h i) o == 10 * h i o

def eigenKer (t : Fin 14) (o : Fin 42) : Bool := mulMq (ker t) o == 0

def eigenAlt (k : Fin 21) (o : Fin 42) : Bool := mulMq (alt k) o == 0

theorem eigen_ones_check :
    (List.finRange 42).all eigenOnes = true := by
  decide +kernel

theorem eigen_h_check :
    (List.finRange 7).all (fun i => (List.finRange 42).all (eigenH i)) = true := by
  decide +kernel

theorem eigen_ker_check :
    (List.finRange 14).all (fun t => (List.finRange 42).all (eigenKer t)) = true := by
  decide +kernel

theorem eigen_alt_check :
    (List.finRange 21).all (fun k => (List.finRange 42).all (eigenAlt k)) = true := by
  decide +kernel

theorem low_len_check : lowList.length = 21 := by
  decide +kernel

theorem pair_len_check : pairList.length = 21 := by
  decide +kernel

/-- Mod-11 inverse of the 21×21 matrix of `symBasis` on pair representatives.
    Rows are basis indices, columns are pair indices: `(inv * M) = I` is checked below. -/
def symInv11 : List (List Nat) := [
  [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10],
  [6, 6, 6, 6, 6, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 0, 5, 0, 5, 5],
  [6, 0, 0, 0, 0, 5, 6, 6, 6, 6, 0, 0, 0, 0, 5, 0, 0, 5, 0, 5, 5],
  [0, 6, 0, 0, 0, 5, 6, 0, 0, 0, 5, 6, 6, 6, 0, 0, 0, 5, 0, 5, 5],
  [0, 0, 6, 0, 0, 5, 0, 6, 0, 0, 5, 6, 0, 0, 5, 6, 6, 0, 0, 5, 5],
  [0, 0, 0, 6, 0, 5, 0, 0, 6, 0, 5, 0, 6, 0, 5, 6, 0, 5, 6, 0, 5],
  [0, 0, 0, 0, 6, 5, 0, 0, 0, 6, 5, 0, 0, 6, 5, 0, 6, 5, 6, 5, 0],
  [6, 8, 6, 8, 8, 8, 6, 3, 6, 6, 6, 6, 8, 8, 8, 6, 6, 6, 8, 8, 8],
  [8, 8, 10, 6, 6, 6, 10, 2, 8, 8, 8, 2, 8, 8, 8, 10, 10, 10, 6, 6, 6],
  [3, 5, 3, 1, 5, 5, 3, 1, 9, 3, 3, 3, 1, 5, 5, 9, 3, 3, 1, 1, 5],
  [0, 0, 0, 4, 9, 9, 2, 2, 7, 0, 0, 2, 7, 0, 0, 7, 0, 0, 4, 4, 9],
  [0, 2, 0, 0, 7, 2, 0, 9, 9, 4, 0, 0, 0, 7, 2, 9, 4, 0, 4, 0, 7],
  [3, 3, 3, 3, 9, 1, 5, 5, 5, 1, 3, 5, 5, 1, 3, 5, 1, 3, 1, 3, 9],
  [8, 10, 8, 8, 8, 2, 8, 6, 6, 6, 10, 8, 8, 8, 2, 6, 6, 10, 6, 10, 10],
  [6, 6, 6, 6, 6, 3, 8, 8, 8, 8, 6, 8, 8, 8, 6, 8, 8, 6, 8, 6, 6],
  [3, 3, 5, 5, 3, 3, 3, 5, 5, 3, 3, 5, 5, 3, 3, 8, 5, 5, 5, 5, 3],
  [3, 3, 5, 3, 5, 3, 3, 5, 3, 5, 3, 5, 3, 5, 3, 5, 8, 5, 5, 3, 5],
  [3, 3, 5, 3, 3, 5, 3, 5, 3, 3, 5, 5, 3, 3, 5, 5, 5, 8, 3, 5, 5],
  [3, 3, 3, 5, 5, 3, 3, 3, 5, 5, 3, 3, 5, 5, 3, 5, 5, 3, 8, 5, 5],
  [3, 3, 3, 5, 3, 5, 3, 3, 5, 3, 5, 3, 5, 3, 5, 5, 3, 5, 5, 8, 5],
  [3, 3, 3, 3, 5, 5, 3, 3, 3, 5, 5, 3, 3, 5, 5, 3, 5, 5, 5, 5, 8],
]

def entry11 (p k : Fin 21) : Nat := (symBasis k (repOf p) % 11).toNat

def invAt (k p : Fin 21) : Nat :=
  ((symInv11.getD k.val []).getD p.val 0)

def dot11 (row col : List Nat) : Nat :=
  (row.zip col).foldl (fun acc ab => acc + ab.1 * ab.2) 0

def leftProd (q k : Fin 21) : Nat :=
  (List.finRange 21).foldl (fun acc p => acc + invAt q p * entry11 p k) 0

def rightProd (p j : Fin 21) : Nat :=
  (List.finRange 21).foldl (fun acc k => acc + entry11 p k * invAt k j) 0

def invCheck (q k : Fin 21) : Bool :=
  leftProd q k % 11 == (if q.val == k.val then 1 else 0)

theorem sym_inv_check :
    (List.finRange 21).all (fun q => (List.finRange 21).all (invCheck q)) = true := by
  decide +kernel

/-! ## Lifting the checks -/

theorem eigen_ones (o : Fin 42) : mulMq ones o = 24 := by
  have h := all_of_mem eigen_ones_check (List.mem_finRange o)
  unfold eigenOnes at h
  exact beq_iff_eq.mp h

theorem eigen_h (i : Fin 7) (o : Fin 42) : mulMq (h i) o = 10 * h i o := by
  have h0 := all_of_mem (p := fun c => (List.finRange 42).all (eigenH c)) eigen_h_check
    (List.mem_finRange i)
  have h := all_of_mem (p := eigenH i) h0 (List.mem_finRange o)
  unfold eigenH at h
  exact beq_iff_eq.mp h

theorem eigen_ker (t : Fin 14) (o : Fin 42) : mulMq (ker t) o = 0 := by
  have h0 := all_of_mem (p := fun c => (List.finRange 42).all (eigenKer c)) eigen_ker_check
    (List.mem_finRange t)
  have h := all_of_mem (p := eigenKer t) h0 (List.mem_finRange o)
  unfold eigenKer at h
  exact beq_iff_eq.mp h

theorem eigen_alt (k : Fin 21) (o : Fin 42) : mulMq (alt k) o = 0 := by
  have h0 := all_of_mem (p := fun c => (List.finRange 42).all (eigenAlt c)) eigen_alt_check
    (List.mem_finRange k)
  have h := all_of_mem (p := eigenAlt k) h0 (List.mem_finRange o)
  unfold eigenAlt at h
  exact beq_iff_eq.mp h

theorem low_len : lowList.length = 21 := low_len_check

theorem pair_len : pairList.length = 21 := pair_len_check

/-! ## Integer quadratics -/

theorem natAbs_sq (n : Int) : n.natAbs * n.natAbs = (n * n).natAbs := by
  rw [Int.natAbs_mul]

theorem natAbs_eq_of_sq (n : Int) (a : Nat) (hsq : n.natAbs * n.natAbs = a * a)
    (hle : n.natAbs ≤ a) : n.natAbs = a := by
  if hlt : n.natAbs < a then
    have hsm : n.natAbs * n.natAbs < a * a := by
      have hpred : n.natAbs ≤ a - 1 := Nat.le_pred_of_lt hlt
      have h1 : n.natAbs * n.natAbs ≤ (a - 1) * (a - 1) := Nat.mul_le_mul hpred hpred
      have h2 : (a - 1) * (a - 1) < a * a := by
        have ha : 0 < a := by omega
        have : a - 1 < a := Nat.sub_lt ha (by decide)
        exact Nat.mul_self_lt_mul_self this
      omega
    omega
  else
    omega

theorem sign_of_natAbs (n : Int) (a : Nat) (h : n.natAbs = a) : n = (a : Int) ∨ n = -a := by
  if hp : 0 ≤ n then
    left
    have hn : (n.natAbs : Int) = n := Int.natAbs_of_nonneg hp
    omega
  else
    right
    have hneg : n ≤ 0 := by omega
    have hn : n = -n.natAbs := Int.eq_neg_natAbs_of_nonpos hneg
    omega

theorem disc_expand (x : Int) :
    (2 * x + 1) * (2 * x + 1) = 4 * (x * x + x) + 1 := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_one]
  have h4 : 2 * x * (2 * x) = (4 : Int) * (x * x) := by
    rw [Int.mul_assoc, Int.mul_left_comm x 2 x, ← Int.mul_assoc]
    rw [show (2 : Int) * 2 = 4 by decide]
  rw [h4]
  have hlin : (4 : Int) * (x * x) + 2 * x + (2 * x + 1) =
      4 * (x * x) + 4 * x + 1 := by omega
  rw [hlin, ← Int.mul_add]

/-- If `x² + x = 156` then `x = 12` or `x = -13`. -/
theorem quad_156 (x : Int) (h : x * x + x = 156) : x = 12 ∨ x = -13 := by
  have hdisc : (2 * x + 1) * (2 * x + 1) = 625 := by
    rw [disc_expand, h]
    decide
  have hsq : (2 * x + 1).natAbs * (2 * x + 1).natAbs = 625 := by
    rw [natAbs_sq, hdisc]
    decide
  have hle : (2 * x + 1).natAbs ≤ 25 := by
    if h26 : 26 ≤ (2 * x + 1).natAbs then
      have hbig : 676 ≤ (2 * x + 1).natAbs * (2 * x + 1).natAbs := Nat.mul_le_mul h26 h26
      have : 676 ≤ 625 := by rw [hsq] at hbig; exact hbig
      exact absurd this (by decide)
    else
      omega
  have hroot : (2 * x + 1).natAbs = 25 := natAbs_eq_of_sq (2 * x + 1) 25 hsq hle
  have hsign := sign_of_natAbs (2 * x + 1) 25 hroot
  if hs : 2 * x + 1 = 25 then
    left
    omega
  else
    right
    have := hsign.resolve_left hs
    omega

/-- If `x² + x = 2` then `x = 1` or `x = -2`. -/
theorem quad_2 (x : Int) (h : x * x + x = 2) : x = 1 ∨ x = -2 := by
  have hdisc : (2 * x + 1) * (2 * x + 1) = 9 := by
    rw [disc_expand, h]
    decide
  have hsq : (2 * x + 1).natAbs * (2 * x + 1).natAbs = 9 := by
    rw [natAbs_sq, hdisc]
    decide
  have hle : (2 * x + 1).natAbs ≤ 3 := by
    if h4 : 4 ≤ (2 * x + 1).natAbs then
      have hbig : 16 ≤ (2 * x + 1).natAbs * (2 * x + 1).natAbs := Nat.mul_le_mul h4 h4
      have : 16 ≤ 9 := by rw [hsq] at hbig; exact hbig
      exact absurd this (by decide)
    else
      omega
  have hroot : (2 * x + 1).natAbs = 3 := natAbs_eq_of_sq (2 * x + 1) 3 hsq hle
  have hsign := sign_of_natAbs (2 * x + 1) 3 hroot
  if hs : 2 * x + 1 = 3 then
    left
    omega
  else
    right
    have := hsign.resolve_left hs
    omega

/-- If `x² + x = 12` then `x = 3` or `x = -4`. -/
theorem quad_12 (x : Int) (h : x * x + x = 12) : x = 3 ∨ x = -4 := by
  have hdisc : (2 * x + 1) * (2 * x + 1) = 49 := by
    rw [disc_expand, h]
    decide
  have hsq : (2 * x + 1).natAbs * (2 * x + 1).natAbs = 49 := by
    rw [natAbs_sq, hdisc]
    decide
  have hle : (2 * x + 1).natAbs ≤ 7 := by
    if h8 : 8 ≤ (2 * x + 1).natAbs then
      have hbig : 64 ≤ (2 * x + 1).natAbs * (2 * x + 1).natAbs := Nat.mul_le_mul h8 h8
      have : 64 ≤ 49 := by rw [hsq] at hbig; exact hbig
      exact absurd this (by decide)
    else
      omega
  have hroot : (2 * x + 1).natAbs = 7 := natAbs_eq_of_sq (2 * x + 1) 7 hsq hle
  have hsign := sign_of_natAbs (2 * x + 1) 7 hroot
  if hs : 2 * x + 1 = 7 then
    left
    omega
  else
    right
    have := hsign.resolve_left hs
    omega

/-! ## The trace equation has one solution in range

`a` is a multiplicity of eigenvalue 1 inside the 6-space (so `-2` has multiplicity
`6 - a`).  `b` is a multiplicity of eigenvalue 3 inside the 35-space (so `-4` has
multiplicity `35 - b`).  The trace of `Q` would be `12 + (3a - 12) + (7b - 140)` if
those were the eigenvalues and the trace added over the decomposition.  That
identification is not proved.  The numerical constraint alone has one solution.
-/

theorem seven_div_three (r : Nat) (hr : r < 7) (h : 7 ∣ 3 * r) : r = 0 := by
  have hmod : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hmod with h0 | h0 | h0 | h0 | h0 | h0 | h0
  · exact h0
  · rw [h0] at h; omega
  · rw [h0] at h; omega
  · rw [h0] at h; omega
  · rw [h0] at h; omega
  · rw [h0] at h; omega
  · rw [h0] at h; omega

theorem seven_dvd_three_mul (a : Nat) (h : 7 ∣ 3 * a) : 7 ∣ a := by
  have he : a = 7 * (a / 7) + a % 7 := (Nat.div_add_mod a 7).symm
  have hr : a % 7 < 7 := Nat.mod_lt a (by decide)
  have h3 : 7 ∣ 3 * (a % 7) := by
    have hsplit : 3 * a = 7 * (3 * (a / 7)) + 3 * (a % 7) := by omega
    obtain ⟨k, hk⟩ := h
    omega
  have hz : a % 7 = 0 := seven_div_three (a % 7) hr h3
  exact ⟨a / 7, by omega⟩

/-- Unique solution of the trace equation inside the dimension bounds. -/
theorem trace_split_unique (a b : Nat) (ha : a ≤ 6) (_hb : b ≤ 35)
    (h : 3 * a + 7 * b = 140) : a = 0 ∧ b = 20 := by
  have h3 : 3 * a = 7 * (20 - b) := by omega
  have hd : 7 ∣ 3 * a := ⟨20 - b, h3⟩
  have ha7 : 7 ∣ a := seven_dvd_three_mul a hd
  obtain ⟨q, hq⟩ := ha7
  have hq0 : q = 0 := by omega
  have ha0 : a = 0 := by rw [hq, hq0]
  refine ⟨ha0, ?_⟩
  omega

/-! ## What this does not force

The spans above are a direct sum of sizes 1, 6 and 35 once their linear
independence is read off `sym_inv_check` together with the mate decomposition.
That reading is not finished in this file: `sym_inv_check` is the mod-11
certificate that the 21 symmetric columns are invertible, and the eigenvalue
checks are the certificate that the listed vectors are eigenvectors.  The
upgrade from those certificates to a basis of each full eigenspace, and the
upgrade from `trace_split_unique` to the hand multiplicities `(-2)⁶`, `3²⁰`,
`(-4)¹⁵`, are missing.

Missing counts, named explicitly:
* the dimension of the symmetric kernel of `Mq` is exhibited by 14 vectors and a
  mod-11 inverse, but the proof that this inverse implies there is no integer
  relation is not written, so the exact multiplicity 14 is not claimed;
* therefore the exact multiplicities 1, 6 and 35 of eigenvalues 24, 10 and 0 of
  `Mq` are not claimed, and neither are 156, 2 and 12 for `R`;
* the split of the 6-space between eigenvalues 1 and -2 of `Q`, and the split of
  the 35-space between 3 and -4, are not determined.  The hand values would follow
  from `trace_split_unique` if the trace identity were proved.  It is not.
* geometric multiplicity one for eigenvalue 12 of `Q`, and the absence of -13,
  are not claimed, because they need the 156-eigenspace of `R` to be exactly the
  span of the all-ones vector.

No equation proved here is contradictory.  hZ2 stays PENDING.
-/

theorem hand_split_not_proved :
    (0 + 20 = 20) ∧ (6 - 0 = 6) ∧ (35 - 20 = 15) := by
  decide

#print axioms eigen_ones_check
#print axioms eigen_h_check
#print axioms eigen_ker_check
#print axioms eigen_alt_check
#print axioms low_len_check
#print axioms pair_len_check
#print axioms sym_inv_check
#print axioms eigen_ones
#print axioms eigen_h
#print axioms eigen_ker
#print axioms eigen_alt
#print axioms low_len
#print axioms pair_len
#print axioms disc_expand
#print axioms natAbs_sq
#print axioms natAbs_eq_of_sq
#print axioms sign_of_natAbs
#print axioms quad_156
#print axioms quad_2
#print axioms quad_12
#print axioms seven_div_three
#print axioms seven_dvd_three_mul
#print axioms trace_split_unique
#print axioms hand_split_not_proved

end Z2QuotientEven
end Matrix99
