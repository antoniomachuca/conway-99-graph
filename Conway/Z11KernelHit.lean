import Conway.Z11Kernel
import Conway.Z11OrbitMatrix
import Conway.Z11Relabel

/-
  A row-0-sorted `Z11OrbitMatrix` is found by `Z11Kernel.search`.
  Together with `Z11Kernel.empty_0` (`search … = []`) this excludes the matrix.
  The search itself is not unfolded: each step uses `search.eq_2`.
-/

namespace Matrix99
namespace Z11Kernel

open Z11OrbitMatrix

def encRow (f : Fin 9 → Nat) : Nat :=
  f 0 + 6 * (f 1 + 6 * (f 2 + 6 * (f 3 + 6 * (f 4 + 6 * (f 5 + 6 * (f 6 + 6 * (f 7 + 6 * f 8)))))))

theorem ble_of_le {a b : Nat} (h : a ≤ b) : a.ble b = true := by
  induction b generalizing a with
  | zero =>
      cases a with
      | zero => rfl
      | succ a => exact absurd h (Nat.not_succ_le_zero a)
  | succ b ih =>
      cases a with
      | zero => rfl
      | succ a =>
          exact ih (Nat.le_of_succ_le_succ h)

theorem eq_of_beq {a b : Nat} (h : a == b) : a = b :=
  beq_iff_eq.mp h

theorem digit_base (a rest : Nat) (ha : a < 6) :
    digit (a + 6 * rest) 0 = a ∧ (a + 6 * rest) / 6 = rest := by
  have hdiv : (a + 6 * rest) / 6 = a / 6 + rest :=
    Nat.add_mul_div_left a rest (by decide : 0 < 6)
  have hmod : (a + 6 * rest) % 6 = a % 6 :=
    Nat.add_mul_mod_self_left a 6 rest
  have ha0 : a / 6 = 0 := Nat.div_eq_of_lt ha
  have ham : a % 6 = a := Nat.mod_eq_of_lt ha
  constructor
  · show digit (a + 6 * rest) 0 = a
    simp only [digit, p6, Nat.div_one]
    rw [hmod, ham]
  · rw [hdiv, ha0, Nat.zero_add]

theorem p6_succ (k : Nat) (hk : k < 8) : p6 (k + 1) = 6 * p6 k := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem digit_at (n k : Nat) (hk : k < 8) : digit n (k + 1) = digit (n / 6) k := by
  show n / p6 (k + 1) % 6 = (n / 6) / p6 k % 6
  rw [p6_succ k hk, ← Nat.div_div_eq_div_mul]

theorem div6 (a rest : Nat) (ha : a < 6) : (a + 6 * rest) / 6 = rest :=
  (digit_base a rest ha).2

theorem digit_enc (f : Fin 9 → Nat) (hf : ∀ i, f i < 6) :
    digit (encRow f) 0 = f 0 ∧ digit (encRow f) 1 = f 1 ∧ digit (encRow f) 2 = f 2 ∧
    digit (encRow f) 3 = f 3 ∧ digit (encRow f) 4 = f 4 ∧ digit (encRow f) 5 = f 5 ∧
    digit (encRow f) 6 = f 6 ∧ digit (encRow f) 7 = f 7 ∧ digit (encRow f) 8 = f 8 := by
  let r8 : Nat := f 8
  let r7 : Nat := f 7 + 6 * r8
  let r6 : Nat := f 6 + 6 * r7
  let r5 : Nat := f 5 + 6 * r6
  let r4 : Nat := f 4 + 6 * r5
  let r3 : Nat := f 3 + 6 * r4
  let r2 : Nat := f 2 + 6 * r3
  let r1 : Nat := f 1 + 6 * r2
  have henc : encRow f = f 0 + 6 * r1 := by
    simp [encRow, r1, r2, r3, r4, r5, r6, r7, r8]
  have d1 := div6 (f 0) r1 (hf 0)
  have d2 := div6 (f 1) r2 (hf 1)
  have d3 := div6 (f 2) r3 (hf 2)
  have d4 := div6 (f 3) r4 (hf 3)
  have d5 := div6 (f 4) r5 (hf 4)
  have d6 := div6 (f 5) r6 (hf 5)
  have d7 := div6 (f 6) r7 (hf 6)
  have d8 := div6 (f 7) r8 (hf 7)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [henc]; exact (digit_base (f 0) r1 (hf 0)).1
  · rw [henc, digit_at _ 0 (by decide), d1]; exact (digit_base (f 1) r2 (hf 1)).1
  · rw [henc, digit_at _ 1 (by decide), d1, digit_at _ 0 (by decide), d2]
    exact (digit_base (f 2) r3 (hf 2)).1
  · rw [henc, digit_at _ 2 (by decide), d1, digit_at _ 1 (by decide), d2,
      digit_at _ 0 (by decide), d3]
    exact (digit_base (f 3) r4 (hf 3)).1
  · rw [henc, digit_at _ 3 (by decide), d1, digit_at _ 2 (by decide), d2,
      digit_at _ 1 (by decide), d3, digit_at _ 0 (by decide), d4]
    exact (digit_base (f 4) r5 (hf 4)).1
  · rw [henc, digit_at _ 4 (by decide), d1, digit_at _ 3 (by decide), d2,
      digit_at _ 2 (by decide), d3, digit_at _ 1 (by decide), d4, digit_at _ 0 (by decide), d5]
    exact (digit_base (f 5) r6 (hf 5)).1
  · rw [henc, digit_at _ 5 (by decide), d1, digit_at _ 4 (by decide), d2,
      digit_at _ 3 (by decide), d3, digit_at _ 2 (by decide), d4, digit_at _ 1 (by decide), d5,
      digit_at _ 0 (by decide), d6]
    exact (digit_base (f 6) r7 (hf 6)).1
  · rw [henc, digit_at _ 6 (by decide), d1, digit_at _ 5 (by decide), d2,
      digit_at _ 4 (by decide), d3, digit_at _ 3 (by decide), d4, digit_at _ 2 (by decide), d5,
      digit_at _ 1 (by decide), d6, digit_at _ 0 (by decide), d7]
    exact (digit_base (f 7) r8 (hf 7)).1
  · rw [henc, digit_at _ 7 (by decide), d1, digit_at _ 6 (by decide), d2,
      digit_at _ 5 (by decide), d3, digit_at _ 4 (by decide), d4, digit_at _ 3 (by decide), d5,
      digit_at _ 2 (by decide), d6, digit_at _ 1 (by decide), d7, digit_at _ 0 (by decide), d8]
    simp only [digit, p6, Nat.div_one, r8, Nat.mod_eq_of_lt (hf 8)]

theorem digit_enc_at (f : Fin 9 → Nat) (hf : ∀ i, f i < 6) (k : Nat) (hk : k < 9) :
    digit (encRow f) k = f ⟨k, hk⟩ := by
  have h := digit_enc f hf
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
    omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2

/-- Entries of a row, as a `Nat → Nat`. Out of range is `0`. -/
def brow (M : Z11OrbitMatrix) (i k : Nat) : Nat :=
  if hi : i < 9 then if hk : k < 9 then M.B ⟨i, hi⟩ ⟨k, hk⟩ else 0 else 0

theorem brow_lt (M : Z11OrbitMatrix) (i k : Nat) : brow M i k ≤ 5 := by
  unfold brow
  split
  · split
    · exact entry_le_five M _ _
    · omega
  · omega

theorem brow_lt_six (M : Z11OrbitMatrix) (i k : Nat) : brow M i k < 6 := by
  have h := brow_lt M i k
  omega

theorem brow_diag (M : Z11OrbitMatrix) (i : Nat) (hi : i < 9) :
    brow M i i = 0 ∨ brow M i i = 2 ∨ brow M i i = 4 := by
  unfold brow
  rw [dif_pos hi, dif_pos hi]
  simpa using diag_cases M ⟨i, hi⟩

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

def sqTo (f : Nat → Nat) (diag : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sqTo f diag n + f n * f n + if n = diag then f n else 0

def dotTo (f g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dotTo f g n + f n * g n

def encPrefix (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => encPrefix f n + f n * p6 n

theorem sumTo_add (f : Nat → Nat) (a b : Nat) :
    sumTo f (a + b) = sumTo f a + sumTo (fun k => f (a + k)) b := by
  induction b with
  | zero => simp [sumTo]
  | succ b ih =>
      rw [Nat.add_succ, sumTo, sumTo, ih, Nat.add_assoc]

def sqFrom (f : Nat → Nat) (diag start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      sqFrom f diag start n + f (start + n) * f (start + n) +
        if start + n = diag then f (start + n) else 0

theorem sqFrom_add (f : Nat → Nat) (diag start a b : Nat) :
    sqFrom f diag start (a + b) =
      sqFrom f diag start a + sqFrom f diag (start + a) b := by
  induction b with
  | zero => simp [sqFrom]
  | succ b ih =>
      rw [Nat.add_succ, sqFrom, sqFrom, ih]
      simp [Nat.add_assoc, Nat.add_left_comm]

theorem sqTo_sqFrom (f : Nat → Nat) (diag n : Nat) :
    sqTo f diag n = sqFrom f diag 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sqTo, sqFrom, ih]
      simp

theorem dotTo_add (f g : Nat → Nat) (a b : Nat) :
    dotTo f g (a + b) = dotTo f g a + dotTo (fun k => f (a + k)) (fun k => g (a + k)) b := by
  induction b with
  | zero => simp [dotTo]
  | succ b ih =>
      rw [Nat.add_succ, dotTo, dotTo, ih, Nat.add_assoc]

theorem sumTo_shift (f : Nat → Nat) (n : Nat) :
    sumTo f (n + 1) = f 0 + sumTo (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
      rw [sumTo, ih, sumTo]
      omega

open ConwayOrbit

theorem finRange_9 : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by
  rfl

private def natRow (f : Fin 9 → Nat) (k : Nat) : Nat :=
  if h : k < 9 then f ⟨k, h⟩ else 0

theorem sumFin_sumTo (f : Fin 9 → Nat) :
    sumFin f = sumTo (natRow f) 9 := by
  rw [sumFin, finRange_9]
  simp [sumTo, natRow, List.map, List.sum_cons, List.sum_nil]
  omega

theorem dotFin_dotTo (f g : Fin 9 → Nat) :
    sumFin (fun k => f k * g k) = dotTo (natRow f) (natRow g) 9 := by
  rw [sumFin, finRange_9]
  simp [dotTo, natRow, List.map, List.sum_cons, List.sum_nil]
  omega

theorem sqFrom_eq (f : Nat → Nat) (diag n : Nat) :
    sqFrom f diag 0 n =
      sumTo (fun k => f k * f k) n + sumTo (fun k => if k = diag then f k else 0) n := by
  induction n with
  | zero => simp [sqFrom, sumTo]
  | succ n ih =>
      rw [sqFrom, sumTo, sumTo, ih, Nat.zero_add]
      omega

theorem sumTo_indicator_zero (f : Nat → Nat) (diag n : Nat) (h : n ≤ diag) :
    sumTo (fun k => if k = diag then f k else 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumTo, ih (Nat.le_of_succ_le h)]
      have hne : n ≠ diag := by omega
      simp [hne]

theorem sumTo_indicator (f : Nat → Nat) (diag n : Nat) (h : diag < n) :
    sumTo (fun k => if k = diag then f k else 0) n = f diag := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [sumTo]
      cases Nat.decEq n diag with
      | isTrue heq =>
          have hle : n ≤ diag := by omega
          rw [sumTo_indicator_zero f diag n hle, heq]
          simp
      | isFalse hne =>
          have hlt : diag < n := by omega
          rw [ih hlt]
          simp [hne]

theorem sqFin_sqFrom (f : Fin 9 → Nat) (d : Fin 9) :
    sumFin (fun k => f k * f k) + f d = sqFrom (natRow f) d.val 0 9 := by
  rw [sqFrom_eq]
  have hmul : sumTo (fun k => natRow (fun j => f j * f j) k) 9 =
      sumTo (fun k => natRow f k * natRow f k) 9 := by
    suffices ∀ n, n ≤ 9 →
        sumTo (fun k => natRow (fun j => f j * f j) k) n =
          sumTo (fun k => natRow f k * natRow f k) n by
      exact this 9 (Nat.le_refl _)
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [sumTo, sumTo, ih (Nat.le_of_succ_le hn)]
        cases Nat.decLt n 9 with
        | isTrue h => simp [natRow, h]
        | isFalse h => simp [natRow, h]
  rw [sumFin_sumTo (fun k => f k * f k), hmul]
  have hind : sumTo (fun k => if k = d.val then natRow f k else 0) 9 = natRow f d.val :=
    sumTo_indicator (natRow f) d.val 9 d.isLt
  rw [hind]
  simp [natRow, d.isLt]

theorem natRow_brow (M : Z11OrbitMatrix) (i : Fin 9) (k : Nat) :
    natRow (fun j => M.B i j) k = brow M i.val k := by
  simp [natRow, brow, i.isLt]

theorem sum_brow (M : Z11OrbitMatrix) (i : Fin 9) : sumTo (brow M i.val) 9 = 14 := by
  have h := sumFin_sumTo (fun j => M.B i j)
  have hs : sumTo (natRow (fun j => M.B i j)) 9 = sumTo (brow M i.val) 9 := by
    suffices ∀ n, n ≤ 9 → sumTo (natRow (fun j => M.B i j)) n = sumTo (brow M i.val) n by
      exact this 9 (Nat.le_refl _)
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [sumTo, sumTo, ih (Nat.le_of_succ_le hn), natRow_brow]
  rw [← hs, ← h]
  simpa using M.row_sum i

theorem sq_brow (M : Z11OrbitMatrix) (i : Fin 9) :
    sqFrom (brow M i.val) i.val 0 9 = 34 := by
  have h := sqFin_sqFrom (fun j => M.B i j) i
  have hs : sqFrom (natRow (fun j => M.B i j)) i.val 0 9 =
      sqFrom (brow M i.val) i.val 0 9 := by
    suffices ∀ n, sqFrom (natRow (fun j => M.B i j)) i.val 0 n =
        sqFrom (brow M i.val) i.val 0 n by
      exact this 9
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [sqFrom, sqFrom, ih, natRow_brow]
  rw [← hs]
  have hsq := sq_row M i
  -- sqFin_sqFrom : sumFin (sq) + f i = sqFrom natRow
  rw [← h]
  simpa using hsq

theorem dot_brow (M : Z11OrbitMatrix) (i j : Fin 9) (hne : i ≠ j) :
    dotTo (brow M i.val) (brow M j.val) 9 + M.B i j = 22 := by
  have heq := M.srg_equation i j
  rw [if_neg hne] at heq
  have hsym : ∀ k, M.B i k * M.B k j = M.B i k * M.B j k := by
    intro k
    rw [M.symm k j]
  have hsum : sumFin (fun k => M.B i k * M.B k j) = sumFin (fun k => M.B i k * M.B j k) := by
    -- congruence of sumFin under pointwise equality
    simp [sumFin, hsym]
  rw [hsum, dotFin_dotTo] at heq
  have hs : dotTo (natRow (fun k => M.B i k)) (natRow (fun k => M.B j k)) 9 =
      dotTo (brow M i.val) (brow M j.val) 9 := by
    suffices ∀ n, dotTo (natRow (fun k => M.B i k)) (natRow (fun k => M.B j k)) n =
        dotTo (brow M i.val) (brow M j.val) n by
      exact this 9
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [dotTo, dotTo, ih, natRow_brow, natRow_brow]
  rw [hs] at heq
  exact heq

/-- How many recursive `search` calls remain, counting the present one. -/
def tailFrom : Nat → Nat
  | 0 => 0
  | n + 1 => tailFrom n + (n + 2)

def calls (i col : Nat) : Nat :=
  (if col ≥ 9 then 0 else 9 - col) + 1 + tailFrom (8 - i)

theorem calls_col (i col : Nat) (h : col < 9) :
    calls i col = calls i (col + 1) + 1 := by
  unfold calls
  cases Nat.decLe 9 col with
  | isTrue hge => omega
  | isFalse hlt =>
      cases Nat.decLe 9 (col + 1) with
      | isTrue hnext =>
          have hc : col = 8 := by omega
          simp [hlt, hnext, hc]
          omega
      | isFalse hnext =>
          simp [hlt, hnext]
          omega

theorem tailFrom_succ (n : Nat) : tailFrom (n + 1) = tailFrom n + (n + 2) := by
  simp [tailFrom]

theorem calls_row (i : Nat) (hi : i < 8) :
    calls i 9 = calls (i + 1) (i + 1) + 1 := by
  unfold calls
  have hge : (9 : Nat) ≥ 9 := by omega
  have hlt : ¬ i + 1 ≥ 9 := by omega
  simp [hge, hlt]
  have hsub : 8 - i = (7 - i) + 1 := by omega
  rw [hsub, tailFrom_succ]
  omega

theorem calls_root : calls 0 0 ≤ 200 := by
  unfold calls
  simp [tailFrom]

theorem encPrefix_full (f : Fin 9 → Nat) :
    encPrefix (natRow f) 9 = encRow f := by
  simp [encPrefix, encRow, natRow, p6]
  omega

theorem beq_rfl (n : Nat) : (n == n) = true :=
  beq_iff_eq.mpr rfl

theorem beq_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hbeq : a == b
  · rfl
  · exact absurd (eq_of_beq hbeq) h

theorem true_ne_false : ¬ ((true : Bool) = false) := by
  intro h
  cases h

def capOf (M : Z11OrbitMatrix) (i col : Nat) : Nat :=
  if i = 0 ∧ 2 ≤ col then brow M 0 (col - 1) else 5

structure Along (M : Z11OrbitMatrix) (i col : Nat) (prev : List Nat)
    (acc remS remQ cap : Nat) (needs : List Nat) : Prop where
  i_le : i ≤ 8
  col_lo : i ≤ col
  col_hi : col ≤ 9
  prev_len : prev.length = i
  prev_row : ∀ j, j < i → prev.getD j 0 = encRow (fun t => brow M j t.val)
  acc_eq : acc = encPrefix (brow M i) col
  remS_eq : remS + sumTo (brow M i) col = 14
  remQ_eq : remQ + sqFrom (brow M i) i 0 col = 34
  needs_len : needs.length = i
  needs_eq : ∀ j, j < i →
    needs.getD j 0 + dotTo (brow M i) (brow M j) col + brow M i j = 22
  cap_eq : cap = capOf M i col

theorem calls_pos (i col : Nat) : 1 ≤ calls i col := by
  unfold calls
  omega

theorem le_five_sum (v : Nat) (h : v ≤ 5) : v * v ≤ 25 :=
  Nat.mul_le_mul h h

theorem diag_add_le (v : Nat) (h : v = 0 ∨ v = 2 ∨ v = 4) : v * v + v ≤ 20 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem brow_diag_le (M : Z11OrbitMatrix) (i : Nat) (hi : i < 9) : brow M i i ≤ 4 := by
  rcases brow_diag M i hi with h | h | h <;> omega

theorem sum_tail (f : Nat → Nat) (col : Nat) (hcol : col ≤ 9) :
    sumTo f 9 = sumTo f col + sumTo (fun k => f (col + k)) (9 - col) := by
  have h := sumTo_add f col (9 - col)
  simpa [show col + (9 - col) = 9 by omega] using h

theorem sq_tail (f : Nat → Nat) (diag col : Nat) (hcol : col ≤ 9) :
    sqFrom f diag 0 9 =
      sqFrom f diag 0 col + sqFrom f diag col (9 - col) := by
  have h := sqFrom_add f diag 0 col (9 - col)
  simpa [show 0 + col = col by omega, show col + (9 - col) = 9 by omega] using h

theorem dot_tail (f g : Nat → Nat) (col : Nat) (hcol : col ≤ 9) :
    dotTo f g 9 = dotTo f g col + dotTo (fun k => f (col + k)) (fun k => g (col + k)) (9 - col) := by
  have h := dotTo_add f g col (9 - col)
  simpa [show col + (9 - col) = 9 by omega] using h

theorem sumTo_congr (f g : Nat → Nat) (h : ∀ k, f k = g k) (n : Nat) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumTo, sumTo, ih, h]

theorem maxBound_le (n col diag : Nat) (f : Nat → Nat)
    (hf : ∀ k, k < 9 → f k ≤ if k = diag then 4 else 5)
    (h : col + n ≤ 9) :
    sumTo (fun k => f (col + k)) n ≤ maxSAux n col diag := by
  induction n generalizing col with
  | zero => simp [sumTo, maxSAux]
  | succ n ih =>
      rw [maxSAux, sumTo_shift (fun k => f (col + k)) n]
      have hc : ¬ col ≥ 9 := by omega
      simp [hc]
      have ih' := ih (col := col + 1) (by omega)
      have htail : sumTo (fun k => f (col + (k + 1))) n =
          sumTo (fun k => f (col + 1 + k)) n :=
        sumTo_congr _ _ (fun k => by
          have harg : col + (k + 1) = (col + 1) + k := by omega
          rw [harg]) n
      rw [htail]
      have hfcol := hf col (by omega)
      cases Nat.decEq col diag with
      | isTrue heq =>
          rw [if_pos heq]
          have h4 : f col ≤ 4 := by simpa [heq] using hfcol
          omega
      | isFalse hne =>
          rw [if_neg hne]
          have h5 : f col ≤ 5 := by simpa [hne] using hfcol
          omega

theorem along_remS {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hA : Along M i col prev acc remS remQ cap needs) :
    remS = sumTo (fun k => brow M i (col + k)) (9 - col) := by
  have hi : i < 9 := by have h := hA.i_le; omega
  have hsplit := sum_tail (brow M i) col hA.col_hi
  have h14 := sum_brow M ⟨i, hi⟩
  have hsum := hA.remS_eq
  rw [hsplit] at h14
  have hcomm : remS + sumTo (brow M i) col = sumTo (brow M i) col + remS := Nat.add_comm _ _
  have heq : sumTo (brow M i) col + remS =
      sumTo (brow M i) col + sumTo (fun k => brow M i (col + k)) (9 - col) := by
    rw [← hcomm, hsum, h14]
  exact Nat.add_left_cancel heq

theorem cell_le_four_or_five (M : Z11OrbitMatrix) (i k : Nat) (hk : k < 9) (hi : i < 9) :
    brow M i k ≤ if k = i then 4 else 5 := by
  cases Nat.decEq k i with
  | isTrue h =>
      rw [if_pos h, h]
      exact brow_diag_le M i hi
  | isFalse h =>
      rw [if_neg h]
      exact brow_lt M i k

theorem maxSAux_past (diag col n : Nat) (h : col ≥ 9) : maxSAux n col diag = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [maxSAux]
      simp [h, ih]

theorem maxSAux_split (diag col n k : Nat) (h : col + n ≤ 9) :
    maxSAux (n + k) col diag = maxSAux n col diag + maxSAux k (col + n) diag := by
  induction n generalizing col with
  | zero => simp [maxSAux]
  | succ n ih =>
      rw [Nat.succ_add, maxSAux, maxSAux]
      have hc : ¬ col ≥ 9 := by omega
      simp [hc]
      rw [ih (col := col + 1) (by omega)]
      have hidx : col + (n + 1) = (col + 1) + n := by omega
      simp [hidx, Nat.add_assoc]

theorem maxS_trim (col diag : Nat) (h : col ≤ 9) :
    maxS col diag = maxSAux (9 - col) col diag := by
  unfold maxS
  have hsplit := maxSAux_split diag col (9 - col) col (by omega)
  have hpast := maxSAux_past diag 9 col (by omega)
  have hidx : col + (9 - col) = 9 := by omega
  have hfuel : (9 - col) + col = 9 := by omega
  rw [hfuel] at hsplit
  rw [hidx] at hsplit
  rw [hpast] at hsplit
  omega

theorem tail_le_maxS (M : Z11OrbitMatrix) (i col : Nat) (hi : i < 9) (hcol : col ≤ 9) :
    sumTo (fun k => brow M i (col + k)) (9 - col) ≤ maxS col i := by
  rw [maxS_trim col i hcol]
  exact maxBound_le (9 - col) col i (brow M i)
    (fun k hk => cell_le_four_or_five M i k hk hi) (by omega)

theorem append_ne_nil_left {α : Type} {a b : List α} (h : a ≠ []) : a ++ b ≠ [] := by
  cases a with
  | nil => exact absurd rfl h
  | cons _ _ =>
      intro hnil
      cases hnil

theorem append_ne_nil_right {α : Type} {a b : List α} (h : b ≠ []) : a ++ b ≠ [] := by
  cases a with
  | nil => simpa using h
  | cons _ _ =>
      intro hnil
      cases hnil

theorem match_arm (c a s q cp : Nat) (ns : List Nat) (fuel : Nat) (prev : List Nat)
    (goal : Nat) :
    (match some (c, a, s, q, cp, ns) with
      | none => ([] : List Nat)
      | some (col', acc', remS', remQ', cap', needs') =>
          search fuel prev col' acc' remS' remQ' cap' goal needs') =
      search fuel prev c a s q cp goal ns := rfl

/-- One live `step` branch makes the whole one-step search nonempty. -/
theorem search_has_branch (fuel : Nat) (prev : List Nat) (col acc remS remQ cap goal : Nat)
    (needs : List Nat) (v : Nat) (hv : v ≤ 5) (hcol : ¬ col ≥ 9)
    (hopen : rowOpen prev col acc remS remQ needs = true)
    (hstep : step v prev col acc remS remQ cap needs =
      some (col + 1, acc + v * p6 col, remS - v,
        remQ - (v * v + if col == prev.length then v else 0),
        if prev.length == 0 && !(col == 0) then v else cap,
        match subAll needs prev col v with
        | some ns => ns
        | none => []))
    (hrec : search fuel prev (col + 1) (acc + v * p6 col) (remS - v)
        (remQ - (v * v + if col == prev.length then v else 0))
        (if prev.length == 0 && !(col == 0) then v else cap) goal
        (match subAll needs prev col v with | some ns => ns | none => []) ≠ []) :
    search fuel.succ prev col acc remS remQ cap goal needs ≠ [] := by
  rw [search.eq_2, if_neg hcol]
  conv => lhs; zeta
  rw [hopen, if_neg true_ne_false]
  -- The six arms are exactly the definition. Discharge by the value of `v`.
  match v, hv with
  | 0, _ =>
      rw [hstep]; simp only [match_arm]
      exact append_ne_nil_left (append_ne_nil_left (append_ne_nil_left
        (append_ne_nil_left (append_ne_nil_left hrec))))
  | 1, _ =>
      rw [hstep]; simp only [match_arm]
      exact append_ne_nil_left (append_ne_nil_left (append_ne_nil_left
        (append_ne_nil_left (append_ne_nil_right hrec))))
  | 2, _ =>
      rw [hstep]; simp only [match_arm]
      exact append_ne_nil_left (append_ne_nil_left (append_ne_nil_left (append_ne_nil_right hrec)))
  | 3, _ =>
      rw [hstep]; simp only [match_arm]
      exact append_ne_nil_left (append_ne_nil_left (append_ne_nil_right hrec))
  | 4, _ =>
      rw [hstep]; simp only [match_arm]
      exact append_ne_nil_left (append_ne_nil_right hrec)
  | 5, _ =>
      rw [hstep]; simp only [match_arm]
      exact append_ne_nil_right hrec
  | _ + 6, hv => omega

theorem along_remQ {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hA : Along M i col prev acc remS remQ cap needs) :
    remQ = 34 - sqFrom (brow M i) i 0 col := by
  -- `remQ + spent = 34`, so the remainder is the Nat subtraction once `spent ≤ 34`.
  have hsum := hA.remQ_eq
  have hle : sqFrom (brow M i) i 0 col ≤ 34 := by
    have h9 : sqFrom (brow M i) i 0 col ≤ sqFrom (brow M i) i 0 9 := by
      have hsplit := sq_tail (brow M i) i col hA.col_hi
      omega
    have h34 := sq_brow M ⟨i, by have h := hA.i_le; omega⟩
    omega
  omega

theorem root_along (M : Z11OrbitMatrix) :
    Along M 0 0 [] 0 14 34 5 [] := by
  refine ⟨by omega, by omega, by omega, rfl, ?_, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · intro j hj
    omega
  · simp [sumTo]
  · simp [sqFrom]
  · intro j hj
    omega

theorem p6_pos (n : Nat) (hn : n ≤ 8) : 0 < p6 n := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by
    omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem brow_eq (M : Z11OrbitMatrix) (i k : Nat) (hi : i < 9) (hk : k < 9) :
    brow M i k = M.B ⟨i, hi⟩ ⟨k, hk⟩ := by
  simp [brow, hi, hk]

theorem brow_symm (M : Z11OrbitMatrix) (a b : Nat) (ha : a < 9) (hb : b < 9) :
    brow M a b = brow M b a := by
  rw [brow_eq M a b ha hb, brow_eq M b a hb ha]
  exact M.symm ⟨a, ha⟩ ⟨b, hb⟩

theorem encPrefix_lt (f : Nat → Nat) (n : Nat) (hn : n ≤ 8)
    (hf : ∀ k, k < n → f k < 6) : encPrefix f n < p6 n := by
  induction n with
  | zero =>
      simp [encPrefix, p6]
  | succ n ih =>
      rw [encPrefix]
      have hnle : n ≤ 8 := by omega
      have ihn := ih hnle (fun k hk => hf k (by omega))
      have hp := p6_succ n (by omega)
      have hf' : f n < 6 := hf n (by omega)
      have hmul : f n * p6 n ≤ 5 * p6 n := Nat.mul_le_mul_right _ (by omega)
      rw [hp]
      omega

theorem digit_mul_six (m t k : Nat) (hk : k ≤ 8) :
    digit (m + t * (6 * p6 k)) k = digit m k := by
  have hp : 0 < p6 k := p6_pos k hk
  have hre : m + t * (6 * p6 k) = m + p6 k * (6 * t) := by
    rw [← Nat.mul_assoc, Nat.mul_comm t 6, Nat.mul_comm]
  rw [hre]
  have hdiv : (m + p6 k * (6 * t)) / p6 k = m / p6 k + 6 * t :=
    Nat.add_mul_div_left m (6 * t) hp
  simp only [digit]
  rw [hdiv]
  exact Nat.add_mul_mod_self_left (m / p6 k) 6 t

theorem p6_factor (k n : Nat) (hk : k < n) (hn : n ≤ 8) : ∃ t, p6 n = p6 k * (6 * t) := by
  induction n with
  | zero =>
      exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      have hlt8 : n < 8 := Nat.lt_of_succ_le hn
      have hnle : n ≤ 8 := Nat.le_trans (Nat.le_succ n) hn
      cases Nat.decEq k n with
      | isTrue heq =>
          rw [heq, p6_succ n hlt8]
          refine ⟨1, ?_⟩
          rw [Nat.mul_one, Nat.mul_comm]
      | isFalse hne =>
          have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hne
          obtain ⟨t, ht⟩ := ih hlt hnle
          rw [p6_succ n hlt8, ht]
          refine ⟨6 * t, ?_⟩
          rw [← Nat.mul_assoc, Nat.mul_comm 6 (p6 k), Nat.mul_assoc]

theorem digit_high (m a k n : Nat) (hk : k < n) (hn : n ≤ 8) :
    digit (m + a * p6 n) k = digit m k := by
  obtain ⟨t, ht⟩ := p6_factor k n hk hn
  rw [ht]
  have hmul : a * (p6 k * (6 * t)) = (a * t) * (6 * p6 k) := by
    have h1 : p6 k * (6 * t) = t * (6 * p6 k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (p6 k) 6, Nat.mul_comm]
    rw [h1, Nat.mul_assoc]
  rw [hmul]
  exact digit_mul_six m (a * t) k (Nat.le_trans (Nat.le_of_lt hk) hn)

theorem digit_place (m a n : Nat) (hm : m < p6 n) (ha : a < 6) (hn : n ≤ 8) :
    digit (m + a * p6 n) n = a := by
  have hp : 0 < p6 n := p6_pos n hn
  have hre : m + a * p6 n = m + p6 n * a := by simp [Nat.mul_comm]
  simp only [digit]
  rw [hre, Nat.add_mul_div_left m a hp, Nat.div_eq_of_lt hm, Nat.zero_add, Nat.mod_eq_of_lt ha]

theorem encPrefix_digit (f : Nat → Nat) (hf : ∀ k, k < 9 → f k < 6)
    (n k : Nat) (hn : n ≤ 9) (hk : k < n) : digit (encPrefix f n) k = f k := by
  induction n generalizing k with
  | zero =>
      exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      rw [encPrefix]
      have hn8 : n ≤ 8 := by
        have h9 : (9 : Nat) = 8 + 1 := rfl
        have hn' : n + 1 ≤ 8 + 1 := by rw [← h9]; exact hn
        exact Nat.le_of_succ_le_succ hn'
      cases Nat.decLt k n with
      | isTrue hlt =>
          rw [digit_high (encPrefix f n) (f n) k n hlt hn8]
          exact ih k (Nat.le_trans hn8 (by decide : (8 : Nat) ≤ 9)) hlt
      | isFalse hge =>
          have hk' : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hge)
          cases hk'
          exact digit_place (encPrefix f n) (f n) n
            (encPrefix_lt f n hn8 (fun t ht =>
              hf t (Nat.lt_trans ht (Nat.lt_of_le_of_lt hn8 (by decide : (8 : Nat) < 9)))))
            (hf n (Nat.lt_of_le_of_lt hn8 (by decide : (8 : Nat) < 9))) hn8

theorem dotTo_shift (f g : Nat → Nat) (n : Nat) :
    dotTo f g (n + 1) = f 0 * g 0 + dotTo (fun k => f (k + 1)) (fun k => g (k + 1)) n := by
  induction n with
  | zero => simp [dotTo]
  | succ n ih =>
      rw [dotTo, ih, dotTo]
      omega

theorem dotBelow_eq (acc p : Nat) (f g : Nat → Nat) (n : Nat)
    (hacc : ∀ k, k < n → digit acc k = f k) (hp : ∀ k, k < n → digit p k = g k) :
    dotBelow acc p n = dotTo f g n := by
  induction n with
  | zero => simp [dotBelow, dotTo]
  | succ n ih =>
      rw [dotBelow, dotTo, ih (fun k hk => hacc k (by omega)) (fun k hk => hp k (by omega))]
      rw [hacc n (by omega), hp n (by omega)]
      exact Nat.add_comm _ _

theorem sqFrom_peel (f : Nat → Nat) (diag col n : Nat) :
    sqFrom f diag col (n + 1) =
      (f col * f col + if col = diag then f col else 0) + sqFrom f diag (col + 1) n := by
  have h := sqFrom_add f diag col 1 n
  have h1 : 1 + n = n + 1 := Nat.add_comm 1 n
  rw [h1] at h
  simpa [sqFrom] using h

theorem sqFrom_as_sum (f : Nat → Nat) (diag start n : Nat) :
    sqFrom f diag start n =
      sumTo (fun k => f (start + k) * f (start + k) +
        if start + k = diag then f (start + k) else 0) n := by
  induction n with
  | zero => simp [sqFrom, sumTo]
  | succ n ih =>
      rw [sqFrom, sumTo, ih]
      omega

theorem subAll_some (needs prev : List Nat) (col v : Nat)
    (hlen : needs.length ≤ prev.length)
    (hle : ∀ j, j < needs.length → v * digit (prev.getD j 0) col ≤ needs.getD j 0) :
    subAll needs prev col v =
      some (List.zipWith (fun n p => n - v * digit p col) needs (prev.take needs.length)) := by
  induction needs generalizing prev with
  | nil =>
      simp [subAll, List.zipWith]
  | cons n ns ih =>
      cases prev with
      | nil =>
          simp at hlen
      | cons p ps =>
          rw [subAll]
          have h0 : v * digit p col ≤ n := by
            have h := hle 0 (by simp)
            simpa using h
          rw [if_pos (ble_of_le h0)]
          have hle' : ∀ j, j < ns.length → v * digit (ps.getD j 0) col ≤ ns.getD j 0 := by
            intro j hj
            have h := hle (j + 1) (by simp [hj])
            simpa using h
          rw [ih ps (by simp at hlen; omega) hle']
          simp [List.zipWith, List.take]

theorem along_sq {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hA : Along M i col prev acc remS remQ cap needs) :
    remQ = sqFrom (brow M i) i col (9 - col) := by
  have hi : i < 9 := by have h := hA.i_le; omega
  have hsplit := sq_tail (brow M i) i col hA.col_hi
  have h34 := sq_brow M ⟨i, hi⟩
  have hsum := hA.remQ_eq
  rw [hsplit] at h34
  have hcomm : remQ + sqFrom (brow M i) i 0 col =
      sqFrom (brow M i) i 0 col + remQ := Nat.add_comm _ _
  have heq : sqFrom (brow M i) i 0 col + remQ =
      sqFrom (brow M i) i 0 col + sqFrom (brow M i) i col (9 - col) := by
    rw [← hcomm, hsum, h34]
  exact Nat.add_left_cancel heq

theorem along_need {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hA : Along M i col prev acc remS remQ cap needs) (j : Nat) (hj : j < i) :
    needs.getD j 0 =
      dotTo (fun k => brow M i (col + k)) (fun k => brow M j (col + k)) (9 - col) := by
  have hi : i < 9 := by have h := hA.i_le; omega
  have hj9 : j < 9 := by omega
  have hne : (⟨i, hi⟩ : Fin 9) ≠ ⟨j, hj9⟩ := by
    intro heq
    have hv := congrArg Fin.val heq
    have hne' : i ≠ j := by omega
    exact hne' (by simpa using hv)
  have hdot := dot_brow M ⟨i, hi⟩ ⟨j, hj9⟩ hne
  have hB : M.B ⟨i, hi⟩ ⟨j, hj9⟩ = brow M i j := (brow_eq M i j hi hj9).symm
  have hsplit := dot_tail (brow M i) (brow M j) col hA.col_hi
  have hneeds := hA.needs_eq j hj
  rw [hsplit, hB] at hdot
  have hsame : needs.getD j 0 + dotTo (brow M i) (brow M j) col + brow M i j =
      dotTo (brow M i) (brow M j) col +
        dotTo (fun k => brow M i (col + k)) (fun k => brow M j (col + k)) (9 - col) +
        brow M i j := by
    rw [hneeds, hdot]
  have hcut := Nat.add_right_cancel hsame
  rw [Nat.add_comm (needs.getD j 0)] at hcut
  exact Nat.add_left_cancel hcut

theorem dotTo_congr_lt (f g f' g' : Nat → Nat) (n : Nat)
    (hf : ∀ k, k < n → f k = f' k) (hg : ∀ k, k < n → g k = g' k) :
    dotTo f g n = dotTo f' g' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [dotTo, dotTo, ih (fun k hk => hf k (by omega)) (fun k hk => hg k (by omega)),
        hf n (by omega), hg n (by omega)]

theorem qcell_bound (M : Z11OrbitMatrix) (i k : Nat) (hi : i < 9) (hk : k < 9) :
    brow M i k * brow M i k + (if k = i then brow M i k else 0) ≤
      if k = i then 20 else 25 := by
  cases Nat.decEq k i with
  | isTrue h =>
      rw [if_pos h, if_pos h, h]
      exact diag_add_le (brow M i i) (brow_diag M i hi)
  | isFalse h =>
      rw [if_neg h, if_neg h, Nat.add_zero]
      exact le_five_sum (brow M i k) (brow_lt M i k)

theorem maxQAux_past (diag col n : Nat) (h : col ≥ 9) : maxQAux n col diag = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [maxQAux]
      simp [h, ih]

theorem maxQAux_split (diag col n k : Nat) (h : col + n ≤ 9) :
    maxQAux (n + k) col diag = maxQAux n col diag + maxQAux k (col + n) diag := by
  induction n generalizing col with
  | zero => simp [maxQAux]
  | succ n ih =>
      rw [Nat.succ_add, maxQAux, maxQAux]
      have hc : ¬ col ≥ 9 := by omega
      simp [hc]
      rw [ih (col := col + 1) (by omega)]
      have hidx : col + (n + 1) = (col + 1) + n := by omega
      simp [hidx, Nat.add_assoc]

theorem maxQ_trim (col diag : Nat) (h : col ≤ 9) :
    maxQ col diag = maxQAux (9 - col) col diag := by
  unfold maxQ
  have hsplit := maxQAux_split diag col (9 - col) col (by omega)
  have hpast := maxQAux_past diag 9 col (by omega)
  have hidx : col + (9 - col) = 9 := by omega
  have hfuel : (9 - col) + col = 9 := by omega
  rw [hfuel] at hsplit
  rw [hidx] at hsplit
  rw [hpast] at hsplit
  omega

theorem maxQBound_le (n col diag : Nat) (f : Nat → Nat)
    (hf : ∀ k, k < 9 → f k ≤ if k = diag then 20 else 25)
    (h : col + n ≤ 9) :
    sumTo (fun k => f (col + k)) n ≤ maxQAux n col diag := by
  induction n generalizing col with
  | zero => simp [sumTo, maxQAux]
  | succ n ih =>
      rw [maxQAux, sumTo_shift (fun k => f (col + k)) n]
      have hc : ¬ col ≥ 9 := by omega
      simp [hc]
      have ih' := ih (col := col + 1) (by omega)
      have htail : sumTo (fun k => f (col + (k + 1))) n =
          sumTo (fun k => f (col + 1 + k)) n :=
        sumTo_congr _ _ (fun k => by
          have harg : col + (k + 1) = (col + 1) + k := by omega
          rw [harg]) n
      rw [htail]
      have hfcol := hf col (by omega)
      cases Nat.decEq col diag with
      | isTrue heq =>
          rw [if_pos heq]
          have h20 : f col ≤ 20 := by simpa [heq] using hfcol
          omega
      | isFalse hne =>
          rw [if_neg hne]
          have h25 : f col ≤ 25 := by simpa [hne] using hfcol
          omega

theorem tail_le_maxQ (M : Z11OrbitMatrix) (i col : Nat) (hi : i < 9) (hcol : col ≤ 9) :
    sqFrom (brow M i) i col (9 - col) ≤ maxQ col i := by
  rw [maxQ_trim col i hcol, sqFrom_as_sum]
  exact maxQBound_le (9 - col) col i
    (fun k => brow M i k * brow M i k + if k = i then brow M i k else 0)
    (fun k hk => qcell_bound M i k hi hk) (by omega)

theorem dotMax_past (fuel col diag row : Nat) (h : col ≥ 9) : dotMax fuel col diag row = 0 := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      rw [dotMax]
      simp [h, ih]

theorem dotMax_extra (n extra col diag row : Nat) (h : col + n ≥ 9) :
    dotMax (n + extra) col diag row = dotMax n col diag row := by
  induction n generalizing col with
  | zero =>
      rw [Nat.zero_add]
      have hcol : col ≥ 9 := by omega
      rw [dotMax_past extra col diag row hcol, dotMax]
  | succ n ih =>
      cases Nat.decLe 9 col with
      | isTrue hge =>
          rw [dotMax_past (n + 1 + extra) col diag row hge,
            dotMax_past (n + 1) col diag row hge]
      | isFalse hlt =>
          rw [Nat.succ_add, dotMax, dotMax]
          simp [hlt]
          exact ih (col := col + 1) (by omega)

theorem dotMax_trim (col diag row : Nat) (h : col ≤ 9) :
    dotMax 9 col diag row = dotMax (9 - col) col diag row := by
  have hfuel : (9 - col) + col = 9 := by omega
  have hreach : col + (9 - col) ≥ 9 := by omega
  have h := dotMax_extra (9 - col) col col diag row hreach
  rw [hfuel] at h
  exact h

theorem dotBound_le (n col diag : Nat) (f : Nat → Nat) (row : Nat)
    (hf : ∀ k, k < 9 → f k ≤ if k = diag then 4 else 5) (h : col + n ≤ 9) :
    dotTo (fun k => f (col + k)) (fun k => digit row (col + k)) n ≤ dotMax n col diag row := by
  induction n generalizing col with
  | zero => simp [dotTo, dotMax]
  | succ n ih =>
      rw [dotMax]
      have hc : ¬ col ≥ 9 := by omega
      simp [hc]
      rw [dotTo_shift (fun k => f (col + k)) (fun k => digit row (col + k)) n]
      have ih' := ih (col := col + 1) (by omega)
      have htail :
          dotTo (fun k => f (col + (k + 1))) (fun k => digit row (col + (k + 1))) n =
          dotTo (fun k => f (col + 1 + k)) (fun k => digit row (col + 1 + k)) n :=
        dotTo_congr_lt _ _ _ _ n
          (fun k _ => by
            have harg : col + (k + 1) = col + 1 + k := by omega
            rw [harg])
          (fun k _ => by
            have harg : col + (k + 1) = col + 1 + k := by omega
            rw [harg])
      rw [← htail] at ih'
      have hfcol := hf col (by omega)
      cases Nat.decEq col diag with
      | isTrue heq =>
          rw [if_pos heq]
          have h4 : f col ≤ 4 := by simpa [heq] using hfcol
          have hmul : f col * digit row col ≤ 4 * digit row col := Nat.mul_le_mul_right _ h4
          exact Nat.add_le_add hmul ih'
      | isFalse hne =>
          rw [if_neg hne]
          have h5 : f col ≤ 5 := by simpa [hne] using hfcol
          have hmul : f col * digit row col ≤ 5 * digit row col := Nat.mul_le_mul_right _ h5
          exact Nat.add_le_add hmul ih'

theorem prev_digit {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hA : Along M i col prev acc remS remQ cap needs) (j k : Nat) (hj : j < i) (hk : k < 9) :
    digit (prev.getD j 0) k = brow M j k := by
  rw [hA.prev_row j hj]
  exact digit_enc_at (fun t => brow M j t.val) (fun t => brow_lt_six M j t.val) k hk

theorem need_le_dotMax {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hA : Along M i col prev acc remS remQ cap needs) (hcol : col ≤ 9) (j : Nat) (hj : j < i) :
    needs.getD j 0 ≤ dotMax 9 col i (prev.getD j 0) := by
  have hi : i < 9 := by have h := hA.i_le; omega
  rw [along_need hA j hj, dotMax_trim col i (prev.getD j 0) hcol]
  have hswap :
      dotTo (fun k => brow M i (col + k)) (fun k => brow M j (col + k)) (9 - col) =
      dotTo (fun k => brow M i (col + k)) (fun k => digit (prev.getD j 0) (col + k)) (9 - col) :=
    dotTo_congr_lt _ _ _ _ (9 - col) (fun _ _ => rfl) (fun k hk => by
      have hck : col + k < 9 := by omega
      exact (prev_digit hA j (col + k) hj hck).symm)
  rw [hswap]
  exact dotBound_le (9 - col) col i (brow M i) (prev.getD j 0)
    (fun k hk => cell_le_four_or_five M i k hk hi) (by omega)

theorem needsOk_of (needs prev : List Nat) (col diag : Nat)
    (hlen : needs.length ≤ prev.length)
    (h : ∀ j, j < needs.length → needs.getD j 0 ≤ dotMax 9 col diag (prev.getD j 0)) :
    needsOk needs prev col diag = true := by
  induction needs generalizing prev with
  | nil => rfl
  | cons n ns ih =>
      cases prev with
      | nil => simp at hlen
      | cons p ps =>
          rw [needsOk]
          have h0 : n ≤ dotMax 9 col diag p := by
            have := h 0 (by simp)
            simpa [List.getD] using this
          rw [ble_of_le h0, Bool.true_and]
          exact ih ps (by simp at hlen; omega) (fun j hj => by
            have := h (j + 1) (by simp [hj])
            simpa [List.getD] using this)

theorem rowOpen_along {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hA : Along M i col prev acc remS remQ cap needs) (hcol : col < 9) :
    rowOpen prev col acc remS remQ needs = true := by
  have hi : i < 9 := by have h := hA.i_le; omega
  have hS : remS ≤ maxS col i := by
    rw [along_remS hA]
    exact tail_le_maxS M i col hi hA.col_hi
  have hQ : remQ ≤ maxQ col i := by
    rw [along_sq hA]
    exact tail_le_maxQ M i col hi hA.col_hi
  have hN : needsOk needs prev col i = true :=
    needsOk_of needs prev col i (by rw [hA.needs_len, hA.prev_len]; exact Nat.le_refl _)
      (fun j hj => by
      have hj' : j < i := by rwa [hA.needs_len] at hj
      exact need_le_dotMax hA (by omega) j hj')
  unfold rowOpen
  dsimp only
  rw [hA.prev_len, ble_of_le hS, ble_of_le hQ, hN]
  rfl

theorem diag_bool (v : Nat) (h : v = 0 ∨ v = 2 ∨ v = 4) :
    (v == 0 || v == 2 || v == 4) = true := by
  rcases h with rfl | rfl | rfl
  · rw [beq_rfl, Bool.true_or, Bool.true_or]
  · rw [beq_ne (by decide : (2 : Nat) ≠ 0), Bool.false_or, beq_rfl, Bool.true_or]
  · rw [beq_ne (by decide : (4 : Nat) ≠ 0), Bool.false_or,
      beq_ne (by decide : (4 : Nat) ≠ 2), Bool.false_or, beq_rfl]

theorem allow_diag {M : Z11OrbitMatrix} (i col : Nat) (hi : i < 9) :
    (if col == i then brow M i col == 0 || brow M i col == 2 || brow M i col == 4 else true) =
      true := by
  cases Nat.decEq col i with
  | isFalse h =>
      rw [beq_ne h]
      simp
  | isTrue h =>
      rw [h, beq_rfl]
      exact diag_bool (brow M i i) (brow_diag M i hi)

theorem row0_le (M : Z11OrbitMatrix) (hs : RowZeroSorted M) (col : Nat)
    (hcol : col < 9) (h2 : 2 ≤ col) : brow M 0 col ≤ brow M 0 (col - 1) := by
  have ha : col - 1 < 9 := by omega
  have hab : (⟨col, hcol⟩ : Fin 9).val = (⟨col - 1, ha⟩ : Fin 9).val + 1 := by
    simp
    omega
  have h1 : 1 ≤ (⟨col - 1, ha⟩ : Fin 9).val := by
    simp
    omega
  have hle := hs ⟨col - 1, ha⟩ ⟨col, hcol⟩ hab h1
  rw [brow_eq M 0 col (by decide) hcol, brow_eq M 0 (col - 1) (by decide) ha]
  exact hle

theorem entry_le_cap (M : Z11OrbitMatrix) (hs : RowZeroSorted M) (i col : Nat)
    (hcol : col < 9) : brow M i col ≤ capOf M i col := by
  unfold capOf
  cases Nat.decEq i 0 with
  | isFalse h =>
      simp [h]
      exact brow_lt M i col
  | isTrue h =>
      subst h
      cases Nat.decLe 2 col with
      | isFalse hlt =>
          rw [if_neg (fun h => hlt h.2)]
          exact brow_lt M 0 col
      | isTrue hge =>
          have ht : 0 = 0 ∧ 2 ≤ col := ⟨rfl, hge⟩
          simp [ht]
          exact row0_le M hs col hcol hge

theorem allow_sort (M : Z11OrbitMatrix) (hs : RowZeroSorted M) (i col cap : Nat)
    (hcap : cap = capOf M i col) (hcol : col < 9) :
    (if i == 0 && !(col == 0) then (brow M i col).ble cap else true) = true := by
  cases Nat.decEq i 0 with
  | isFalse hi =>
      rw [beq_ne hi]
      simp
  | isTrue hi =>
      subst hi
      cases Nat.decEq col 0 with
      | isTrue hc =>
          rw [hc, beq_rfl]
          simp
      | isFalse hc =>
          have hle : brow M 0 col ≤ cap := by
            rw [hcap]
            exact entry_le_cap M hs 0 col hcol
          rw [beq_rfl, beq_ne hc]
          simp
          exact hle

theorem entry_le_remS {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hA : Along M i col prev acc remS remQ cap needs) (hcol : col < 9) :
    brow M i col ≤ remS := by
  rw [along_remS hA]
  have hlen : 9 - col = (8 - col) + 1 := by omega
  rw [hlen, sumTo_shift]
  have h0 : brow M i (col + 0) = brow M i col := by
    rw [Nat.add_zero]
  rw [h0]
  omega

theorem add_eq_cell (v col i : Nat) :
    v * v + (if col == i then v else 0) = v * v + if col = i then v else 0 := by
  cases Nat.decEq col i with
  | isTrue h =>
      subst h
      rw [beq_rfl]
      simp
  | isFalse h =>
      rw [beq_ne h, if_neg h]
      simp

theorem add_le_remQ {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hA : Along M i col prev acc remS remQ cap needs) (hcol : col < 9) :
    brow M i col * brow M i col + (if col == i then brow M i col else 0) ≤ remQ := by
  rw [along_sq hA]
  have hlen : 9 - col = (8 - col) + 1 := by omega
  rw [hlen, sqFrom_peel, add_eq_cell]
  omega

theorem subAll_spec (needs prev : List Nat) (col v : Nat)
    (hlen : needs.length ≤ prev.length)
    (hle : ∀ j, j < needs.length → v * digit (prev.getD j 0) col ≤ needs.getD j 0) :
    ∃ ns, subAll needs prev col v = some ns ∧ ns.length = needs.length ∧
      ∀ j, j < ns.length → ns.getD j 0 = needs.getD j 0 - v * digit (prev.getD j 0) col := by
  induction needs generalizing prev with
  | nil =>
      exact ⟨[], rfl, rfl, fun j hj => by simp at hj⟩
  | cons n ns ih =>
      cases prev with
      | nil => simp at hlen
      | cons p ps =>
          have h0 : v * digit p col ≤ n := by
            have := hle 0 (by simp)
            simpa [List.getD] using this
          have hle' : ∀ j, j < ns.length → v * digit (ps.getD j 0) col ≤ ns.getD j 0 := by
            intro j hj
            have := hle (j + 1) (by simp [hj])
            simpa [List.getD] using this
          obtain ⟨rest, hr, hlenr, hget⟩ := ih ps (by simp at hlen; omega) hle'
          refine ⟨(n - v * digit p col) :: rest, ?_, ?_, ?_⟩
          · rw [subAll, if_pos (ble_of_le h0), hr]
          · simp [hlenr]
          · intro j hj
            cases j with
            | zero => simp [List.getD]
            | succ j =>
                simpa [List.getD] using hget j (by simp at hj; omega)

theorem prod_le_need {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hA : Along M i col prev acc remS remQ cap needs) (hcol : col < 9) (j : Nat) (hj : j < i) :
    brow M i col * digit (prev.getD j 0) col ≤ needs.getD j 0 := by
  rw [prev_digit hA j col hj hcol, along_need hA j hj]
  have hlen : 9 - col = (8 - col) + 1 := by omega
  rw [hlen, dotTo_shift]
  have h0 : col + 0 = col := Nat.add_zero col
  simp [h0]

theorem cap_succ (M : Z11OrbitMatrix) (i col cap v : Nat)
    (hv : v = brow M i col) (hcap : cap = capOf M i col) :
    (if i == 0 && !(col == 0) then v else cap) = capOf M i (col + 1) := by
  cases Nat.decEq i 0 with
  | isFalse hi =>
      rw [beq_ne hi, hcap]
      unfold capOf
      simp [hi]
  | isTrue hi =>
      subst hi
      cases Nat.decEq col 0 with
      | isTrue hc =>
          rw [hc, beq_rfl, hcap]
          simp [capOf]
          intro h
          omega
      | isFalse hc =>
          rw [beq_rfl, beq_ne hc, hv, hcap]
          unfold capOf
          have hge : 2 ≤ col + 1 := by omega
          have ht : 0 = 0 ∧ 2 ≤ col + 1 := ⟨rfl, hge⟩
          simp [ht]

theorem step_accepts {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hs : RowZeroSorted M) (hA : Along M i col prev acc remS remQ cap needs) (hcol : col < 9) :
    step (brow M i col) prev col acc remS remQ cap needs =
      some (col + 1, acc + brow M i col * p6 col, remS - brow M i col,
        remQ - (brow M i col * brow M i col +
          if col == prev.length then brow M i col else 0),
        if prev.length == 0 && !(col == 0) then brow M i col else cap,
        match subAll needs prev col (brow M i col) with
        | some ns => ns
        | none => []) := by
  have hi : i < 9 := by have h := hA.i_le; omega
  have vdef : brow M i col = brow M i col := rfl
  obtain ⟨ns, hsub, -, -⟩ := subAll_spec needs prev col (brow M i col)
    (by rw [hA.needs_len, hA.prev_len]; exact Nat.le_refl _)
    (fun j hj => by
      have hj' : j < i := by rwa [hA.needs_len] at hj
      exact prod_le_need hA hcol j hj')
  have hdiag := allow_diag (M := M) i col hi
  have hsort := allow_sort M hs i col cap hA.cap_eq hcol
  have hsb := ble_of_le (entry_le_remS hA hcol)
  have hqb := ble_of_le (add_le_remQ hA hcol)
  unfold step
  dsimp only
  rw [hA.prev_len]
  rw [hdiag, hsort, hsb, hqb, hsub]
  rfl

theorem along_succ {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hA : Along M i col prev acc remS remQ cap needs) (hcol : col < 9)
    (ns : List Nat) (hlen : ns.length = needs.length)
    (hget : ∀ j, j < ns.length →
      ns.getD j 0 = needs.getD j 0 - brow M i col * digit (prev.getD j 0) col) :
    Along M i (col + 1) prev (acc + brow M i col * p6 col) (remS - brow M i col)
      (remQ - (brow M i col * brow M i col + if col == i then brow M i col else 0))
      (if i == 0 && !(col == 0) then brow M i col else cap) ns := by
  have hi : i < 9 := by have h := hA.i_le; omega
  have hvle := entry_le_remS hA hcol
  have hade := add_le_remQ hA hcol
  have hprev : prev.length = i := hA.prev_len
  refine ⟨hA.i_le, ?_, ?_, hA.prev_len, hA.prev_row, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hA.col_lo; omega
  · omega
  · rw [hA.acc_eq, encPrefix]
  · rw [sumTo]
    have hback : remS - brow M i col + brow M i col = remS := Nat.sub_add_cancel hvle
    have hsum := hA.remS_eq
    omega
  · rw [sqFrom]
    simp only [Nat.zero_add]
    have hcell := add_eq_cell (brow M i col) col i
    rw [Nat.add_assoc]
    rw [← hcell]
    rw [Nat.add_comm (sqFrom (brow M i) i 0 col)]
    rw [← Nat.add_assoc, Nat.sub_add_cancel hade]
    exact hA.remQ_eq
  · rw [hlen, hA.needs_len]
  · intro j hj
    have hj0 : j < needs.length := by rw [hA.needs_len]; exact hj
    have hns := hget j (by rwa [hlen])
    have hdigit := prev_digit hA j col hj hcol
    have hold := hA.needs_eq j hj
    rw [dotTo]
    rw [hns, hdigit]
    have hprod : brow M i col * brow M j col ≤ needs.getD j 0 := by
      rw [← hdigit]
      exact prod_le_need hA hcol j hj
    have hback : needs.getD j 0 - brow M i col * brow M j col + brow M i col * brow M j col =
        needs.getD j 0 := Nat.sub_add_cancel hprod
    omega
  · exact cap_succ M i col cap (brow M i col) rfl hA.cap_eq

theorem search_before_end (M : Z11OrbitMatrix) (hs : RowZeroSorted M) (fuel : Nat)
    (ih : ∀ i col prev acc remS remQ cap needs,
      calls i col ≤ fuel → Along M i col prev acc remS remQ cap needs →
      search fuel prev col acc remS remQ cap 9 needs ≠ [])
    (i col : Nat) (prev : List Nat) (acc remS remQ cap : Nat) (needs : List Nat)
    (hfuel : calls i col ≤ Nat.succ fuel)
    (hA : Along M i col prev acc remS remQ cap needs) (hlt : ¬ 9 ≤ col) :
    search (Nat.succ fuel) prev col acc remS remQ cap 9 needs ≠ [] := by
  have hcol : col < 9 := by omega
  have hopen := rowOpen_along hA hcol
  have hstep := step_accepts hs hA hcol
  obtain ⟨ns, hsub, hlen, hget⟩ := subAll_spec needs prev col (brow M i col)
    (by rw [hA.needs_len, hA.prev_len]; exact Nat.le_refl _)
    (fun j hj => by
      have hj' : j < i := by rwa [hA.needs_len] at hj
      exact prod_le_need hA hcol j hj')
  have hA' := along_succ hA hcol ns hlen hget
  have hfuel' : calls i (col + 1) ≤ fuel := by
    have h := calls_col i col hcol
    omega
  have hadd : brow M i col * brow M i col +
      (if col == prev.length then brow M i col else 0) =
      brow M i col * brow M i col + if col == i then brow M i col else 0 := by
    rw [hA.prev_len]
  have hcap' : (if prev.length == 0 && !(col == 0) then brow M i col else cap) =
      (if i == 0 && !(col == 0) then brow M i col else cap) := by
    rw [hA.prev_len]
  have hrec := ih i (col + 1) prev (acc + brow M i col * p6 col) (remS - brow M i col)
    (remQ - (brow M i col * brow M i col + if col == i then brow M i col else 0))
    (if i == 0 && !(col == 0) then brow M i col else cap) ns hfuel' hA'
  have hmatch : (match subAll needs prev col (brow M i col) with
      | some ns => ns | none => []) = ns := by rw [hsub]
  rw [← hadd, ← hcap', ← hmatch] at hrec
  exact search_has_branch fuel prev col acc remS remQ cap 9 needs (brow M i col)
    (brow_lt M i col) hlt hopen hstep hrec

theorem allZero_of_getD (ns : List Nat) (h : ∀ j, j < ns.length → ns.getD j 0 = 0) :
    allZero ns = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
      have h0 : n = 0 := by
        have := h 0 (by simp)
        simpa [List.getD] using this
      rw [allZero, h0, beq_rfl, Bool.true_and]
      exact ih (fun j hj => by
        have := h (j + 1) (by simp [hj])
        simpa [List.getD] using this)

theorem encPrefix_nat (M : Z11OrbitMatrix) (i : Nat) (hi : i < 9) (n : Nat) :
    encPrefix (brow M i) n = encPrefix (natRow (fun t => M.B ⟨i, hi⟩ t)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [encPrefix, encPrefix, ih, natRow_brow]

theorem enc_finished (M : Z11OrbitMatrix) (i : Nat) (hi : i < 9) :
    encPrefix (brow M i) 9 = encRow (fun t => brow M i t.val) := by
  rw [encPrefix_nat M i hi 9, encPrefix_full]
  have hfun : (fun t => M.B ⟨i, hi⟩ t) = fun t => brow M i t.val := by
    funext t
    simp [brow, hi, t.isLt]
  rw [hfun]

theorem enc_digit (M : Z11OrbitMatrix) (row k : Nat) (hrow : row < 9) (hk : k < 9) :
    digit (encRow (fun t => brow M row t.val)) k = brow M row k :=
  digit_enc_at (fun t => brow M row t.val) (fun t => brow_lt_six M row t.val) k hk

theorem getD_append_lt (l : List Nat) (a j : Nat) (hj : j < l.length) :
    (l ++ [a]).getD j 0 = l.getD j 0 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
      cases j with
      | zero => simp [List.getD]
      | succ j =>
          simp [List.getD]
          exact ih j (by simp at hj; omega)

theorem getD_append_last (l : List Nat) (a : Nat) : (l ++ [a]).getD l.length 0 = a := by
  induction l with
  | nil => simp [List.getD]
  | cons x xs ih =>
      simp [List.getD, ih]

structure PrepAt (M : Z11OrbitMatrix) (r j : Nat) (prev : List Nat)
    (acc remS remQ : Nat) (needs : List Nat) : Prop where
  r_le : r ≤ 8
  j_le : j ≤ r
  prev_len : prev.length = r
  prev_row : ∀ t, t < r → prev.getD t 0 = encRow (fun u => brow M t u.val)
  acc_eq : acc = encPrefix (brow M r) j
  remS_eq : remS + sumTo (brow M r) j = 14
  remQ_eq : remQ + sqFrom (brow M r) r 0 j = 34
  needs_len : needs.length = j
  needs_eq : ∀ t, t < j →
    needs.getD t 0 + dotTo (brow M r) (brow M t) j + brow M r t = 22

theorem along_of_prep {M : Z11OrbitMatrix} {r : Nat} {prev : List Nat}
    {acc remS remQ : Nat} {needs : List Nat}
    (hP : PrepAt M r r prev acc remS remQ needs) :
    Along M r r prev acc remS remQ 5 needs := by
  refine ⟨hP.r_le, Nat.le_refl _, ?_, hP.prev_len, hP.prev_row, hP.acc_eq, hP.remS_eq,
    hP.remQ_eq, hP.needs_len, hP.needs_eq, ?_⟩
  · have h := hP.r_le
    omega
  · unfold capOf
    cases Nat.decEq r 0 with
    | isTrue h => simp [h]
    | isFalse h => simp [h]

theorem updateNeeds_subAll (needs prev : List Nat) (col v : Nat) :
    updateNeeds needs prev col v = subAll needs prev col v := by
  induction needs generalizing prev with
  | nil => rfl
  | cons n ns ih =>
      cases prev with
      | nil => rfl
      | cons p ps =>
          simp [updateNeeds, subAll, ih]

theorem prep_entry_le {M : Z11OrbitMatrix} {r j : Nat} {prev : List Nat}
    {acc remS remQ : Nat} {needs : List Nat}
    (hP : PrepAt M r j prev acc remS remQ needs) (hj : j < r) :
    brow M r j ≤ remS := by
  have hr : r < 9 := by have h := hP.r_le; omega
  have hsplit := sum_tail (brow M r) j (by omega)
  have h14 := sum_brow M ⟨r, hr⟩
  have hsum := hP.remS_eq
  rw [hsplit] at h14
  have hcomm : remS + sumTo (brow M r) j = sumTo (brow M r) j + remS := Nat.add_comm _ _
  have heq : sumTo (brow M r) j + remS =
      sumTo (brow M r) j + sumTo (fun k => brow M r (j + k)) (9 - j) := by
    rw [← hcomm, hsum, h14]
  have hrem : remS = sumTo (fun k => brow M r (j + k)) (9 - j) := Nat.add_left_cancel heq
  rw [hrem]
  have hlen : 9 - j = (8 - j) + 1 := by omega
  rw [hlen, sumTo_shift]
  rw [Nat.add_zero]
  omega

theorem prep_square_le {M : Z11OrbitMatrix} {r j : Nat} {prev : List Nat}
    {acc remS remQ : Nat} {needs : List Nat}
    (hP : PrepAt M r j prev acc remS remQ needs) (hj : j < r) :
    brow M r j * brow M r j ≤ remQ := by
  have hr : r < 9 := by have h := hP.r_le; omega
  have hsplit := sq_tail (brow M r) r j (by omega)
  have h34 := sq_brow M ⟨r, hr⟩
  have hsum := hP.remQ_eq
  rw [hsplit] at h34
  have hcomm : remQ + sqFrom (brow M r) r 0 j = sqFrom (brow M r) r 0 j + remQ :=
    Nat.add_comm _ _
  have heq : sqFrom (brow M r) r 0 j + remQ =
      sqFrom (brow M r) r 0 j + sqFrom (brow M r) r j (9 - j) := by
    rw [← hcomm, hsum, h34]
  have hrem : remQ = sqFrom (brow M r) r j (9 - j) := Nat.add_left_cancel heq
  rw [hrem]
  have hlen : 9 - j = (8 - j) + 1 := by omega
  rw [hlen, sqFrom_peel]
  have hne : j ≠ r := by omega
  simp [hne]

theorem prep_sub_le (M : Z11OrbitMatrix) (r j : Nat) (hr : r < 9) (hj : j < r) :
    brow M r j + dotTo (brow M r) (brow M j) j + brow M r j * brow M j j ≤ 22 := by
  have hj9 : j < 9 := by omega
  have hneF : (⟨r, hr⟩ : Fin 9) ≠ ⟨j, hj9⟩ := by
    intro heq
    exact (by omega : r ≠ j) (by simpa using congrArg Fin.val heq)
  have hdot := dot_brow M ⟨r, hr⟩ ⟨j, hj9⟩ hneF
  have hB : M.B ⟨r, hr⟩ ⟨j, hj9⟩ = brow M r j := (brow_eq M r j hr hj9).symm
  have hsplit := dot_tail (brow M r) (brow M j) j (by omega)
  rw [hsplit, hB] at hdot
  have hlen : 9 - j = (8 - j) + 1 := by omega
  rw [hlen, dotTo_shift] at hdot
  have h0 : j + 0 = j := Nat.add_zero j
  simp [h0] at hdot
  have hsym : brow M j j = brow M j j := rfl
  omega

theorem prep_digit {M : Z11OrbitMatrix} {r j : Nat} {prev : List Nat}
    {acc remS remQ : Nat} {needs : List Nat}
    (hP : PrepAt M r j prev acc remS remQ needs) (t k : Nat) (ht : t < r) (hk : k < 9) :
    digit (prev.getD t 0) k = brow M t k := by
  have ht9 : t < 9 := by have h := hP.r_le; omega
  rw [hP.prev_row t ht]
  exact enc_digit M t k ht9 hk

theorem prep_one {M : Z11OrbitMatrix} {r j : Nat} {prev : List Nat}
    {acc remS remQ : Nat} {needs : List Nat}
    (hP : PrepAt M r j prev acc remS remQ needs) (hj : j < r) :
    ∃ needs1 sub,
      updateNeeds needs prev j (brow M r j) = some needs1 ∧
      sub = brow M r j + dotTo (brow M r) (brow M j) j + brow M r j * brow M j j ∧
      sub ≤ 22 ∧
      PrepAt M r (j + 1) prev (acc + brow M r j * p6 j) (remS - brow M r j)
        (remQ - brow M r j * brow M r j) (needs1 ++ [22 - sub]) := by
  have hr : r < 9 := by have h := hP.r_le; omega
  have hj9 : j < 9 := by omega
  have hv : brow M r j = digit (prev.getD j 0) r := by
    rw [prep_digit hP j r hj (by omega), brow_symm M r j hr (by omega)]
  have hprod_le : ∀ t, t < needs.length →
      brow M r j * digit (prev.getD t 0) j ≤ needs.getD t 0 := by
    intro t ht
    have htj : t < j := by rwa [hP.needs_len] at ht
    have hdigit := prep_digit hP t j (by omega) hj9
    have hneed := hP.needs_eq t htj
    rw [hdigit]
    have hdot := dot_brow M ⟨r, hr⟩ ⟨t, by omega⟩ (by
      intro heq
      exact (by omega : r ≠ t) (by simpa using congrArg Fin.val heq))
    have hB : M.B ⟨r, hr⟩ ⟨t, by omega⟩ = brow M r t :=
      (brow_eq M r t hr (by omega)).symm
    have hsplit := dot_tail (brow M r) (brow M t) j (by omega)
    rw [hsplit, hB] at hdot
    have hlen : 9 - j = (8 - j) + 1 := by omega
    rw [hlen, dotTo_shift, Nat.add_zero] at hdot
    have hold := hneed
    omega
  obtain ⟨needs1, hsubA, hlen1, hget1⟩ := subAll_spec needs prev j (brow M r j)
    (by rw [hP.needs_len, hP.prev_len]; exact Nat.le_of_lt hj) hprod_le
  have hupd : updateNeeds needs prev j (brow M r j) = some needs1 := by
    rw [updateNeeds_subAll, hsubA]
  let sub := brow M r j + dotTo (brow M r) (brow M j) j + brow M r j * brow M j j
  have hsuble : sub ≤ 22 := prep_sub_le M r j hr hj
  have hvle := prep_entry_le hP hj
  have hv2 := prep_square_le hP hj
  refine ⟨needs1, sub, hupd, rfl, hsuble, ?_⟩
  refine ⟨hP.r_le, ?_, hP.prev_len, hP.prev_row, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [hP.acc_eq, encPrefix]
  · rw [sumTo, Nat.add_comm (sumTo (brow M r) j) (brow M r j), ← Nat.add_assoc,
      Nat.sub_add_cancel hvle]
    exact hP.remS_eq
  · rw [sqFrom]
    simp only [Nat.zero_add]
    have hne : ¬ j = r := by omega
    rw [if_neg hne, Nat.add_zero, Nat.add_comm (sqFrom (brow M r) r 0 j),
      ← Nat.add_assoc, Nat.sub_add_cancel hv2]
    exact hP.remQ_eq
  · simp [hlen1, hP.needs_len]
  · intro t ht
    have hlenj : needs1.length = j := by rw [hlen1, hP.needs_len]
    cases Nat.decLt t j with
    | isTrue htj =>
        have hgetD : (needs1 ++ [22 - sub]).getD t 0 = needs1.getD t 0 :=
          getD_append_lt needs1 (22 - sub) t (by rw [hlenj]; exact htj)
        have hold := hP.needs_eq t htj
        have hns := hget1 t (by rw [hlen1, hP.needs_len]; exact htj)
        have hdigit := prep_digit hP t j (by omega) hj9
        rw [hgetD, hns, hdigit, dotTo]
        have hback : needs.getD t 0 - brow M r j * brow M t j + brow M r j * brow M t j =
            needs.getD t 0 := by
          apply Nat.sub_add_cancel
          have hprod := hprod_le t (by rw [hP.needs_len]; exact htj)
          rw [hdigit] at hprod
          exact hprod
        omega
    | isFalse hge =>
        have heqt : t = j := by omega
        rw [heqt]
        have hlast : (needs1 ++ [22 - sub]).getD needs1.length 0 = 22 - sub :=
          getD_append_last needs1 (22 - sub)
        rw [hlenj] at hlast
        rw [hlast, dotTo]
        have hdotj : dotTo (brow M r) (brow M j) j + brow M r j * brow M j j + brow M r j = sub := by
          simp [sub, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
        have hcancel : 22 - sub + sub = 22 := Nat.sub_add_cancel hsuble
        omega

theorem prep_fuel_step (r j fuel : Nat) (hj : j < r) (hfuel : r - j + 1 ≤ fuel + 1) :
    r - (j + 1) + 1 ≤ fuel := by
  omega

theorem prep_fuel_pos (r j : Nat) : ¬ r - j + 1 ≤ 0 :=
  fun h => Nat.not_succ_le_zero 0 (Nat.le_trans (Nat.le_add_left 1 (r - j)) h)

theorem getOpt_getD (l : List Nat) (j : Nat) (hj : j < l.length) :
    l[j]? = some (l.getD j 0) := by
  rw [List.getElem?_eq_getElem hj]
  simp [List.getD, hj]

theorem prep_hcode {M : Z11OrbitMatrix} {r j : Nat} {prev : List Nat}
    {acc remS remQ : Nat} {needs : List Nat}
    (hP : PrepAt M r j prev acc remS remQ needs) (hj : j < r) (sub : Nat)
    (hsub : sub = brow M r j + dotTo (brow M r) (brow M j) j + brow M r j * brow M j j) :
    brow M r j + dotBelow acc (prev.getD j 0) j + brow M r j * digit (prev.getD j 0) j = sub := by
  have hr9 : r < 9 := Nat.lt_of_le_of_lt hP.r_le (by decide : (8 : Nat) < 9)
  have hj9 : j < 9 := Nat.lt_trans hj hr9
  have hdot : dotBelow acc (prev.getD j 0) j = dotTo (brow M r) (brow M j) j := by
    rw [hP.acc_eq]
    exact dotBelow_eq (encPrefix (brow M r) j) (prev.getD j 0) (brow M r) (brow M j) j
      (fun k hk => encPrefix_digit (brow M r) (fun t ht => brow_lt_six M r t) j k
        (Nat.le_of_lt hj9) hk)
      (fun k hk => prep_digit hP j k hj (Nat.lt_of_lt_of_le hk (Nat.le_of_lt hj9)))
  have hdj : digit (prev.getD j 0) j = brow M j j := prep_digit hP j j hj hj9
  rw [hdot, hdj, hsub]

theorem prepGo_unfold {M : Z11OrbitMatrix} {r j : Nat} {prev : List Nat}
    {acc remS remQ : Nat} {needs : List Nat} (fuel : Nat)
    (hP : PrepAt M r j prev acc remS remQ needs) (hj : j < r) :
    ∃ needs1 sub,
      updateNeeds needs prev j (brow M r j) = some needs1 ∧
      sub = brow M r j + dotTo (brow M r) (brow M j) j + brow M r j * brow M j j ∧
      prepGo (fuel + 1) prev r j acc remS remQ needs =
        prepGo fuel prev r (j + 1) (acc + brow M r j * p6 j) (remS - brow M r j)
          (remQ - brow M r j * brow M r j) (needs1 ++ [22 - sub]) ∧
      PrepAt M r (j + 1) prev (acc + brow M r j * p6 j) (remS - brow M r j)
        (remQ - brow M r j * brow M r j) (needs1 ++ [22 - sub]) := by
  obtain ⟨needs1, sub, hupd, hsub, hsuble, hP'⟩ := prep_one hP hj
  have hr9 : r < 9 := Nat.lt_of_le_of_lt hP.r_le (by decide : (8 : Nat) < 9)
  have hj9 : j < 9 := Nat.lt_trans hj hr9
  have hcode := prep_hcode hP hj sub hsub
  refine ⟨needs1, sub, hupd, hsub, ?_, hP'⟩
  rw [prepGo, if_neg (Nat.not_le_of_lt hj)]
  have hv : digit (prev.getD j 0) r = brow M r j := by
    rw [prep_digit hP j r hj hr9]
    exact brow_symm M j r hj9 hr9
  have hjl : j < prev.length := by
    rw [hP.prev_len]
    exact hj
  simp only [getOpt_getD prev j hjl]
  rw [hv, hupd, hcode, ble_of_le hsuble]
  rfl

theorem prepGo_complete {M : Z11OrbitMatrix} {r j : Nat} {prev : List Nat}
    {acc remS remQ : Nat} {needs : List Nat}
    (hP : PrepAt M r j prev acc remS remQ needs) (hfuel : r - j + 1 ≤ fuel) :
    ∃ acc' remS' remQ' needs',
      prepGo fuel prev r j acc remS remQ needs = some (acc', remS', remQ', needs') ∧
      PrepAt M r r prev acc' remS' remQ' needs' := by
  induction fuel generalizing j acc remS remQ needs with
  | zero =>
      exact absurd hfuel (prep_fuel_pos r j)
  | succ fuel ih =>
      cases Nat.decLe r j with
      | isTrue hdone =>
          have heq : j = r := Nat.le_antisymm hP.j_le hdone
          cases heq
          rw [prepGo, if_pos (Nat.le_refl r)]
          exact ⟨acc, remS, remQ, needs, rfl, hP⟩
      | isFalse hlt =>
          have hj : j < r := Nat.lt_of_not_le hlt
          obtain ⟨_, _, -, -, hgo, hP'⟩ := prepGo_unfold fuel hP hj
          rw [hgo]
          exact ih hP' (prep_fuel_step r j fuel hj hfuel)

theorem prep_start {M : Z11OrbitMatrix} {i col : Nat} {prev : List Nat}
    {acc remS remQ cap : Nat} {needs : List Nat}
    (hA : Along M i col prev acc remS remQ cap needs) (hcol : col = 9) (hi : i < 8) :
    PrepAt M (i + 1) 0 (prev ++ [acc]) 0 14 34 [] := by
  have hi9 : i < 9 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · omega
  · omega
  · simp [List.length_append, hA.prev_len]
  · intro t ht
    have hlen : prev.length = i := hA.prev_len
    cases Nat.decLt t i with
    | isTrue hti =>
        rw [getD_append_lt prev acc t (by rw [hlen]; exact hti), hA.prev_row t hti]
    | isFalse hge =>
        have ht' : t = i := by omega
        have hget : (prev ++ [acc]).getD i 0 = acc := by
          rw [← hlen]
          exact getD_append_last prev acc
        rw [ht', hget, hA.acc_eq, hcol]
        exact enc_finished M i hi9
  · simp [encPrefix]
  · simp [sumTo]
  · simp [sqFrom]
  · intro t ht
    omega

theorem search_at_end (M : Z11OrbitMatrix) (fuel : Nat)
    (ih : ∀ i col prev acc remS remQ cap needs,
      calls i col ≤ fuel → Along M i col prev acc remS remQ cap needs →
      search fuel prev col acc remS remQ cap 9 needs ≠ [])
    (i col : Nat) (prev : List Nat) (acc remS remQ cap : Nat) (needs : List Nat)
    (hfuel : calls i col ≤ Nat.succ fuel)
    (hA : Along M i col prev acc remS remQ cap needs) (hdone : 9 ≤ col) :
    search (Nat.succ fuel) prev col acc remS remQ cap 9 needs ≠ [] := by
  have hcol : col = 9 := Nat.le_antisymm hA.col_hi hdone
  have hremS : remS = 0 := by
    have h := along_remS hA
    rw [hcol, Nat.sub_self] at h
    exact h
  have hremQ : remQ = 0 := by
    have h := along_sq hA
    rw [hcol, Nat.sub_self] at h
    exact h
  have hzero : allZero needs = true := by
    apply allZero_of_getD
    intro j hj
    have hj' : j < i := by rw [hA.needs_len] at hj; exact hj
    have h := along_need hA j hj'
    rw [hcol, Nat.sub_self] at h
    exact h
  rw [search.eq_2, if_pos hdone]
  have hcond : (remS == 0 && remQ == 0 && allZero needs) = true := by
    rw [hremS, hremQ, hzero, beq_rfl]
    rfl
  rw [hcond]
  conv => lhs; zeta
  cases Nat.decEq i 8 with
  | isTrue h8 =>
      have hlen : (prev ++ [acc]).length = 9 := by
        simp [List.length_append, hA.prev_len, h8]
      rw [hlen, beq_rfl]
      intro hnil
      cases hnil
  | isFalse hne =>
      have hi8 : i < 8 := Nat.lt_of_le_of_ne hA.i_le hne
      clear hne
      have hlen : (prev ++ [acc]).length = i + 1 := by
        simp [List.length_append, hA.prev_len]
      have hneq : i + 1 ≠ 9 :=
        Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.succ_le_of_lt hi8))
      rw [beq_ne (by rw [hlen]; exact hneq)]
      have hP := prep_start hA hcol hi8
      have hpf : (i + 1) - 0 + 1 ≤ 9 := by
        rw [Nat.sub_zero]
        exact Nat.succ_le_succ (Nat.succ_le_of_lt hi8)
      obtain ⟨acc', remS', remQ', needs', hgo, hPend⟩ :=
        prepGo_complete (fuel := 9) hP hpf
      have hprep : prep (prev ++ [acc]) =
          prepGo 9 (prev ++ [acc]) (i + 1) 0 0 14 34 [] := by
        simp [prep, hlen]
      rw [hprep, hgo, search_of_prep_some, hlen]
      have hfuel' : calls (i + 1) (i + 1) ≤ fuel := by
        have hrow := calls_row i hi8
        rw [hcol, hrow] at hfuel
        exact Nat.le_of_succ_le_succ hfuel
      exact ih (i + 1) (i + 1) (prev ++ [acc]) acc' remS' remQ' 5 needs' hfuel'
        (along_of_prep hPend)

theorem search_along (M : Z11OrbitMatrix) (hs : RowZeroSorted M) :
    ∀ fuel, (∀ i col prev acc remS remQ cap needs,
      calls i col ≤ fuel →
      Along M i col prev acc remS remQ cap needs →
      search fuel prev col acc remS remQ cap 9 needs ≠ []) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i col prev acc remS remQ cap needs hfuel _hA
      have hpos := calls_pos i col
      omega
  | succ fuel ih =>
      intro i col prev acc remS remQ cap needs hfuel hA
      cases Nat.decLe 9 col with
      | isTrue hdone =>
          exact search_at_end M fuel ih i col prev acc remS remQ cap needs hfuel hA hdone
      | isFalse hlt =>
          exact search_before_end M hs fuel ih i col prev acc remS remQ cap needs hfuel hA hlt

theorem search_hits (M : Z11OrbitMatrix) (hs : RowZeroSorted M) :
    search 200 [] 0 0 14 34 5 9 [] ≠ [] :=
  search_along M hs 200 0 0 [] 0 14 34 5 [] calls_root (root_along M)

#print axioms search_hits
#print axioms search_along
#print axioms search_before_end
#print axioms search_at_end
#print axioms step_accepts
#print axioms rowOpen_along
#print axioms prep_fuel_step
#print axioms getOpt_getD
#print axioms prep_hcode
#print axioms prepGo_unfold
#print axioms prepGo_complete
#print axioms along_sq
#print axioms along_need

end Z11Kernel
end Matrix99
