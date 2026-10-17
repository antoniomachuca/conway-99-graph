/-
  Conway/Z3Fixed3Cases.lean

  Case split of the fixed-3 orbit matrix in normal form (`NormalC`) by the
  structure of its first 15 orbits: the fixed points 0, 1, 2 and the three
  neighbour blocks 3..6, 7..10, 11..14.

  * `T pi m1 m2 i j` (i, j < 15): the table of the 15 x 15 block determined
    by the matching `m1` of block 7..10, the matching `m2` of block 11..14
    (matching `m` pairs t with t xor (m + 1)) and the permutation `pi` between
    them (orbit 7 + t is adjacent to orbit 11 + pi t).
  * `block15`: for `NormalC M`, `M.B i j = T (piOf M) (m1Of M) (m2Of M) i j`
    for all i, j < 15, where the configuration is read off from `M`.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.Z3Fixed3CNFNF

namespace Matrix99
open ConwayOrbit

namespace Z3Fixed3OrbitMatrix
namespace Cases

/-! ## The table -/

def blkN (i : Nat) : Nat := (i - 3) / 4
def posN (i : Nat) : Nat := (i - 3) % 4
/-- Partner of `t` in the matching `m` of four points: t xor (m + 1). -/
def mt (m t : Nat) : Nat := Nat.xor t (m + 1)
def mOf (m1 m2 b : Nat) : Nat := if b = 1 then m1 else if b = 2 then m2 else 0

def T (pi : List Nat) (m1 m2 i j : Nat) : Nat :=
  if i < 3 then (if j < 3 then (if i = j then 0 else 1) else (if blkN j = i then 3 else 0))
  else if j < 3 then (if blkN i = j then 1 else 0)
  else if blkN i = blkN j then (if posN j = mt (mOf m1 m2 (blkN i)) (posN i) then 1 else 0)
  else if blkN i = 0 ∨ blkN j = 0 then (if posN i = posN j then 1 else 0)
  else if blkN i = 1 then (if pi.getD (posN i) 0 = posN j then 1 else 0)
  else (if pi.getD (posN j) 0 = posN i then 1 else 0)

/-! ## Reading off the configuration -/

/-- Position of the 1 among four values. -/
def idx4 (a b c _d : Nat) : Nat := if a = 1 then 0 else if b = 1 then 1 else if c = 1 then 2 else 3

theorem idx4_cases (a b c d : Nat) (h : a + b + c + d = 1) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ idx4 a b c d = 0) ∨
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ idx4 a b c d = 1) ∨
    (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0 ∧ idx4 a b c d = 2) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 ∧ idx4 a b c d = 3) := by
  unfold idx4
  if ha : a = 1 then
    rw [if_pos ha]; exact Or.inl ⟨ha, by omega, by omega, by omega, rfl⟩
  else if hb : b = 1 then
    rw [if_neg ha, if_pos hb]; exact Or.inr (Or.inl ⟨by omega, hb, by omega, by omega, rfl⟩)
  else if hc : c = 1 then
    rw [if_neg ha, if_neg hb, if_pos hc]
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hc, by omega, rfl⟩))
  else
    rw [if_neg ha, if_neg hb, if_neg hc]
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, rfl⟩))

def piOf (M : Z3Fixed3OrbitMatrix) : List Nat :=
  [idx4 (M.B 7 11) (M.B 7 12) (M.B 7 13) (M.B 7 14),
   idx4 (M.B 8 11) (M.B 8 12) (M.B 8 13) (M.B 8 14),
   idx4 (M.B 9 11) (M.B 9 12) (M.B 9 13) (M.B 9 14),
   idx4 (M.B 10 11) (M.B 10 12) (M.B 10 13) (M.B 10 14)]

def m1Of (M : Z3Fixed3OrbitMatrix) : Nat :=
  if M.B 7 8 = 1 then 0 else if M.B 7 9 = 1 then 1 else 2

def m2Of (M : Z3Fixed3OrbitMatrix) : Nat :=
  if M.B 11 12 = 1 then 0 else if M.B 11 13 = 1 then 1 else 2

#print axioms idx4_cases
/-! ## The table, region by region -/

section Tlemmas
variable (pi : List Nat) (m1 m2 i j : Nat)

theorem T_ff (hi : i < 3) (hj : j < 3) : T pi m1 m2 i j = if i = j then 0 else 1 := by
  unfold T; rw [if_pos hi, if_pos hj]

theorem T_fn (hi : i < 3) (hj : ¬ j < 3) : T pi m1 m2 i j = if blkN j = i then 3 else 0 := by
  unfold T; rw [if_pos hi, if_neg hj]

theorem T_nf (hi : ¬ i < 3) (hj : j < 3) : T pi m1 m2 i j = if blkN i = j then 1 else 0 := by
  unfold T; rw [if_neg hi, if_pos hj]

theorem T_same (hi : ¬ i < 3) (hj : ¬ j < 3) (h : blkN i = blkN j) :
    T pi m1 m2 i j = if posN j = mt (mOf m1 m2 (blkN i)) (posN i) then 1 else 0 := by
  unfold T; rw [if_neg hi, if_neg hj, if_pos h]

theorem T_zero (hi : ¬ i < 3) (hj : ¬ j < 3) (h : blkN i ≠ blkN j) (h0 : blkN i = 0 ∨ blkN j = 0) :
    T pi m1 m2 i j = if posN i = posN j then 1 else 0 := by
  unfold T; rw [if_neg hi, if_neg hj, if_neg h, if_pos h0]

theorem T_12 (hi : ¬ i < 3) (hj : ¬ j < 3) (h1 : blkN i = 1) (h2 : blkN j = 2) :
    T pi m1 m2 i j = if pi.getD (posN i) 0 = posN j then 1 else 0 := by
  unfold T
  rw [if_neg hi, if_neg hj, if_neg (by omega), if_neg (fun h => by omega), if_pos h1]

theorem T_21 (hi : ¬ i < 3) (hj : ¬ j < 3) (h1 : blkN i = 2) (h2 : blkN j = 1) :
    T pi m1 m2 i j = if pi.getD (posN j) 0 = posN i then 1 else 0 := by
  unfold T
  rw [if_neg hi, if_neg hj, if_neg (by omega), if_neg (fun h => by omega), if_neg (by omega)]

end Tlemmas

theorem bpos_eq_blkN (k : Fin 35) (h3 : 3 ≤ k.val) (h15 : k.val < 15) : bpos k = blkN k.val := by
  unfold bpos blkN
  if e1 : k.val < 7 then rw [if_pos e1]; omega
  else if e2 : k.val < 11 then rw [if_neg e1, if_pos e2]; omega
  else rw [if_neg e1, if_neg e2, if_pos h15]; omega

/-! ## Facts about a matrix in normal form -/

theorem fin7 (i : Fin 35) (h1 : 7 ≤ i.val) (h2 : i.val < 11) : i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by
  have : i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
  rcases this with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

theorem fin11 (i : Fin 35) (h1 : 11 ≤ i.val) (h2 : i.val < 15) :
    i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by
  have : i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 := by omega
  rcases this with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

section facts
variable (M : Z3Fixed3OrbitMatrix) (hN : NormalC M)
include hN

/-- Row `j` (a neighbour orbit) meets the neighbour block `b` exactly once. -/
theorem rowN (j : Fin 35) (hj : 3 ≤ j.val) (hj15 : j.val < 15) (b : Fin 35) (hb : b.val < 3)
    (p0 p1 p2 p3 : Fin 35) (h0 : p0.val = 3 + 4 * b.val) (h1 : p1.val = 4 + 4 * b.val)
    (h2 : p2.val = 5 + 4 * b.val) (h3 : p3.val = 6 + 4 * b.val) :
    M.B j p0 + M.B j p1 + M.B j p2 + M.B j p3 = 1 := by
  have hr := rowBlock M hN.1.1 hj hb p0 p1 p2 p3 h0 h1 h2 h3
  have hbp : bpos j < 3 := by
    unfold bpos
    if e1 : j.val < 7 then rw [if_pos e1]; decide
    else if e2 : j.val < 11 then rw [if_neg e1, if_pos e2]; decide
    else rw [if_neg e1, if_neg e2, if_pos hj15]; decide
  rw [if_pos hbp] at hr
  omega

theorem diagN (j : Fin 35) (hj : 3 ≤ j.val) (hj15 : j.val < 15) : M.B j j = 0 := by
  have hbp : bpos j < 3 := by
    unfold bpos
    if e1 : j.val < 7 then rw [if_pos e1]; decide
    else if e2 : j.val < 11 then rw [if_neg e1, if_pos e2]; decide
    else rw [if_neg e1, if_neg e2, if_pos hj15]; decide
  have hb : (⟨bpos j, by omega⟩ : Fin 35).val < 3 := hbp
  apply nbr_diag_zero M (a := ⟨bpos j, by omega⟩) hb (by omega)
  rw [fixedB_bn M hN.1.1 hj hb, if_pos rfl]

/-- The matching inside block 7..10. -/
theorem blk1 (i j : Fin 35) (hi : 7 ≤ i.val) (hi2 : i.val < 11) (hj : 7 ≤ j.val) (hj2 : j.val < 11) :
    M.B i j = if posN j.val = mt (m1Of M) (posN i.val) then 1 else 0 := by
  have r7 := rowN M hN 7 (by decide) (by decide) 1 (by decide) 7 8 9 10
    (by decide) (by decide) (by decide) (by decide)
  have r8 := rowN M hN 8 (by decide) (by decide) 1 (by decide) 7 8 9 10
    (by decide) (by decide) (by decide) (by decide)
  have r9 := rowN M hN 9 (by decide) (by decide) 1 (by decide) 7 8 9 10
    (by decide) (by decide) (by decide) (by decide)
  have r10 := rowN M hN 10 (by decide) (by decide) 1 (by decide) 7 8 9 10
    (by decide) (by decide) (by decide) (by decide)
  have d7 := diagN M hN 7 (by decide) (by decide)
  have d8 := diagN M hN 8 (by decide) (by decide)
  have d9 := diagN M hN 9 (by decide) (by decide)
  have d10 := diagN M hN 10 (by decide) (by decide)
  have s78 := sym3 M (j := 7) (k := 8) (by decide) (by decide)
  have s79 := sym3 M (j := 7) (k := 9) (by decide) (by decide)
  have s710 := sym3 M (j := 7) (k := 10) (by decide) (by decide)
  have s89 := sym3 M (j := 8) (k := 9) (by decide) (by decide)
  have s810 := sym3 M (j := 8) (k := 10) (by decide) (by decide)
  have s910 := sym3 M (j := 9) (k := 10) (by decide) (by decide)
  have hm : (M.B 7 8 = 1 ∧ m1Of M = 0) ∨ (M.B 7 9 = 1 ∧ m1Of M = 1) ∨
      (M.B 7 10 = 1 ∧ m1Of M = 2) := by
    unfold m1Of
    if h8 : M.B 7 8 = 1 then exact Or.inl ⟨h8, by rw [if_pos h8]⟩
    else if h9 : M.B 7 9 = 1 then exact Or.inr (Or.inl ⟨h9, by rw [if_neg h8, if_pos h9]⟩)
    else exact Or.inr (Or.inr ⟨by omega, by rw [if_neg h8, if_neg h9]⟩)
  rcases hm with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;>
    rcases fin7 i hi hi2 with rfl | rfl | rfl | rfl <;>
    rcases fin7 j hj hj2 with rfl | rfl | rfl | rfl <;>
    first
    | (rw [if_pos (by decide)]; omega)
    | (rw [if_neg (by decide)]; omega)

/-- The matching inside block 11..14. -/
theorem blk2 (i j : Fin 35) (hi : 11 ≤ i.val) (hi2 : i.val < 15) (hj : 11 ≤ j.val)
    (hj2 : j.val < 15) :
    M.B i j = if posN j.val = mt (m2Of M) (posN i.val) then 1 else 0 := by
  have r11 := rowN M hN 11 (by decide) (by decide) 2 (by decide) 11 12 13 14
    (by decide) (by decide) (by decide) (by decide)
  have r12 := rowN M hN 12 (by decide) (by decide) 2 (by decide) 11 12 13 14
    (by decide) (by decide) (by decide) (by decide)
  have r13 := rowN M hN 13 (by decide) (by decide) 2 (by decide) 11 12 13 14
    (by decide) (by decide) (by decide) (by decide)
  have r14 := rowN M hN 14 (by decide) (by decide) 2 (by decide) 11 12 13 14
    (by decide) (by decide) (by decide) (by decide)
  have d11 := diagN M hN 11 (by decide) (by decide)
  have d12 := diagN M hN 12 (by decide) (by decide)
  have d13 := diagN M hN 13 (by decide) (by decide)
  have d14 := diagN M hN 14 (by decide) (by decide)
  have s1 := sym3 M (j := 11) (k := 12) (by decide) (by decide)
  have s2 := sym3 M (j := 11) (k := 13) (by decide) (by decide)
  have s3 := sym3 M (j := 11) (k := 14) (by decide) (by decide)
  have s4 := sym3 M (j := 12) (k := 13) (by decide) (by decide)
  have s5 := sym3 M (j := 12) (k := 14) (by decide) (by decide)
  have s6 := sym3 M (j := 13) (k := 14) (by decide) (by decide)
  have hm : (M.B 11 12 = 1 ∧ m2Of M = 0) ∨ (M.B 11 13 = 1 ∧ m2Of M = 1) ∨
      (M.B 11 14 = 1 ∧ m2Of M = 2) := by
    unfold m2Of
    if h8 : M.B 11 12 = 1 then exact Or.inl ⟨h8, by rw [if_pos h8]⟩
    else if h9 : M.B 11 13 = 1 then exact Or.inr (Or.inl ⟨h9, by rw [if_neg h8, if_pos h9]⟩)
    else exact Or.inr (Or.inr ⟨by omega, by rw [if_neg h8, if_neg h9]⟩)
  rcases hm with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;>
    rcases fin11 i hi hi2 with rfl | rfl | rfl | rfl <;>
    rcases fin11 j hj hj2 with rfl | rfl | rfl | rfl <;>
    first
    | (rw [if_pos (by decide)]; omega)
    | (rw [if_neg (by decide)]; omega)

/-- Row `r` of block 7..10 against block 11..14. -/
theorem blk12_row (r : Fin 35) (hr : 7 ≤ r.val) (hr2 : r.val < 11)
    (e : (piOf M).getD (posN r.val) 0 = idx4 (M.B r 11) (M.B r 12) (M.B r 13) (M.B r 14))
    (j : Fin 35) (hj : 11 ≤ j.val) (hj2 : j.val < 15) :
    M.B r j = if (piOf M).getD (posN r.val) 0 = posN j.val then 1 else 0 := by
  have rs := rowN M hN r (by omega) (by omega) 2 (by decide) 11 12 13 14
    (by decide) (by decide) (by decide) (by decide)
  rw [e]
  rcases idx4_cases _ _ _ _ rs with ⟨a1, a2, a3, a4, hx⟩ | ⟨a1, a2, a3, a4, hx⟩ |
      ⟨a1, a2, a3, a4, hx⟩ | ⟨a1, a2, a3, a4, hx⟩ <;> rw [hx] <;>
    rcases fin11 j hj hj2 with rfl | rfl | rfl | rfl <;>
    first
    | (rw [if_pos (by decide)]; omega)
    | (rw [if_neg (by decide)]; omega)

theorem blk12 (i j : Fin 35) (hi : 7 ≤ i.val) (hi2 : i.val < 11) (hj : 11 ≤ j.val)
    (hj2 : j.val < 15) :
    M.B i j = if (piOf M).getD (posN i.val) 0 = posN j.val then 1 else 0 := by
  rcases fin7 i hi hi2 with rfl | rfl | rfl | rfl
  · exact blk12_row M hN 7 (by decide) (by decide) rfl j hj hj2
  · exact blk12_row M hN 8 (by decide) (by decide) rfl j hj hj2
  · exact blk12_row M hN 9 (by decide) (by decide) rfl j hj hj2
  · exact blk12_row M hN 10 (by decide) (by decide) rfl j hj hj2

end facts

/-- The 15 x 15 block of a normal-form matrix is the table of its configuration. -/
theorem block15 (M : Z3Fixed3OrbitMatrix) (hN : NormalC M) (i j : Fin 35) (hi : i.val < 15)
    (hj : j.val < 15) : M.B i j = T (piOf M) (m1Of M) (m2Of M) i.val j.val := by
  have hBN := hN.1.1
  if hi3 : i.val < 3 then
    if hj3 : j.val < 3 then
      rw [T_ff _ _ _ _ _ hi3 hj3]
      if e : i.val = j.val then
        rw [if_pos e, show i = j from Fin.ext e]
        exact M.diag_fixed j hj3
      else
        rw [if_neg e]
        exact fixed_adj M hi3 hj3 (fun h => e (congrArg Fin.val h))
    else
      rw [T_fn _ _ _ _ _ hi3 hj3, fixedB_bn M hBN (by omega) hi3,
        bpos_eq_blkN j (by omega) hj]
  else if hj3 : j.val < 3 then
    rw [T_nf _ _ _ _ _ hi3 hj3, fixed_col_eq M hj3 hi3, adj3_bn M hBN (by omega) hj3,
      bpos_eq_blkN i (by omega) hi]
  else
    have bi : blkN i.val = 0 ∨ blkN i.val = 1 ∨ blkN i.val = 2 := by unfold blkN; omega
    have bj : blkN j.val = 0 ∨ blkN j.val = 1 ∨ blkN j.val = 2 := by unfold blkN; omega
    have r0 : ∀ k : Fin 35, ¬ k.val < 3 → k.val < 15 → blkN k.val = 0 → k.val < 7 :=
      fun k _ _ h => by unfold blkN at h; omega
    have r1 : ∀ k : Fin 35, ¬ k.val < 3 → k.val < 15 → blkN k.val = 1 → 7 ≤ k.val ∧ k.val < 11 :=
      fun k _ _ h => by unfold blkN at h; exact ⟨by omega, by omega⟩
    have r2 : ∀ k : Fin 35, ¬ k.val < 3 → k.val < 15 → blkN k.val = 2 → 11 ≤ k.val :=
      fun k _ _ h => by unfold blkN at h; omega
    rcases bi with bi | bi | bi <;> rcases bj with bj | bj | bj
    · -- first block / first block
      rw [T_same _ _ _ _ _ hi3 hj3 (bi.trans bj.symm),
        nf_first M hN i j (by omega) (r0 i hi3 hi bi) (by omega) (r0 j hj3 hj bj)]
      have ri := r0 i hi3 hi bi
      have rj := r0 j hj3 hj bj
      rw [bi, show mOf (m1Of M) (m2Of M) 0 = 0 from rfl]
      rcases fin_cases4 i (by omega) ri with rfl | rfl | rfl | rfl <;>
        rcases fin_cases4 j (by omega) rj with rfl | rfl | rfl | rfl <;> decide
    · rw [T_zero _ _ _ _ _ hi3 hj3 (by omega) (Or.inl bi),
        nf_cross M hN i j (by omega) (r0 i hi3 hi bi) (r1 j hj3 hj bj).1 hj]
      if e : posN i.val = posN j.val then
        rw [if_pos e]; unfold posN at e
        have := r1 j hj3 hj bj
        have := r0 i hi3 hi bi
        rw [if_pos (Or.inl (by omega))]
      else
        rw [if_neg e]; unfold posN at e
        have := r1 j hj3 hj bj
        have := r0 i hi3 hi bi
        have n1 : j.val ≠ i.val + 4 := fun h => e (by omega)
        have n2 : j.val ≠ i.val + 8 := fun h => by omega
        rw [if_neg (fun h => h.elim n1 n2)]
    · rw [T_zero _ _ _ _ _ hi3 hj3 (by omega) (Or.inl bi),
        nf_cross M hN i j (by omega) (r0 i hi3 hi bi) (by have := r2 j hj3 hj bj; omega) hj]
      if e : posN i.val = posN j.val then
        rw [if_pos e]; unfold posN at e
        have := r2 j hj3 hj bj
        have := r0 i hi3 hi bi
        rw [if_pos (Or.inr (by omega))]
      else
        rw [if_neg e]; unfold posN at e
        have := r2 j hj3 hj bj
        have := r0 i hi3 hi bi
        have n1 : j.val ≠ i.val + 4 := fun h => by omega
        have n2 : j.val ≠ i.val + 8 := fun h => e (by omega)
        rw [if_neg (fun h => h.elim n1 n2)]
    · rw [T_zero _ _ _ _ _ hi3 hj3 (by omega) (Or.inr bj), sym3 M (j := j) (k := i) hj3 hi3,
        nf_cross M hN j i (by omega) (r0 j hj3 hj bj) (r1 i hi3 hi bi).1 hi]
      if e : posN i.val = posN j.val then
        rw [if_pos e]; unfold posN at e
        have := r1 i hi3 hi bi
        have := r0 j hj3 hj bj
        rw [if_pos (Or.inl (by omega))]
      else
        rw [if_neg e]; unfold posN at e
        have := r1 i hi3 hi bi
        have := r0 j hj3 hj bj
        have n1 : i.val ≠ j.val + 4 := fun h => e (by omega)
        have n2 : i.val ≠ j.val + 8 := fun h => by omega
        rw [if_neg (fun h => h.elim n1 n2)]
    · have ri := r1 i hi3 hi bi
      have rj := r1 j hj3 hj bj
      rw [T_same _ _ _ _ _ hi3 hj3 (bi.trans bj.symm), blk1 M hN i j ri.1 ri.2 rj.1 rj.2, bi]
      rfl
    · have ri := r1 i hi3 hi bi
      rw [T_12 _ _ _ _ _ hi3 hj3 bi bj, blk12 M hN i j ri.1 ri.2 (r2 j hj3 hj bj) hj]
    · rw [T_zero _ _ _ _ _ hi3 hj3 (by omega) (Or.inr bj), sym3 M (j := j) (k := i) hj3 hi3,
        nf_cross M hN j i (by omega) (r0 j hj3 hj bj) (by have := r2 i hi3 hi bi; omega) hi]
      if e : posN i.val = posN j.val then
        rw [if_pos e]; unfold posN at e
        have := r2 i hi3 hi bi
        have := r0 j hj3 hj bj
        rw [if_pos (Or.inr (by omega))]
      else
        rw [if_neg e]; unfold posN at e
        have := r2 i hi3 hi bi
        have := r0 j hj3 hj bj
        have n1 : i.val ≠ j.val + 4 := fun h => by omega
        have n2 : i.val ≠ j.val + 8 := fun h => e (by omega)
        rw [if_neg (fun h => h.elim n1 n2)]
    · have rj := r1 j hj3 hj bj
      rw [T_21 _ _ _ _ _ hi3 hj3 bi bj, sym3 M (j := j) (k := i) hj3 hi3,
        blk12 M hN j i rj.1 rj.2 (r2 i hi3 hi bi) hi]
    · rw [T_same _ _ _ _ _ hi3 hj3 (bi.trans bj.symm),
        blk2 M hN i j (r2 i hi3 hi bi) hi (r2 j hj3 hj bj) hj, bi]
      rfl

/-! ## The configuration is one of 216 -/

/-- The 24 permutations of {0, 1, 2, 3} in lexicographic order. -/
def perms4 : List (List Nat) := [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1], [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0], [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0], [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

theorem perm_mem : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    [a.val, b.val, c.val, d.val] ∈ perms4 := by decide

theorem idx4_le (a b c d : Nat) : idx4 a b c d < 4 := by
  unfold idx4
  if ha : a = 1 then rw [if_pos ha]; decide
  else if hb : b = 1 then rw [if_neg ha, if_pos hb]; decide
  else if hc : c = 1 then rw [if_neg ha, if_neg hb, if_pos hc]; decide
  else rw [if_neg ha, if_neg hb, if_neg hc]; decide

theorem m1Of_le (M : Z3Fixed3OrbitMatrix) : m1Of M < 3 := by
  unfold m1Of
  if h8 : M.B 7 8 = 1 then rw [if_pos h8]; decide
  else if h9 : M.B 7 9 = 1 then rw [if_neg h8, if_pos h9]; decide
  else rw [if_neg h8, if_neg h9]; decide

theorem m2Of_le (M : Z3Fixed3OrbitMatrix) : m2Of M < 3 := by
  unfold m2Of
  if h8 : M.B 11 12 = 1 then rw [if_pos h8]; decide
  else if h9 : M.B 11 13 = 1 then rw [if_neg h8, if_pos h9]; decide
  else rw [if_neg h8, if_neg h9]; decide

/-- Two rows of block 7..10 meet block 11..14 in different columns. -/
theorem idx4_ne (M : Z3Fixed3OrbitMatrix) (hN : NormalC M) (r s : Fin 35) (hr : 7 ≤ r.val)
    (hr2 : r.val < 11) (hs : 7 ≤ s.val) (hs2 : s.val < 11) (hrs : r ≠ s) :
    idx4 (M.B r 11) (M.B r 12) (M.B r 13) (M.B r 14) ≠
      idx4 (M.B s 11) (M.B s 12) (M.B s 13) (M.B s 14) := by
  have rr := rowN M hN r (by omega) (by omega) 2 (by decide) 11 12 13 14
    (by decide) (by decide) (by decide) (by decide)
  have rs := rowN M hN s (by omega) (by omega) 2 (by decide) 11 12 13 14
    (by decide) (by decide) (by decide) (by decide)
  -- column sums of block 7..10 against block 11..14
  have col : ∀ c : Fin 35, 11 ≤ c.val → c.val < 15 → M.B r c + M.B s c ≤ 1 := by
    intro c hc hc2
    have h := rowN M hN c (by omega) hc2 1 (by decide) 7 8 9 10
      (by decide) (by decide) (by decide) (by decide)
    have nc : ¬ c.val < 3 := by omega
    rw [sym3 M (j := 7) (k := c) (by decide) nc, sym3 M (j := 8) (k := c) (by decide) nc,
      sym3 M (j := 9) (k := c) (by decide) nc, sym3 M (j := 10) (k := c) (by decide) nc] at h
    rcases fin7 r hr hr2 with rfl | rfl | rfl | rfl <;>
      rcases fin7 s hs hs2 with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hrs | omega
  have c11 := col 11 (by decide) (by decide)
  have c12 := col 12 (by decide) (by decide)
  have c13 := col 13 (by decide) (by decide)
  have c14 := col 14 (by decide) (by decide)
  rcases idx4_cases _ _ _ _ rr with ⟨a1, a2, a3, a4, hx⟩ | ⟨a1, a2, a3, a4, hx⟩ |
      ⟨a1, a2, a3, a4, hx⟩ | ⟨a1, a2, a3, a4, hx⟩ <;>
    rcases idx4_cases _ _ _ _ rs with ⟨b1, b2, b3, b4, hy⟩ | ⟨b1, b2, b3, b4, hy⟩ |
      ⟨b1, b2, b3, b4, hy⟩ | ⟨b1, b2, b3, b4, hy⟩ <;>
    rw [hx, hy] <;> first | decide | omega

theorem piOf_mem (M : Z3Fixed3OrbitMatrix) (hN : NormalC M) : piOf M ∈ perms4 := by
  have n := fun (r s : Fin 35) hr hr2 hs hs2 hrs => idx4_ne M hN r s hr hr2 hs hs2 hrs
  have h := perm_mem ⟨_, idx4_le (M.B 7 11) (M.B 7 12) (M.B 7 13) (M.B 7 14)⟩
    ⟨_, idx4_le (M.B 8 11) (M.B 8 12) (M.B 8 13) (M.B 8 14)⟩
    ⟨_, idx4_le (M.B 9 11) (M.B 9 12) (M.B 9 13) (M.B 9 14)⟩
    ⟨_, idx4_le (M.B 10 11) (M.B 10 12) (M.B 10 13) (M.B 10 14)⟩
    (fun e => n 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (congrArg Fin.val e))
    (fun e => n 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (congrArg Fin.val e))
    (fun e => n 7 10 (by decide) (by decide) (by decide) (by decide) (by decide)
      (congrArg Fin.val e))
    (fun e => n 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (congrArg Fin.val e))
    (fun e => n 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)
      (congrArg Fin.val e))
    (fun e => n 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
      (congrArg Fin.val e))
  exact h


#print axioms blk1
#print axioms blk2
#print axioms blk12
#print axioms block15
#print axioms piOf_mem


end Cases
end Z3Fixed3OrbitMatrix
end Matrix99
