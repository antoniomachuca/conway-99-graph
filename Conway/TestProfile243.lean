namespace Conway99.Layer2

def bucketSum5 (d0 d1 d2 d3 d4 : Fin 3) : Nat :=
  d0.val + d1.val + d2.val + d3.val + d4.val

def zeroCount5 (d0 d1 d2 d3 d4 : Fin 3) : Nat :=
  (if d0.val == 0 then 1 else 0) +
  (if d1.val == 0 then 1 else 0) +
  (if d2.val == 0 then 1 else 0) +
  (if d3.val == 0 then 1 else 0) +
  (if d4.val == 0 then 1 else 0)

def twoCount5 (d0 d1 d2 d3 d4 : Fin 3) : Nat :=
  (if d0.val == 2 then 1 else 0) +
  (if d1.val == 2 then 1 else 0) +
  (if d2.val == 2 then 1 else 0) +
  (if d3.val == 2 then 1 else 0) +
  (if d4.val == 2 then 1 else 0)

def isBlocked (a b : Fin 3) : Nat :=
  if a.val == 0 || b.val == 0 then 1 else 0

def isForced (a b : Fin 3) : Nat :=
  if a.val == 2 && b.val == 2 then 1 else 0

def blockedPairs5 (d0 d1 d2 d3 d4 : Fin 3) : Nat :=
  isBlocked d0 d1 + isBlocked d0 d2 + isBlocked d0 d3 + isBlocked d0 d4 +
  isBlocked d1 d2 + isBlocked d1 d3 + isBlocked d1 d4 +
  isBlocked d2 d3 + isBlocked d2 d4 +
  isBlocked d3 d4

def forcedPairs5 (d0 d1 d2 d3 d4 : Fin 3) : Nat :=
  isForced d0 d1 + isForced d0 d2 + isForced d0 d3 + isForced d0 d4 +
  isForced d1 d2 + isForced d1 d3 + isForced d1 d4 +
  isForced d2 d3 + isForced d2 d4 +
  isForced d3 d4

theorem profile_243_check :
    ∀ (d0 d1 d2 d3 d4 : Fin 3),
      bucketSum5 d0 d1 d2 d3 d4 = 6 →
      twoCount5 d0 d1 d2 d3 d4 = zeroCount5 d0 d1 d2 d3 d4 + 1 ∧
      2 * forcedPairs5 d0 d1 d2 d3 d4 = zeroCount5 d0 d1 d2 d3 d4 * (zeroCount5 d0 d1 d2 d3 d4 + 1) ∧
      7 * zeroCount5 d0 d1 d2 d3 d4 ≤ 2 * blockedPairs5 d0 d1 d2 d3 d4 ∧
      zeroCount5 d0 d1 d2 d3 d4 ≤ forcedPairs5 d0 d1 d2 d3 d4 := by
  decide

/-- General identity for any degree vector in {0, 1, 2}^5:
    `twoCount + 5 = zeroCount + bucketSum`. -/
theorem profile_general_identity :
    ∀ (d0 d1 d2 d3 d4 : Fin 3),
      twoCount5 d0 d1 d2 d3 d4 + 5 = zeroCount5 d0 d1 d2 d3 d4 + bucketSum5 d0 d1 d2 d3 d4 := by
  decide

#print axioms profile_243_check
#print axioms profile_general_identity

end Conway99.Layer2

def k5Deg (x : Fin 5 → Fin 5 → Nat) (k : Fin 5) : Nat :=
  x k 0 + x k 1 + x k 2 + x k 3 + x k 4

def k5TotalDeg (x : Fin 5 → Fin 5 → Nat) : Nat :=
  k5Deg x 0 + k5Deg x 1 + k5Deg x 2 + k5Deg x 3 + k5Deg x 4

def k5UpperSum (x : Fin 5 → Fin 5 → Nat) : Nat :=
  x 0 1 + x 0 2 + x 0 3 + x 0 4 +
  x 1 2 + x 1 3 + x 1 4 +
  x 2 3 + x 2 4 +
  x 3 4

theorem k5_handshaking (x : Fin 5 → Fin 5 → Nat)
    (h_symm : ∀ k l : Fin 5, x k l = x l k)
    (h_diag : ∀ k : Fin 5, x k k = 0) :
    k5TotalDeg x = 2 * k5UpperSum x := by
  unfold k5TotalDeg k5Deg k5UpperSum
  have h00 := h_diag 0; have h11 := h_diag 1; have h22 := h_diag 2
  have h33 := h_diag 3; have h44 := h_diag 4
  have s10 := h_symm 1 0; have s20 := h_symm 2 0; have s30 := h_symm 3 0; have s40 := h_symm 4 0
  have s21 := h_symm 2 1; have s31 := h_symm 3 1; have s41 := h_symm 4 1
  have s32 := h_symm 3 2; have s42 := h_symm 4 2; have s43 := h_symm 4 3
  omega

theorem k5_parity_odd (x : Fin 5 → Fin 5 → Nat)
    (h_symm : ∀ k l : Fin 5, x k l = x l k)
    (h_diag : ∀ k : Fin 5, x k k = 0) :
    k5TotalDeg x % 2 = 0 := by
  rw [k5_handshaking x h_symm h_diag]
  omega

#print axioms k5_handshaking
#print axioms k5_parity_odd


theorem k5_forced_edge_01 (x : Fin 5 → Fin 5 → Nat)
    (h_symm : ∀ k l : Fin 5, x k l = x l k)
    (h_diag : ∀ k : Fin 5, x k k = 0)
    (h_cap  : ∀ k l : Fin 5, x k l ≤ 2)
    (h_sum  : k5TotalDeg x = 6)
    (hd0    : k5Deg x 0 = 2)
    (hd1    : k5Deg x 1 = 2) :
    x 0 1 ≥ 1 := by
  have h_hand := k5_handshaking x h_symm h_diag
  unfold k5TotalDeg k5Deg k5UpperSum at *
  have h00 := h_diag 0; have h11 := h_diag 1; have h22 := h_diag 2
  have h33 := h_diag 3; have h44 := h_diag 4
  have s10 := h_symm 1 0; have s20 := h_symm 2 0; have s30 := h_symm 3 0; have s40 := h_symm 4 0
  have s21 := h_symm 2 1; have s31 := h_symm 3 1; have s41 := h_symm 4 1
  have s32 := h_symm 3 2; have s42 := h_symm 4 2; have s43 := h_symm 4 3
  omega

#print axioms k5_forced_edge_01
