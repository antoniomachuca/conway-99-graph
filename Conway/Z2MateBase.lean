/-
  Conway/Z2MateBase.lean

  Integrated from Batch 3 Direction 12 (`scratch/r00_batch3_20261128/dir12_mate_base_decomp/`):
  the `T_mate` base-level decomposition `(X_B, Z_B, Y_B) = (2 U_B, 2 V_B, 2 W_B)` of a
  `QuotientSystem Q S` on the 21 bases `Fin 21`, cut-switching partner-cycle signs `(-1)^ℓ`,
  mod-4 K-blindness, and the m = 7 mate-odd dimension arithmetic (`d_3 ≥ 6`, `d_{-4} ≥ 1`).

  Bridges directly to `Matrix99.Z2Quotient.QuotientSystem`:
  * `X_B Q`, `Z_B Q`, `Y_B Q` defined on `Fin 21 → Fin 21 → Int` via `lift` and `mate`.
  * `X_B_symm`, `Z_B_symm`, `X_B_diag`, `Z_B_diag`, `Y_B_diag`, `X_B_diag_mod4` (K-blindness mod 4),
    `X_B_sub_Z_B`, `X_B_sub_Y_B`, `X_B_sq_sub_Z_B_sq`, `Z_B_partner_bounds`.
  * `cycSign_eq`, `cycSign_odd` (switched partner-cycle sign = `(-1)^ℓ`).
  * `m7_d3`, `m7_d4`, `m7_d3_ge`, `m7_d4_ge` (arithmetic core of `d_3 ≥ 6`, `d_{-4} ≥ 1` at `m = 7`).

  Scope: structural decomposition and bounds; does not refute r00 or hZ2 (both stay PENDING).
  Status: PROVED (choice-free); exact `#print axioms` lines at the end of the file.
-/
import Conway.Z2QuotientMate

namespace Matrix99
namespace Z2MateBase

open Z2Quotient Z2TwinQuotient Z2QuotientMate

/-! ## Part 1. The 21×21 mate-base blocks `(2 U_B, 2 V_B, 2 W_B)` on `QuotientSystem` -/

/-- Mate-even base block `X_B = 2 U_B`: sum of the 2×2 mate block of `Q` at `(e, f)`. -/
def X_B (Q : Fin 42 → Fin 42 → Nat) (e f : Fin 21) : Int :=
  (Q (lift e) (lift f) : Int) + Q (lift e) (mate (lift f)) +
    Q (mate (lift e)) (lift f) + Q (mate (lift e)) (mate (lift f))

/-- Mate-odd base block `Z_B = 2 V_B`: alternating sum of the 2×2 mate block of `Q`. -/
def Z_B (Q : Fin 42 → Fin 42 → Nat) (e f : Fin 21) : Int :=
  (Q (lift e) (lift f) : Int) + Q (mate (lift e)) (mate (lift f)) -
    Q (lift e) (mate (lift f)) - Q (mate (lift e)) (lift f)

/-- Cross mate block `Y_B = 2 W_B`: `(even, odd)` compression of `Q`. -/
def Y_B (Q : Fin 42 → Fin 42 → Nat) (e f : Fin 21) : Int :=
  (Q (lift e) (lift f) : Int) - Q (lift e) (mate (lift f)) +
    Q (mate (lift e)) (lift f) - Q (mate (lift e)) (mate (lift f))

/-- Diagonal mate statistic `κ_e = Q(O⁺_e, O⁻_e) ∈ {0, 1, 2}` (`= 2` iff `e ∈ K`). -/
def kappa (Q : Fin 42 → Fin 42 → Nat) (e : Fin 21) : Nat :=
  Q (lift e) (mate (lift e))

theorem X_B_symm {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (e f : Fin 21) : X_B Q e f = X_B Q f e := by
  unfold X_B
  rw [Q_symm h (lift e) (lift f), Q_symm h (lift e) (mate (lift f)),
      Q_symm h (mate (lift e)) (lift f), Q_symm h (mate (lift e)) (mate (lift f))]
  omega

theorem Z_B_symm {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (e f : Fin 21) : Z_B Q e f = Z_B Q f e := by
  unfold Z_B
  rw [Q_symm h (lift e) (lift f), Q_symm h (lift e) (mate (lift f)),
      Q_symm h (mate (lift e)) (lift f), Q_symm h (mate (lift e)) (mate (lift f))]
  omega

theorem X_B_diag {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (e : Fin 21) : X_B Q e e = 2 * (kappa Q e : Int) := by
  unfold X_B kappa
  rw [Q_diag h (lift e), Q_diag h (mate (lift e)), Q_symm h (mate (lift e)) (lift e)]
  omega

theorem Z_B_diag {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (e : Fin 21) : Z_B Q e e = -(2 * (kappa Q e : Int)) := by
  unfold Z_B kappa
  rw [Q_diag h (lift e), Q_diag h (mate (lift e)), Q_symm h (mate (lift e)) (lift e)]
  omega

theorem Y_B_diag {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (e : Fin 21) : Y_B Q e e = 0 := by
  unfold Y_B
  rw [Q_diag h (lift e), Q_diag h (mate (lift e)), Q_symm h (mate (lift e)) (lift e)]
  omega

/-- **K-blindness mod 4** directly on `QuotientSystem Q S`:
    `X_B(e, e) mod 4 = 2` iff `κ_e = 1`, and `0` for BOTH `κ_e = 0` and `κ_e = 2` (`e ∈ K`). -/
theorem X_B_diag_mod4 {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (e : Fin 21) :
    X_B Q e e % 4 = if kappa Q e = 1 then 2 else 0 := by
  rw [X_B_diag h e]
  have hle : kappa Q e ≤ 2 := Q_le h (lift e) (mate (lift e))
  have hc : kappa Q e = 0 ∨ kappa Q e = 1 ∨ kappa Q e = 2 := by omega
  rcases hc with h | h | h <;> rw [h] <;> decide

theorem X_B_sub_Z_B (Q : Fin 42 → Fin 42 → Nat) (e f : Fin 21) :
    X_B Q e f - Z_B Q e f =
      2 * ((Q (lift e) (mate (lift f)) : Int) + Q (mate (lift e)) (lift f)) := by
  unfold X_B Z_B; omega

theorem X_B_sub_Y_B (Q : Fin 42 → Fin 42 → Nat) (e f : Fin 21) :
    X_B Q e f - Y_B Q e f =
      2 * ((Q (lift e) (mate (lift f)) : Int) + Q (mate (lift e)) (mate (lift f))) := by
  unfold X_B Y_B; omega

private theorem sq_diff (P R : Int) : (P + R) * (P + R) - (P - R) * (P - R) = 4 * (P * R) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm R P]
  omega

theorem X_B_sq_sub_Z_B_sq (Q : Fin 42 → Fin 42 → Nat) (e f : Fin 21) :
    X_B Q e f * X_B Q e f - Z_B Q e f * Z_B Q e f =
      4 * (((Q (lift e) (lift f) : Int) + Q (mate (lift e)) (mate (lift f))) *
           ((Q (lift e) (mate (lift f)) : Int) + Q (mate (lift e)) (lift f))) := by
  have hX : X_B Q e f =
      ((Q (lift e) (lift f) : Int) + Q (mate (lift e)) (mate (lift f))) +
      ((Q (lift e) (mate (lift f)) : Int) + Q (mate (lift e)) (lift f)) := by
    unfold X_B; omega
  have hZ : Z_B Q e f =
      ((Q (lift e) (lift f) : Int) + Q (mate (lift e)) (mate (lift f))) -
      ((Q (lift e) (mate (lift f)) : Int) + Q (mate (lift e)) (lift f)) := by
    unfold Z_B; omega
  rw [hX, hZ]
  exact sq_diff _ _

/-- Partner-edge bounds on `Z_B`: if `Q(O⁺_e, O⁺_f) = 2`, then `0 ≤ Z_B(e, f) ≤ 4`. -/
theorem Z_B_partner_bounds {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (e f : Fin 21) (hp : Q (lift e) (lift f) = 2) :
    0 ≤ Z_B Q e f ∧ Z_B Q e f ≤ 4 := by
  obtain ⟨w, hw, huniq⟩ := partner h (lift e)
  have hwf : lift f = w := huniq (lift f) hp
  have hb : Q (lift e) (mate (lift f)) ≤ 1 := by
    have hle := Q_le h (lift e) (mate (lift f))
    if h2 : Q (lift e) (mate (lift f)) = 2 then
      have hsame := huniq (mate (lift f)) h2
      rw [← hwf] at hsame
      exact absurd hsame (mate_ne (lift f))
    else
      omega
  obtain ⟨w', hw', huniq'⟩ := partner h (lift f)
  have hwe : lift e = w' := huniq' (lift e) (by rw [Q_symm h]; exact hp)
  have hc : Q (mate (lift e)) (lift f) ≤ 1 := by
    have hle := Q_le h (mate (lift e)) (lift f)
    if h2 : Q (mate (lift e)) (lift f) = 2 then
      have hsame := huniq' (mate (lift e)) (by rw [Q_symm h]; exact h2)
      rw [← hwe] at hsame
      exact absurd hsame (mate_ne (lift e))
    else
      omega
  have hd : Q (mate (lift e)) (mate (lift f)) ≤ 2 := Q_le h _ _
  unfold Z_B
  rw [hp]
  exact ⟨by omega, by omega⟩

/-! ## Part 2. Cut-switched sign of a partner cycle is `(-1)^ℓ` -/

def sgn : Bool → Int
  | true => 1
  | false => -1

def negpow : Nat → Int
  | 0 => 1
  | n + 1 => - negpow n

def aux (h : Bool) : List Bool → Int
  | [] => 1
  | [x] => sgn (!x) * sgn h
  | x :: y :: rest => sgn (!x) * sgn y * aux h (y :: rest)

def cycSign : List Bool → Int
  | [] => 1
  | h :: t => aux h (h :: t)

theorem sgn_not (x : Bool) : sgn (!x) = - sgn x := by cases x <;> rfl

theorem sgn_mul_self (x : Bool) : sgn x * sgn x = 1 := by cases x <;> rfl

theorem aux_eq (h : Bool) : ∀ (x : Bool) (rest : List Bool),
    aux h (x :: rest) = negpow (rest.length + 1) * (sgn x * sgn h)
  | x, [] => by cases x <;> cases h <;> rfl
  | x, y :: rest => by
      have ih := aux_eq h y rest
      show sgn (!x) * sgn y * aux h (y :: rest) = - negpow (rest.length + 1) * (sgn x * sgn h)
      rw [ih]
      cases x <;> cases y <;> cases h <;> simp only [sgn, Bool.not_true, Bool.not_false] <;> omega

theorem cycSign_eq (l : List Bool) (hl : l ≠ []) : cycSign l = negpow l.length := by
  cases l with
  | nil => exact absurd rfl hl
  | cons h t =>
      show aux h (h :: t) = negpow (t.length + 1)
      rw [aux_eq, sgn_mul_self]
      omega

theorem negpow_even : ∀ k : Nat, negpow (2 * k) = 1
  | 0 => rfl
  | k + 1 => by
      show - (- negpow (2 * k)) = 1
      rw [negpow_even k]
      rfl

theorem negpow_odd (k : Nat) : negpow (2 * k + 1) = -1 := by
  show - negpow (2 * k) = -1
  rw [negpow_even k]

theorem cycSign_odd (l : List Bool) (hl : l ≠ []) (hodd : l.length % 2 = 1) : cycSign l = -1 := by
  have h : l.length = 2 * (l.length / 2) + 1 := by omega
  rw [cycSign_eq l hl, h, negpow_odd]

/-! ## Part 3. Dimension arithmetic at `m = 7` (`d_3 ≥ 6`, `d_{-4} ≥ 1`) -/

set_option linter.unusedVariables false

theorem m7_d3 (e3 e4 d3 d4 ρ : Nat) (h1 : e3 + d3 + ρ = 20) (h2 : e4 + d4 + ρ = 15)
    (h3 : e3 + e4 + ρ = 14) (h4 : d3 + d4 + ρ = 21) : e4 + 6 = d3 := by omega

theorem m7_d4 (e3 e4 d3 d4 ρ : Nat) (h1 : e3 + d3 + ρ = 20) (h2 : e4 + d4 + ρ = 15)
    (h3 : e3 + e4 + ρ = 14) (h4 : d3 + d4 + ρ = 21) : e3 + 1 = d4 := by omega

theorem m7_d3_ge (e3 e4 d3 d4 ρ : Nat) (h1 : e3 + d3 + ρ = 20) (h2 : e4 + d4 + ρ = 15)
    (h3 : e3 + e4 + ρ = 14) (h4 : d3 + d4 + ρ = 21) : 6 ≤ d3 := by omega

theorem m7_d4_ge (e3 e4 d3 d4 ρ : Nat) (h1 : e3 + d3 + ρ = 20) (h2 : e4 + d4 + ρ = 15)
    (h3 : e3 + e4 + ρ = 14) (h4 : d3 + d4 + ρ = 21) : 1 ≤ d4 := by omega

end Z2MateBase
end Matrix99

#print axioms Matrix99.Z2MateBase.X_B_symm
#print axioms Matrix99.Z2MateBase.Z_B_symm
#print axioms Matrix99.Z2MateBase.X_B_diag
#print axioms Matrix99.Z2MateBase.Z_B_diag
#print axioms Matrix99.Z2MateBase.Y_B_diag
#print axioms Matrix99.Z2MateBase.X_B_diag_mod4
#print axioms Matrix99.Z2MateBase.X_B_sub_Z_B
#print axioms Matrix99.Z2MateBase.X_B_sub_Y_B
#print axioms Matrix99.Z2MateBase.X_B_sq_sub_Z_B_sq
#print axioms Matrix99.Z2MateBase.Z_B_partner_bounds
#print axioms Matrix99.Z2MateBase.cycSign_eq
#print axioms Matrix99.Z2MateBase.cycSign_odd
#print axioms Matrix99.Z2MateBase.m7_d3
#print axioms Matrix99.Z2MateBase.m7_d4
#print axioms Matrix99.Z2MateBase.m7_d3_ge
#print axioms Matrix99.Z2MateBase.m7_d4_ge
