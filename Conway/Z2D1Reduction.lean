/-
  Conway/Z2D1Reduction.lean

  Choice-free algebraic and symmetry-reduction pieces of the Phase 7 `D1`
  reduction on `Matrix99.Z2Quotient.QuotientSystem`.

  Part 1. The integer matrix
    `V4 = (4 I_7  0 ; gᵀ  4 I_42)`
  satisfies, for every integer matrix `S` (in particular for every
  `QuotientSystem Q S`),
    `V4 · Mp(S) · V4ᵀ = diag(64 I_7, 4 M_sS)`
  exactly over `ℤ`. Scaling by the mod-343 units `86 = 4⁻¹`, `43` and `171`
  gives `W · Mp · Wᵀ ≡ I_7 ⊕ M_sS (mod 343)`. The integer `257` is not that
  inverse: `4 * 257 % 343 = 342`.

  Part 2. The binary form `ax² + 2bxy + cy²` over `ℤ/7ℤ` is anisotropic when
  `ac - b²` is a nonzero quadratic residue, the 2×2 Gram minor of two vectors
  stays in `{0,1,2,4}` mod 7, and a value divisible by 49 is divisible by 343.

  Part 3. The four-tier classifier `lineTier` on the seven lines has a minimum,
  and a line of minimal tier forbids every richer configuration on every line.

  These theorems do not prove `r00`, `hZ2`, van der Blij's lemma, or the
  Conway–Sloane oddity formula. `r00` and `hZ2` stay PENDING. The optional
  relabelling that moves a minimizing line to index 0 is not in this file:
  `E` and `g` are tied to the fixed matching, and that action is a separate
  construction.
-/
import Conway.Z2Mod7Frame

namespace Matrix99
namespace Z2D1Reduction

open Z2Quotient
open Z2QuotientSpectrum
open Z2CD08
open Z2TwinQuotient
open Z2Mod7Frame

/-! ## Part 2a. 2×2 determinant and Lagrange's identity -/

private theorem coef_a22 (a21 a22 b11 b12 b21 b22 : Int) :
    b11 * (a21 * b12 + a22 * b22) - b12 * (a21 * b11 + a22 * b21) =
      a22 * (b11 * b22 - b12 * b21) := by
  rw [Int.mul_add, Int.mul_add]
  have hkill : b11 * (a21 * b12) - b12 * (a21 * b11) = 0 := by
    have h : b11 * (a21 * b12) = b12 * (a21 * b11) := by ac_rfl
    rw [h, Int.sub_self]
  have hkeep : b11 * (a22 * b22) - b12 * (a22 * b21) =
      a22 * (b11 * b22 - b12 * b21) := by
    rw [Int.mul_sub]
    ac_rfl
  calc
    b11 * (a21 * b12) + b11 * (a22 * b22) - (b12 * (a21 * b11) + b12 * (a22 * b21))
      = b11 * (a21 * b12) + b11 * (a22 * b22) +
          (-(b12 * (a21 * b11)) + -(b12 * (a22 * b21))) := by
          rw [Int.sub_eq_add_neg, Int.neg_add]
      _ = (b11 * (a21 * b12) - b12 * (a21 * b11)) +
            (b11 * (a22 * b22) - b12 * (a22 * b21)) := by
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
          ac_rfl
      _ = 0 + a22 * (b11 * b22 - b12 * b21) := by rw [hkill, hkeep]
      _ = a22 * (b11 * b22 - b12 * b21) := by rw [Int.zero_add]

private theorem coef_a21 (a21 a22 b11 b12 b21 b22 : Int) :
    b21 * (a21 * b12 + a22 * b22) - b22 * (a21 * b11 + a22 * b21) =
      -(a21 * (b11 * b22 - b12 * b21)) := by
  rw [Int.mul_add, Int.mul_add]
  have hkill : b21 * (a22 * b22) - b22 * (a22 * b21) = 0 := by
    have h : b21 * (a22 * b22) = b22 * (a22 * b21) := by ac_rfl
    rw [h, Int.sub_self]
  have hkeep : b21 * (a21 * b12) - b22 * (a21 * b11) =
      -(a21 * (b11 * b22 - b12 * b21)) := by
    rw [← Int.neg_sub, Int.mul_sub]
    ac_rfl
  calc
    b21 * (a21 * b12) + b21 * (a22 * b22) - (b22 * (a21 * b11) + b22 * (a22 * b21))
      = (b21 * (a21 * b12) - b22 * (a21 * b11)) +
          (b21 * (a22 * b22) - b22 * (a22 * b21)) := by
          rw [Int.sub_eq_add_neg, Int.neg_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
          ac_rfl
      _ = -(a21 * (b11 * b22 - b12 * b21)) + 0 := by rw [hkeep, hkill]
      _ = -(a21 * (b11 * b22 - b12 * b21)) := by rw [Int.add_zero]

private theorem factor_sub (a b c p q : Int) :
    a * b * p + -(a * c * q) = a * (b * p - c * q) := by
  rw [Int.mul_assoc, Int.mul_assoc, ← Int.sub_eq_add_neg, ← Int.mul_sub]

private theorem det2_mul (a11 a12 a21 a22 b11 b12 b21 b22 : Int) :
    (a11 * b11 + a12 * b21) * (a21 * b12 + a22 * b22) -
        (a11 * b12 + a12 * b22) * (a21 * b11 + a22 * b21) =
      (a11 * a22 - a12 * a21) * (b11 * b22 - b12 * b21) := by
  have hL : (a11 * b11 + a12 * b21) * (a21 * b12 + a22 * b22) -
        (a11 * b12 + a12 * b22) * (a21 * b11 + a22 * b21) =
      (a11 * b11 * (a21 * b12 + a22 * b22) + -(a11 * b12 * (a21 * b11 + a22 * b21))) +
        (a12 * b21 * (a21 * b12 + a22 * b22) + -(a12 * b22 * (a21 * b11 + a22 * b21))) := by
    rw [Int.sub_eq_add_neg, Int.add_mul, Int.add_mul, Int.neg_add]
    ac_rfl
  rw [hL, factor_sub, factor_sub, coef_a22, coef_a21, Int.mul_neg]
  rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.sub_eq_add_neg, ← Int.sub_mul]

private theorem two_mul_xy (b x y : Int) : (2 : Int) * b * x * y = b * x * y + b * y * x := by
  rw [Int.mul_assoc, Int.mul_assoc, Int.two_mul]
  ac_rfl

/-- `q_J(x, y) = a x² + 2b xy + c y²`. -/
def qJ (a b c x y : Int) : Int := a * x * x + 2 * b * x * y + c * y * y

/-- Bilinear form of `J = [[a, b], [b, c]]`. -/
def bilinJ (a b c u1 u2 v1 v2 : Int) : Int :=
  a * u1 * v1 + b * (u1 * v2 + u2 * v1) + c * u2 * v2

private theorem qJ_expand (a b c x y : Int) :
    qJ a b c x y = x * (a * x + b * y) + y * (b * x + c * y) := by
  unfold qJ
  rw [two_mul_xy, Int.mul_add x, Int.mul_add y]
  ac_rfl

private theorem bilin_expand (a b c u1 u2 v1 v2 : Int) :
    bilinJ a b c u1 u2 v1 v2 =
      u1 * (a * v1 + b * v2) + u2 * (b * v1 + c * v2) := by
  unfold bilinJ
  rw [Int.mul_add b, Int.mul_add u1, Int.mul_add u2]
  ac_rfl

private theorem bilin_comm (a b c u1 u2 v1 v2 : Int) :
    bilinJ a b c u1 u2 v1 v2 = bilinJ a b c v1 v2 u1 u2 := by
  unfold bilinJ
  ac_rfl

/-- Lagrange: `q(u) q(v) - ⟨u, v⟩² = (u₁v₂ - u₂v₁)² (ac - b²)`. -/
theorem lagrange_gram (a b c u1 u2 v1 v2 : Int) :
    qJ a b c u1 u2 * qJ a b c v1 v2 -
        bilinJ a b c u1 u2 v1 v2 * bilinJ a b c u1 u2 v1 v2 =
      (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) * (a * c - b * b) := by
  have hu := qJ_expand a b c u1 u2
  have hv := qJ_expand a b c v1 v2
  have hb := bilin_expand a b c u1 u2 v1 v2
  have hb2 := bilin_expand a b c v1 v2 u1 u2
  have hc := bilin_comm a b c u1 u2 v1 v2
  have hprod : bilinJ a b c u1 u2 v1 v2 * bilinJ a b c u1 u2 v1 v2 =
      bilinJ a b c u1 u2 v1 v2 * bilinJ a b c v1 v2 u1 u2 :=
    congrArg (fun z => bilinJ a b c u1 u2 v1 v2 * z) hc
  rw [hu, hv, hprod, hb, hb2]
  have hdet := det2_mul u1 u2 v1 v2 (a * u1 + b * u2) (a * v1 + b * v2)
      (b * u1 + c * u2) (b * v1 + c * v2)
  rw [hdet]
  have hJ := det2_mul a b b c u1 v1 u2 v2
  have hcross : (a * c - b * b) * (u1 * v2 - v1 * u2) =
      (a * c - b * b) * (u1 * v2 - u2 * v1) := by ac_rfl
  rw [hcross] at hJ
  rw [hJ]
  ac_rfl

/-! ## Part 2b. Residues modulo 7 -/

theorem emod7_cases (z : Int) :
    z % 7 = 0 ∨ z % 7 = 1 ∨ z % 7 = 2 ∨ z % 7 = 3 ∨
      z % 7 = 4 ∨ z % 7 = 5 ∨ z % 7 = 6 := by
  have h7 : (7 : Int) ≠ 0 := by decide
  have hnn := Int.emod_nonneg z h7
  have hlt := Int.emod_lt_of_pos z (by decide : (0 : Int) < 7)
  have hr : ((z % 7).toNat : Int) = z % 7 := Int.toNat_of_nonneg hnn
  have hltN : (z % 7).toNat < 7 := by
    exact Int.ofNat_lt.mp (by rw [hr]; exact hlt)
  match h : (z % 7).toNat, hltN with
  | 0, _ =>
      exact Or.inl (by rw [h] at hr; exact hr.symm)
  | 1, _ =>
      exact Or.inr (Or.inl (by rw [h] at hr; exact hr.symm))
  | 2, _ =>
      exact Or.inr (Or.inr (Or.inl (by rw [h] at hr; exact hr.symm)))
  | 3, _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h] at hr; exact hr.symm))))
  | 4, _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h] at hr; exact hr.symm)))))
  | 5, _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h] at hr; exact hr.symm))))))
  | 6, _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h] at hr; exact hr.symm))))))
  | n + 7, hn =>
      exact absurd hn (Nat.not_lt.mpr (Nat.le_add_left 7 n))

theorem sq_mod7 (t : Int) :
    (t * t) % 7 = 0 ∨ (t * t) % 7 = 1 ∨ (t * t) % 7 = 2 ∨ (t * t) % 7 = 4 := by
  have ht := emod7_cases t
  have hmul : (t * t) % 7 = ((t % 7) * (t % 7)) % 7 := Int.mul_emod t t 7
  rcases ht with h | h | h | h | h | h | h <;> (rw [hmul, h]; decide)

private theorem qr_mul_mod7 (s d : Int)
    (hs : s % 7 = 0 ∨ s % 7 = 1 ∨ s % 7 = 2 ∨ s % 7 = 4)
    (hd : d % 7 = 1 ∨ d % 7 = 2 ∨ d % 7 = 4) :
    (s * d) % 7 = 0 ∨ (s * d) % 7 = 1 ∨ (s * d) % 7 = 2 ∨ (s * d) % 7 = 4 := by
  have hmul : (s * d) % 7 = ((s % 7) * (d % 7)) % 7 := Int.mul_emod s d 7
  rcases hs with hs | hs | hs | hs <;> rcases hd with hd | hd | hd <;>
    (rw [hmul, hs, hd]; decide)

/-- A square times a nonzero quadratic residue mod 7 is `0`, `1`, `2` or `4`. -/
theorem leg49_minor_qr7 (a b c u1 u2 v1 v2 : Fin 7)
    (hdet : ((a.val : Int) * c.val - (b.val : Int) * b.val) % 7 = 1 ∨
        ((a.val : Int) * c.val - (b.val : Int) * b.val) % 7 = 2 ∨
        ((a.val : Int) * c.val - (b.val : Int) * b.val) % 7 = 4) :
    (qJ (a.val : Int) (b.val : Int) (c.val : Int) u1.val u2.val *
        qJ (a.val : Int) (b.val : Int) (c.val : Int) v1.val v2.val -
      bilinJ (a.val : Int) (b.val : Int) (c.val : Int) u1.val u2.val v1.val v2.val *
        bilinJ (a.val : Int) (b.val : Int) (c.val : Int) u1.val u2.val v1.val v2.val) % 7 = 0 ∨
    (qJ (a.val : Int) (b.val : Int) (c.val : Int) u1.val u2.val *
        qJ (a.val : Int) (b.val : Int) (c.val : Int) v1.val v2.val -
      bilinJ (a.val : Int) (b.val : Int) (c.val : Int) u1.val u2.val v1.val v2.val *
        bilinJ (a.val : Int) (b.val : Int) (c.val : Int) u1.val u2.val v1.val v2.val) % 7 = 1 ∨
    (qJ (a.val : Int) (b.val : Int) (c.val : Int) u1.val u2.val *
        qJ (a.val : Int) (b.val : Int) (c.val : Int) v1.val v2.val -
      bilinJ (a.val : Int) (b.val : Int) (c.val : Int) u1.val u2.val v1.val v2.val *
        bilinJ (a.val : Int) (b.val : Int) (c.val : Int) u1.val u2.val v1.val v2.val) % 7 = 2 ∨
    (qJ (a.val : Int) (b.val : Int) (c.val : Int) u1.val u2.val *
        qJ (a.val : Int) (b.val : Int) (c.val : Int) v1.val v2.val -
      bilinJ (a.val : Int) (b.val : Int) (c.val : Int) u1.val u2.val v1.val v2.val *
        bilinJ (a.val : Int) (b.val : Int) (c.val : Int) u1.val u2.val v1.val v2.val) % 7 = 4 := by
  have hL := lagrange_gram (a.val : Int) (b.val : Int) (c.val : Int)
      (u1.val : Int) (u2.val : Int) (v1.val : Int) (v2.val : Int)
  rw [hL]
  have hs := sq_mod7 ((u1.val : Int) * v2.val - (u2.val : Int) * v1.val)
  exact qr_mul_mod7 _ _ hs hdet

/-! ## Part 2c. Anisotropy by a kernel check on `Fin 7` -/

def qrDet (a b c : Nat) : Bool :=
  let d := (a * c + 6 * (b * b)) % 7
  decide (d = 1) || decide (d = 2) || decide (d = 4)

def qForm (a b c x y : Nat) : Nat :=
  (a * x * x + 2 * b * x * y + c * y * y) % 7

def anisotropicCheck : Bool :=
  (List.finRange 7).all fun a =>
    (List.finRange 7).all fun b =>
      (List.finRange 7).all fun c =>
        (List.finRange 7).all fun x =>
          (List.finRange 7).all fun y =>
            (!qrDet a.1 b.1 c.1) || qForm a.1 b.1 c.1 x.1 y.1 != 0 ||
              (decide (x.1 = 0) && decide (y.1 = 0))

theorem anisotropicCheck_ok : anisotropicCheck = true := by
  decide

private theorem allFin {n : Nat} {p : Fin n → Bool}
    (h : (List.finRange n).all p = true) (i : Fin n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

private theorem diff7 (A B : Int) : A + 6 * B - (A - B) = 7 * B := by omega

private theorem emod_same (n k : Int) (h : (7 : Int) ∣ n - k) : n % 7 = k % 7 := by
  obtain ⟨t, ht⟩ := h
  have hnk : n = k + 7 * t := by
    have h1 : n = (n - k) + k := (Int.sub_add_cancel n k).symm
    rw [h1, ht, Int.add_comm]
  rw [hnk, Int.add_mul_emod_self_left]

private theorem det_emod (a b c : Nat) :
    ((a : Int) * c - (b : Int) * b) % 7 =
      (((a * c + 6 * (b * b) : Nat) : Int) % 7) := by
  have hA : ((a * c : Nat) : Int) = (a : Int) * c := (Int.natCast_mul a c).symm
  have hB : ((b * b : Nat) : Int) = (b : Int) * b := (Int.natCast_mul b b).symm
  have h6 : ((6 * (b * b) : Nat) : Int) = (6 : Int) * ((b * b : Nat) : Int) :=
    (Int.natCast_mul 6 (b * b)).symm
  have hsum : ((a * c + 6 * (b * b) : Nat) : Int) =
      ((a * c : Nat) : Int) + ((6 * (b * b) : Nat) : Int) :=
    (Int.natCast_add (a * c) (6 * (b * b))).symm
  have hd := diff7 ((a : Int) * c) ((b : Int) * b)
  have hdiv : (7 : Int) ∣ ((a * c + 6 * (b * b) : Nat) : Int) -
      ((a : Int) * c - (b : Int) * b) := by
    refine ⟨(b : Int) * b, ?_⟩
    rw [hsum, h6, hB, hA]
    exact hd
  exact (emod_same _ _ hdiv).symm

private theorem qrDet_of_int (a b c : Nat)
    (h : ((a : Int) * c - (b : Int) * b) % 7 = 1 ∨
        ((a : Int) * c - (b : Int) * b) % 7 = 2 ∨
        ((a : Int) * c - (b : Int) * b) % 7 = 4) :
    qrDet a b c = true := by
  have hmod := det_emod a b c
  have hcast : (((a * c + 6 * (b * b) : Nat) : Int) % 7) =
      (((a * c + 6 * (b * b)) % 7 : Nat) : Int) := (Int.natCast_emod _ 7).symm
  rw [hmod, hcast] at h
  have hN : (a * c + 6 * (b * b)) % 7 = 1 ∨
      (a * c + 6 * (b * b)) % 7 = 2 ∨
      (a * c + 6 * (b * b)) % 7 = 4 := by
    rcases h with h | h | h
    · exact Or.inl (Int.ofNat_inj.mp h)
    · exact Or.inr (Or.inl (Int.ofNat_inj.mp h))
    · exact Or.inr (Or.inr (Int.ofNat_inj.mp h))
  unfold qrDet
  rcases hN with h | h | h
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide

private theorem nat_form_cast (a b c x y : Nat) :
    ((a * x * x + 2 * b * x * y + c * y * y : Nat) : Int) =
      (a : Int) * x * x + 2 * (b : Int) * x * y + (c : Int) * y * y := by
  have haxx : ((a * x * x : Nat) : Int) = (a : Int) * x * x := by
    rw [Int.natCast_mul (a * x) x, Int.natCast_mul a x]
  have hbxy : ((2 * b * x * y : Nat) : Int) = (2 : Int) * b * x * y := by
    rw [Int.natCast_mul (2 * b * x) y, Int.natCast_mul (2 * b) x, Int.natCast_mul 2 b]
    rw [show ((2 : Nat) : Int) = 2 by decide]
  have hcyy : ((c * y * y : Nat) : Int) = (c : Int) * y * y := by
    rw [Int.natCast_mul (c * y) y, Int.natCast_mul c y]
  rw [Int.natCast_add, Int.natCast_add, haxx, hbxy, hcyy]

private theorem emod_nat (n : Nat) : ((n : Int) % 7).toNat = n % 7 := by
  have h : ((n : Int) % 7) = ((n % 7 : Nat) : Int) := Int.natCast_emod n 7
  rw [h, Int.toNat_natCast]

private theorem qForm_of_int (a b c x y : Nat)
    (h : ((a : Int) * x * x + 2 * (b : Int) * x * y + (c : Int) * y * y) % 7 = 0) :
    qForm a b c x y = 0 := by
  unfold qForm
  have hcast := nat_form_cast a b c x y
  have hem : ((a * x * x + 2 * b * x * y + c * y * y : Nat) : Int) % 7 = 0 := by
    rw [hcast, h]
  have hto := emod_nat (a * x * x + 2 * b * x * y + c * y * y)
  rw [hem, Int.toNat_zero] at hto
  exact hto.symm

private theorem resolve_aniso (p : Bool) (q : Nat) (r : Bool)
    (h : (!p || q != 0 || r) = true) (hp : p = true) (hq : q = 0) : r = true := by
  subst hp
  subst hq
  cases r with
  | true => rfl
  | false => cases h

/-- If `ac - b²` is a nonzero quadratic residue mod 7, the form represents 0
only at the origin. -/
theorem anisotropic_qr7 (a b c x y : Fin 7)
    (hdet : ((a.val : Int) * c.val - (b.val : Int) * b.val) % 7 = 1 ∨
        ((a.val : Int) * c.val - (b.val : Int) * b.val) % 7 = 2 ∨
        ((a.val : Int) * c.val - (b.val : Int) * b.val) % 7 = 4)
    (hq : ((a.val : Int) * x.val * x.val + 2 * (b.val : Int) * x.val * y.val +
        (c.val : Int) * y.val * y.val) % 7 = 0) :
    x = 0 ∧ y = 0 := by
  have hdetB := qrDet_of_int a.1 b.1 c.1 hdet
  have hqB := qForm_of_int a.1 b.1 c.1 x.1 y.1 hq
  have hy := allFin (allFin (allFin (allFin (allFin anisotropicCheck_ok a) b) c) x) y
  have hr : (decide (x.1 = 0) && decide (y.1 = 0)) = true :=
    resolve_aniso (qrDet a.1 b.1 c.1) (qForm a.1 b.1 c.1 x.1 y.1)
      (decide (x.1 = 0) && decide (y.1 = 0)) hy hdetB hqB
  cases hdx : decide (x.1 = 0) with
  | false =>
      cases hdy : decide (y.1 = 0) with
      | false =>
          rw [hdx, hdy] at hr
          cases hr
      | true =>
          rw [hdx, hdy] at hr
          cases hr
  | true =>
      cases hdy : decide (y.1 = 0) with
      | false =>
          rw [hdx, hdy] at hr
          cases hr
      | true =>
          exact ⟨Fin.ext (of_decide_eq_true hdx), Fin.ext (of_decide_eq_true hdy)⟩

/-! ## Part 2d. Divisibility by 49 lifts to divisibility by 343 -/

def mod7n (z : Int) : Fin 7 :=
  ⟨(z % 7).toNat, by
    have hnn := Int.emod_nonneg z (by decide : (7 : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos z (by decide : (0 : Int) < 7)
    exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hnn]; exact hlt)⟩

private theorem mod7n_spec (z : Int) : ((mod7n z).val : Int) = z % 7 := by
  unfold mod7n
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by decide : (7 : Int) ≠ 0))

private theorem dvd_emod (z : Int) : (7 : Int) ∣ z - z % 7 := by
  refine ⟨z / 7, ?_⟩
  have h := Int.mul_ediv_add_emod z 7
  have h2 : z - z % 7 = (7 * (z / 7) + z % 7) - z % 7 := by
    apply congrArg (fun t => t - z % 7)
    exact h.symm
  rw [h2, Int.add_sub_cancel]

private theorem dvd_mul (p q : Int) (h : (7 : Int) ∣ p) : (7 : Int) ∣ p * q := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k * q, by rw [hk, Int.mul_assoc]⟩

private theorem dvd_add (p q : Int) (hp : (7 : Int) ∣ p) (hq : (7 : Int) ∣ q) :
    (7 : Int) ∣ p + q := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨m, hm⟩ := hq
  exact ⟨k + m, by rw [hk, hm, ← Int.mul_add]⟩

private theorem dvd_add3 (p q r : Int) (hp : (7 : Int) ∣ p) (hq : (7 : Int) ∣ q)
    (hr : (7 : Int) ∣ r) : (7 : Int) ∣ p + q + r :=
  dvd_add (p + q) r (dvd_add p q hp hq) hr

private theorem cong_id (a a' x x' : Int) :
    a * x - a' * x' = a * (x - x') + (a - a') * x' := by
  have hR : a * (x - x') + (a - a') * x' =
      a * x - a * x' + (a * x' - a' * x') := by
    rw [Int.mul_sub, Int.sub_mul]
  rw [hR, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  symm
  calc
    a * x + -(a * x') + (a * x' + -(a' * x'))
      = a * x + (-(a * x') + a * x') + -(a' * x') := by ac_rfl
    _ = a * x + 0 + -(a' * x') := by rw [Int.add_left_neg]
    _ = a * x + -(a' * x') := by rw [Int.add_zero]

private theorem cong_mul (a a' x x' : Int) (ha : (7 : Int) ∣ a - a') (hx : (7 : Int) ∣ x - x') :
    (7 : Int) ∣ a * x - a' * x' := by
  rw [cong_id]
  have hx' : (7 : Int) ∣ a * (x - x') := by
    rw [Int.mul_comm]
    exact dvd_mul (x - x') a hx
  exact dvd_add _ _ hx' (dvd_mul (a - a') x' ha)

private theorem cong_sq (a a' x x' : Int) (ha : (7 : Int) ∣ a - a') (hx : (7 : Int) ∣ x - x') :
    (7 : Int) ∣ a * x * x - a' * x' * x' := by
  have h1 := cong_mul a a' x x' ha hx
  exact cong_mul (a * x) (a' * x') x x' h1 hx

private theorem cong_bxy (b b' x x' y y' : Int)
    (hb : (7 : Int) ∣ b - b') (hx : (7 : Int) ∣ x - x') (hy : (7 : Int) ∣ y - y') :
    (7 : Int) ∣ 2 * b * x * y - 2 * b' * x' * y' := by
  have h1 := cong_mul b b' x x' hb hx
  have hprod := cong_mul (b * x) (b' * x') y y' h1 hy
  have hfactor : 2 * b * x * y - 2 * b' * x' * y' =
      (b * x * y - b' * x' * y') * 2 := by
    have hL : (2 : Int) * b * x * y = b * x * y * 2 := by ac_rfl
    have hR : (2 : Int) * b' * x' * y' = b' * x' * y' * 2 := by ac_rfl
    rw [hL, hR, ← Int.sub_mul]
  rw [hfactor]
  exact dvd_mul (b * x * y - b' * x' * y') 2 hprod

private theorem qJ_sub (a b c x y a' b' c' x' y' : Int) :
    qJ a b c x y - qJ a' b' c' x' y' =
      (a * x * x - a' * x' * x') + (2 * b * x * y - 2 * b' * x' * y') +
        (c * y * y - c' * y' * y') := by
  unfold qJ
  rw [Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.sub_eq_add_neg]
  ac_rfl

private theorem form_residues (a b c x y : Int) :
    qForm (mod7n a).1 (mod7n b).1 (mod7n c).1 (mod7n x).1 (mod7n y).1 =
      (qJ a b c x y % 7).toNat := by
  have haxx := cong_sq a (a % 7) x (x % 7) (dvd_emod a) (dvd_emod x)
  have hbxy := cong_bxy b (b % 7) x (x % 7) y (y % 7) (dvd_emod b) (dvd_emod x) (dvd_emod y)
  have hcyy := cong_sq c (c % 7) y (y % 7) (dvd_emod c) (dvd_emod y)
  have hsplit := qJ_sub a b c x y (a % 7) (b % 7) (c % 7) (x % 7) (y % 7)
  have hdiv : (7 : Int) ∣ qJ a b c x y - qJ (a % 7) (b % 7) (c % 7) (x % 7) (y % 7) := by
    rw [hsplit]
    exact dvd_add3 _ _ _ haxx hbxy hcyy
  let na := (mod7n a).1
  let nb := (mod7n b).1
  let nc := (mod7n c).1
  let nx := (mod7n x).1
  let ny := (mod7n y).1
  have hres : qJ (a % 7) (b % 7) (c % 7) (x % 7) (y % 7) =
      ((na * nx * nx + 2 * nb * nx * ny + nc * ny * ny : Nat) : Int) := by
    rw [← mod7n_spec a, ← mod7n_spec b, ← mod7n_spec c, ← mod7n_spec x, ← mod7n_spec y]
    unfold qJ
    exact (nat_form_cast na nb nc nx ny).symm
  rw [hres] at hdiv
  have hs := emod_same _ _ hdiv
  have hs' : ((na * nx * nx + 2 * nb * nx * ny + nc * ny * ny : Nat) : Int) % 7 =
      (((na * nx * nx + 2 * nb * nx * ny + nc * ny * ny) % 7 : Nat) : Int) :=
    (Int.natCast_emod _ 7).symm
  have hto : (qJ a b c x y % 7).toNat =
      (na * nx * nx + 2 * nb * nx * ny + nc * ny * ny) % 7 := by
    rw [hs, hs', Int.toNat_natCast]
  unfold qForm
  exact hto.symm

/-- If `49` divides `7(ax² + 2bxy + cy²)` and `ac - b²` is a nonzero quadratic
residue mod 7, then `7` divides both variables and `343` divides that value. -/
theorem val7_odd_mod343 (a b c x y : Int)
    (hdet : (a * c - b * b) % 7 = 1 ∨ (a * c - b * b) % 7 = 2 ∨
        (a * c - b * b) % 7 = 4)
    (hq : (49 : Int) ∣ 7 * (a * x * x + 2 * b * x * y + c * y * y)) :
    (7 : Int) ∣ x ∧ (7 : Int) ∣ y ∧
      (343 : Int) ∣ 7 * (a * x * x + 2 * b * x * y + c * y * y) := by
  have h7qf : (7 : Int) ∣ qJ a b c x y := by
    obtain ⟨k, hk⟩ := hq
    have hqe : qJ a b c x y = 7 * k := by
      apply Int.eq_of_mul_eq_mul_left (by decide : (7 : Int) ≠ 0)
      unfold qJ
      rw [hk, show (49 : Int) = 7 * 7 by decide, Int.mul_assoc]
    exact ⟨k, hqe⟩
  have hq0 : qJ a b c x y % 7 = 0 := (Int.dvd_iff_emod_eq_zero).mp h7qf
  have ha0 : (7 : Int) ∣ a - ((mod7n a).1 : Int) := by
    rw [mod7n_spec]; exact dvd_emod a
  have hb0 : (7 : Int) ∣ b - ((mod7n b).1 : Int) := by
    rw [mod7n_spec]; exact dvd_emod b
  have hc0 : (7 : Int) ∣ c - ((mod7n c).1 : Int) := by
    rw [mod7n_spec]; exact dvd_emod c
  have hac := cong_mul a ((mod7n a).1 : Int) c ((mod7n c).1 : Int) ha0 hc0
  have hbb := cong_mul b ((mod7n b).1 : Int) b ((mod7n b).1 : Int) hb0 hb0
  have hsplit : (a * c - b * b) - (((mod7n a).1 : Int) * (mod7n c).1 -
      ((mod7n b).1 : Int) * (mod7n b).1) =
      (a * c - ((mod7n a).1 : Int) * (mod7n c).1) -
        (b * b -       ((mod7n b).1 : Int) * (mod7n b).1) := by
    omega
  have hdetDiv : (7 : Int) ∣ (a * c - b * b) - (((mod7n a).1 : Int) * (mod7n c).1 -
      ((mod7n b).1 : Int) * (mod7n b).1) := by
    rw [hsplit]
    have hneg : (7 : Int) ∣ -(b * b - ((mod7n b).1 : Int) * (mod7n b).1) := by
      obtain ⟨k, hk⟩ := hbb
      exact ⟨-k, by rw [hk, Int.mul_neg]⟩
    rw [Int.sub_eq_add_neg]
    exact dvd_add _ _ hac hneg
  have hdetEq := emod_same _ _ hdetDiv
  have hdetR := hdet
  rw [hdetEq] at hdetR
  have hqNat : qForm (mod7n a).1 (mod7n b).1 (mod7n c).1 (mod7n x).1 (mod7n y).1 = 0 := by
    rw [form_residues, hq0, Int.toNat_zero]
  have hqInt : (((mod7n a).1 : Int) * (mod7n x).1 * (mod7n x).1 +
      2 * ((mod7n b).1 : Int) * (mod7n x).1 * (mod7n y).1 +
      ((mod7n c).1 : Int) * (mod7n y).1 * (mod7n y).1) % 7 = 0 := by
    rw [← nat_form_cast, show (7 : Int) = ((7 : Nat) : Int) by decide, ← Int.natCast_emod]
    unfold qForm at hqNat
    rw [hqNat]
    rfl
  have hxy := anisotropic_qr7 (mod7n a) (mod7n b) (mod7n c) (mod7n x) (mod7n y) hdetR hqInt
  have hx0 : x % 7 = 0 := by
    have hv : (mod7n x).val = 0 := congrArg Fin.val hxy.1
    rw [← mod7n_spec, hv, Int.natCast_zero]
  have hy0 : y % 7 = 0 := by
    have hv : (mod7n y).val = 0 := congrArg Fin.val hxy.2
    rw [← mod7n_spec, hv, Int.natCast_zero]
  have hx7 : (7 : Int) ∣ x := (Int.dvd_iff_emod_eq_zero).mpr hx0
  have hy7 : (7 : Int) ∣ y := (Int.dvd_iff_emod_eq_zero).mpr hy0
  obtain ⟨x1, hx1⟩ := hx7
  obtain ⟨y1, hy1⟩ := hy7
  have hscale : qJ a b c x y = 49 * (a * x1 * x1 + 2 * b * x1 * y1 + c * y1 * y1) := by
    unfold qJ
    rw [hx1, hy1]
    have h49 : (7 : Int) * 7 = 49 := by decide
    calc
      a * (7 * x1) * (7 * x1) + 2 * b * (7 * x1) * (7 * y1) + c * (7 * y1) * (7 * y1)
        = (7 * 7) * (a * x1 * x1) + (7 * 7) * (2 * b * x1 * y1) +
            (7 * 7) * (c * y1 * y1) := by ac_rfl
      _ = 49 * (a * x1 * x1) + 49 * (2 * b * x1 * y1) + 49 * (c * y1 * y1) := by rw [h49]
      _ = 49 * (a * x1 * x1 + 2 * b * x1 * y1 + c * y1 * y1) := by
          rw [← Int.mul_add, ← Int.mul_add]
  refine ⟨(Int.dvd_iff_emod_eq_zero).mpr hx0, (Int.dvd_iff_emod_eq_zero).mpr hy0, ?_⟩
  unfold qJ at hscale
  rw [hscale, ← Int.mul_assoc, show (7 : Int) * 49 = 343 by decide]
  exact ⟨a * x1 * x1 + 2 * b * x1 * y1 + c * y1 * y1, rfl⟩

/-- Two multiples of 7 have a product divisible by 49, after any further integer factor. -/
theorem mod49_invariance_step (bi bj u : Int) (hi : (7 : Int) ∣ bi) (hj : (7 : Int) ∣ bj) :
    (49 : Int) ∣ bi * bj * u := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  refine ⟨i * j * u, ?_⟩
  rw [hi, hj]
  calc
    (7 * i) * (7 * j) * u = (7 * 7) * (i * j * u) := by ac_rfl
    _ = 49 * (i * j * u) := by rw [show (7 : Int) * 7 = 49 by decide]

theorem mod49_invariance_emod (bi bj u : Int) (hi : (7 : Int) ∣ bi) (hj : (7 : Int) ∣ bj) :
    (bi * bj * u) % 49 = 0 :=
  (Int.dvd_iff_emod_eq_zero).mp (mod49_invariance_step bi bj u hi hj)

/-! ## Part 1. Exact block form of `V4 · Mp · V4ᵀ` -/

def V4 : Ix → Ix → Int
  | .inl i, .inl j => 4 * (if i = j then 1 else 0)
  | .inl _, .inr _ => 0
  | .inr o, .inl i => g i o
  | .inr o, .inr o' => 4 * dl o o'

def V4tr : Ix → Ix → Int
  | .inl i, .inl j => 4 * (if i = j then 1 else 0)
  | .inl i, .inr o => g i o
  | .inr _, .inl _ => 0
  | .inr o, .inr o' => 4 * dl o o'

def V4Mp (S : Fin 42 → Fin 42 → Int) : Ix → Ix → Int :=
  mulIx (Mp_block S) V4tr

def V4Schur (S : Fin 42 → Fin 42 → Int) : Ix → Ix → Int :=
  mulIx V4 (V4Mp S)

private theorem V4_inr_inr (o o' : Fin 42) : V4 (.inr o) (.inr o') = 4 * dl o o' := rfl

private theorem V4tr_inr_inr (o o' : Fin 42) : V4tr (.inr o) (.inr o') = 4 * dl o o' := rfl

private theorem neg_mul_four (t : Int) : -t * 4 = (-4) * t := by
  rw [Int.mul_comm, Int.mul_neg, Int.neg_mul]

private theorem factor_sub_one (a m : Int) : a * m - m = (a - 1) * m := by
  have h1 : m = (1 : Int) * m := (Int.one_mul m).symm
  have hstep : a * m - m = a * m - 1 * m := congrArg (fun t => a * m - t) h1
  rw [hstep, ← Int.sub_mul]

private theorem V4Mp_inl_inl (S : Fin 42 → Fin 42 → Int) (i j : Fin 7) :
    V4Mp S (.inl i) (.inl j) = if i = j then 16 else 0 := by
  unfold V4Mp mulIx sumIx
  have hL : sumI (fun k : Fin 7 => Mp_block S (.inl i) (.inl k) * V4tr (.inl k) (.inl j)) =
      if i = j then 16 else 0 := by
    have hc : ∀ k, Mp_block S (.inl i) (.inl k) * V4tr (.inl k) (.inl j) =
        if k = i then (if i = j then 16 else 0) else 0 := by
      intro k
      have hM : Mp_block S (.inl i) (.inl k) = if i = k then 4 else 0 := rfl
      have hU : V4tr (.inl k) (.inl j) = 4 * (if k = j then 1 else 0) := rfl
      rw [hM, hU]
      if hk : k = i then
        rw [hk, if_pos rfl, if_pos rfl]
        if hij : i = j then
          rw [if_pos hij, if_pos hij, show (4 : Int) * (4 * 1) = 16 by decide]
        else
          rw [if_neg hij, if_neg hij, Int.mul_zero, Int.mul_zero]
      else
        rw [if_neg (Ne.symm hk), Int.zero_mul, if_neg hk]
    rw [sumI_congr hc, sum_if7]
  have hR : sumI (fun w : Fin 42 => Mp_block S (.inl i) (.inr w) * V4tr (.inr w) (.inl j)) = 0 := by
    have hc : ∀ w, Mp_block S (.inl i) (.inr w) * V4tr (.inr w) (.inl j) = 0 := by
      intro w
      have hU : V4tr (.inr w) (.inl j) = 0 := rfl
      rw [hU, Int.mul_zero]
    rw [sumI_congr hc, sumI_zero]
  rw [hL, hR, Int.add_zero]

private theorem V4Mp_inl_inr (S : Fin 42 → Fin 42 → Int) (i : Fin 7) (o : Fin 42) :
    V4Mp S (.inl i) (.inr o) = 0 := by
  unfold V4Mp mulIx sumIx
  have hL : sumI (fun k : Fin 7 => Mp_block S (.inl i) (.inl k) * V4tr (.inl k) (.inr o)) =
      4 * g i o := by
    have hc : ∀ k, Mp_block S (.inl i) (.inl k) * V4tr (.inl k) (.inr o) =
        if k = i then 4 * g i o else 0 := by
      intro k
      have hM : Mp_block S (.inl i) (.inl k) = if i = k then 4 else 0 := rfl
      have hU : V4tr (.inl k) (.inr o) = g k o := rfl
      rw [hM, hU]
      if hk : k = i then
        rw [hk, if_pos rfl, if_pos rfl]
      else
        rw [if_neg (Ne.symm hk), Int.zero_mul, if_neg hk]
    rw [sumI_congr hc, sum_if7]
  have hR : sumI (fun w : Fin 42 => Mp_block S (.inl i) (.inr w) * V4tr (.inr w) (.inr o)) =
      (-4) * g i o := by
    have hc : ∀ w, Mp_block S (.inl i) (.inr w) * V4tr (.inr w) (.inr o) =
        ((-4) * g i w) * dl w o := by
      intro w
      have hM : Mp_block S (.inl i) (.inr w) = -g i w := rfl
      rw [hM, V4tr_inr_inr, ← Int.mul_assoc, neg_mul_four]
    rw [sumI_congr hc]
    exact mul_dl (fun _ w => (-4) * g i w) o o
  rw [hL, hR, ← Int.add_mul, Int.add_right_neg, Int.zero_mul]

private theorem V4Mp_inr_inl (S : Fin 42 → Fin 42 → Int) (o : Fin 42) (i : Fin 7) :
    V4Mp S (.inr o) (.inl i) = (-4) * g i o := by
  unfold V4Mp mulIx sumIx
  have hL : sumI (fun k : Fin 7 => Mp_block S (.inr o) (.inl k) * V4tr (.inl k) (.inl i)) =
      (-4) * g i o := by
    have hc : ∀ k, Mp_block S (.inr o) (.inl k) * V4tr (.inl k) (.inl i) =
        if k = i then (-4) * g i o else 0 := by
      intro k
      have hM : Mp_block S (.inr o) (.inl k) = -g k o := rfl
      have hU : V4tr (.inl k) (.inl i) = 4 * (if k = i then 1 else 0) := rfl
      rw [hM, hU]
      if hk : k = i then
        rw [hk, if_pos rfl, if_pos rfl, Int.mul_one, neg_mul_four]
      else
        rw [if_neg hk, Int.mul_zero, Int.mul_zero, if_neg hk]
    rw [sumI_congr hc, sum_if7]
  have hR : sumI (fun w : Fin 42 => Mp_block S (.inr o) (.inr w) * V4tr (.inr w) (.inl i)) = 0 := by
    have hc : ∀ w, Mp_block S (.inr o) (.inr w) * V4tr (.inr w) (.inl i) = 0 := by
      intro w
      have hU : V4tr (.inr w) (.inl i) = 0 := rfl
      rw [hU, Int.mul_zero]
    rw [sumI_congr hc, sumI_zero]
  rw [hL, hR, Int.add_zero]

private theorem V4Mp_inr_inr (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    V4Mp S (.inr o) (.inr o') = -G o o' + (12 * dl o o' - 4 * S o o') := by
  unfold V4Mp mulIx sumIx
  have hL : sumI (fun k : Fin 7 => Mp_block S (.inr o) (.inl k) * V4tr (.inl k) (.inr o')) =
      -G o o' := by
    have hc : ∀ k, Mp_block S (.inr o) (.inl k) * V4tr (.inl k) (.inr o') =
        -(g k o * g k o') := by
      intro k
      have hM : Mp_block S (.inr o) (.inl k) = -g k o := rfl
      have hU : V4tr (.inl k) (.inr o') = g k o' := rfl
      rw [hM, hU, ← Int.neg_mul]
    rw [sumI_congr hc, sumI_neg]
    unfold G
    rfl
  have hR : sumI (fun w : Fin 42 => Mp_block S (.inr o) (.inr w) * V4tr (.inr w) (.inr o')) =
      12 * dl o o' - 4 * S o o' := by
    have hc : ∀ w, Mp_block S (.inr o) (.inr w) * V4tr (.inr w) (.inr o') =
        4 * ((3 * dl o w - S o w) * dl w o') := by
      intro w
      have hM : Mp_block S (.inr o) (.inr w) = 3 * dl o w - S o w := rfl
      rw [hM, V4tr_inr_inr]
      ac_rfl
    rw [sumI_congr hc, sumI_mul_left]
    have hpick : sumI (fun w => (3 * dl o w - S o w) * dl w o') = 3 * dl o o' - S o o' :=
      mul_dl (fun o w => 3 * dl o w - S o w) o o'
    rw [hpick, Int.mul_sub, ← Int.mul_assoc, show (4 : Int) * 3 = 12 by decide]
  rw [hL, hR]

private theorem negG_MsS (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    -G o o' + (12 * dl o o' - 4 * S o o') = MsS S o o' := by
  rw [MsS_entry]
  unfold Gm
  omega

theorem V4Schur_inl_inl (S : Fin 42 → Fin 42 → Int) (i j : Fin 7) :
    V4Schur S (.inl i) (.inl j) = if i = j then 64 else 0 := by
  unfold V4Schur mulIx sumIx
  have hL : sumI (fun k : Fin 7 => V4 (.inl i) (.inl k) * V4Mp S (.inl k) (.inl j)) =
      if i = j then 64 else 0 := by
    have hc : ∀ k, V4 (.inl i) (.inl k) * V4Mp S (.inl k) (.inl j) =
        if k = i then (if i = j then 64 else 0) else 0 := by
      intro k
      have hV : V4 (.inl i) (.inl k) = 4 * (if i = k then 1 else 0) := rfl
      rw [hV, V4Mp_inl_inl]
      if hk : k = i then
        rw [hk, if_pos rfl, if_pos rfl, Int.mul_one]
        if hij : i = j then
          rw [if_pos hij, if_pos hij, show (4 : Int) * 16 = 64 by decide]
        else
          rw [if_neg hij, if_neg hij, Int.mul_zero]
      else
        rw [if_neg (Ne.symm hk), Int.mul_zero, Int.zero_mul, if_neg hk]
    rw [sumI_congr hc, sum_if7]
  have hR : sumI (fun w : Fin 42 => V4 (.inl i) (.inr w) * V4Mp S (.inr w) (.inl j)) = 0 := by
    have hc : ∀ w, V4 (.inl i) (.inr w) * V4Mp S (.inr w) (.inl j) = 0 := by
      intro w
      have hV : V4 (.inl i) (.inr w) = 0 := rfl
      rw [hV, Int.zero_mul]
    rw [sumI_congr hc, sumI_zero]
  rw [hL, hR, Int.add_zero]

theorem V4Schur_inl_inr (S : Fin 42 → Fin 42 → Int) (i : Fin 7) (o : Fin 42) :
    V4Schur S (.inl i) (.inr o) = 0 := by
  unfold V4Schur mulIx sumIx
  have hL : sumI (fun k : Fin 7 => V4 (.inl i) (.inl k) * V4Mp S (.inl k) (.inr o)) = 0 := by
    have hc : ∀ k, V4 (.inl i) (.inl k) * V4Mp S (.inl k) (.inr o) = 0 := by
      intro k
      rw [V4Mp_inl_inr, Int.mul_zero]
    rw [sumI_congr hc, sumI_zero]
  have hR : sumI (fun w : Fin 42 => V4 (.inl i) (.inr w) * V4Mp S (.inr w) (.inr o)) = 0 := by
    have hc : ∀ w, V4 (.inl i) (.inr w) * V4Mp S (.inr w) (.inr o) = 0 := by
      intro w
      have hV : V4 (.inl i) (.inr w) = 0 := rfl
      rw [hV, Int.zero_mul]
    rw [sumI_congr hc, sumI_zero]
  rw [hL, hR, Int.add_zero]

theorem V4Schur_inr_inl (S : Fin 42 → Fin 42 → Int) (o : Fin 42) (i : Fin 7) :
    V4Schur S (.inr o) (.inl i) = 0 := by
  unfold V4Schur mulIx sumIx
  have hL : sumI (fun k : Fin 7 => V4 (.inr o) (.inl k) * V4Mp S (.inl k) (.inl i)) =
      16 * g i o := by
    have hc : ∀ k, V4 (.inr o) (.inl k) * V4Mp S (.inl k) (.inl i) =
        if k = i then 16 * g i o else 0 := by
      intro k
      have hV : V4 (.inr o) (.inl k) = g k o := rfl
      rw [hV, V4Mp_inl_inl]
      if hk : k = i then
        rw [hk, if_pos rfl, if_pos rfl, Int.mul_comm]
      else
        rw [if_neg hk, Int.mul_zero, if_neg hk]
    rw [sumI_congr hc, sum_if7]
  have hR : sumI (fun w : Fin 42 => V4 (.inr o) (.inr w) * V4Mp S (.inr w) (.inl i)) =
      (-16) * g i o := by
    have hc : ∀ w, V4 (.inr o) (.inr w) * V4Mp S (.inr w) (.inl i) =
        dl o w * ((-16) * g i w) := by
      intro w
      rw [V4_inr_inr, V4Mp_inr_inl]
      ac_rfl
    rw [sumI_congr hc]
    exact dl_mul (fun w _ => (-16) * g i w) o o
  rw [hL, hR, ← Int.add_mul, show (16 : Int) + -16 = 0 by decide, Int.zero_mul]

theorem V4Schur_inr_inr (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    V4Schur S (.inr o) (.inr o') = 4 * MsS S o o' := by
  unfold V4Schur mulIx sumIx
  have hL : sumI (fun k : Fin 7 => V4 (.inr o) (.inl k) * V4Mp S (.inl k) (.inr o')) = 0 := by
    have hc : ∀ k, V4 (.inr o) (.inl k) * V4Mp S (.inl k) (.inr o') = 0 := by
      intro k
      rw [V4Mp_inl_inr, Int.mul_zero]
    rw [sumI_congr hc, sumI_zero]
  have hR : sumI (fun w : Fin 42 => V4 (.inr o) (.inr w) * V4Mp S (.inr w) (.inr o')) =
      4 * (-G o o' + (12 * dl o o' - 4 * S o o')) := by
    have hc : ∀ w, V4 (.inr o) (.inr w) * V4Mp S (.inr w) (.inr o') =
        4 * (dl o w * V4Mp S (.inr w) (.inr o')) := by
      intro w
      rw [V4_inr_inr, ← Int.mul_assoc]
    rw [sumI_congr hc, sumI_mul_left]
    have hpick := dl_mul (fun w o' => V4Mp S (.inr w) (.inr o')) o o'
    rw [hpick, V4Mp_inr_inr]
  rw [hL, hR, Int.zero_add, negG_MsS]

theorem V4Schur_block (S : Fin 42 → Fin 42 → Int) (x y : Ix) :
    V4Schur S x y =
      match x, y with
      | .inl i, .inl j => if i = j then 64 else 0
      | .inl _, .inr _ => 0
      | .inr _, .inl _ => 0
      | .inr o, .inr o' => 4 * MsS S o o' := by
  cases x with
  | inl i =>
    cases y with
    | inl j => exact V4Schur_inl_inl S i j
    | inr o => exact V4Schur_inl_inr S i o
  | inr o =>
    cases y with
    | inl i => exact V4Schur_inr_inl S o i
    | inr o' => exact V4Schur_inr_inr S o o'

def inv4_343 : Nat := 86

def scale7 : Nat := 43

def scale42 : Nat := 171

theorem inv4_343_spec : 4 * inv4_343 % 343 = 1 := by decide

theorem four_mul_257_mod343 : 4 * 257 % 343 = 342 := by decide

theorem scale7_spec : 64 * scale7 * scale7 % 343 = 1 := by decide

theorem scale42_spec : 4 * scale42 * scale42 % 343 = 1 := by decide

private theorem dvd343_zero : (343 : Int) ∣ 0 :=
  ⟨0, (Int.mul_zero (343 : Int)).symm⟩

theorem V4Schur_inl_inl_mod343 (S : Fin 42 → Fin 42 → Int) (i j : Fin 7) :
    (343 : Int) ∣ V4Schur S (.inl i) (.inl j) * ((86 : Int) * 86 * 86) -
      (if i = j then 1 else 0) := by
  rw [V4Schur_inl_inl]
  if hij : i = j then
    rw [if_pos hij, if_pos hij]
    exact ⟨118681, by decide⟩
  else
    rw [if_neg hij, if_neg hij, Int.zero_mul, Int.sub_zero]
    exact dvd343_zero

theorem V4Schur_inr_inr_mod343 (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    (343 : Int) ∣ V4Schur S (.inr o) (.inr o') * 86 - MsS S o o' := by
  rw [V4Schur_inr_inr]
  have hpull : (4 * MsS S o o') * 86 - MsS S o o' = (4 * 86 - 1) * MsS S o o' := by
    have hcomm : (4 * MsS S o o') * 86 = (4 * 86) * MsS S o o' := by
      rw [Int.mul_assoc, Int.mul_comm (MsS S o o') 86, ← Int.mul_assoc]
    rw [hcomm, factor_sub_one]
  rw [hpull, show (4 : Int) * 86 - 1 = 343 by decide]
  exact ⟨MsS S o o', rfl⟩

theorem V4Schur_inl_inr_mod343 (S : Fin 42 → Fin 42 → Int) (i : Fin 7) (o : Fin 42) :
    (343 : Int) ∣ V4Schur S (.inl i) (.inr o) := by
  rw [V4Schur_inl_inr]
  exact dvd343_zero

theorem V4Schur_inr_inl_mod343 (S : Fin 42 → Fin 42 → Int) (o : Fin 42) (i : Fin 7) :
    (343 : Int) ∣ V4Schur S (.inr o) (.inl i) := by
  rw [V4Schur_inr_inl]
  exact dvd343_zero

def sigma : Ix → Int
  | .inl _ => scale7
  | .inr _ => scale42

def Wblk : Ix → Ix → Int
  | x, y => sigma x * V4 x y

def Wtr : Ix → Ix → Int
  | x, y => V4tr x y * sigma y

def Wtarget (S : Fin 42 → Fin 42 → Int) : Ix → Ix → Int
  | .inl i, .inl j => if i = j then 1 else 0
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr o, .inr o' => MsS S o o'

private theorem sumIx_congr {f g : Ix → Int} (h : ∀ z, f z = g z) : sumIx f = sumIx g := by
  unfold sumIx
  rw [sumI_congr (fun i => h (.inl i)), sumI_congr (fun o => h (.inr o))]

private theorem sumIx_mul_left (c : Int) (f : Ix → Int) :
    sumIx (fun z => c * f z) = c * sumIx f := by
  unfold sumIx
  rw [sumI_mul_left, sumI_mul_left, ← Int.mul_add]

private theorem sumIx_mul_right (f : Ix → Int) (c : Int) :
    sumIx (fun z => f z * c) = sumIx f * c := by
  unfold sumIx
  rw [sumI_mul_right, sumI_mul_right, Int.add_mul]

private theorem WMp_scale (S : Fin 42 → Fin 42 → Int) (z y : Ix) :
    mulIx (Mp_block S) Wtr z y = mulIx (Mp_block S) V4tr z y * sigma y := by
  unfold mulIx
  have hc : ∀ w, Mp_block S z w * Wtr w y = Mp_block S z w * V4tr w y * sigma y := by
    intro w
    have hW : Wtr w y = V4tr w y * sigma y := rfl
    rw [hW, ← Int.mul_assoc]
  rw [sumIx_congr hc, sumIx_mul_right]

def WSchur (S : Fin 42 → Fin 42 → Int) : Ix → Ix → Int :=
  mulIx Wblk (mulIx (Mp_block S) Wtr)

private theorem WSchur_factor (S : Fin 42 → Fin 42 → Int) (x y : Ix) :
    WSchur S x y = sigma x * sigma y * V4Schur S x y := by
  unfold WSchur
  have hc : ∀ z, Wblk x z * mulIx (Mp_block S) Wtr z y =
      (sigma x * sigma y) * (V4 x z * V4Mp S z y) := by
    intro z
    have hW : Wblk x z = sigma x * V4 x z := rfl
    rw [hW, WMp_scale]
    ac_rfl
  have hmul : mulIx Wblk (mulIx (Mp_block S) Wtr) x y =
      sumIx (fun z => Wblk x z * mulIx (Mp_block S) Wtr z y) := rfl
  rw [hmul, sumIx_congr hc, sumIx_mul_left]
  unfold V4Schur V4Mp mulIx
  rfl

theorem W_isometry_mod343 (S : Fin 42 → Fin 42 → Int) (x y : Ix) :
    (343 : Int) ∣ WSchur S x y - Wtarget S x y := by
  rw [WSchur_factor]
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      rw [V4Schur_inl_inl]
      have hsi : sigma (.inl i) = (scale7 : Int) := rfl
      have hsj : sigma (.inl j) = (scale7 : Int) := rfl
      have ht : Wtarget S (.inl i) (.inl j) = if i = j then 1 else 0 := rfl
      rw [hsi, hsj, ht]
      unfold scale7
      if hij : i = j then
        rw [if_pos hij, if_pos hij]
        exact ⟨345, by decide⟩
      else
        rw [if_neg hij, if_neg hij, Int.mul_zero, Int.sub_zero]
        exact dvd343_zero
    | inr o =>
      rw [V4Schur_inl_inr]
      have ht : Wtarget S (.inl i) (.inr o) = 0 := rfl
      rw [ht, Int.mul_zero, Int.sub_self]
      exact dvd343_zero
  | inr o =>
    cases y with
    | inl i =>
      rw [V4Schur_inr_inl]
      have ht : Wtarget S (.inr o) (.inl i) = 0 := rfl
      rw [ht, Int.mul_zero, Int.sub_self]
      exact dvd343_zero
    | inr o' =>
      rw [V4Schur_inr_inr]
      have hso : sigma (.inr o) = (scale42 : Int) := rfl
      have hso' : sigma (.inr o') = (scale42 : Int) := rfl
      have ht : Wtarget S (.inr o) (.inr o') = MsS S o o' := rfl
      rw [hso, hso', ht]
      have hpull : (scale42 : Int) * scale42 * (4 * MsS S o o') - MsS S o o' =
          ((scale42 : Int) * scale42 * 4 - 1) * MsS S o o' := by
        have hcomm : (scale42 : Int) * scale42 * (4 * MsS S o o') =
            ((scale42 : Int) * scale42 * 4) * MsS S o o' := by ac_rfl
        rw [hcomm, factor_sub_one]
      rw [hpull, show ((scale42 : Int) * scale42 * 4 - 1) = 343 * 341 by unfold scale42; decide]
      exact ⟨341 * MsS S o o', by rw [Int.mul_assoc]⟩

/-! ## Part 3. Four-tier line classifier -/

def hasStar (Q : Fin 42 → Fin 42 → Nat) (v : Fin 7) : Bool :=
  (List.finRange 42).any fun o1 =>
    (List.finRange 42).any fun o2 =>
      decide (E v o1 = 1) && decide (E v o2 = 1) && decide (o1 ≠ mate o2) &&
        decide (Q o1 o2 = 2)

def hasK1 (Q : Fin 42 → Fin 42 → Nat) (v : Fin 7) : Bool :=
  (List.finRange 42).any fun o =>
    decide (E v o = 1) && decide (Q o (mate o) = 1)

def hasC4 (Q : Fin 42 → Fin 42 → Nat) (v : Fin 7) : Bool :=
  (List.finRange 42).any fun a =>
    (List.finRange 42).any fun b =>
      (List.finRange 42).any fun c =>
        (List.finRange 42).any fun d =>
          decide (E v a = 1) && decide (E v b = 1) && decide (E v c = 1) &&
            decide (E v d = 1) && decide (a ≠ b) && decide (a ≠ c) && decide (a ≠ d) &&
            decide (b ≠ c) && decide (b ≠ d) && decide (c ≠ d) && decide (Q a b = 1) &&
            decide (Q b c = 1) && decide (Q c d = 1) && decide (Q d a = 1)

def lineTier (Q : Fin 42 → Fin 42 → Nat) (v : Fin 7) : Nat :=
  if hasStar Q v then 0 else if hasK1 Q v then 1 else if hasC4 Q v then 2 else 3

private theorem band_left (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · cases b
    · cases h
    · exact ⟨rfl, rfl⟩

theorem hasStar_iff (Q : Fin 42 → Fin 42 → Nat) (v : Fin 7) :
    hasStar Q v = true ↔
      ∃ o1 o2 : Fin 42, E v o1 = 1 ∧ E v o2 = 1 ∧ o1 ≠ mate o2 ∧ Q o1 o2 = 2 := by
  unfold hasStar
  constructor
  · intro h
    obtain ⟨o1, _, h1⟩ := List.any_eq_true.mp h
    obtain ⟨o2, _, h2⟩ := List.any_eq_true.mp h1
    obtain ⟨habc, hd⟩ := band_left _ _ h2
    obtain ⟨hab, hc⟩ := band_left _ _ habc
    obtain ⟨ha, hb⟩ := band_left _ _ hab
    exact ⟨o1, o2, of_decide_eq_true ha, of_decide_eq_true hb, of_decide_eq_true hc,
      of_decide_eq_true hd⟩
  · intro ⟨o1, o2, h1, h2, h3, h4⟩
    rw [List.any_eq_true]
    refine ⟨o1, List.mem_finRange o1, ?_⟩
    rw [List.any_eq_true]
    refine ⟨o2, List.mem_finRange o2, ?_⟩
    rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4]
    rfl

theorem hasK1_iff (Q : Fin 42 → Fin 42 → Nat) (v : Fin 7) :
    hasK1 Q v = true ↔ ∃ o : Fin 42, E v o = 1 ∧ Q o (mate o) = 1 := by
  unfold hasK1
  constructor
  · intro h
    obtain ⟨o, _, ho⟩ := List.any_eq_true.mp h
    obtain ⟨ha, hb⟩ := band_left _ _ ho
    exact ⟨o, of_decide_eq_true ha, of_decide_eq_true hb⟩
  · intro ⟨o, h1, h2⟩
    rw [List.any_eq_true]
    refine ⟨o, List.mem_finRange o, ?_⟩
    rw [decide_eq_true h1, decide_eq_true h2]
    rfl

theorem hasC4_iff (Q : Fin 42 → Fin 42 → Nat) (v : Fin 7) :
    hasC4 Q v = true ↔
      ∃ a b c d : Fin 42, E v a = 1 ∧ E v b = 1 ∧ E v c = 1 ∧ E v d = 1 ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        Q a b = 1 ∧ Q b c = 1 ∧ Q c d = 1 ∧ Q d a = 1 := by
  unfold hasC4
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h
    obtain ⟨b, _, hb⟩ := List.any_eq_true.mp ha
    obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hb
    obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hc
    obtain ⟨r1, p14⟩ := band_left _ _ hd
    obtain ⟨r2, p13⟩ := band_left _ _ r1
    obtain ⟨r3, p12⟩ := band_left _ _ r2
    obtain ⟨r4, p11⟩ := band_left _ _ r3
    obtain ⟨r5, p10⟩ := band_left _ _ r4
    obtain ⟨r6, p9⟩ := band_left _ _ r5
    obtain ⟨r7, p8⟩ := band_left _ _ r6
    obtain ⟨r8, p7⟩ := band_left _ _ r7
    obtain ⟨r9, p6⟩ := band_left _ _ r8
    obtain ⟨r10, p5⟩ := band_left _ _ r9
    obtain ⟨r11, p4⟩ := band_left _ _ r10
    obtain ⟨r12, p3⟩ := band_left _ _ r11
    obtain ⟨p1, p2⟩ := band_left _ _ r12
    exact ⟨a, b, c, d, of_decide_eq_true p1, of_decide_eq_true p2, of_decide_eq_true p3,
      of_decide_eq_true p4, of_decide_eq_true p5, of_decide_eq_true p6, of_decide_eq_true p7,
      of_decide_eq_true p8, of_decide_eq_true p9, of_decide_eq_true p10, of_decide_eq_true p11,
      of_decide_eq_true p12, of_decide_eq_true p13, of_decide_eq_true p14⟩
  · intro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    rw [List.any_eq_true]
    refine ⟨a, List.mem_finRange a, ?_⟩
    rw [List.any_eq_true]
    refine ⟨b, List.mem_finRange b, ?_⟩
    rw [List.any_eq_true]
    refine ⟨c, List.mem_finRange c, ?_⟩
    rw [List.any_eq_true]
    refine ⟨d, List.mem_finRange d, ?_⟩
    rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4,
      decide_eq_true h5, decide_eq_true h6, decide_eq_true h7, decide_eq_true h8,
      decide_eq_true h9, decide_eq_true h10, decide_eq_true h11, decide_eq_true h12,
      decide_eq_true h13, decide_eq_true h14]
    rfl

def argminAux {n : Nat} (f : Fin n → Nat) (best : Fin n) : List (Fin n) → Fin n
  | [] => best
  | i :: rest => argminAux f (if f i < f best then i else best) rest

private theorem argminAux_le {n : Nat} (f : Fin n → Nat) (best : Fin n) (l : List (Fin n)) :
    (∀ j, j ∈ l → f (argminAux f best l) ≤ f j) ∧ f (argminAux f best l) ≤ f best := by
  induction l generalizing best with
  | nil =>
    unfold argminAux
    refine ⟨?_, Nat.le_refl _⟩
    intro j hj
    cases hj
  | cons i rest ih =>
    if hlt : f i < f best then
      unfold argminAux
      rw [if_pos hlt]
      obtain ⟨hrest, hbest⟩ := ih i
      refine ⟨?_, Nat.le_trans hbest (Nat.le_of_lt hlt)⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hbest
      · exact hrest j hj
    else
      unfold argminAux
      rw [if_neg hlt]
      obtain ⟨hrest, hbest⟩ := ih best
      refine ⟨?_, hbest⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Nat.le_trans hbest (Nat.le_of_not_lt hlt)
      · exact hrest j hj

theorem exists_min_lineTier (Q : Fin 42 → Fin 42 → Nat) :
    ∃ v0 : Fin 7, ∀ v : Fin 7, lineTier Q v0 ≤ lineTier Q v := by
  have h := argminAux_le (lineTier Q) (⟨0, by decide⟩ : Fin 7) (List.finRange 7)
  exact ⟨argminAux (lineTier Q) ⟨0, by decide⟩ (List.finRange 7),
    fun v => h.1 v (List.mem_finRange v)⟩

private theorem tier_of_star (Q : Fin 42 → Fin 42 → Nat) (v : Fin 7) (h : hasStar Q v = true) :
    lineTier Q v = 0 := by
  unfold lineTier
  rw [if_pos h]

private theorem tier_le_k1 (Q : Fin 42 → Fin 42 → Nat) (v : Fin 7) (h : hasK1 Q v = true) :
    lineTier Q v ≤ 1 := by
  unfold lineTier
  if hs : hasStar Q v then
    rw [if_pos hs]
    exact Nat.zero_le 1
  else
    rw [if_neg hs, if_pos h]
    exact Nat.le_refl 1

private theorem tier_le_c4 (Q : Fin 42 → Fin 42 → Nat) (v : Fin 7) (h : hasC4 Q v = true) :
    lineTier Q v ≤ 2 := by
  unfold lineTier
  if hs : hasStar Q v then
    rw [if_pos hs]
    exact Nat.zero_le 2
  else if hk : hasK1 Q v then
    rw [if_neg hs, if_pos hk]
    exact Nat.le_succ 1
  else
    rw [if_neg hs, if_neg hk, if_pos h]
    exact Nat.le_refl 2

theorem hier_consequences_of_min (Q : Fin 42 → Fin 42 → Nat)
    (hmin : ∀ v : Fin 7, lineTier Q 0 ≤ lineTier Q v) :
    (1 ≤ lineTier Q 0 → ∀ v, hasStar Q v = false) ∧
    (2 ≤ lineTier Q 0 → (∀ v, hasStar Q v = false) ∧ (∀ v, hasK1 Q v = false)) ∧
    (lineTier Q 0 = 3 → (∀ v, hasStar Q v = false) ∧ (∀ v, hasK1 Q v = false) ∧
      (∀ v, hasC4 Q v = false)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hge v
    cases hv : hasStar Q v with
    | false => rfl
    | true =>
      have hle := hmin v
      rw [tier_of_star Q v hv] at hle
      have hz : lineTier Q 0 = 0 := Nat.eq_zero_of_le_zero hle
      rw [hz] at hge
      exact absurd hge (Nat.not_succ_le_zero 0)
  · intro hge
    have h1 : 1 ≤ lineTier Q 0 := Nat.le_of_succ_le hge
    refine ⟨?_, ?_⟩
    · intro v
      cases hv : hasStar Q v with
      | false => rfl
      | true =>
        have hle := hmin v
        rw [tier_of_star Q v hv] at hle
        have hz : lineTier Q 0 = 0 := Nat.eq_zero_of_le_zero hle
        rw [hz] at h1
        exact absurd h1 (Nat.not_succ_le_zero 0)
    · intro v
      cases hv : hasK1 Q v with
      | false => rfl
      | true =>
        exact absurd (Nat.le_trans hge (Nat.le_trans (hmin v) (tier_le_k1 Q v hv)))
          (Nat.not_succ_le_self 1)
  · intro h3
    have h2 : 2 ≤ lineTier Q 0 := by
      rw [h3]
      exact Nat.le_succ 2
    have h1 : 1 ≤ lineTier Q 0 := Nat.le_of_succ_le h2
    refine ⟨?_, ?_, ?_⟩
    · intro v
      cases hv : hasStar Q v with
      | false => rfl
      | true =>
        have hle := hmin v
        rw [tier_of_star Q v hv] at hle
        have hz : lineTier Q 0 = 0 := Nat.eq_zero_of_le_zero hle
        rw [hz] at h1
        exact absurd h1 (Nat.not_succ_le_zero 0)
    · intro v
      cases hv : hasK1 Q v with
      | false => rfl
      | true =>
        exact absurd (Nat.le_trans h2 (Nat.le_trans (hmin v) (tier_le_k1 Q v hv)))
          (Nat.not_succ_le_self 1)
    · intro v
      cases hv : hasC4 Q v with
      | false => rfl
      | true =>
        have hle := Nat.le_trans (hmin v) (tier_le_c4 Q v hv)
        rw [h3] at hle
        exact absurd hle (Nat.not_succ_le_self 2)

#print axioms lagrange_gram
#print axioms emod7_cases
#print axioms sq_mod7
#print axioms leg49_minor_qr7
#print axioms anisotropicCheck_ok
#print axioms anisotropic_qr7
#print axioms val7_odd_mod343
#print axioms mod49_invariance_step
#print axioms mod49_invariance_emod
#print axioms V4Schur_inl_inl
#print axioms V4Schur_inl_inr
#print axioms V4Schur_inr_inl
#print axioms V4Schur_inr_inr
#print axioms V4Schur_block
#print axioms inv4_343_spec
#print axioms four_mul_257_mod343
#print axioms scale7_spec
#print axioms scale42_spec
#print axioms V4Schur_inl_inl_mod343
#print axioms V4Schur_inr_inr_mod343
#print axioms V4Schur_inl_inr_mod343
#print axioms V4Schur_inr_inl_mod343
#print axioms W_isometry_mod343
#print axioms hasStar_iff
#print axioms hasK1_iff
#print axioms hasC4_iff
#print axioms exists_min_lineTier
#print axioms hier_consequences_of_min

end Z2D1Reduction
end Matrix99
