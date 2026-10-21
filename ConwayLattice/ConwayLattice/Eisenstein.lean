/-
  ConwayLattice/Eisenstein.lean

  The Eisenstein integers ℤ[ω], ω² + ω + 1 = 0, as a Euclidean domain with the
  conjugation ω ↦ ω², the reduction `rho : ℤ[ω] →+* ZMod 3` (ω ↦ 1) and the
  embedding `toC : ℤ[ω] →+* ℂ`.  Used by `ConwayLattice/Discriminant.lean`.
-/
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace ConwayLattice

/-- `⟨a, b⟩` is `a + b ω`. -/
@[ext] structure Eis where
  re : ℤ
  im : ℤ
deriving DecidableEq

namespace Eis

instance : Zero Eis := ⟨⟨0, 0⟩⟩
instance : One Eis := ⟨⟨1, 0⟩⟩
instance : Add Eis := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg Eis := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub Eis := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul Eis :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
instance : SMul ℕ Eis := ⟨fun n x => ⟨n * x.re, n * x.im⟩⟩
instance : SMul ℤ Eis := ⟨fun n x => ⟨n * x.re, n * x.im⟩⟩
instance : NatCast Eis := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast Eis := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : Eis).re = 0 := rfl
@[simp] lemma zero_im : (0 : Eis).im = 0 := rfl
@[simp] lemma one_re : (1 : Eis).re = 1 := rfl
@[simp] lemma one_im : (1 : Eis).im = 0 := rfl
@[simp] lemma add_re (x y : Eis) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : Eis) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : Eis) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : Eis) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : Eis) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : Eis) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : Eis) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : Eis) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] lemma nsmul_re (n : ℕ) (x : Eis) : (n • x).re = n * x.re := rfl
@[simp] lemma nsmul_im (n : ℕ) (x : Eis) : (n • x).im = n * x.im := rfl
@[simp] lemma zsmul_re (n : ℤ) (x : Eis) : (n • x).re = n * x.re := rfl
@[simp] lemma zsmul_im (n : ℤ) (x : Eis) : (n • x).im = n * x.im := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : Eis).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : Eis).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : Eis).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : Eis).im = 0 := rfl

instance : CommRing Eis where
  add_assoc := by intros; ext <;> simp <;> ring
  zero_add := by intros; ext <;> simp
  add_zero := by intros; ext <;> simp
  nsmul n x := n • x
  nsmul_zero := by intros; ext <;> simp
  nsmul_succ := by intros; ext <;> simp <;> ring
  zsmul n x := n • x
  zsmul_zero' := by intros; ext <;> simp
  zsmul_succ' := by intros; ext <;> simp <;> ring
  zsmul_neg' := by intros; ext <;> simp [Int.negSucc_eq] <;> ring
  add_comm := by intros; ext <;> simp <;> ring
  mul_assoc := by intros; ext <;> simp <;> ring
  one_mul := by intros; ext <;> simp
  mul_one := by intros; ext <;> simp
  left_distrib := by intros; ext <;> simp <;> ring
  right_distrib := by intros; ext <;> simp <;> ring
  zero_mul := by intros; ext <;> simp
  mul_zero := by intros; ext <;> simp
  neg_add_cancel := by intros; ext <;> simp
  sub_eq_add_neg := by intros; ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ := by intros; ext <;> simp
  intCast_ofNat := by intros; ext <;> simp
  intCast_negSucc := by intros; ext <;> simp [Int.negSucc_eq] <;> ring
  mul_comm := by intros; ext <;> simp <;> ring
  npow := npowRec

instance : Nontrivial Eis := ⟨⟨0, 1, fun h => by simpa using congrArg Eis.re h⟩⟩

/-- `ω`. -/
def w : Eis := ⟨0, 1⟩

lemma w_sq : w * w = -1 - w := by ext <;> simp [w]

lemma one_add_w_add_w_sq : 1 + w + w * w = 0 := by ext <;> simp [w]

lemma eq_re_add_im (x : Eis) : x = (x.re : Eis) + (x.im : Eis) * w := by
  ext <;> simp [w]

/-! ### Conjugation -/

instance : Star Eis := ⟨fun x => ⟨x.re - x.im, -x.im⟩⟩

@[simp] lemma star_re (x : Eis) : (star x).re = x.re - x.im := rfl
@[simp] lemma star_im (x : Eis) : (star x).im = -x.im := rfl

instance : StarRing Eis where
  star_involutive := by intro x; ext <;> simp
  star_mul := by intro x y; ext <;> simp <;> ring
  star_add := by intro x y; ext <;> simp <;> ring

lemma star_w : star w = w * w := by ext <;> simp [w]

/-- A conjugation-fixed element is an integer. -/
lemma eq_intCast_of_star_eq (x : Eis) (h : star x = x) : x = (x.re : Eis) := by
  have him : x.im = 0 := by
    have := congrArg Eis.im h
    simp at this
    omega
  ext <;> simp [him]

/-! ### Norm and Euclidean division -/

/-- The norm `a² - ab + b²`. -/
def nrm (x : Eis) : ℤ := x.re * x.re - x.re * x.im + x.im * x.im

lemma mul_star_self (x : Eis) : x * star x = (nrm x : Eis) := by
  ext <;> simp [nrm] <;> ring

lemma nrm_mul (x y : Eis) : nrm (x * y) = nrm x * nrm y := by
  simp only [nrm, mul_re, mul_im]; ring

lemma nrm_star (x : Eis) : nrm (star x) = nrm x := by
  simp only [nrm, star_re, star_im]; ring

lemma nrm_nonneg (x : Eis) : 0 ≤ nrm x := by
  unfold nrm; nlinarith [sq_nonneg (x.re - x.im), sq_nonneg x.re, sq_nonneg x.im]

lemma nrm_eq_zero {x : Eis} (h : nrm x = 0) : x = 0 := by
  unfold nrm at h
  have h1 : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
  have h2 : x.re = 0 := by subst_vars; nlinarith [sq_nonneg x.re]
  ext <;> simp [h1, h2]

lemma nrm_pos {x : Eis} (h : x ≠ 0) : 0 < nrm x :=
  lt_of_le_of_ne (nrm_nonneg x) (fun e => h (nrm_eq_zero e.symm))

/-- Nearest integer to `p / n` for `n > 0`. -/
def rnd (p n : ℤ) : ℤ := (2 * p + n) / (2 * n)

lemma rnd_spec (p n : ℤ) (hn : 0 < n) :
    -n ≤ 2 * (p - n * rnd p n) ∧ 2 * (p - n * rnd p n) ≤ n := by
  unfold rnd
  have h2n : (0 : ℤ) < 2 * n := by omega
  have hdm := Int.mul_ediv_add_emod (2 * p + n) (2 * n)
  have hlo := Int.emod_nonneg (2 * p + n) (ne_of_gt h2n)
  have hhi := Int.emod_lt_of_pos (2 * p + n) h2n
  constructor <;> nlinarith

/-- Quotient: round `x * star y / nrm y` coordinatewise. -/
def quo (x y : Eis) : Eis :=
  if y = 0 then 0 else ⟨rnd (x * star y).re (nrm y), rnd (x * star y).im (nrm y)⟩

/-- Remainder. -/
def rem (x y : Eis) : Eis := x - y * quo x y

lemma nrm_rem_lt (x : Eis) {y : Eis} (hy : y ≠ 0) : nrm (rem x y) < nrm y := by
  have hn := nrm_pos hy
  set n := nrm y with hn_def
  set p := x * star y with hp
  set q : Eis := ⟨rnd p.re n, rnd p.im n⟩ with hq
  have hquo : quo x y = q := by simp [quo, hy, hq, hp, hn_def]
  have hkey : rem x y * star y = ⟨p.re - n * q.re, p.im - n * q.im⟩ := by
    unfold rem
    rw [hquo, sub_mul, mul_comm y q, mul_assoc, mul_star_self, ← hp]
    ext <;> simp [← hn_def] <;> ring
  obtain ⟨h1, h2⟩ := rnd_spec p.re n hn
  obtain ⟨h3, h4⟩ := rnd_spec p.im n hn
  have hnorm : nrm (rem x y) * n = nrm ⟨p.re - n * q.re, p.im - n * q.im⟩ := by
    rw [← hkey, nrm_mul, nrm_star]
  set e1 := p.re - n * q.re
  set e2 := p.im - n * q.im
  have he1 : -n ≤ 2 * e1 ∧ 2 * e1 ≤ n := ⟨h1, h2⟩
  have he2 : -n ≤ 2 * e2 ∧ 2 * e2 ≤ n := ⟨h3, h4⟩
  have hb : 4 * nrm (⟨e1, e2⟩ : Eis) ≤ 3 * (n * n) := by
    simp only [nrm]
    nlinarith [mul_nonneg (sub_nonneg.mpr he1.2) (sub_nonneg.mpr he2.2),
      mul_nonneg (sub_nonneg.mpr he1.2) (by linarith [he2.1] : (0 : ℤ) ≤ 2 * e2 + n),
      mul_nonneg (by linarith [he1.1] : (0 : ℤ) ≤ 2 * e1 + n) (sub_nonneg.mpr he2.2),
      mul_nonneg (by linarith [he1.1] : (0 : ℤ) ≤ 2 * e1 + n)
        (by linarith [he2.1] : (0 : ℤ) ≤ 2 * e2 + n)]
  have hr0 := nrm_nonneg (rem x y)
  nlinarith

instance : EuclideanDomain Eis where
  quotient := quo
  quotient_zero := by intro a; simp [quo]
  remainder := rem
  quotient_mul_add_remainder_eq := by intro a b; simp [rem]
  r := fun a b => (nrm a).natAbs < (nrm b).natAbs
  r_wellFounded := (measure fun a => (nrm a).natAbs).wf
  remainder_lt := by
    intro a b hb
    have h1 := nrm_rem_lt a hb
    have h2 := nrm_nonneg (rem a b)
    show (nrm (rem a b)).natAbs < (nrm b).natAbs
    omega
  mul_left_not_lt := by
    intro a b hb
    have hb1 : 1 ≤ nrm b := nrm_pos hb
    have ha := nrm_nonneg a
    show ¬ (nrm (a * b)).natAbs < (nrm a).natAbs
    rw [nrm_mul]
    have : nrm a ≤ nrm a * nrm b := by nlinarith
    have h0 : 0 ≤ nrm a * nrm b := by nlinarith
    omega

/-- An integer that divides another integer in ℤ[ω] divides it in ℤ. -/
lemma intCast_dvd_intCast {m n : ℤ} (h : (m : Eis) ∣ (n : Eis)) : m ∣ n := by
  obtain ⟨c, hc⟩ := h
  have hre := congrArg Eis.re hc
  simp at hre
  exact ⟨c.re, hre⟩

/-! ### Reduction modulo 1 - ω -/

/-- `ρ (a + b ω) = a + b` in `ZMod 3`. -/
def rho : Eis →+* ZMod 3 where
  toFun x := ((x.re + x.im : ℤ) : ZMod 3)
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im]
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination (-(x.im : ZMod 3) * (y.im : ZMod 3)) * h3
  map_zero' := by simp
  map_add' x y := by simp only [add_re, add_im]; push_cast; ring

lemma rho_apply (x : Eis) : rho x = ((x.re + x.im : ℤ) : ZMod 3) := rfl

@[simp] lemma rho_star (x : Eis) : rho (star x) = rho x := by
  simp only [rho_apply, star_re, star_im]
  push_cast
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination (-(x.im : ZMod 3)) * h3

@[simp] lemma rho_w : rho w = 1 := by simp [rho_apply, w]

@[simp] lemma rho_intCast (n : ℤ) : rho (n : Eis) = (n : ZMod 3) := by simp [rho_apply]

/-! ### Embedding into ℂ -/

/-- `ω` in ℂ. -/
noncomputable def wC : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma wC_sq : wC * wC = -1 - wC := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [wC] <;> nlinarith [h3]

lemma conj_wC : (starRingEnd ℂ) wC = -1 - wC := by
  apply Complex.ext <;> simp [wC] <;> ring

/-- `a + b ω ↦ a + b ωℂ`. -/
noncomputable def toC : Eis →+* ℂ where
  toFun x := (x.re : ℂ) + (x.im : ℂ) * wC
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im]
    push_cast
    linear_combination (-((x.im : ℂ) * (y.im : ℂ))) * wC_sq
  map_zero' := by simp
  map_add' x y := by simp only [add_re, add_im]; push_cast; ring

lemma toC_apply (x : Eis) : toC x = (x.re : ℂ) + (x.im : ℂ) * wC := rfl

lemma toC_star (x : Eis) : toC (star x) = star (toC x) := by
  rw [toC_apply, toC_apply, Complex.star_def, map_add, map_mul, conj_wC]
  simp only [star_re, star_im, map_intCast]
  push_cast; ring

@[simp] lemma toC_intCast (n : ℤ) : toC (n : Eis) = (n : ℂ) := by simp [toC_apply]

end Eis

end ConwayLattice
