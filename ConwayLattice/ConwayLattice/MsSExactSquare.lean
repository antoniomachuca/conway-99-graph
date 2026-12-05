/-
  Wave 5, Track 1, Deliverable 1A.

  Every 15 × 15 principal minor of `M_sS = 12 I - G - 4 S` of a
  `Matrix99.Z2Quotient.QuotientSystem Q S` is an exact integer square:
  `det (M_sS|_{P,P}) = 2^18 * 7^(15 - b) * u^2`, `b = rank_{F₇} M_sS`, `b` odd.

  Method.  Write `M_sS = U W Uᵀ` with `U` a saturated eigenbasis, so `W (Uᵀ U) = 28 I`.
  For a modulus `m ∣ 28`, if the image of `W` mod `m` has `m^r` elements then
  `m^(15 - r) ∣ det W` and `m^r ∣ det (Uᵀ U)` (cardinality of `ℤ^15 / W ℤ^15`).
  `m = 7` uses `r = b` (`r13_of_quotientSystem`: `b` odd, `b ≤ 13`); `m = 4` uses `r = 6`,
  read from `M_sS ≡ -G (mod 4)` and an explicit rank-6 certificate for `G` mod 4.
  Both bounds are then equalities, since `det W * det (Uᵀ U) = 28^15 = 2^30 * 7^15`.
  No gluing and no `p`-adic theory is used.

  Check (inside `ConwayLattice/`):
    nice -n 10 lake build ConwayLattice.MsSExactSquare
    nice -n 10 lake env lean -M3072 -j1 ConwayLattice/MsSExactSquare.lean

  Status: PROVED (classical).  `r00` and `hZ2` remain PENDING.
-/
import ConwayLattice.Corank0SqBridge
import ConwayLattice.R13Bridge
import ConwayLattice.DiscriminantGroupMilgram

namespace ConwayLattice
namespace MsSExactSquare

open Matrix ConwayLattice ConwayLattice.Corank0SqBridge
open Matrix99.Z2Quotient (QuotientSystem G)
open ConwayLattice.R13Bridge (MsSMat rankMod7 r13_of_quotientSystem)

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ## Part 1. Images modulo `m` -/

/-- Entrywise reduction of an integer matrix modulo `m`. -/
abbrev redM (m : ℕ) {α β : Type*} (A : Matrix α β ℤ) : Matrix α β (ZMod m) :=
  A.map (Int.castRingHom (ZMod m))

/-- Number of elements of the image of `A mod m`. -/
noncomputable def rcard (m : ℕ) {α β : Type*} [Fintype β] (A : Matrix α β ℤ) : ℕ :=
  Nat.card (LinearMap.range (redM m A).mulVecLin)

lemma redM_mul (m : ℕ) {α β γ : Type*} [Fintype β] (A : Matrix α β ℤ) (B : Matrix β γ ℤ) :
    redM m (A * B) = redM m A * redM m B := Matrix.map_mul

section Images

variable {m : ℕ} {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma rcard_mul_of_leftInv [DecidableEq β] (L : Matrix β α ℤ) (P : Matrix α β ℤ)
    (X : Matrix β γ ℤ) (h : L * P = 1) : rcard m (P * X) = rcard m X := by
  have hinj : Function.Injective (redM m P).mulVecLin := by
    refine Function.LeftInverse.injective (g := (redM m L).mulVec) fun v => ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    have h1 : redM m L * redM m P = 1 := by
      rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [h1, Matrix.one_mulVec]
  have hr : LinearMap.range (redM m (P * X)).mulVecLin =
      (LinearMap.range (redM m X).mulVecLin).map (redM m P).mulVecLin := by
    rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, ← Matrix.map_mul]
  unfold rcard
  rw [hr]
  exact (Nat.card_congr (Submodule.equivMapOfInjective _ hinj _).toEquiv).symm

omit [Fintype α] in
lemma rcard_mul_of_rightInv [DecidableEq β] (X : Matrix α β ℤ) (P : Matrix β γ ℤ)
    (R : Matrix γ β ℤ) (h : P * R = 1) : rcard m (X * P) = rcard m X := by
  have hr : LinearMap.range (redM m (X * P)).mulVecLin =
      LinearMap.range (redM m X).mulVecLin := by
    apply le_antisymm
    · rw [redM_mul, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · have hX : redM m X = redM m (X * P) * redM m R := by
        rw [← redM_mul, Matrix.mul_assoc, h, Matrix.mul_one]
      conv_lhs => rw [hX, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
  unfold rcard
  rw [hr]

end Images

/-- If the image of `A mod m` has at most `m^r` elements (in the sense of divisibility),
    then `m^(n - r)` divides `det A`. -/
theorem pow_sub_dvd_det {m n r : ℕ} [NeZero m] (A : Matrix (Fin n) (Fin n) ℤ)
    (h : rcard m A ∣ m ^ r) : (m : ℤ) ^ (n - r) ∣ A.det := by
  by_cases hdet : A.det = 0
  · rw [hdet]; exact dvd_zero _
  by_cases hr : r ≤ n
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  let R : AddSubgroup (Fin n → ZMod m) :=
    (LinearMap.range (redM m A).mulVecLin).toAddSubgroup
  let φ : (Fin n → ℤ) →+ (Fin n → ZMod m) := (Int.castAddHom (ZMod m)).compLeft (Fin n)
  let g : (Fin n → ℤ) →ₗ[ℤ] ((Fin n → ZMod m) ⧸ R) :=
    ((QuotientAddGroup.mk' R).comp φ).toIntLinearMap
  have hg : Matrix.discSubmodule A ≤ LinearMap.ker g := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    change QuotientAddGroup.mk' R (φ (A *ᵥ v)) = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    refine ⟨φ v, ?_⟩
    funext i
    exact (RingHom.map_mulVec (Int.castRingHom (ZMod m)) A v i).symm
  let f : Matrix.DiscriminantGroup A →ₗ[ℤ] ((Fin n → ZMod m) ⧸ R) :=
    (Matrix.discSubmodule A).liftQ g hg
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective R y
    have hx : ∀ i, ∃ z : ℤ, (z : ZMod m) = x i := fun i => ZMod.intCast_surjective (x i)
    choose z hz using hx
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    change QuotientAddGroup.mk' R (φ z) = QuotientAddGroup.mk' R x
    congr 1
    funext i
    exact hz i
  have hdvd : Nat.card ((Fin n → ZMod m) ⧸ R) ∣ A.det.natAbs := by
    rw [← Matrix.natCard_discriminantGroup A hdet]
    exact AddSubgroup.card_dvd_of_surjective f.toAddMonoidHom hf
  have hprod : Nat.card R * Nat.card ((Fin n → ZMod m) ⧸ R) = m ^ n := by
    rw [← AddSubgroup.index_eq_card, AddSubgroup.card_mul_index, Nat.card_fun, Nat.card_zmod,
      Nat.card_fin]
  obtain ⟨c, hc⟩ : Nat.card R ∣ m ^ r := h
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : Nat.card ((Fin n → ZMod m) ⧸ R) = m ^ (n - r) * c := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hm r)
    calc m ^ r * Nat.card ((Fin n → ZMod m) ⧸ R)
        = Nat.card R * c * Nat.card ((Fin n → ZMod m) ⧸ R) := by rw [hc]
      _ = Nat.card R * Nat.card ((Fin n → ZMod m) ⧸ R) * c := by ring
      _ = m ^ n * c := by rw [hprod]
      _ = m ^ r * (m ^ (n - r) * c) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
  have h2 : m ^ (n - r) ∣ A.det.natAbs := dvd_trans ⟨c, hq⟩ hdvd
  have h3 := Int.natCast_dvd.mpr h2
  simpa using h3

/-- Two-sided divisibility for a factorisation `W * H = lam • 1`: with `m ∣ lam` and
    `#image(W mod m) = m^r`, `m^(n - r) ∣ det W` and `m^r ∣ det H`. -/
theorem split_dvd {m n r : ℕ} [NeZero m] (W H : Matrix (Fin n) (Fin n) ℤ) (lam : ℤ)
    (hWH : W * H = lam • 1) (hm : (m : ℤ) ∣ lam) (hW : rcard m W = m ^ r) (hr : r ≤ n) :
    (m : ℤ) ^ (n - r) ∣ W.det ∧ (m : ℤ) ^ r ∣ H.det := by
  refine ⟨pow_sub_dvd_det W (hW ▸ dvd_rfl), ?_⟩
  have hle : LinearMap.range (redM m H).mulVecLin ≤ LinearMap.ker (redM m W).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← redM_mul, hWH]
    have h0 : redM m (lam • (1 : Matrix (Fin n) (Fin n) ℤ)) = 0 := by
      ext i j
      change (Int.castRingHom (ZMod m)) ((lam • (1 : Matrix (Fin n) (Fin n) ℤ)) i j) = 0
      rw [Matrix.smul_apply, smul_eq_mul, map_mul]
      have : (Int.castRingHom (ZMod m)) lam = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd lam m).mpr hm
      rw [this, zero_mul]
    rw [h0, Matrix.zero_mulVec]
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hker : Nat.card (LinearMap.ker (redM m W).mulVecLin) = m ^ (n - r) := by
    have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (redM m W).mulVecLin)
    rw [← Nat.card_congr (redM m W).mulVecLin.quotKerEquivRange.toEquiv.symm, Nat.card_fun,
      Nat.card_zmod, Nat.card_fin] at h1
    change m ^ n = _ * rcard m W at h1
    rw [hW] at h1
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hmpos r)
    rw [← pow_add, Nat.sub_add_cancel hr, h1]
  have hdvd : rcard m H ∣ m ^ (n - r) := by
    rw [← hker]
    exact AddSubgroup.card_dvd_of_le (H := (LinearMap.range (redM m H).mulVecLin).toAddSubgroup)
      (K := (LinearMap.ker (redM m W).mulVecLin).toAddSubgroup) hle
  have h := pow_sub_dvd_det H hdvd
  rwa [Nat.sub_sub_self hr] at h

/-! ## Part 2. The image of `M_sS` modulo 4 has `4^6` elements -/

/-- Six orbits whose `G`-minor has determinant 7. -/
def J6 : Fin 6 → Fin 42 := ![0, 2, 4, 6, 8, 10]

/-- Inverse modulo 4 of `G|_{J6,J6}`. -/
def Ai : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j => if i = j then 2 else 1

def C4 : Matrix (Fin 42) (Fin 6) ℤ := Matrix.of fun o k => -G o (J6 k)

def B4 : Matrix (Fin 6) (Fin 42) ℤ :=
  Matrix.of fun k o => (∑ l : Fin 6, Ai k l * G (J6 l) o) % 4

def L4 : Matrix (Fin 6) (Fin 42) ℤ :=
  Matrix.of fun k o => -∑ l : Fin 6, Ai k l * (if J6 l = o then 1 else 0)

def R4 : Matrix (Fin 42) (Fin 6) ℤ :=
  Matrix.of fun o k => if o = J6 k then 1 else 0

private lemma G_cert : ∀ o o' : Fin 42,
    (-G o o' - ∑ k : Fin 6, C4 o k * B4 k o') % 4 = 0 := by decide +kernel

private lemma L4_cert : ∀ i j : Fin 6,
    ((L4 * C4) i j - (1 : Matrix (Fin 6) (Fin 6) ℤ) i j) % 4 = 0 := by decide +kernel

private lemma B4_cert : ∀ i j : Fin 6,
    ((B4 * R4) i j - (1 : Matrix (Fin 6) (Fin 6) ℤ) i j) % 4 = 0 := by decide +kernel

private lemma cast4_eq {a b : ℤ} (h : (a - b) % 4 = 0) :
    (Int.castRingHom (ZMod 4)) a = (Int.castRingHom (ZMod 4)) b := by
  have h4 : (((a - b : ℤ)) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 4).mpr (by omega)
  rw [Int.cast_sub, sub_eq_zero] at h4
  exact h4

/-- `M_sS mod 4` has an image with exactly `4^6` elements. -/
theorem rcard4_M_sS (S : Fin 42 → Fin 42 → ℤ) : rcard 4 (M_sS S) = 4 ^ 6 := by
  have hM : redM 4 (M_sS S) = redM 4 C4 * redM 4 B4 := by
    rw [← Matrix.map_mul]
    ext o o'
    have hC : (Int.castRingHom (ZMod 4)) (-G o o') =
        (Int.castRingHom (ZMod 4)) ((C4 * B4) o o') := by
      apply cast4_eq
      rw [Matrix.mul_apply]
      exact G_cert o o'
    change (Int.castRingHom (ZMod 4)) (M_sS S o o') =
      (Int.castRingHom (ZMod 4)) ((C4 * B4) o o')
    rw [← hC]
    apply cast4_eq
    simp only [M_sS, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, GMat, SMat,
      Matrix.of_apply, smul_eq_mul]
    split_ifs <;> omega
  have hL : redM 4 L4 * redM 4 C4 = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_one (Int.castRingHom (ZMod 4)) (map_zero _) (map_one _)]
    ext i j
    exact cast4_eq (L4_cert i j)
  have hR : redM 4 B4 * redM 4 R4 = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_one (Int.castRingHom (ZMod 4)) (map_zero _) (map_one _)]
    ext i j
    exact cast4_eq (B4_cert i j)
  have hinj : Function.Injective (redM 4 C4).mulVecLin := by
    refine Function.LeftInverse.injective (g := (redM 4 L4).mulVec) fun v => ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
  have hrange : LinearMap.range (redM 4 (M_sS S)).mulVecLin =
      LinearMap.range (redM 4 C4).mulVecLin := by
    rw [hM, Matrix.mulVecLin_mul]
    apply LinearMap.range_comp_of_range_eq_top
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(redM 4 R4).mulVec y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  unfold rcard
  rw [hrange, ← Nat.card_congr (LinearEquiv.ofInjective _ hinj).toEquiv, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin]

lemma MsSMat_eq_M_sS (S : Fin 42 → Fin 42 → ℤ) : MsSMat S = M_sS S := by
  rw [ConwayLattice.R13Bridge.MsSMat_eq, M_sS, GMat_eq]
  rfl

/-- `M_sS mod 7` has an image with `7^b` elements, `b = rankMod7 (M_sS)`. -/
theorem rcard7_M_sS (S : Fin 42 → Fin 42 → ℤ) :
    rcard 7 (M_sS S) = 7 ^ rankMod7 (MsSMat S) := by
  rw [MsSMat_eq_M_sS]
  unfold rcard rankMod7
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card]
  rfl

/-! ## Part 3. Exact determinants of the saturated factorisation -/

/-- Saturated factorisation of `M_sS` with both determinants computed exactly:
    `det W = 2^18 7^(15-b)` and `det (Uᵀ U) = 2^12 7^b`, where `b = rankMod7 (M_sS)`. -/
theorem msS_saturated_factor {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) :
    ∃ (U : Matrix (Fin 42) (Fin 15) ℤ) (V : Matrix (Fin 15) (Fin 42) ℤ)
      (W : Matrix (Fin 15) (Fin 15) ℤ),
      V * U = 1 ∧ M_sS S = U * W * Uᵀ ∧ W * (Uᵀ * U) = (28 : ℤ) • 1 ∧
      W.det = 2 ^ 18 * 7 ^ (15 - rankMod7 (MsSMat S)) ∧
      (Uᵀ * U).det = 2 ^ 12 * 7 ^ rankMod7 (MsSMat S) := by
  obtain ⟨a, U, V, hVU, hAU, hUV⟩ :=
    exists_kernel_basis (M_sS S - (28 : ℤ) • (1 : Matrix (Fin 42) (Fin 42) ℤ))
  have hMsym := M_sS_symm h
  have hMsq := M_sS_sq h
  have hMU : M_sS S * U = (28 : ℤ) • U := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hAU
    exact sub_eq_zero.mp hAU
  have hAM : (M_sS S - (28 : ℤ) • (1 : Matrix (Fin 42) (Fin 42) ℤ)) * M_sS S = 0 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hMsq, sub_self]
  have hUVM : U * V * M_sS S = M_sS S := by
    ext i j
    have hcol : (M_sS S - (28 : ℤ) • (1 : Matrix (Fin 42) (Fin 42) ℤ)) *ᵥ
        (M_sS S *ᵥ Pi.single j 1) = 0 := by
      rw [mulVec_mulVec, hAM, zero_mulVec]
    have hi := congrFun (hUV (M_sS S *ᵥ Pi.single j 1) hcol) i
    have h1 : (U *ᵥ (V *ᵥ (M_sS S *ᵥ Pi.single j 1))) i = (U * V * M_sS S) i j := by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_single]
      simp
    have h2 : (M_sS S *ᵥ Pi.single j 1) i = M_sS S i j := by
      rw [mulVec_single]
      simp
    rw [← h1, hi, h2]
  have hMVU : M_sS S * Vᵀ * Uᵀ = M_sS S := by
    have ht := congrArg Matrix.transpose hUVM
    simpa [Matrix.transpose_mul, Matrix.mul_assoc, hMsym] using ht
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin a) (Fin a) ℤ, W = V * M_sS S * Vᵀ := ⟨_, rfl⟩
  have hM : M_sS S = U * W * Uᵀ := by
    calc M_sS S = M_sS S * Vᵀ * Uᵀ := hMVU.symm
      _ = (U * V * M_sS S) * Vᵀ * Uᵀ := by rw [hUVM]
      _ = U * W * Uᵀ := by simp only [hW, Matrix.mul_assoc]
  have hWG : W * (Uᵀ * U) = (28 : ℤ) • (1 : Matrix (Fin a) (Fin a) ℤ) := by
    calc W * (Uᵀ * U)
        = V * (M_sS S * Vᵀ * Uᵀ) * U := by simp only [hW, Matrix.mul_assoc]
      _ = V * (M_sS S * U) := by rw [hMVU, Matrix.mul_assoc]
      _ = (28 : ℤ) • 1 := by rw [hMU, Matrix.mul_smul, hVU]
  have ha : a = 15 := by
    have htr : (M_sS S).trace = (a : ℤ) * 28 := by
      calc (M_sS S).trace = (U * (W * Uᵀ)).trace := by rw [← Matrix.mul_assoc, ← hM]
        _ = ((W * Uᵀ) * U).trace := Matrix.trace_mul_comm U (W * Uᵀ)
        _ = ((28 : ℤ) • (1 : Matrix (Fin a) (Fin a) ℤ)).trace := by rw [Matrix.mul_assoc, hWG]
        _ = (a : ℤ) * 28 := by simp [Matrix.trace, Matrix.diag]
    rw [M_sS_trace h] at htr
    omega
  subst ha
  refine ⟨U, V, W, hVU, hM, hWG, ?_⟩
  have hUtVt : Uᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  have hrc : ∀ m : ℕ, rcard m (M_sS S) = rcard m W := by
    intro m
    rw [hM, Matrix.mul_assoc, rcard_mul_of_leftInv V U _ hVU,
      rcard_mul_of_rightInv W Uᵀ Vᵀ hUtVt]
  have hb := (r13_of_quotientSystem h).2
  have h7 := split_dvd (m := 7) (r := rankMod7 (MsSMat S)) W (Uᵀ * U) 28 hWG (by decide)
    (by rw [← hrc, rcard7_M_sS]) (by omega)
  have h4 := split_dvd (m := 4) (r := 6) W (Uᵀ * U) 28 hWG (by decide)
    (by rw [← hrc, rcard4_M_sS]) (by omega)
  generalize rankMod7 (MsSMat S) = b at h7 hb ⊢
  have hcop : ∀ i j : ℕ, IsCoprime ((2 : ℤ) ^ i) ((7 : ℤ) ^ j) := fun i j =>
    IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
  have h4W : (2 : ℤ) ^ 18 ∣ W.det := by
    have e : ((4 : ℕ) : ℤ) ^ (15 - 6) = 2 ^ 18 := by norm_num
    rw [← e]; exact h4.1
  have h4G : (2 : ℤ) ^ 12 ∣ (Uᵀ * U).det := by
    have e : ((4 : ℕ) : ℤ) ^ 6 = 2 ^ 12 := by norm_num
    rw [← e]; exact h4.2
  obtain ⟨x, hx⟩ : (2 : ℤ) ^ 18 * 7 ^ (15 - b) ∣ W.det :=
    (hcop 18 (15 - b)).mul_dvd h4W (by exact_mod_cast h7.1)
  obtain ⟨y, hy⟩ : (2 : ℤ) ^ 12 * 7 ^ b ∣ (Uᵀ * U).det :=
    (hcop 12 b).mul_dvd h4G (by exact_mod_cast h7.2)
  have hprod : W.det * (Uᵀ * U).det = 28 ^ 15 := by
    have h1 := congrArg Matrix.det hWG
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h1
    exact h1
  have h28 : (28 : ℤ) ^ 15 = (2 ^ 18 * 7 ^ (15 - b)) * (2 ^ 12 * 7 ^ b) := by
    have h7s : (7 : ℤ) ^ (15 - b) * 7 ^ b = 7 ^ 15 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : b ≤ 15)]
    calc (28 : ℤ) ^ 15 = 2 ^ 18 * 2 ^ 12 * 7 ^ 15 := by norm_num
      _ = 2 ^ 18 * 2 ^ 12 * (7 ^ (15 - b) * 7 ^ b) := by rw [h7s]
      _ = (2 ^ 18 * 7 ^ (15 - b)) * (2 ^ 12 * 7 ^ b) := by ring
  have hxy : x * y = 1 := by
    have hne : (28 : ℤ) ^ 15 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    rw [mul_one]
    calc (28 : ℤ) ^ 15 * (x * y)
        = (2 ^ 18 * 7 ^ (15 - b) * x) * (2 ^ 12 * 7 ^ b * y) := by rw [h28]; ring
      _ = 28 ^ 15 := by rw [← hx, ← hy, hprod]
  have hWpos : 0 < W.det := by
    have hG := det_transpose_mul_pos U V hVU
    have : 0 < W.det * (Uᵀ * U).det := by rw [hprod]; positivity
    exact pos_of_mul_pos_left this hG.le
  have hxpos : 0 < x := by
    have hA : (0 : ℤ) < 2 ^ 18 * 7 ^ (15 - b) := by positivity
    rw [hx] at hWpos
    exact pos_of_mul_pos_right hWpos hA.le
  have hx1 : x = 1 := Int.eq_one_of_mul_eq_one_right hxpos.le hxy
  have hy1 : y = 1 := by rw [hx1, one_mul] at hxy; exact hxy
  exact ⟨by rw [hx, hx1, mul_one], by rw [hy, hy1, mul_one]⟩

/-! ## Part 4. The exact square law -/

/-- `15 - b` is even, `b = rankMod7 (M_sS)`. -/
theorem even_fifteen_sub_rank {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) : Even (15 - rankMod7 (MsSMat S)) := by
  obtain ⟨⟨t, ht⟩, hb⟩ := r13_of_quotientSystem h
  exact ⟨7 - t, by omega⟩

/-- Every `15 × 15` principal minor: `det = 2^18 * 7^(15 - b) * u^2`. -/
theorem msS_minor_eq {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 15 → Fin 42) :
    ∃ u : ℤ, ((M_sS S).submatrix P P).det = 2 ^ 18 * 7 ^ (15 - rankMod7 (MsSMat S)) * u ^ 2 := by
  obtain ⟨U, _, W, _, hM, _, hW, _⟩ := msS_saturated_factor h
  refine ⟨(U.submatrix P id).det, ?_⟩
  rw [← hW]
  conv_lhs => rw [hM]
  rw [submatrix_mul_three, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- **Deliverable 1A.**  Every `15 × 15` principal minor of `M_sS` is an exact integer square. -/
theorem msS_minor_isSquare {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 15 → Fin 42) :
    ∃ k : ℤ, ((M_sS S).submatrix P P).det = k ^ 2 := by
  obtain ⟨u, hu⟩ := msS_minor_eq h P
  obtain ⟨t, ht⟩ := even_fifteen_sub_rank h
  refine ⟨2 ^ 9 * 7 ^ t * u, ?_⟩
  rw [hu, ht, pow_add]
  ring

/-- Sylvester `2 × 2` border corollary: for a nonsingular `13`-pivot `P` and a mate pair with
    `Q x (mate x) = 0`, `Δx Δy - β² = det (M_sS|_{P,P}) * k²`. -/
theorem sylvester2_mate_M_sS_exact_sq {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}
    (h : QuotientSystem Q S) (P : Fin 13 → Fin 42) (x : Fin 42)
    (hq0 : Q x (Matrix99.Z2TwinQuotient.mate x) = 0)
    (hD : ((M_sS S).submatrix P P).det ≠ 0) :
    let A := (M_sS S).submatrix P P
    let cx : Fin 13 → ℤ := fun i => M_sS S (P i) x
    let cy : Fin 13 → ℤ := fun i => M_sS S (P i) (Matrix99.Z2TwinQuotient.mate x)
    let Δx : ℤ := A.det * 10 - cx ⬝ᵥ (A.adjugate *ᵥ cx)
    let Δy : ℤ := A.det * 10 - cy ⬝ᵥ (A.adjugate *ᵥ cy)
    let β : ℤ := -(cy ⬝ᵥ (A.adjugate *ᵥ cx))
    ∃ k : ℤ, Δx * Δy - β ^ 2 = A.det * k ^ 2 := by
  intro A cx cy Δx Δy β
  have hdiag : ∀ z : Fin 42, M_sS S z z = 10 := fun z => by
    simp only [M_sS, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, GMat, SMat,
      Matrix.of_apply, smul_eq_mul, mul_one, Matrix99.Z2QuotientSpectrum.G_diag z,
      Matrix99.Z2QuotientSpectrum.S_diag_zero h z, mul_zero, sub_zero]
    norm_num
  have hxy := M_sS_mate_entry h x hq0
  have hs := sylvester_border2_submatrix (M_sS S) (M_sS_symm h) P x
    (Matrix99.Z2TwinQuotient.mate x) hD
  simp only [hdiag x, hdiag (Matrix99.Z2TwinQuotient.mate x), hxy, mul_zero, zero_sub] at hs
  let e : Fin 15 ≃ Fin 13 ⊕ Fin 2 := (finSumFinEquiv (m := 13) (n := 2)).symm
  obtain ⟨k, hk⟩ := msS_minor_isSquare h (Sum.elim P ![x, Matrix99.Z2TwinQuotient.mate x] ∘ e)
  have hsub : ((M_sS S).submatrix (Sum.elim P ![x, Matrix99.Z2TwinQuotient.mate x] ∘ e)
        (Sum.elim P ![x, Matrix99.Z2TwinQuotient.mate x] ∘ e)).det =
      ((M_sS S).submatrix (Sum.elim P ![x, Matrix99.Z2TwinQuotient.mate x])
        (Sum.elim P ![x, Matrix99.Z2TwinQuotient.mate x])).det :=
    Matrix.det_submatrix_equiv_self e
      ((M_sS S).submatrix (Sum.elim P ![x, Matrix99.Z2TwinQuotient.mate x])
        (Sum.elim P ![x, Matrix99.Z2TwinQuotient.mate x]))
  rw [hsub] at hk
  rw [hk] at hs
  exact ⟨k, hs.symm⟩

end MsSExactSquare
end ConwayLattice

#print axioms ConwayLattice.MsSExactSquare.redM_mul
#print axioms ConwayLattice.MsSExactSquare.rcard_mul_of_leftInv
#print axioms ConwayLattice.MsSExactSquare.rcard_mul_of_rightInv
#print axioms ConwayLattice.MsSExactSquare.pow_sub_dvd_det
#print axioms ConwayLattice.MsSExactSquare.split_dvd
#print axioms ConwayLattice.MsSExactSquare.rcard4_M_sS
#print axioms ConwayLattice.MsSExactSquare.MsSMat_eq_M_sS
#print axioms ConwayLattice.MsSExactSquare.rcard7_M_sS
#print axioms ConwayLattice.MsSExactSquare.msS_saturated_factor
#print axioms ConwayLattice.MsSExactSquare.even_fifteen_sub_rank
#print axioms ConwayLattice.MsSExactSquare.msS_minor_eq
#print axioms ConwayLattice.MsSExactSquare.msS_minor_isSquare
#print axioms ConwayLattice.MsSExactSquare.sylvester2_mate_M_sS_exact_sq
