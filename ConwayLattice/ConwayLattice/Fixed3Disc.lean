/-
  ConwayLattice/Fixed3Disc.lean

  The discriminant obstruction for an automorphism of order 3 with exactly three fixed points
  (Djematene, Zenodo 10.5281/zenodo.23305123, manuscript on order 3, section on three fixed
  points; not refereed).  Index set `Ix = Fin 32 ⊕ Fin 3`: 32 free orbits, 3 fixed points.

  Data (`Fx3Data`): Q (32 × 32, integer, symmetric), a (32 × 3, integer), M (32 × 32 over ℤ[ω],
  Hermitian) with, for Ã = [[Q, a], [3aᵀ, J₃ - I₃]], weights w = (3, …, 3, 1, 1, 1) and
  Jw = 1 wᵀ:

    Ã Jw = 14 Jw,   Ã² + Ã = 12 I + 2 Jw,   M² + M = 12 I,   ρ(M) = Q (mod 3).

  Proof (four steps of the manuscript).  N = 11(Ã + 4I) - 2 Jw is 77 on L = ker_ℤ(Ã - 3I) and its
  fixed rows vanish mod 3, so the fixed coordinates of L are divisible by 3.  The weighted Gram
  matrix G̃ = B°ᵀ Δ B° (B = Δ B°, Δ = diag(1, 3)) satisfies G̃ K = 77 I.  Gluing L with 1 inside
  ker((Ã - 3I)(Ã - 14I)), where 9(Ã + 4I) - Jw is 63, gives 3^a · 99 · det G̃ = t² d_W with
  11 ∤ d_W, so det G̃ ≡ 2 (mod 3).  Reducing mod 3 against the Eisenstein lattice of M gives
  det G̃ ≡ 1 (mod 3).
-/
import ConwayLattice.Discriminant

namespace ConwayLattice
namespace Fx3

open Matrix ComplexOrder

abbrev Ix := Fin 32 ⊕ Fin 3

/-- Orbit sizes. -/
def wt : Ix → ℤ
  | Sum.inl _ => 3
  | Sum.inr _ => 1

/-- `Δ = diag(1, 3)`, so that `D Δ = 3 I`. -/
def dl : Ix → ℤ
  | Sum.inl _ => 1
  | Sum.inr _ => 3

def Dm : Matrix Ix Ix ℤ := Matrix.diagonal wt
def Δm : Matrix Ix Ix ℤ := Matrix.diagonal dl

/-- `Jw = 1 wᵀ`. -/
def Jw : Matrix Ix Ix ℤ := Matrix.of fun _ j => wt j

/-- `J₃ - I₃`: the three fixed points form a triangle. -/
def F3 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => if i = j then 0 else 1

def At (Q : Matrix (Fin 32) (Fin 32) ℤ) (a : Matrix (Fin 32) (Fin 3) ℤ) : Matrix Ix Ix ℤ :=
  Matrix.fromBlocks Q a ((3 : ℤ) • aᵀ) F3

structure Fx3Data where
  Q : Matrix (Fin 32) (Fin 32) ℤ
  a : Matrix (Fin 32) (Fin 3) ℤ
  M : Matrix (Fin 32) (Fin 32) Eis
  Q_symm : Qᵀ = Q
  row : At Q a * Jw = (14 : ℤ) • Jw
  eqn : At Q a * At Q a + At Q a = (12 : ℤ) • (1 : Matrix Ix Ix ℤ) + (2 : ℤ) • Jw
  M_herm : Mᴴ = M
  M_eq : M * M + M = (12 : ℤ) • (1 : Matrix (Fin 32) (Fin 32) Eis)
  cong : ∀ i j, Eis.rho (M i j) = ((Q i j : ℤ) : ZMod 3)

/-! ### Weights -/

lemma wt_dl (v : Ix) : wt v * dl v = 3 := by cases v <;> rfl

lemma Dm_Δm : Dm * Δm = (3 : ℤ) • 1 := by
  ext u v
  simp only [Dm, Δm, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : u = v
  · subst h; simp [wt_dl]
  · simp [h]

lemma Δm_Dm : Δm * Dm = (3 : ℤ) • 1 := by
  rw [Δm, Dm, Matrix.diagonal_mul_diagonal]
  have : (fun i => dl i * wt i) = fun i => wt i * dl i := funext fun i => mul_comm _ _
  rw [this, ← Matrix.diagonal_mul_diagonal]
  exact Dm_Δm

lemma Dm_symm : Dmᵀ = Dm := Matrix.diagonal_transpose _
lemma Δm_symm : Δmᵀ = Δm := Matrix.diagonal_transpose _

lemma F3_symm : F3ᵀ = F3 := by
  ext i j; simp only [F3, Matrix.transpose_apply, Matrix.of_apply, eq_comm]

lemma sum_wt : ∑ v : Ix, wt v = 99 := by
  simp [Fintype.sum_sum_type, wt]

lemma Jw_mul_Jw : Jw * Jw = (99 : ℤ) • Jw := by
  ext u v
  simp only [Jw, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.sum_mul, sum_wt]

section Alg

variable (D : Fx3Data)

lemma DAt_symm : (Dm * At D.Q D.a)ᵀ = Dm * At D.Q D.a := by
  ext u v
  simp only [Matrix.transpose_apply, Dm, Matrix.diagonal_mul]
  rcases u with U | i <;> rcases v with V | j
  · have := congrFun (congrFun D.Q_symm U) V
    simp only [Matrix.transpose_apply] at this
    simp [At, wt, this]
  · simp [At, wt]
  · simp [At, wt]
  · by_cases h : i = j
    · subst h; rfl
    · simp [At, wt, F3, h, Ne.symm h]

/-- `wᵀ Ã = 14 wᵀ`. -/
lemma Jw_At : Jw * At D.Q D.a = (14 : ℤ) • Jw := by
  have hrow : ∀ k, ∑ m, At D.Q D.a k m = 14 := by
    intro k
    have := congrFun (congrFun D.row k) (Sum.inr 0)
    simpa [Matrix.mul_apply, Jw, wt] using this
  ext u v
  have hs := congrFun (congrFun (DAt_symm D) v)
  simp only [Matrix.transpose_apply, Dm, Matrix.diagonal_mul] at hs
  simp only [Jw, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have : ∀ m, wt m * At D.Q D.a m v = wt v * At D.Q D.a v m := fun m => hs m
  rw [Finset.sum_congr rfl fun m _ => this m, ← Finset.mul_sum, hrow]; ring

lemma A3_A4 : (At D.Q D.a - (3 : ℤ) • 1) * (At D.Q D.a + (4 : ℤ) • 1) = (2 : ℤ) • Jw := by
  have : (At D.Q D.a - (3 : ℤ) • 1) * (At D.Q D.a + (4 : ℤ) • 1) =
      At D.Q D.a * At D.Q D.a + At D.Q D.a - (12 : ℤ) • 1 := by noncomm_ring
  rw [this, D.eqn, add_sub_cancel_left]

lemma A3_Jw : (At D.Q D.a - (3 : ℤ) • 1) * Jw = (11 : ℤ) • Jw := by
  rw [Matrix.sub_mul, D.row, Matrix.smul_mul, Matrix.one_mul, ← sub_smul]; norm_num

lemma Jw_A3 : Jw * (At D.Q D.a - (3 : ℤ) • 1) = (11 : ℤ) • Jw := by
  rw [Matrix.mul_sub, Jw_At, Matrix.mul_smul, Matrix.mul_one, ← sub_smul]; norm_num

lemma A14_Jw : (At D.Q D.a - (14 : ℤ) • 1) * Jw = 0 := by
  rw [Matrix.sub_mul, D.row, Matrix.smul_mul, Matrix.one_mul, sub_self]

/-- `N = 11(Ã + 4I) - 2 Jw`. -/
def NZ : Matrix Ix Ix ℤ := (11 : ℤ) • (At D.Q D.a + (4 : ℤ) • 1) - (2 : ℤ) • Jw

lemma A3_NZ : (At D.Q D.a - (3 : ℤ) • 1) * NZ D = 0 := by
  have : (At D.Q D.a - (3 : ℤ) • 1) * NZ D =
      (11 : ℤ) • ((At D.Q D.a - (3 : ℤ) • 1) * (At D.Q D.a + (4 : ℤ) • 1)) -
        (2 : ℤ) • ((At D.Q D.a - (3 : ℤ) • 1) * Jw) := by
    simp only [NZ, Matrix.mul_sub, Matrix.mul_smul]
  rw [this, A3_A4, A3_Jw, smul_smul, smul_smul]; norm_num

lemma DJw_symm : (Dm * Jw)ᵀ = Dm * Jw := by
  ext u v; simp [Dm, Jw, Matrix.diagonal_mul, mul_comm]

lemma DNZ_symm : (Dm * NZ D)ᵀ = Dm * NZ D := by
  have e : Dm * NZ D = (11 : ℤ) • (Dm * At D.Q D.a + (4 : ℤ) • Dm) - (2 : ℤ) • (Dm * Jw) := by
    simp only [NZ, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one]
  rw [e, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_smul, DAt_symm, Dm_symm, DJw_symm]

/-- The fixed rows of `N` vanish mod 3. -/
lemma NZ_fixed_row (i : Fin 3) (m : Ix) : (3 : ℤ) ∣ NZ D (Sum.inr i) m := by
  rcases m with V | j
  · simp only [NZ, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, At,
      Matrix.fromBlocks_apply₂₁, Matrix.one_apply, Jw, Matrix.of_apply, wt, smul_eq_mul,
      Matrix.transpose_apply, reduceCtorEq, if_false, mul_zero, add_zero]
    exact ⟨11 * D.a V i - 2, by ring⟩
  · simp only [NZ, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, At,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Jw, Matrix.of_apply, wt, F3, smul_eq_mul,
      Sum.inr.injEq]
    by_cases h : i = j
    · subst h; simp
    · simp [h]

end Alg

/-! ### The integral lattice `L = ker (Ã - 3I)` -/

section Zside

variable (D : Fx3Data)

structure ZLat where
  a : ℕ
  B : Matrix Ix (Fin a) ℤ
  C : Matrix (Fin a) Ix ℤ
  CB : C * B = 1
  AB : At D.Q D.a * B = (3 : ℤ) • B
  JB : Jw * B = 0
  ker : ∀ v, (At D.Q D.a - (3 : ℤ) • 1) *ᵥ v = 0 → B *ᵥ (C *ᵥ v) = v

lemma exists_ZLat : Nonempty (ZLat D) := by
  obtain ⟨a, B, C, hCB, hAB, hker⟩ := exists_kernel_basis (At D.Q D.a - (3 : ℤ) • 1)
  have hQB : At D.Q D.a * B = (3 : ℤ) • B := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at hAB; exact hAB
  have hJB : Jw * B = 0 := by
    have h1 : Jw * At D.Q D.a * B = (14 : ℤ) • (Jw * B) := by rw [Jw_At, Matrix.smul_mul]
    have h2 : Jw * At D.Q D.a * B = (3 : ℤ) • (Jw * B) := by
      rw [Matrix.mul_assoc, hQB, Matrix.mul_smul]
    have h3 : (11 : ℤ) • (Jw * B) = 0 := by
      have := h1.symm.trans h2
      rw [← sub_eq_zero, ← sub_smul] at this; norm_num at this
      rw [this, smul_zero]
    exact cancel_zsmul (by norm_num) h3
  exact ⟨⟨a, B, C, hCB, hQB, hJB, hker⟩⟩

variable {D}

lemma ZLat.NB (L : ZLat D) : NZ D * L.B = (77 : ℤ) • L.B := by
  rw [NZ, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, L.AB,
    Matrix.smul_mul, Matrix.one_mul, L.JB, smul_zero, sub_zero, ← add_smul, smul_smul]
  norm_num

/-- Step 1: the fixed coordinates of `L` are divisible by 3. -/
lemma ZLat.fixed_dvd (L : ZLat D) (i : Fin 3) (k : Fin L.a) : (3 : ℤ) ∣ L.B (Sum.inr i) k := by
  have h := congrFun (congrFun L.NB (Sum.inr i)) k
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  have hdvd : (3 : ℤ) ∣ ∑ m, NZ D (Sum.inr i) m * L.B m k :=
    Finset.dvd_sum fun m _ => dvd_mul_of_dvd_left (NZ_fixed_row D i m) _
  rw [h] at hdvd
  rcases Int.prime_three.dvd_or_dvd hdvd with h77 | hx
  · norm_num at h77
  · exact hx

/-- `B = Δ B°`. -/
def ZLat.B0 (L : ZLat D) : Matrix Ix (Fin L.a) ℤ :=
  Matrix.of fun v k => match v with
    | Sum.inl U => L.B (Sum.inl U) k
    | Sum.inr i => L.B (Sum.inr i) k / 3

lemma ZLat.Δ_B0 (L : ZLat D) : Δm * L.B0 = L.B := by
  ext v k
  rw [Δm, Matrix.diagonal_mul]
  rcases v with U | i
  · simp [ZLat.B0, dl]
  · simp only [ZLat.B0, dl, Matrix.of_apply]
    exact Int.mul_ediv_cancel' (L.fixed_dvd i k)

/-- The weighted Gram matrix `G̃ = B°ᵀ Δ B°`. -/
def ZLat.Gt (L : ZLat D) : Matrix (Fin L.a) (Fin L.a) ℤ := L.B0ᵀ * Δm * L.B0

lemma ZLat.G3 (L : ZLat D) : L.Bᵀ * Dm * L.B = (3 : ℤ) • L.Gt := by
  rw [← L.Δ_B0, Matrix.transpose_mul, Δm_symm, ZLat.Gt]
  have : Δm * Dm * Δm = (3 : ℤ) • Δm := by
    rw [Matrix.mul_assoc, Dm_Δm, Matrix.mul_smul, Matrix.mul_one]
  calc L.B0ᵀ * Δm * Dm * (Δm * L.B0) = L.B0ᵀ * (Δm * Dm * Δm) * L.B0 := by
        simp only [Matrix.mul_assoc]
    _ = (3 : ℤ) • (L.B0ᵀ * Δm * L.B0) := by
        rw [this, Matrix.mul_smul, Matrix.smul_mul]

/-- `X = N Δ`. -/
def XZ (D : Fx3Data) : Matrix Ix Ix ℤ := NZ D * Δm

lemma D_XZ : Dm * XZ D = (3 : ℤ) • (NZ D)ᵀ := by
  have h := DNZ_symm D
  rw [Matrix.transpose_mul, Dm_symm] at h
  rw [XZ, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, Dm_Δm, Matrix.mul_smul, Matrix.mul_one]

lemma XZ_symm : (XZ D)ᵀ = XZ D := by
  have h3 : (3 : ℤ) • (XZ D)ᵀ = (3 : ℤ) • XZ D := by
    calc (3 : ℤ) • (XZ D)ᵀ = Δm * ((3 : ℤ) • (NZ D)ᵀ) := by
          rw [XZ, Matrix.transpose_mul, Δm_symm, Matrix.mul_smul]
      _ = Δm * Dm * XZ D := by rw [Matrix.mul_assoc Δm Dm, D_XZ]
      _ = (3 : ℤ) • XZ D := by rw [Δm_Dm, Matrix.smul_mul, Matrix.one_mul]
  have := sub_eq_zero.mpr h3
  rw [← smul_sub] at this
  exact sub_eq_zero.mp (cancel_zsmul (by norm_num) this)

lemma A3_XZ : (At D.Q D.a - (3 : ℤ) • 1) * XZ D = 0 := by
  rw [XZ, ← Matrix.mul_assoc, A3_NZ, Matrix.zero_mul]

def ZLat.K (L : ZLat D) : Matrix (Fin L.a) (Fin L.a) ℤ := L.C * XZ D * L.Cᵀ

lemma ZLat.factor (L : ZLat D) : XZ D = L.B * L.K * L.Bᵀ := by
  have hcol : L.B * (L.C * XZ D) = XZ D := cols_in_kernel' _ _ _ _ L.ker A3_XZ
  have hright : XZ D * L.Cᵀ * L.Bᵀ = XZ D := by
    have := congrArg Matrix.transpose hcol
    rwa [XZ_symm, Matrix.transpose_mul, Matrix.transpose_mul, XZ_symm] at this
  calc XZ D = L.B * (L.C * XZ D) := hcol.symm
    _ = L.B * (L.C * (XZ D * L.Cᵀ * L.Bᵀ)) := by rw [hright]
    _ = L.B * L.K * L.Bᵀ := by simp only [ZLat.K, Matrix.mul_assoc]

/-- Step 2: `G̃ K = 77 I`. -/
lemma ZLat.GK (L : ZLat D) : L.Gt * L.K = (77 : ℤ) • 1 := by
  have e1 : L.Bᵀ * Dm * XZ D * L.Cᵀ = (L.Bᵀ * Dm * L.B) * L.K := by
    rw [L.factor]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.transpose_mul L.C L.B, L.CB, Matrix.transpose_one, Matrix.mul_one]
  have e2 : L.Bᵀ * Dm * XZ D * L.Cᵀ = (231 : ℤ) • 1 := by
    have h : L.Bᵀ * Dm * XZ D * L.Cᵀ = (3 : ℤ) • ((NZ D * L.B)ᵀ * L.Cᵀ) := by
      rw [Matrix.mul_assoc L.Bᵀ Dm, D_XZ, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul]
    rw [h, L.NB, Matrix.transpose_smul, Matrix.smul_mul, ← Matrix.transpose_mul, L.CB,
      Matrix.transpose_one, smul_smul]
    norm_num
  rw [e2, L.G3, Matrix.smul_mul] at e1
  have : (3 : ℤ) • (L.Gt * L.K - (77 : ℤ) • 1) = 0 := by
    rw [smul_sub, ← e1, smul_smul]; norm_num
  exact sub_eq_zero.mp (cancel_zsmul (by norm_num) this)

lemma ZLat.det_eq (L : ZLat D) : L.Gt.det * L.K.det = 77 ^ L.a := by
  rw [← Matrix.det_mul, L.GK, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

lemma ZLat.det_pos (L : ZLat D) : 0 < L.Gt.det := by
  set φ := Int.castRingHom ℂ
  have hpsd : ((L.B.map φ)ᴴ * Dm.map φ * L.B.map φ).PosSemidef := by
    apply Matrix.PosSemidef.conjTranspose_mul_mul_same
    rw [Dm, Matrix.diagonal_map (by simp), Matrix.posSemidef_diagonal_iff]
    intro v; cases v <;> simp [wt, φ]
  have hmap : (L.Bᵀ * Dm * L.B).map φ = (L.B.map φ)ᴴ * Dm.map φ * L.B.map φ := by
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 2
    ext i j; simp [Matrix.conjTranspose_apply, φ]
  have hnn : (0 : ℂ) ≤ φ (L.Bᵀ * Dm * L.B).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
    exact hpsd.det_nonneg
  have h0 : 0 ≤ (L.Bᵀ * Dm * L.B).det := by
    have := (Complex.le_def.mp hnn).1
    simp [φ] at this; exact_mod_cast this
  rw [L.G3, Matrix.det_smul, Fintype.card_fin] at h0
  have h3 : (0 : ℤ) < 3 ^ L.a := by positivity
  have hge : 0 ≤ L.Gt.det := by
    by_contra hneg
    push_neg at hneg
    have : (3 : ℤ) ^ L.a * L.Gt.det < 0 := mul_neg_of_pos_of_neg h3 hneg
    linarith
  have hne : L.Gt.det ≠ 0 := by
    intro h; have := L.det_eq; rw [h, zero_mul] at this
    exact (pow_ne_zero _ (by norm_num : (77 : ℤ) ≠ 0)) this.symm
  exact lt_of_le_of_ne hge (Ne.symm hne)

end Zside

/-! ### Generic: `X = N Δ` for a `D`-self-adjoint `N` -/

lemma D_X_of (N : Matrix Ix Ix ℤ) (h : (Dm * N)ᵀ = Dm * N) : Dm * (N * Δm) = (3 : ℤ) • Nᵀ := by
  rw [Matrix.transpose_mul, Dm_symm] at h
  rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, Dm_Δm, Matrix.mul_smul, Matrix.mul_one]

lemma X_symm_of (N : Matrix Ix Ix ℤ) (h : (Dm * N)ᵀ = Dm * N) : (N * Δm)ᵀ = N * Δm := by
  have h3 : (3 : ℤ) • (N * Δm)ᵀ = (3 : ℤ) • (N * Δm) := by
    calc (3 : ℤ) • (N * Δm)ᵀ = Δm * ((3 : ℤ) • Nᵀ) := by
          rw [Matrix.transpose_mul, Δm_symm, Matrix.mul_smul]
      _ = Δm * Dm * (N * Δm) := by rw [Matrix.mul_assoc Δm Dm, D_X_of N h]
      _ = (3 : ℤ) • (N * Δm) := by rw [Δm_Dm, Matrix.smul_mul, Matrix.one_mul]
  have := sub_eq_zero.mpr h3
  rw [← smul_sub] at this
  exact sub_eq_zero.mp (cancel_zsmul (by norm_num) this)

lemma factor_of {a : ℕ} (A X : Matrix Ix Ix ℤ) (B : Matrix Ix (Fin a) ℤ) (C : Matrix (Fin a) Ix ℤ)
    (hker : ∀ v, A *ᵥ v = 0 → B *ᵥ (C *ᵥ v) = v) (hAX : A * X = 0) (hX : Xᵀ = X) :
    X = B * (C * X * Cᵀ) * Bᵀ := by
  have hcol : B * (C * X) = X := cols_in_kernel' _ _ _ _ hker hAX
  have hright : X * Cᵀ * Bᵀ = X := by
    have := congrArg Matrix.transpose hcol
    rwa [hX, Matrix.transpose_mul, Matrix.transpose_mul, hX] at this
  calc X = B * (C * X) := hcol.symm
    _ = B * (C * (X * Cᵀ * Bᵀ)) := by rw [hright]
    _ = B * (C * X * Cᵀ) * Bᵀ := by simp only [Matrix.mul_assoc]

/-! ### Step 4: the W-lattice and the parity of `v₁₁(det G̃)` -/

section Wside

variable (D : Fx3Data)

def AW : Matrix Ix Ix ℤ := (At D.Q D.a - (3 : ℤ) • 1) * (At D.Q D.a - (14 : ℤ) • 1)

/-- `N_W = 9(Ã + 4I) - Jw`. -/
def NW : Matrix Ix Ix ℤ := (9 : ℤ) • (At D.Q D.a + (4 : ℤ) • 1) - Jw

lemma AW_comm : AW D = (At D.Q D.a - (14 : ℤ) • 1) * (At D.Q D.a - (3 : ℤ) • 1) := by
  unfold AW; noncomm_ring

lemma AW_NW : AW D * NW D = 0 := by
  have e1 : AW D * NW D =
      (9 : ℤ) • ((At D.Q D.a - (3 : ℤ) • 1) * (At D.Q D.a + (4 : ℤ) • 1) *
        (At D.Q D.a - (14 : ℤ) • 1)) -
        (At D.Q D.a - (3 : ℤ) • 1) * ((At D.Q D.a - (14 : ℤ) • 1) * Jw) := by
    unfold AW NW; noncomm_ring
  rw [e1, A3_A4, A14_Jw, Matrix.mul_zero, sub_zero, Matrix.smul_mul, Matrix.mul_sub, Jw_At,
    Matrix.mul_smul, Matrix.mul_one, sub_self, smul_zero, smul_zero]

lemma DNW_symm : (Dm * NW D)ᵀ = Dm * NW D := by
  have e : Dm * NW D = (9 : ℤ) • (Dm * At D.Q D.a + (4 : ℤ) • Dm) - Dm * Jw := by
    simp only [NW, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one]
  rw [e, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_smul, DAt_symm, Dm_symm, DJw_symm]

/-- On `ker A_W`: `9 (Ã - 3I) B_W = Jw B_W`. -/
lemma U_rel {aW : ℕ} (BW : Matrix Ix (Fin aW) ℤ) (h : AW D * BW = 0) :
    (9 : ℤ) • ((At D.Q D.a - (3 : ℤ) • 1) * BW) = Jw * BW := by
  set U := (At D.Q D.a - (3 : ℤ) • 1) * BW with hU
  have hAU : At D.Q D.a * U = (14 : ℤ) • U := by
    have : (At D.Q D.a - (14 : ℤ) • 1) * U = 0 := by
      rw [hU, ← Matrix.mul_assoc, ← AW_comm, h]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at this; exact this
  have hJU : Jw * U = (11 : ℤ) • (Jw * BW) := by
    rw [hU, ← Matrix.mul_assoc, Jw_A3, Matrix.smul_mul]
  have h99 : (99 : ℤ) • U = Jw * U := by
    have e1 : (At D.Q D.a * At D.Q D.a + At D.Q D.a) * U = (210 : ℤ) • U := by
      rw [Matrix.add_mul, Matrix.mul_assoc, hAU, Matrix.mul_smul, hAU, smul_smul, ← add_smul]
      norm_num
    rw [D.eqn, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul] at e1
    have e2 : (2 : ℤ) • ((99 : ℤ) • U - Jw * U) = 0 := by
      rw [smul_sub, smul_smul]
      have : (2 : ℤ) • (Jw * U) = (210 : ℤ) • U - (12 : ℤ) • U := by rw [← e1]; abel
      rw [this, ← sub_smul, ← sub_smul]; norm_num
    exact sub_eq_zero.mp (cancel_zsmul (by norm_num) e2)
  have : (11 : ℤ) • ((9 : ℤ) • U - Jw * BW) = 0 := by
    rw [smul_sub, smul_smul, ← hJU, ← h99]; norm_num
  exact sub_eq_zero.mp (cancel_zsmul (by norm_num) this)

lemma NW_on {aW : ℕ} (BW : Matrix Ix (Fin aW) ℤ) (h : AW D * BW = 0) :
    NW D * BW = (63 : ℤ) • BW := by
  have h9 := U_rel D BW h
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul] at h9
  rw [NW, Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← h9]
  module

lemma AW_Jw : AW D * Jw = 0 := by
  rw [AW, Matrix.mul_assoc, A14_Jw, Matrix.mul_zero]

variable {D}

/-- `3^a · 99 · det G̃ = t² d_W` with `d_W ∣ 189^{a_W}` (up to a cofactor). -/
lemma glue (L : ZLat D) :
    ∃ (t dW kW : ℤ) (aW : ℕ),
      (3 : ℤ) ^ L.a * L.Gt.det * 99 = t * dW * t ∧ dW * kW = 189 ^ aW := by
  obtain ⟨aW, BW, CW, hCBW, hABW, hkerW⟩ := exists_kernel_basis (AW D)
  -- W-Gram
  set XW := NW D * Δm with hXW
  have hXWs : XWᵀ = XW := X_symm_of _ (DNW_symm D)
  have hAXW : AW D * XW = 0 := by rw [hXW, ← Matrix.mul_assoc, AW_NW, Matrix.zero_mul]
  set KW := CW * XW * CWᵀ with hKW
  have hfW : XW = BW * KW * BWᵀ := factor_of _ _ _ _ hkerW hAXW hXWs
  have hGK : (BWᵀ * Dm * BW) * KW = (189 : ℤ) • 1 := by
    have e1 : BWᵀ * Dm * XW * CWᵀ = (BWᵀ * Dm * BW) * KW := by
      conv_lhs => rw [hfW]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.transpose_mul CW BW, hCBW, Matrix.transpose_one, Matrix.mul_one]
    have e2 : BWᵀ * Dm * XW * CWᵀ = (189 : ℤ) • 1 := by
      have h : BWᵀ * Dm * XW * CWᵀ = (3 : ℤ) • ((NW D * BW)ᵀ * CWᵀ) := by
        rw [hXW, Matrix.mul_assoc BWᵀ Dm, D_X_of _ (DNW_symm D), Matrix.mul_smul, Matrix.smul_mul,
          Matrix.transpose_mul]
      rw [h, NW_on D BW hABW, Matrix.transpose_smul, Matrix.smul_mul, ← Matrix.transpose_mul,
        hCBW, Matrix.transpose_one, smul_smul]
      norm_num
    rw [← e1, e2]
  have hdetW : (BWᵀ * Dm * BW).det * KW.det = 189 ^ aW := by
    rw [← Matrix.det_mul, hGK, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  -- glued matrix
  let ones : Matrix Ix Unit ℤ := Matrix.of fun _ _ => 1
  let wrow : Matrix Unit Ix ℤ := Matrix.of fun _ j => wt j
  have hJw : ones * wrow = Jw := by ext i j; simp [ones, wrow, Jw, Matrix.mul_apply]
  have hwB : wrow * L.B = 0 := by
    ext u k
    have := congrFun (congrFun L.JB (Sum.inr 0)) k
    simpa [Jw, wrow, Matrix.mul_apply] using this
  let X : Matrix Ix (Fin L.a ⊕ Unit) ℤ := Matrix.fromCols L.B ones
  have hA3B : (At D.Q D.a - (3 : ℤ) • 1) * L.B = 0 := by
    rw [Matrix.sub_mul, L.AB, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hAX : AW D * X = 0 := by
    have h1 : AW D * L.B = 0 := by rw [AW_comm, Matrix.mul_assoc, hA3B, Matrix.mul_zero]
    have h2 : AW D * ones = 0 := by
      ext i u
      have := congrFun (congrFun (AW_Jw D) i) (Sum.inr 0)
      simpa [Jw, wt, ones, Matrix.mul_apply] using this
    simp only [X, Matrix.mul_fromCols, h1, h2]
    ext i j; cases j <;> rfl
  have hX : BW * (CW * X) = X := cols_in_kernel' _ _ _ _ hkerW hAX
  set T := CW * X with hT
  -- Y with X Y = 99 BW
  set Z := (99 : ℤ) • BW - Jw * BW with hZdef
  have hZ : (At D.Q D.a - (3 : ℤ) • 1) * Z = 0 := by
    have h9 := U_rel D BW hABW
    have e : (At D.Q D.a - (3 : ℤ) • 1) * Z =
        (11 : ℤ) • ((9 : ℤ) • ((At D.Q D.a - (3 : ℤ) • 1) * BW) - Jw * BW) := by
      rw [hZdef, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, A3_Jw, Matrix.smul_mul,
        smul_sub, smul_smul]
      norm_num
    rw [e, h9, sub_self, smul_zero]
  have hBCZ : L.B * (L.C * Z) = Z := cols_in_kernel' _ _ _ _ L.ker hZ
  let Y : Matrix (Fin L.a ⊕ Unit) (Fin aW) ℤ := Matrix.fromRows (L.C * Z) (wrow * BW)
  have hXY : X * Y = (99 : ℤ) • BW := by
    simp only [X, Y, Matrix.fromCols_mul_fromRows, hBCZ]
    rw [← Matrix.mul_assoc, hJw, hZdef, sub_add_cancel]
  have hTY : T * Y = (99 : ℤ) • 1 := by
    have h1 : BW * (T * Y) = (99 : ℤ) • BW := by rw [← Matrix.mul_assoc, hX, hXY]
    have h2 := congrArg (CW * ·) h1
    rw [← Matrix.mul_assoc, hCBW, Matrix.one_mul, Matrix.mul_smul, hCBW] at h2
    exact h2
  have hXinj : ∀ Z' : Matrix (Fin L.a ⊕ Unit) (Fin L.a ⊕ Unit) ℤ, X * Z' = 0 → Z' = 0 := by
    intro Z' hZ'
    rw [← Matrix.fromRows_toRows Z'] at hZ' ⊢
    simp only [X, Matrix.fromCols_mul_fromRows] at hZ'
    have hJ : Jw * (L.B * Z'.toRows₁ + ones * Z'.toRows₂) = (99 : ℤ) • (ones * Z'.toRows₂) := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, L.JB, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc]
      have : Jw * ones = (99 : ℤ) • ones := by
        ext i u
        simp only [Jw, ones, Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.smul_apply,
          smul_eq_mul, sum_wt]
      rw [this, Matrix.smul_mul]
    rw [hZ', Matrix.mul_zero] at hJ
    have h2 : ones * Z'.toRows₂ = 0 := cancel_zsmul (by norm_num) hJ.symm
    have h2' : Z'.toRows₂ = 0 := by
      ext u j
      have := congrFun (congrFun h2 (Sum.inr 0)) j
      simpa [ones, Matrix.mul_apply] using this
    rw [h2', Matrix.mul_zero, add_zero] at hZ'
    have h1' : Z'.toRows₁ = 0 := by
      have := congrArg (L.C * ·) hZ'
      simp only [← Matrix.mul_assoc, L.CB, Matrix.one_mul, Matrix.mul_zero] at this
      exact this
    rw [h1', h2']; ext i j; cases i <;> rfl
  have hYT : Y * T = (99 : ℤ) • 1 := by
    have h1 : X * (Y * T - (99 : ℤ) • 1) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hXY, Matrix.smul_mul, hX, Matrix.mul_smul,
        Matrix.mul_one, sub_self]
    exact sub_eq_zero.mp (hXinj _ h1)
  have hcard : aW = L.a + 1 := by
    have h := Matrix.trace_mul_comm T Y
    rw [hTY, hYT, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_one] at h
    simp at h
    omega
  let e : Fin aW ≃ Fin L.a ⊕ Unit := Fintype.equivOfCardEq (by simp [hcard])
  let T' : Matrix (Fin L.a ⊕ Unit) (Fin L.a ⊕ Unit) ℤ := T.submatrix e.symm id
  let GW' := (BWᵀ * Dm * BW).submatrix e.symm e.symm
  have hXX : Xᵀ * Dm * X = T'ᵀ * GW' * T' := by
    have h1 : Xᵀ * Dm * X = Tᵀ * (BWᵀ * Dm * BW) * T := by
      conv_lhs => rw [← hX]
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [T', GW', Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]
  have hDones : onesᵀ * Dm = wrow := by
    ext u j; simp [ones, wrow, Dm, Matrix.mul_diagonal]
  have hblock : Xᵀ * Dm * X =
      Matrix.fromBlocks (L.Bᵀ * Dm * L.B) 0 (onesᵀ * Dm * L.B) (onesᵀ * Dm * ones) := by
    have hz : L.Bᵀ * Dm * ones = 0 := by
      have : (onesᵀ * Dm * L.B)ᵀ = L.Bᵀ * Dm * ones := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Dm_symm, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      rw [← this, hDones, hwB, Matrix.transpose_zero]
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols, hz]
  have h99 : (onesᵀ * Dm * ones).det = 99 := by
    rw [hDones, Matrix.det_unique]
    simp [wrow, ones, Matrix.mul_apply, Fintype.sum_sum_type, wt]
  refine ⟨T'.det, (BWᵀ * Dm * BW).det, KW.det, aW, ?_, hdetW⟩
  have := congrArg Matrix.det hXX
  rw [hblock, Matrix.det_fromBlocks_zero₁₂, h99, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_submatrix_equiv_self, L.G3, Matrix.det_smul,
    Fintype.card_fin] at this
  linear_combination this

end Wside

/-! ### Arithmetic -/

lemma not11_of {aW : ℕ} {kW dW : ℤ} (h : dW * kW = 189 ^ aW) : ¬ (11 : ℤ) ∣ dW := by
  intro h11
  have h1 : (11 : ℤ) ∣ 189 ^ aW := h ▸ dvd_mul_of_dvd_left h11 kW
  have hp : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have := hp.dvd_of_dvd_pow h1
  norm_num at this

lemma Gt_mod_three {a aW : ℕ} {d k t dW kW : ℤ} (hd : 0 < d) (hk : d * k = 77 ^ a)
    (hglue : (3 : ℤ) ^ a * d * 99 = t * dW * t) (hW : dW * kW = 189 ^ aW) : d % 3 = 2 := by
  have h11 := not11_of hW
  obtain ⟨Dn, rfl⟩ : ∃ Dn : ℕ, d = Dn := ⟨d.toNat, by omega⟩
  have hD : Dn ∣ 7 ^ a * 11 ^ a := by
    have e : (7 : ℤ) ^ a * 11 ^ a = (Dn : ℤ) * k := by rw [← mul_pow]; norm_num; rw [← hk]
    have : (Dn : ℤ) ∣ (7 : ℤ) ^ a * 11 ^ a := ⟨k, e⟩
    exact_mod_cast this
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hD
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hz
  have hNat : 3 ^ a * (7 ^ i * 11 ^ j) * 99 = t.natAbs * dW.natAbs * t.natAbs := by
    have := congrArg Int.natAbs hglue
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hW0 : dW.natAbs ≠ 0 := by
    intro h0; rw [h0] at hNat; simp at hNat
  have ht0 : t.natAbs ≠ 0 := by
    intro h0; rw [h0] at hNat; simp at hNat
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hWv : padicValNat 11 dW.natAbs = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h; exact h11 (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have hz11 : ∀ q : ℕ, ¬ 11 ∣ q → padicValNat 11 q = 0 := fun q hq =>
    padicValNat.eq_zero_of_not_dvd hq
  have h7 : padicValNat 11 (7 ^ i) = 0 := by
    apply hz11; intro h
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 11) h; norm_num at this
  have h3 : padicValNat 11 (3 ^ a) = 0 := by
    apply hz11; intro h
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 11) h; norm_num at this
  have h9 : padicValNat 11 9 = 0 := hz11 9 (by norm_num)
  have hv := congrArg (padicValNat 11) hNat
  rw [padicValNat.mul (by positivity) (by norm_num), padicValNat.mul (by positivity)
      (by positivity), padicValNat.mul (by positivity) (by positivity), h3, h7,
    padicValNat.prime_pow, padicValNat.mul (mul_ne_zero ht0 hW0) ht0, padicValNat.mul ht0 hW0,
    hWv, show (99 : ℕ) = 9 * 11 by rfl, padicValNat.mul (by norm_num) (by norm_num), h9,
    padicValNat.self (by norm_num)] at hv
  have hodd : j % 2 = 1 := by omega
  have := nat_mod_three (i := i) hodd
  omega

/-! ### The ℤ[ω] side (32 free orbits) -/

section Eside

variable (D : Fx3Data)

lemma scal_herm32 (k : ℤ) : ((k : ℤ) • (1 : Matrix (Fin 32) (Fin 32) Eis))ᴴ = k • 1 := by
  apply Matrix.ext; intro i j
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.one_apply, star_zsmul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- `N' = M + 4I`. -/
def NE : Matrix (Fin 32) (Fin 32) Eis := D.M + (4 : ℤ) • 1

lemma NE_herm : (NE D)ᴴ = NE D := by
  rw [NE, Matrix.conjTranspose_add, D.M_herm, scal_herm32]

lemma M3_NE : (D.M - (3 : ℤ) • 1) * NE D = 0 := by
  have : (D.M - (3 : ℤ) • 1) * NE D = D.M * D.M + D.M - (12 : ℤ) • 1 := by
    unfold NE; noncomm_ring
  rw [this, D.M_eq, sub_self]

structure ELat where
  a : ℕ
  B : Matrix (Fin 32) (Fin a) Eis
  C : Matrix (Fin a) (Fin 32) Eis
  CB : C * B = 1
  MB : D.M * B = (3 : ℤ) • B
  ker : ∀ v, (D.M - (3 : ℤ) • 1) *ᵥ v = 0 → B *ᵥ (C *ᵥ v) = v

lemma exists_ELat : Nonempty (ELat D) := by
  obtain ⟨a, B, C, hCB, hAB, hker⟩ := exists_kernel_basis (D.M - (3 : ℤ) • 1)
  have hMB : D.M * B = (3 : ℤ) • B := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at hAB; exact hAB
  exact ⟨⟨a, B, C, hCB, hMB, hker⟩⟩

variable {D}

lemma ELat.NB (L : ELat D) : NE D * L.B = (7 : Eis) • L.B := by
  rw [NE, Matrix.add_mul, L.MB, Matrix.smul_mul, Matrix.one_mul, ← add_smul]
  rw [← Int.cast_smul_eq_zsmul Eis]
  norm_num

lemma ELat.col (L : ELat D) : L.B * (L.C * NE D) = NE D :=
  cols_in_kernel' _ _ _ _ L.ker (M3_NE D)

def ELat.K (L : ELat D) : Matrix (Fin L.a) (Fin L.a) Eis := L.C * NE D * L.Cᴴ

lemma ELat.gram (L : ELat D) :
    NE D = L.B * L.K * L.Bᴴ ∧ L.K * (L.Bᴴ * L.B) = (7 : Eis) • 1 :=
  gram_lemma (NE D) L.B L.C 7 (NE_herm D) L.CB L.col L.NB

lemma ELat.det_eq (L : ELat D) : L.K.det * (L.Bᴴ * L.B).det = 7 ^ L.a :=
  gram_det _ _ _ L.gram.2

lemma ELat.rho_det (L : ELat D) : Eis.rho (L.Bᴴ * L.B).det = 1 := by
  set d' := (L.Bᴴ * L.B).det with hd'
  have hstar : star d' = d' := by
    rw [hd', ← Matrix.det_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hint := Eis.eq_intCast_of_star_eq d' hstar
  set e := d'.re
  have hdvd : e ∣ 7 ^ L.a := by
    apply Eis.intCast_dvd_intCast
    refine ⟨L.K.det, ?_⟩
    rw [← hint, mul_comm, L.det_eq]; push_cast; rfl
  have hnn : (0 : ℂ) ≤ Eis.toC d' := gram_det_nonneg Eis.toC Eis.toC_star L.B
  rw [hint, Eis.toC_intCast] at hnn
  have he0 : 0 ≤ e := by
    have := (Complex.le_def.mp hnn).1
    simp at this; exact_mod_cast this
  obtain ⟨E, hE⟩ : ∃ E : ℕ, e = E := ⟨e.toNat, by omega⟩
  have hEd : E ∣ 7 ^ L.a := by rw [hE] at hdvd; exact_mod_cast hdvd
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hEd
  rw [hint, Eis.rho_intCast, hE, hc]
  push_cast
  have : (7 : ZMod 3) = 1 := by decide
  rw [this, one_pow]

end Eside

/-! ### Reduction modulo 3 and the contradiction -/

/-- Selection of the free coordinates. -/
def Pf : Matrix (Fin 32) Ix (ZMod 3) := Matrix.of fun U v => if v = Sum.inl U then 1 else 0

lemma Pf_PfT : Pf * Pfᵀ = 1 := by
  ext U V
  simp [Pf, Matrix.mul_apply, Matrix.one_apply, eq_comm]

lemma NZ_ll (D : Fx3Data) (U V : Fin 32) :
    NZ D (Sum.inl U) (Sum.inl V) = 11 * (D.Q U V + 4 * (if U = V then 1 else 0)) - 6 := by
  simp only [NZ, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, At,
    Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Sum.inl.injEq, Jw, Matrix.of_apply, wt,
    smul_eq_mul]
  ring

lemma NE_apply (D : Fx3Data) (U V : Fin 32) :
    Eis.rho (NE D U V) = ((D.Q U V : ℤ) : ZMod 3) + 4 * (if U = V then 1 else 0) := by
  rw [NE, Matrix.add_apply, Matrix.smul_apply, map_add, D.cong, map_zsmul, Matrix.one_apply]
  by_cases h : U = V <;> simp [h, zsmul_eq_mul]

lemma X_mod3 (D : Fx3Data) :
    (XZ D).map (Int.castRingHom (ZMod 3)) = Pfᵀ * ((2 : ZMod 3) • (NE D).map Eis.rho) * Pf := by
  ext v v'
  rw [Matrix.map_apply, XZ, Δm, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Pf, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.map_apply]
  rcases v with U | i <;> rcases v' with V | j
  · simp only [Sum.inl.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, smul_eq_mul, dl, eq_intCast]
    rw [NE_apply, NZ_ll]
    by_cases h : U = V
    · subst h; simp only [if_true]; push_cast
      generalize ((D.Q U U : ℤ) : ZMod 3) = x; revert x; decide
    · simp only [h, if_false]; push_cast
      generalize ((D.Q U V : ℤ) : ZMod 3) = x; revert x; decide
  · simp only [dl, eq_intCast, Int.cast_mul]
    have : ((3 : ℤ) : ZMod 3) = 0 := by decide
    simp only [this, mul_zero]
    simp
  · simp only [reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, dl, mul_one,
      eq_intCast]
    obtain ⟨c, hc⟩ := NZ_fixed_row D i (Sum.inl V)
    rw [hc]; push_cast
    have : (3 : ZMod 3) = 0 := by decide
    rw [this, zero_mul]
  · simp only [dl, eq_intCast, Int.cast_mul]
    have : ((3 : ℤ) : ZMod 3) = 0 := by decide
    simp only [this, mul_zero]
    simp

lemma rank_le_of_eq' {k m : ℕ} {Kb : Matrix (Fin k) (Fin k) (ZMod 3)}
    (P : Matrix (Fin k) (Fin m) (ZMod 3)) (Z : Matrix (Fin m) (Fin k) (ZMod 3))
    (hK : Kb = P * Z) (hdet : Kb.det ≠ 0) : k ≤ m :=
  rank_le_of_eq P Z hK hdet

/-- No `Fx3Data` exists.  PROVED (classical). -/
theorem no_Fx3Data (D : Fx3Data) : False := by
  obtain ⟨L⟩ := exists_ZLat D
  obtain ⟨E⟩ := exists_ELat D
  obtain ⟨t, dW, kW, aW, hglue, hW⟩ := glue L
  have hd3 := Gt_mod_three L.det_pos L.det_eq hglue hW
  set φ := Int.castRingHom (ZMod 3) with hφ
  set ρ := Eis.rho with hρ
  have hX3 := X_mod3 D
  have hBstar : (E.Bᴴ).map ρ = (E.B.map ρ)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, ρ]
  have hCstar : (E.Cᴴ).map ρ = (E.C.map ρ)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, ρ]
  have hNE3 : (NE D).map ρ = (2 : ZMod 3) • (Pf * (XZ D).map φ * Pfᵀ) := by
    rw [hX3]
    have : Pf * (Pfᵀ * ((2 : ZMod 3) • (NE D).map ρ) * Pf) * Pfᵀ =
        (2 : ZMod 3) • (NE D).map ρ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Pf_PfT, Matrix.one_mul, Matrix.mul_assoc,
        Pf_PfT, Matrix.mul_one]
    rw [this, smul_smul]
    have h4 : (2 : ZMod 3) * 2 = 1 := by decide
    rw [h4, one_smul]
  set P := L.C.map φ * Pfᵀ * E.B.map ρ with hP
  set P' := E.C.map ρ * Pf * L.B.map φ with hP'
  have hKbar : L.K.map φ = P * ((2 : ZMod 3) • (E.K.map ρ * Pᵀ)) := by
    have h1 : L.K.map φ = L.C.map φ * (XZ D).map φ * (L.C.map φ)ᵀ := by
      rw [ZLat.K, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    have h2 : (NE D).map ρ = E.B.map ρ * E.K.map ρ * (E.B.map ρ)ᵀ := by
      conv_lhs => rw [E.gram.1]
      rw [Matrix.map_mul, Matrix.map_mul, hBstar]
    rw [h1, hX3, h2, hP, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hK'bar : E.K.map ρ = P' * ((2 : ZMod 3) • (L.K.map φ * P'ᵀ)) := by
    have h1 : E.K.map ρ = E.C.map ρ * (NE D).map ρ * (E.C.map ρ)ᵀ := by
      rw [ELat.K, Matrix.map_mul, Matrix.map_mul, hCstar]
    have h2 : (XZ D).map φ = L.B.map φ * L.K.map φ * (L.B.map φ)ᵀ := by
      conv_lhs => rw [L.factor]
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    rw [h1, hNE3, h2, hP', Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hdZ : (L.K.map φ).det * φ L.Gt.det = 2 ^ L.a := by
    have := congrArg φ L.det_eq
    rw [map_mul, map_pow] at this
    rw [show (L.K.map φ).det = φ L.K.det from (RingHom.map_det φ L.K).symm, mul_comm, this]
    rfl
  have hdE : (E.K.map ρ).det * ρ (E.Bᴴ * E.B).det = 1 := by
    have := congrArg ρ E.det_eq
    rw [map_mul, RingHom.map_det, map_pow] at this
    rw [show E.K.map ρ = ρ.mapMatrix E.K from rfl, this]
    have : ρ 7 = 1 := by rw [hρ, map_ofNat]; decide
    rw [this, one_pow]
  have hKne : (L.K.map φ).det ≠ 0 := by
    intro h; rw [h, zero_mul] at hdZ
    exact absurd hdZ.symm (pow_ne_zero _ (by decide))
  have hK'ne : (E.K.map ρ).det ≠ 0 := by
    intro h; rw [h, zero_mul] at hdE; exact zero_ne_one hdE
  have hle1 := rank_le_of_eq' P _ hKbar hKne
  have hle2 := rank_le_of_eq' P' _ hK'bar hK'ne
  have hρd := E.rho_det
  have hφd : φ L.Gt.det = 2 := by
    have hdec : L.Gt.det = 2 + 3 * (L.Gt.det / 3) := by
      have := Int.mul_ediv_add_emod L.Gt.det 3; omega
    show ((L.Gt.det : ℤ) : ZMod 3) = 2
    rw [hdec]; push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, add_zero]
  rw [hρd, _root_.mul_one] at hdE
  rw [hφd] at hdZ
  have haa : E.a = L.a := le_antisymm hle2 hle1
  have key : ∀ (k : ℕ) (Pk : Matrix (Fin k) (Fin k) (ZMod 3))
      (K1 K2 : Matrix (Fin k) (Fin k) (ZMod 3)),
      K1 = Pk * ((2 : ZMod 3) • (K2 * Pkᵀ)) → K2.det = 1 → K1.det * 2 = 2 ^ k → False := by
    intro k Pk K1 K2 h1 h2 h3
    rw [h1, Matrix.mul_smul, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, h2] at h3
    have h2k : (2 : ZMod 3) ^ k ≠ 0 := pow_ne_zero _ (by decide)
    have hsq : Pk.det * Pk.det * 2 = 1 := by
      apply mul_left_cancel₀ h2k
      linear_combination h3
    have : ∀ x : ZMod 3, x * x * 2 ≠ 1 := by decide
    exact this _ hsq
  obtain ⟨Ea, EB, EC, ECB, EMB, Eker⟩ := E
  simp only at haa hKbar hdE P hP
  subst haa
  exact key _ P _ _ hKbar hdE hdZ

#print axioms no_Fx3Data

#print axioms glue
#print axioms Gt_mod_three

#print axioms ZLat.fixed_dvd
#print axioms ZLat.GK
#print axioms ZLat.det_pos

#print axioms DAt_symm
#print axioms Jw_At
#print axioms A3_NZ
#print axioms DNZ_symm
#print axioms NZ_fixed_row

end Fx3
end ConwayLattice
