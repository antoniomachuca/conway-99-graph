/-
  ConwayLattice/Discriminant.lean

  The discriminant obstruction (Djematene, Zenodo 10.5281/zenodo.23305123, fixed-point-free
  part; reviewed in research/discriminant_obstruction/).  There is no pair (Q, M) with

  * Q ∈ M₃₃(ℤ) symmetric, Q J = 14 J, Q² + Q = 12 I + 6 J;
  * M ∈ M₃₃(ℤ[ω]) Hermitian, M² + M = 12 I;
  * ρ(M) = Q mod 3 entrywise, ρ : ℤ[ω] → 𝔽₃, ω ↦ 1.

  Proof.  L = ker_ℤ(Q - 3I) and L' = ker_ℤ[ω](M - 3I) have bases B, B' with integral left
  inverses (`exists_kernel_basis`).  N = 11(Q + 4I) - 6J is 77 on L and N' = M + 4I is 7 on L',
  so d = det(BᵀB) divides 77^a and d' = det(B'ᴴB') divides 7^a' (`gram_lemma`).  Gluing L with
  the all-ones vector inside ker((Q - 3I)(Q - 14I)), where 3(Q + 4I) - J is 21, gives
  33 d = t² d_W with 11 ∤ d_W, so d ≡ 2 (mod 3).  d' is a positive power of 7, so d' ≡ 1.
  Reducing mod 3, N̄ = 2 N̄', which forces a = a' and d ≡ d' · (square) (mod 3): contradiction.
-/
import ConwayLattice.Eisenstein
import ConwayLattice.SatKernel
import ConwayLattice.Gram
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace ConwayLattice

open Matrix ComplexOrder

/-- The all-ones 33 × 33 matrix. -/
def J33 : Matrix (Fin 33) (Fin 33) ℤ := Matrix.of fun _ _ => 1

/-- The data read off a fixed-point-free order-3 automorphism. -/
structure QMData where
  Q : Matrix (Fin 33) (Fin 33) ℤ
  M : Matrix (Fin 33) (Fin 33) Eis
  Q_symm : Qᵀ = Q
  Q_row : Q * J33 = (14 : ℤ) • J33
  Q_eq : Q * Q + Q = (12 : ℤ) • (1 : Matrix (Fin 33) (Fin 33) ℤ) + (6 : ℤ) • J33
  M_herm : Mᴴ = M
  M_eq : M * M + M = (12 : ℤ) • (1 : Matrix (Fin 33) (Fin 33) Eis)
  cong : ∀ i j, Eis.rho (M i j) = ((Q i j : ℤ) : ZMod 3)

/-! ### Generic helpers -/

lemma cancel_zsmul {m n : Type*} {k : ℤ} (hk : k ≠ 0) {X : Matrix m n ℤ} (h : k • X = 0) :
    X = 0 := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at this
  exact this.resolve_left hk

/-- Columns of `N` in the kernel of `A` are fixed by `B * C`. -/
lemma cols_in_kernel' {R : Type*} [CommRing R] {n a : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin n) (Fin n) R) (N : Matrix (Fin n) ι R)
    (B : Matrix (Fin n) (Fin a) R) (C : Matrix (Fin a) (Fin n) R)
    (hker : ∀ v, A *ᵥ v = 0 → B *ᵥ (C *ᵥ v) = v) (hAN : A * N = 0) :
    B * (C * N) = N := by
  ext i j
  have hcol : A *ᵥ (fun k => N k j) = 0 := by
    ext k
    have := congrFun (congrFun hAN k) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have := congrFun (hker _ hcol) i
  rw [← this]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]

lemma J_transpose : J33ᵀ = J33 := by ext i j; simp [J33]

lemma scal_herm (k : ℤ) : ((k : ℤ) • (1 : Matrix (Fin 33) (Fin 33) Eis))ᴴ = k • 1 := by
  apply Matrix.ext; intro i j
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.one_apply, star_zsmul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

section Zside

variable (D : QMData)

lemma J_mul_Q : J33 * D.Q = (14 : ℤ) • J33 := by
  have := congrArg Matrix.transpose D.Q_row
  rwa [Matrix.transpose_mul, D.Q_symm, J_transpose, Matrix.transpose_smul, J_transpose] at this

lemma Q3_Q4 : (D.Q - (3 : ℤ) • 1) * (D.Q + (4 : ℤ) • 1) = (6 : ℤ) • J33 := by
  have : (D.Q - (3 : ℤ) • 1) * (D.Q + (4 : ℤ) • 1) = D.Q * D.Q + D.Q - (12 : ℤ) • 1 := by
    noncomm_ring
  rw [this, D.Q_eq, add_sub_cancel_left]

lemma Q3_J : (D.Q - (3 : ℤ) • 1) * J33 = (11 : ℤ) • J33 := by
  rw [Matrix.sub_mul, D.Q_row, Matrix.smul_mul, Matrix.one_mul, ← sub_smul]; norm_num

lemma J_Q3 : J33 * (D.Q - (3 : ℤ) • 1) = (11 : ℤ) • J33 := by
  rw [Matrix.mul_sub, J_mul_Q, Matrix.mul_smul, Matrix.mul_one, ← sub_smul]; norm_num

lemma Q14_J : (D.Q - (14 : ℤ) • 1) * J33 = 0 := by
  rw [Matrix.sub_mul, D.Q_row, Matrix.smul_mul, Matrix.one_mul, sub_self]

/-- `N = 11 (Q + 4I) - 6J`. -/
def NZ : Matrix (Fin 33) (Fin 33) ℤ := (11 : ℤ) • (D.Q + (4 : ℤ) • 1) - (6 : ℤ) • J33

lemma NZ_symm : (NZ D)ᴴ = NZ D := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [NZ, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_one, D.Q_symm, J_transpose]

lemma Q3_NZ : (D.Q - (3 : ℤ) • 1) * NZ D = 0 := by
  have : (D.Q - (3 : ℤ) • 1) * NZ D =
      (11 : ℤ) • ((D.Q - (3 : ℤ) • 1) * (D.Q + (4 : ℤ) • 1)) -
        (6 : ℤ) • ((D.Q - (3 : ℤ) • 1) * J33) := by
    simp only [NZ, Matrix.mul_sub, Matrix.mul_smul]
  rw [this, Q3_Q4, Q3_J, smul_smul, smul_smul]; norm_num

/-- The integral lattice `ker (Q - 3I)`. -/
structure ZLat where
  a : ℕ
  B : Matrix (Fin 33) (Fin a) ℤ
  C : Matrix (Fin a) (Fin 33) ℤ
  CB : C * B = 1
  QB : D.Q * B = (3 : ℤ) • B
  JB : J33 * B = 0
  ker : ∀ v, (D.Q - (3 : ℤ) • 1) *ᵥ v = 0 → B *ᵥ (C *ᵥ v) = v

lemma exists_ZLat : Nonempty (ZLat D) := by
  obtain ⟨a, B, C, hCB, hAB, hker⟩ := exists_kernel_basis (D.Q - (3 : ℤ) • 1)
  have hQB : D.Q * B = (3 : ℤ) • B := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at hAB; exact hAB
  have hJB : J33 * B = 0 := by
    have h1 : J33 * D.Q * B = (14 : ℤ) • (J33 * B) := by rw [J_mul_Q, Matrix.smul_mul]
    have h2 : J33 * D.Q * B = (3 : ℤ) • (J33 * B) := by
      rw [Matrix.mul_assoc, hQB, Matrix.mul_smul]
    have h3 : (11 : ℤ) • (J33 * B) = 0 := by
      have := h1.symm.trans h2
      rw [← sub_eq_zero, ← sub_smul] at this; norm_num at this
      rw [this, smul_zero]
    exact cancel_zsmul (by norm_num) h3
  exact ⟨⟨a, B, C, hCB, hQB, hJB, hker⟩⟩

variable {D}

lemma ZLat.NB (L : ZLat D) : NZ D * L.B = (77 : ℤ) • L.B := by
  rw [NZ, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, L.QB, Matrix.smul_mul,
    Matrix.one_mul, L.JB, smul_zero, sub_zero, ← add_smul, smul_smul]
  norm_num

lemma ZLat.col (L : ZLat D) : L.B * (L.C * NZ D) = NZ D :=
  cols_in_kernel' _ _ _ _ L.ker (Q3_NZ D)

/-- `K = C N Cᴴ`. -/
def ZLat.K (L : ZLat D) : Matrix (Fin L.a) (Fin L.a) ℤ := L.C * NZ D * L.Cᴴ

lemma ZLat.gram (L : ZLat D) :
    NZ D = L.B * L.K * L.Bᴴ ∧ L.K * (L.Bᴴ * L.B) = (77 : ℤ) • 1 :=
  gram_lemma (NZ D) L.B L.C 77 (NZ_symm D) L.CB L.col L.NB

lemma ZLat.det_eq (L : ZLat D) : L.K.det * (L.Bᴴ * L.B).det = 77 ^ L.a :=
  gram_det _ _ _ L.gram.2

lemma ZLat.det_pos (L : ZLat D) : 0 < (L.Bᴴ * L.B).det := by
  have hnn := gram_det_nonneg (Int.castRingHom ℂ) (fun x => by simp) L.B
  have hne : (L.Bᴴ * L.B).det ≠ 0 := by
    intro h; have := L.det_eq; rw [h] at this; simp at this
    exact (pow_ne_zero _ (by norm_num : (77 : ℤ) ≠ 0)) this.symm
  have : (0 : ℝ) ≤ ((L.Bᴴ * L.B).det : ℝ) := by
    have := (Complex.le_def.mp hnn).1
    simpa using this
  have h0 : 0 ≤ (L.Bᴴ * L.B).det := by exact_mod_cast this
  omega

end Zside

/-! ### The W-lattice and the 11-adic parity of `d` -/

section Wside

/-- `A_W = (Q - 3I)(Q - 14I)`. -/
def AW (D : QMData) : Matrix (Fin 33) (Fin 33) ℤ := (D.Q - (3 : ℤ) • 1) * (D.Q - (14 : ℤ) • 1)

/-- `N_W = 3(Q + 4I) - J`. -/
def NW (D : QMData) : Matrix (Fin 33) (Fin 33) ℤ := (3 : ℤ) • (D.Q + (4 : ℤ) • 1) - J33

lemma AW_comm (D : QMData) :
    AW D = (D.Q - (14 : ℤ) • 1) * (D.Q - (3 : ℤ) • 1) := by
  unfold AW; noncomm_ring

lemma AW_NW (D : QMData) : AW D * NW D = 0 := by
  have e1 : AW D * NW D =
      (3 : ℤ) • ((D.Q - (3 : ℤ) • 1) * (D.Q + (4 : ℤ) • 1) * (D.Q - (14 : ℤ) • 1)) -
        (D.Q - (3 : ℤ) • 1) * ((D.Q - (14 : ℤ) • 1) * J33) := by
    unfold AW NW; noncomm_ring
  rw [e1, Q3_Q4, Q14_J, Matrix.mul_zero, sub_zero, Matrix.smul_mul, Matrix.mul_sub, J_mul_Q,
    Matrix.mul_smul, Matrix.mul_one, sub_self, smul_zero, smul_zero]

lemma NW_symm (D : QMData) : (NW D)ᴴ = NW D := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [NW, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_one, D.Q_symm, J_transpose]

/-- On `ker A_W`: `3 (Q - 3I) BW = J BW`. -/
lemma U_rel (D : QMData) {aW : ℕ} (BW : Matrix (Fin 33) (Fin aW) ℤ) (h : AW D * BW = 0) :
    (3 : ℤ) • ((D.Q - (3 : ℤ) • 1) * BW) = J33 * BW := by
  set U := (D.Q - (3 : ℤ) • 1) * BW with hU
  have hQU : D.Q * U = (14 : ℤ) • U := by
    have : (D.Q - (14 : ℤ) • 1) * U = 0 := by
      rw [hU, ← Matrix.mul_assoc, ← AW_comm, h]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at this; exact this
  have hJU : J33 * U = (11 : ℤ) • (J33 * BW) := by
    rw [hU, ← Matrix.mul_assoc, J_Q3, Matrix.smul_mul]
  have h33 : (33 : ℤ) • U = J33 * U := by
    have e1 : (D.Q * D.Q + D.Q) * U = (210 : ℤ) • U := by
      rw [Matrix.add_mul, Matrix.mul_assoc, hQU, Matrix.mul_smul, hQU, smul_smul, ← add_smul]
      norm_num
    rw [D.Q_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul] at e1
    have e2 : (6 : ℤ) • ((33 : ℤ) • U - J33 * U) = 0 := by
      rw [smul_sub, smul_smul]
      have : (6 : ℤ) • (J33 * U) = (210 : ℤ) • U - (12 : ℤ) • U := by rw [← e1]; abel
      rw [this, ← sub_smul, ← sub_smul]; norm_num
    exact sub_eq_zero.mp (cancel_zsmul (by norm_num) e2)
  have : (11 : ℤ) • ((3 : ℤ) • U - J33 * BW) = 0 := by
    rw [smul_sub, smul_smul, ← hJU, ← h33]; norm_num
  exact sub_eq_zero.mp (cancel_zsmul (by norm_num) this)

lemma NW_on (D : QMData) {aW : ℕ} (BW : Matrix (Fin 33) (Fin aW) ℤ) (h : AW D * BW = 0) :
    NW D * BW = (21 : ℤ) • BW := by
  have h3 := U_rel D BW h
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul] at h3
  rw [NW, Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    ← h3]
  module

/-- `33 d = t² d_W` with `d_W ∣ 21^aW` (up to a cofactor). -/
lemma glue {D : QMData} (L : ZLat D) :
    ∃ (t dW kW : ℤ) (aW : ℕ), (L.Bᴴ * L.B).det * 33 = t * dW * t ∧ kW * dW = 21 ^ aW := by
  obtain ⟨aW, BW, CW, hCBW, hABW, hkerW⟩ := exists_kernel_basis (AW D)
  -- the W-lattice Gram identity
  have hcolW : BW * (CW * NW D) = NW D := cols_in_kernel' _ _ _ _ hkerW (AW_NW D)
  have hgW := gram_lemma (NW D) BW CW 21 (NW_symm D) hCBW hcolW (NW_on D BW hABW)
  have hdetW := gram_det _ _ _ hgW.2
  -- the glued matrix X = [B | 1]
  let ones : Matrix (Fin 33) Unit ℤ := Matrix.of fun _ _ => 1
  let X : Matrix (Fin 33) (Fin L.a ⊕ Unit) ℤ := Matrix.fromCols L.B ones
  have hones : ∀ (Y : Matrix (Fin 33) (Fin 33) ℤ) i, (Y * ones) i () = (Y * J33) i i := by
    intro Y i; simp [ones, J33, Matrix.mul_apply]
  have hQ3B : (D.Q - (3 : ℤ) • 1) * L.B = 0 := by
    rw [Matrix.sub_mul, L.QB, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hAX : AW D * X = 0 := by
    have h1 : AW D * L.B = 0 := by
      rw [AW_comm, Matrix.mul_assoc, hQ3B, Matrix.mul_zero]
    have h2 : AW D * ones = 0 := by
      ext i u
      rw [hones, AW, Matrix.mul_assoc, Q14_J, Matrix.mul_zero]; rfl
    simp only [X, Matrix.mul_fromCols, h1, h2]
    ext i j; cases j <;> rfl
  have hX : BW * (CW * X) = X := cols_in_kernel' _ _ _ _ hkerW hAX
  set T := CW * X with hT
  -- Y with X * Y = 33 BW
  let sums : Matrix Unit (Fin aW) ℤ := Matrix.of fun _ j => ∑ i, BW i j
  set Z := (33 : ℤ) • BW - J33 * BW with hZdef
  have hZ : (D.Q - (3 : ℤ) • 1) * Z = 0 := by
    have h3 := U_rel D BW hABW
    have e : (D.Q - (3 : ℤ) • 1) * Z =
        (11 : ℤ) • ((3 : ℤ) • ((D.Q - (3 : ℤ) • 1) * BW) - J33 * BW) := by
      rw [hZdef, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, Q3_J, Matrix.smul_mul,
        smul_sub, smul_smul]
      norm_num
    rw [e, h3, sub_self, smul_zero]
  have hBCZ : L.B * (L.C * Z) = Z := cols_in_kernel' _ _ _ _ L.ker hZ
  let Y : Matrix (Fin L.a ⊕ Unit) (Fin aW) ℤ := Matrix.fromRows (L.C * Z) sums
  have hXY : X * Y = (33 : ℤ) • BW := by
    simp only [X, Y, Matrix.fromCols_mul_fromRows, hBCZ]
    have : ones * sums = J33 * BW := by
      ext i j; simp [ones, sums, J33, Matrix.mul_apply]
    rw [this, hZdef, sub_add_cancel]
  have hTY : T * Y = (33 : ℤ) • 1 := by
    have h1 : BW * (T * Y) = (33 : ℤ) • BW := by rw [← Matrix.mul_assoc, hX, hXY]
    have h2 := congrArg (CW * ·) h1
    rw [← Matrix.mul_assoc, hCBW, Matrix.one_mul, Matrix.mul_smul, hCBW] at h2
    exact h2
  -- X is injective: X Z' = 0 → Z' = 0
  have hXinj : ∀ Z' : Matrix (Fin L.a ⊕ Unit) (Fin L.a ⊕ Unit) ℤ, X * Z' = 0 → Z' = 0 := by
    intro Z' hZ'
    rw [← Matrix.fromRows_toRows Z'] at hZ' ⊢
    simp only [X, Matrix.fromCols_mul_fromRows] at hZ'
    have hJ : J33 * (L.B * Z'.toRows₁ + ones * Z'.toRows₂) =
        (33 : ℤ) • (ones * Z'.toRows₂) := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, L.JB, Matrix.zero_mul, zero_add,
        ← Matrix.mul_assoc]
      have : J33 * ones = (33 : ℤ) • ones := by ext i u; simp [J33, ones, Matrix.mul_apply]
      rw [this, Matrix.smul_mul]
    rw [hZ', Matrix.mul_zero] at hJ
    have h2 : ones * Z'.toRows₂ = 0 := cancel_zsmul (by norm_num) hJ.symm
    have h2' : Z'.toRows₂ = 0 := by
      ext u j
      have := congrFun (congrFun h2 0) j
      simpa [ones, Matrix.mul_apply] using this
    rw [h2', Matrix.mul_zero, add_zero] at hZ'
    have h1' : Z'.toRows₁ = 0 := by
      have := congrArg (L.C * ·) hZ'
      simp only [← Matrix.mul_assoc, L.CB, Matrix.one_mul, Matrix.mul_zero] at this
      exact this
    rw [h1', h2']; ext i j; cases i <;> rfl
  have hYT : Y * T = (33 : ℤ) • 1 := by
    have h1 : X * (Y * T - (33 : ℤ) • 1) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hXY, Matrix.smul_mul, hX, Matrix.mul_smul,
        Matrix.mul_one, sub_self]
    exact sub_eq_zero.mp (hXinj _ h1)
  have hcard : aW = L.a + 1 := by
    have h := Matrix.trace_mul_comm T Y
    rw [hTY, hYT, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_one] at h
    simp at h
    omega
  -- reindex T to a square matrix
  let e : Fin aW ≃ Fin L.a ⊕ Unit := Fintype.equivOfCardEq (by simp [hcard])
  let T' : Matrix (Fin L.a ⊕ Unit) (Fin L.a ⊕ Unit) ℤ := T.submatrix e.symm id
  let GW' := (BWᴴ * BW).submatrix e.symm e.symm
  have hXX : Xᴴ * X = T'ᴴ * GW' * T' := by
    have h1 : Xᴴ * X = Tᴴ * (BWᴴ * BW) * T := by
      conv_lhs => rw [← hX]
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [T', GW', Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]
  have hBones : L.Bᴴ * ones = 0 := by
    have := congrArg Matrix.transpose L.JB
    ext u j
    have h := congrFun (congrFun this u) 0
    simpa [ones, J33, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hblock : Xᴴ * X = Matrix.fromBlocks (L.Bᴴ * L.B) 0 (onesᵀ * L.B) (onesᵀ * ones) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial X, Matrix.transpose_fromCols,
      Matrix.fromRows_mul_fromCols, ← Matrix.conjTranspose_eq_transpose_of_trivial L.B, hBones]
  have h33 : (onesᵀ * ones).det = 33 := by
    rw [Matrix.det_unique]; simp [ones, Matrix.mul_apply]
  refine ⟨T'.det, (BWᴴ * BW).det, (CW * NW D * CWᴴ).det, aW, ?_, hdetW⟩
  have := congrArg Matrix.det hXX
  rw [hblock, Matrix.det_fromBlocks_zero₁₂, h33, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, Matrix.det_submatrix_equiv_self] at this
  rw [this]
  simp only [star_trivial]

end Wside

/-! ### Arithmetic -/

lemma not_eleven_dvd {aW : ℕ} {kW dW : ℤ} (h : kW * dW = 21 ^ aW) : ¬ (11 : ℤ) ∣ dW := by
  intro h11
  have h1 : (11 : ℤ) ∣ 21 ^ aW := h ▸ dvd_mul_of_dvd_right h11 kW
  have hp : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have := hp.dvd_of_dvd_pow h1
  norm_num at this

lemma nat_mod_three {i j : ℕ} (hj : j % 2 = 1) : (7 ^ i * 11 ^ j) % 3 = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
  have h1 : 7 ^ i % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have h2 : 11 ^ (2 * m + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  rw [Nat.mul_mod, h1, h2]

lemma d_mod_three {a aW : ℕ} {d k t dW kW : ℤ} (hd : 0 < d) (hk : k * d = 77 ^ a)
    (hglue : d * 33 = t * dW * t) (hW : kW * dW = 21 ^ aW) : d % 3 = 2 := by
  have h11 := not_eleven_dvd hW
  obtain ⟨D, rfl⟩ : ∃ D : ℕ, d = D := ⟨d.toNat, by omega⟩
  have hD : D ∣ 7 ^ a * 11 ^ a := by
    have e : (7 : ℤ) ^ a * 11 ^ a = (D : ℤ) * k := by rw [← mul_pow]; norm_num; rw [← hk]; ring
    have : (D : ℤ) ∣ (7 : ℤ) ^ a * 11 ^ a := ⟨k, e⟩
    exact_mod_cast this
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hD
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hz
  have hNat : 7 ^ i * 11 ^ j * 33 = t.natAbs * dW.natAbs * t.natAbs := by
    have := congrArg Int.natAbs hglue
    simpa [Int.natAbs_mul] using this
  have hW0 : dW.natAbs ≠ 0 := by
    intro h0; rw [h0] at hNat; simp at hNat
  have ht0 : t.natAbs ≠ 0 := by
    intro h0; rw [h0] at hNat; simp at hNat
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hWv : padicValNat 11 dW.natAbs = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h; exact h11 (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have h7 : padicValNat 11 (7 ^ i) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 11) h)
    norm_num at this
  have h3 : padicValNat 11 3 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have hv := congrArg (padicValNat 11) hNat
  rw [padicValNat.mul (by positivity) (by norm_num), padicValNat.mul (by positivity)
      (by positivity), padicValNat.mul (mul_ne_zero ht0 hW0) ht0, padicValNat.mul ht0 hW0, hWv,
    h7, padicValNat.prime_pow, show (33 : ℕ) = 3 * 11 by rfl,
    padicValNat.mul (by norm_num) (by norm_num), h3, padicValNat.self (by norm_num)] at hv
  have hodd : j % 2 = 1 := by omega
  have := nat_mod_three (i := i) hodd
  omega

/-! ### The ℤ[ω] side -/

section Eside

variable (D : QMData)

/-- `N' = M + 4I`. -/
def NE : Matrix (Fin 33) (Fin 33) Eis := D.M + (4 : ℤ) • 1

lemma NE_herm : (NE D)ᴴ = NE D := by
  rw [NE, Matrix.conjTranspose_add, D.M_herm, scal_herm]

lemma M3_NE : (D.M - (3 : ℤ) • 1) * NE D = 0 := by
  have : (D.M - (3 : ℤ) • 1) * NE D = D.M * D.M + D.M - (12 : ℤ) • 1 := by
    unfold NE; noncomm_ring
  rw [this, D.M_eq, sub_self]

/-- The Eisenstein lattice `ker (M - 3I)`. -/
structure ELat where
  a : ℕ
  B : Matrix (Fin 33) (Fin a) Eis
  C : Matrix (Fin a) (Fin 33) Eis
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

/-- `K' = C' N' C'ᴴ`. -/
def ELat.K (L : ELat D) : Matrix (Fin L.a) (Fin L.a) Eis := L.C * NE D * L.Cᴴ

lemma ELat.gram (L : ELat D) :
    NE D = L.B * L.K * L.Bᴴ ∧ L.K * (L.Bᴴ * L.B) = (7 : Eis) • 1 :=
  gram_lemma (NE D) L.B L.C 7 (NE_herm D) L.CB L.col L.NB

lemma ELat.det_eq (L : ELat D) : L.K.det * (L.Bᴴ * L.B).det = 7 ^ L.a :=
  gram_det _ _ _ L.gram.2

/-- `ρ(d') = 1`: `d'` is a positive power of 7. -/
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

/-! ### The contradiction -/

lemma rank_le_of_eq {k m : ℕ} {Kb : Matrix (Fin k) (Fin k) (ZMod 3)}
    (P : Matrix (Fin k) (Fin m) (ZMod 3)) (Z : Matrix (Fin m) (Fin k) (ZMod 3))
    (hK : Kb = P * Z) (hdet : Kb.det ≠ 0) : k ≤ m := by
  have hu : IsUnit Kb := (Matrix.isUnit_iff_isUnit_det Kb).mpr (Ne.isUnit hdet)
  have h1 := Matrix.rank_of_isUnit Kb hu
  have h2 : Kb.rank ≤ P.rank := hK ▸ Matrix.rank_mul_le_left P Z
  have h3 := Matrix.rank_le_width P
  simp at h1
  omega

lemma N_mod3 (D : QMData) :
    (NZ D).map (Int.castRingHom (ZMod 3)) = (2 : ZMod 3) • (NE D).map Eis.rho := by
  ext i j
  rw [Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply]
  simp only [NZ, NE, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, J33, Matrix.of_apply,
    smul_eq_mul]
  rw [map_add, D.cong, map_zsmul, eq_intCast]
  by_cases h : i = j
  · subst h
    simp only [Matrix.one_apply_eq, map_one, zsmul_eq_mul, Int.cast_sub, Int.cast_mul,
      Int.cast_add, Int.cast_one, mul_one, smul_eq_mul]
    generalize ((D.Q i i : ℤ) : ZMod 3) = x
    revert x; decide
  · simp only [Matrix.one_apply_ne h, map_zero, smul_zero, mul_zero, add_zero, Int.cast_sub,
      Int.cast_mul, Int.cast_one, mul_one, smul_eq_mul]
    generalize ((D.Q i j : ℤ) : ZMod 3) = x
    revert x; decide

theorem no_QMData (D : QMData) : False := by
  obtain ⟨L⟩ := exists_ZLat D
  obtain ⟨E⟩ := exists_ELat D
  -- integer side: d ≡ 2 (mod 3)
  obtain ⟨t, dW, kW, aW, hglue, hW⟩ := glue L
  have hd3 := d_mod_three L.det_pos L.det_eq hglue hW
  set φ := Int.castRingHom (ZMod 3) with hφ
  set ρ := Eis.rho with hρ
  have hN3 : (NZ D).map φ = (2 : ZMod 3) • (NE D).map ρ := N_mod3 D
  have hNE3 : (NE D).map ρ = (2 : ZMod 3) • (NZ D).map φ := by
    rw [hN3, smul_smul]
    have : (2 : ZMod 3) * 2 = 1 := by decide
    rw [this, one_smul]
  have hBstar : (E.Bᴴ).map ρ = (E.B.map ρ)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, ρ]
  have hCstar : (E.Cᴴ).map ρ = (E.C.map ρ)ᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, ρ]
  have hBZ : (L.Bᴴ).map φ = (L.B.map φ)ᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_map]
  have hCZ : (L.Cᴴ).map φ = (L.C.map φ)ᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_map]
  -- K̄ = P (2 K̄' Pᵀ) and K̄' = P' (2 K̄ P'ᵀ)
  set P := L.C.map φ * E.B.map ρ with hP
  set P' := E.C.map ρ * L.B.map φ with hP'
  have hKbar : L.K.map φ = P * ((2 : ZMod 3) • (E.K.map ρ * Pᵀ)) := by
    have h1 : L.K.map φ = L.C.map φ * (NZ D).map φ * (L.C.map φ)ᵀ := by
      rw [ZLat.K, Matrix.map_mul, Matrix.map_mul, hCZ]
    have h2 : (NE D).map ρ = E.B.map ρ * E.K.map ρ * (E.B.map ρ)ᵀ := by
      conv_lhs => rw [E.gram.1]
      rw [Matrix.map_mul, Matrix.map_mul, hBstar]
    rw [h1, hN3, h2, hP, Matrix.transpose_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hK'bar : E.K.map ρ = P' * ((2 : ZMod 3) • (L.K.map φ * P'ᵀ)) := by
    have h1 : E.K.map ρ = E.C.map ρ * (NE D).map ρ * (E.C.map ρ)ᵀ := by
      rw [ELat.K, Matrix.map_mul, Matrix.map_mul, hCstar]
    have h2 : (NZ D).map φ = L.B.map φ * L.K.map φ * (L.B.map φ)ᵀ := by
      conv_lhs => rw [L.gram.1]
      rw [Matrix.map_mul, Matrix.map_mul, hBZ]
    rw [h1, hNE3, h2, hP', Matrix.transpose_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  -- determinant relations mod 3
  have hdZ : (L.K.map φ).det * φ (L.Bᴴ * L.B).det = 2 ^ L.a := by
    have := congrArg φ L.det_eq
    rw [map_mul, RingHom.map_det, map_pow] at this
    rw [show L.K.map φ = φ.mapMatrix L.K from rfl, this]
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
  have hle1 := rank_le_of_eq P _ hKbar hKne
  have hle2 := rank_le_of_eq P' _ hK'bar hK'ne
  have hρd := E.rho_det
  have hφd : φ (L.Bᴴ * L.B).det = 2 := by
    have hdec : (L.Bᴴ * L.B).det = 2 + 3 * ((L.Bᴴ * L.B).det / 3) := by
      have := Int.mul_ediv_add_emod (L.Bᴴ * L.B).det 3; omega
    show (((L.Bᴴ * L.B).det : ℤ) : ZMod 3) = 2
    rw [hdec]; push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, add_zero]
  rw [hρd, _root_.mul_one] at hdE
  rw [hφd] at hdZ
  -- make P square
  have haa : E.a = L.a := le_antisymm hle2 hle1
  have key : ∀ (k : ℕ) (Pk : Matrix (Fin k) (Fin k) (ZMod 3)) (K1 K2 : Matrix (Fin k) (Fin k) (ZMod 3)),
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
  -- transport along E.a = L.a
  obtain ⟨Ea, EB, EC, ECB, EMB, Eker⟩ := E
  simp only at haa hKbar hdE P hP
  subst haa
  exact key _ P _ _ hKbar hdE hdZ

#print axioms exists_kernel_basis
#print axioms gram_lemma
#print axioms gram_det_nonneg
#print axioms glue
#print axioms d_mod_three
#print axioms ELat.rho_det
#print axioms N_mod3
#print axioms no_QMData

end ConwayLattice
