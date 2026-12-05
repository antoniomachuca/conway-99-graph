/-
  Wave 6, Track 2, Layer 2C (bridge part).

  For every `QuotientSystem Q S`: the Hasse invariant of the rank-22 lattice, of every
  nonsingular 15-pivot of `M_sS` (corank 0) and of every nonsingular 14-pivot extended by
  `⟨det⟩` (corank 1) is `-1` at `p = 2, 7` and `+1` at all other primes.

  These are necessary conditions on a `QuotientSystem`; none of them refutes one.
  `r00` and `hZ2` remain PENDING.
-/
import ConwayLattice.MsSHasseW15Bridge
import ConwayLattice.HilbertReciprocity

namespace ConwayLattice
namespace HilbertWitt

open Matrix ConwayLattice ConwayLattice.MsSHasseW15 ConwayLattice.Corank0SqBridge
  ConwayLattice.MsSExactSquare
open Matrix99.Z2Quotient (QuotientSystem)
open ConwayLattice.R13Bridge (Rank22System mkRank22System)

/-- `c_p(W15)`. -/
def w15c (p : ℕ) : ℤ := if p = 2 ∨ p = 7 then -1 else 1

variable {Q : Fin 42 → Fin 42 → ℕ} {S : Fin 42 → Fin 42 → ℤ}

theorem rank22_diag_pos (h : QuotientSystem Q S) (sys : Rank22System S) :
    ∃ d : Fin 22 → ℤ, (∀ i, Odd (d i)) ∧ (∀ i, 0 < d i) ∧
      IsCongr (toQ sys.A) (diagonal fun i => (d i : ℚ)) ∧ hasse2 d = -1 := by
  obtain ⟨T, d, hT, hTAT, hd, _, _, hh⟩ := rank22_diag_two_adic h sys
  have hT0 : T.det ≠ 0 := by
    intro e
    rw [e] at hT
    exact (by decide : ¬ Odd (0 : ℤ)) hT
  have hpos : ∀ i, 0 < d i := by
    intro i
    have hcol : (fun k => T k i) ≠ 0 := fun e =>
      hT0 (det_eq_zero_of_column_eq_zero i fun k => congrFun e k)
    have e : (fun k => T k i) ⬝ᵥ (sys.A *ᵥ fun k => T k i) = d i := by
      have := congrFun (congrFun hTAT i) i
      rw [diagonal_apply_eq, Matrix.mul_assoc] at this
      rw [← this]
      rfl
    exact e ▸ sys.hA_pos _ hcol
  have hq : (toQ T)ᵀ * toQ sys.A * ((toQ T)ᵀ)ᵀ = diagonal fun i => (d i : ℚ) := by
    have := congrArg (fun X => toQ X) hTAT
    simp only [toQ, Matrix.map_mul, ← transpose_map, transpose_transpose] at this ⊢
    rw [this, diagonal_map (map_zero _)]
    rfl
  refine ⟨d, hd, hpos, isCongr_of_det (Equiv.refl _) _ _ _ hq ?_, hh⟩
  rw [det_diagonal, Finset.prod_ne_zero_iff]
  intro i _
  exact_mod_cast (hpos i).ne'

theorem rank22_posQ (h : QuotientSystem Q S) (sys : Rank22System S) : PosQ (toQ sys.A) := by
  obtain ⟨d, _, hpos, hc, _⟩ := rank22_diag_pos h sys
  exact (posQ_diagonal fun i => by exact_mod_cast hpos i).congr hc.symm

/-- **Rank 22.**  Every rational diagonalisation of the lattice has `c₂ = c₇ = -1` and
    `c_p = 1` elsewhere. -/
theorem rank22_hasse (h : QuotientSystem Q S) (sys : Rank22System S) (e : Fin 22 → ℚ)
    (he : IsCongr (toQ sys.A) (diagonal e)) (p : ℕ) (hp : p.Prime) :
    hasse p hp e = w15c p := by
  obtain ⟨d, hd, hpos, hc, hh⟩ := rank22_diag_pos h sys
  have d0 : ∀ i, (d i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hpos i).ne'
  rw [← hasse_congr_eq hp d0 (hc.symm.trans he)]
  have two : hasse 2 Nat.prime_two (fun i => (d i : ℚ)) = -1 := by
    rw [hasse_two_eq_hasse2 d hd, hh]
  have other : ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → p ≠ 7 →
      hasse p hp (fun i => (d i : ℚ)) = 1 := by
    intro p hp h2 h7
    refine hasse_eq_one_of_not_dvd_det hp h2 sys.A sys.hA_symm (fun hdv => h7 ?_) hc
    rw [sys.hA_det] at hdv
    have : (p : ℤ) ∣ 7 := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdv
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast this)
  unfold w15c
  by_cases h2 : p = 2
  · subst h2
    rw [if_pos (Or.inl rfl)]
    exact two
  by_cases h7 : p = 7
  swap
  · rw [if_neg (not_or.mpr ⟨h2, h7⟩)]
    exact other p hp h2 h7
  subst h7
  rw [if_pos (Or.inr rfl)]
  let T : Finset ℕ := insert 2 (insert 7 (∏ i, d i).natAbs.primeFactors)
  have h2T : 2 ∈ T := Finset.mem_insert_self _ _
  have h7T : 7 ∈ T.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hrec : ∏ q ∈ T, hasseN q (fun i => (d i : ℚ)) = 1 := by
    refine hasse_reciprocity_pos T h2T _ (fun i => by exact_mod_cast hpos i) fun i q hq hdv => ?_
    have e : intRep (d i : ℚ) = d i := by simp [intRep]
    rw [e] at hdv
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hq, ?_, ?_⟩))
    · exact Int.natCast_dvd.mp (hdv.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    · exact Int.natAbs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => (hpos j).ne')
  have rest : ∏ q ∈ (T.erase 2).erase 7, hasseN q (fun i => (d i : ℚ)) = 1 := by
    refine Finset.prod_eq_one fun q hq => ?_
    simp only [Finset.mem_erase] at hq
    obtain ⟨q7, q2, hqT⟩ := hq
    have qp : q.Prime := by
      rcases Finset.mem_insert.mp hqT with e | e
      · exact absurd e q2
      rcases Finset.mem_insert.mp e with e | e
      · exact absurd e q7
      exact Nat.prime_of_mem_primeFactors e
    rw [hasseN_prime qp]
    exact other q qp q2 q7
  rw [← Finset.mul_prod_erase T _ h2T, ← Finset.mul_prod_erase (T.erase 2) _ h7T, rest, mul_one,
    hasseN_prime Nat.prime_two, two, hasseN_prime hp] at hrec
  omega

/-- Removing the summand `I_7`. -/
theorem hasse_of_plusI7 {ι : Type*} [Fintype ι] [DecidableEq ι] (h : QuotientSystem Q S)
    (sys : Rank22System S) (F : Matrix ι ι ℚ) (hF : IsCongr (toQ sys.A) (plusI7 F))
    (e : Fin 15 → ℚ) (he : IsCongr F (diagonal e)) :
    (∀ i, 0 < e i) ∧ ∀ (p : ℕ) (hp : p.Prime), hasse p hp e = w15c p := by
  have hFpos : PosQ F := by
    have := ((rank22_posQ h sys).congr hF).submatrix (Sum.inr : ι → Fin 7 ⊕ ι) Sum.inr_injective
    have e : (plusI7 F).submatrix Sum.inr Sum.inr = F := by ext i j; rfl
    rwa [e] at this
  have hpos : ∀ i, 0 < e i := by
    intro i
    have := hFpos.congr he (Pi.single i 1) (by simp)
    rwa [single_one_dotProduct, mulVec_diagonal, Pi.single_eq_same, mul_one] at this
  refine ⟨hpos, fun p hp => ?_⟩
  have e0 : ∀ i, e i ≠ 0 := fun i => (hpos i).ne'
  let g : Fin 7 ⊕ Fin 15 → ℚ := Sum.elim (fun _ => 1) e
  have hg : plusI7 (diagonal e) = diagonal g := by
    rw [plusI7, ← diagonal_one, fromBlocks_diagonal]
  let f : Fin 22 → ℚ := g ∘ (finSumFinEquiv (m := 7) (n := 15)).symm
  have hf : IsCongr (toQ sys.A) (diagonal f) := by
    have h1 := hF.trans he.plusI7
    rw [hg] at h1
    have h2 := isCongr_reindex (diagonal g) (finSumFinEquiv (m := 7) (n := 15)).symm
    rw [submatrix_diagonal_equiv] at h2
    exact h1.trans h2
  have pad : f = (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 (Fin.cons 1
      (Fin.cons 1 e : Fin 16 → ℚ) : Fin 17 → ℚ) : Fin 18 → ℚ) : Fin 19 → ℚ) : Fin 20 → ℚ) :
      Fin 21 → ℚ) : Fin 22 → ℚ) := by
    funext x
    fin_cases x <;> rfl
  have nz : ∀ {n : ℕ} (d : Fin n → ℚ), (∀ i, d i ≠ 0) →
      ∀ i, (Fin.cons 1 d : Fin (n + 1) → ℚ) i ≠ 0 := by
    intro n d hd i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact one_ne_zero
    · exact hd i
  rw [← rank22_hasse h sys f hf p hp, pad, hasse_cons_one hp _ (nz _ (nz _ (nz _ (nz _ (nz _
    (nz _ e0)))))), hasse_cons_one hp _ (nz _ (nz _ (nz _ (nz _ (nz _ e0))))),
    hasse_cons_one hp _ (nz _ (nz _ (nz _ (nz _ e0)))),
    hasse_cons_one hp _ (nz _ (nz _ (nz _ e0))), hasse_cons_one hp _ (nz _ (nz _ e0)),
    hasse_cons_one hp _ (nz _ e0), hasse_cons_one hp _ e0]

private lemma pivot_symm (h : QuotientSystem Q S) {n : ℕ} (P : Fin n → Fin 42) :
    (toQ ((M_sS S).submatrix P P))ᵀ = toQ ((M_sS S).submatrix P P) := by
  have hs : ((M_sS S).submatrix P P)ᵀ = (M_sS S).submatrix P P := by
    rw [transpose_submatrix, M_sS_symm h]
  simp only [toQ, ← transpose_map, hs]

/-- **Corank 0.** -/
theorem pivot15_hasse (h : QuotientSystem Q S) (P : Fin 15 → Fin 42)
    (hD : ((M_sS S).submatrix P P).det ≠ 0) (e : Fin 15 → ℚ)
    (he : IsCongr (toQ ((M_sS S).submatrix P P)) (diagonal e)) (p : ℕ) (hp : p.Prime) :
    hasse p hp e = w15c p :=
  (hasse_of_plusI7 h (mkRank22System h) _ (rank22_congr_pivot h _ P hD) e he).2 p hp

/-- **Corank 0, Bareiss form.**  All leading minors of a nonsingular 15-pivot are nonzero and
    `∏_{1 ≤ k < 15} (D_k, -D_{k+1})_p = c_p(W15)`. -/
theorem pivot15_leadingMinors_hasse (h : QuotientSystem Q S) (P : Fin 15 → Fin 42)
    (hD : ((M_sS S).submatrix P P).det ≠ 0) :
    (∀ k ≤ 15, leadingMinor (toQ ((M_sS S).submatrix P P)) k ≠ 0) ∧
      ∀ (p : ℕ) (hp : p.Prime),
        ∏ k ∈ Finset.Ico 1 15,
            hilbertSym p hp (leadingMinor (toQ ((M_sS S).submatrix P P)) k)
              (-leadingMinor (toQ ((M_sS S).submatrix P P)) (k + 1)) = w15c p := by
  have hc := rank22_congr_pivot h (mkRank22System h) P hD
  have hpos : PosQ (toQ ((M_sS S).submatrix P P)) := by
    have := ((rank22_posQ h _).congr hc).submatrix (Sum.inr : Fin 15 → Fin 7 ⊕ Fin 15)
      Sum.inr_injective
    exact this
  have hm := hpos.leadingMinor_ne_zero
  refine ⟨hm, fun p hp => ?_⟩
  obtain ⟨d, _, hd, hh⟩ := exists_diag_hasse_leadingMinors _ (pivot_symm h P) hm
  rw [← hh p hp]
  exact pivot15_hasse h P hD d hd p hp

/-- `N ≅_ℚ I_7 ⊥ M_sS|_{P,P} ⊥ ⟨det M_sS|_{P,P}⟩` for every nonsingular 14-pivot. -/
theorem rank22_congr_pivot14 (h : QuotientSystem Q S) (sys : Rank22System S)
    (P : Fin 14 → Fin 42) (hD : ((M_sS S).submatrix P P).det ≠ 0) :
    IsCongr (toQ sys.A) (plusI7 (fromBlocks (toQ ((M_sS S).submatrix P P)) 0 0
      (diagonal fun _ : Fin 1 => (((M_sS S).submatrix P P).det : ℚ)))) := by
  obtain ⟨x, hx⟩ := exists_pivot15_extension h P hD
  obtain ⟨R, hR⟩ : ∃ R : Fin 14 ⊕ Fin 1 → Fin 42, R = Sum.elim P (fun _ => x) := ⟨_, rfl⟩
  rw [← hR] at hx
  let e := (finSumFinEquiv (m := 14) (n := 1)).symm
  have hre : ((M_sS S).submatrix (R ∘ e) (R ∘ e)).det = ((M_sS S).submatrix R R).det :=
    det_submatrix_equiv_self e ((M_sS S).submatrix R R)
  have hP' : ((M_sS S).submatrix (R ∘ e) (R ∘ e)).det ≠ 0 := by rw [hre]; exact hx
  obtain ⟨k, hk⟩ := msS_minor_isSquare h (R ∘ e)
  rw [hre] at hk
  have hcast : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℤ),
      (toQ X).det = (X.det : ℚ) := fun X => (RingHom.map_det (Int.castRingHom ℚ) X).symm
  let B := toQ ((M_sS S).submatrix R R)
  have hB11 : B.toBlocks₁₁ = toQ ((M_sS S).submatrix P P) := by
    ext i j; simp [B, hR, toBlocks₁₁]
  have hBs : Bᵀ = B := by
    have hs : ((M_sS S).submatrix R R)ᵀ = (M_sS S).submatrix R R := by
      rw [transpose_submatrix, M_sS_symm h]
    simp only [B, toQ, ← transpose_map, hs]
  have hA : B.toBlocks₁₁.det ≠ 0 := by
    rw [hB11, hcast]; exact_mod_cast hD
  have hk0 : (k : ℚ) ≠ 0 := by
    intro e0
    apply hx
    rw [hk, show k = 0 by exact_mod_cast e0]
    ring
  have hBk : B.det = (k : ℚ) ^ 2 := by
    change (toQ ((M_sS S).submatrix R R)).det = _
    rw [hcast, hk]; push_cast; rfl
  have hbord := isCongr_border B hBs hA k hk0 hBk
  rw [hB11, hcast] at hbord
  have hidx : IsCongr (toQ ((M_sS S).submatrix (R ∘ e) (R ∘ e))) B := by
    have := (isCongr_reindex B e).symm
    exact this
  exact (rank22_congr_pivot h sys (R ∘ e) hP').trans (hidx.trans hbord).plusI7

/-- **Corank 1.** -/
theorem pivot14_hasse (h : QuotientSystem Q S) (P : Fin 14 → Fin 42)
    (hD : ((M_sS S).submatrix P P).det ≠ 0) (e : Fin 15 → ℚ)
    (he : IsCongr (fromBlocks (toQ ((M_sS S).submatrix P P)) 0 0
      (diagonal fun _ : Fin 1 => (((M_sS S).submatrix P P).det : ℚ))) (diagonal e))
    (p : ℕ) (hp : p.Prime) : hasse p hp e = w15c p :=
  (hasse_of_plusI7 h (mkRank22System h) _ (rank22_congr_pivot14 h _ P hD) e he).2 p hp

/-- **Corank 1, Bareiss form.**
    `(∏_{1 ≤ k < 14} (D_k, -D_{k+1})_p) · (D₁₄, -1)_p = c_p(W15)`. -/
theorem pivot14_leadingMinors_hasse (h : QuotientSystem Q S) (P : Fin 14 → Fin 42)
    (hD : ((M_sS S).submatrix P P).det ≠ 0) :
    (∀ k ≤ 14, leadingMinor (toQ ((M_sS S).submatrix P P)) k ≠ 0) ∧
      ∀ (p : ℕ) (hp : p.Prime),
        (∏ k ∈ Finset.Ico 1 14,
            hilbertSym p hp (leadingMinor (toQ ((M_sS S).submatrix P P)) k)
              (-leadingMinor (toQ ((M_sS S).submatrix P P)) (k + 1))) *
          hilbertSym p hp (leadingMinor (toQ ((M_sS S).submatrix P P)) 14) (-1) = w15c p := by
  have hc := rank22_congr_pivot14 h (mkRank22System h) P hD
  obtain ⟨M, hM⟩ : ∃ M, M = toQ ((M_sS S).submatrix P P) := ⟨_, rfl⟩
  have hdet : (((M_sS S).submatrix P P).det : ℚ) = leadingMinor M 14 := by
    rw [leadingMinor_self, hM]
    exact RingHom.map_det (Int.castRingHom ℚ) _
  rw [← hM, hdet] at hc
  have hpos : PosQ M := by
    have := ((rank22_posQ h _).congr hc).submatrix
      (fun i : Fin 14 => (Sum.inr (Sum.inl i) : Fin 7 ⊕ (Fin 14 ⊕ Fin 1)))
      (fun _ _ e => Sum.inl_injective (Sum.inr_injective e))
    exact this
  have hm := hpos.leadingMinor_ne_zero
  rw [← hM]
  refine ⟨hm, fun p hp => ?_⟩
  have hB := isCongr_leadingMinors M (hM ▸ pivot_symm h P) hm
  have hblk := isCongr_fromBlocks hB
    (isCongr_refl (diagonal fun _ : Fin 1 => leadingMinor M 14))
  rw [fromBlocks_diagonal] at hblk
  have hre := isCongr_reindex (diagonal (Sum.elim
    (fun k : Fin 14 => leadingMinor M k * leadingMinor M (k + 1))
    (fun _ : Fin 1 => leadingMinor M 14))) (finSumFinEquiv (m := 14) (n := 1)).symm
  rw [submatrix_diagonal_equiv] at hre
  have e : (Sum.elim (fun k : Fin 14 => leadingMinor M k * leadingMinor M (k + 1))
      (fun _ : Fin 1 => leadingMinor M 14)) ∘ (finSumFinEquiv (m := 14) (n := 1)).symm =
      (Fin.snoc (fun k : Fin 14 => leadingMinor M k * leadingMinor M (k + 1))
        (leadingMinor M 14) : Fin 15 → ℚ) := by
    funext x
    fin_cases x <;> rfl
  rw [e] at hre
  rw [← hasse_telescope_corank_one hp _ (leadingMinor_zero M) 14 hm]
  exact (hasse_of_plusI7 h (mkRank22System h) _ hc _ (hblk.trans hre)).2 p hp

end HilbertWitt
end ConwayLattice

#print axioms ConwayLattice.HilbertWitt.rank22_diag_pos
#print axioms ConwayLattice.HilbertWitt.rank22_posQ
#print axioms ConwayLattice.HilbertWitt.rank22_hasse
#print axioms ConwayLattice.HilbertWitt.hasse_of_plusI7
#print axioms ConwayLattice.HilbertWitt.pivot15_hasse
#print axioms ConwayLattice.HilbertWitt.pivot15_leadingMinors_hasse
#print axioms ConwayLattice.HilbertWitt.rank22_congr_pivot14
#print axioms ConwayLattice.HilbertWitt.pivot14_hasse
#print axioms ConwayLattice.HilbertWitt.pivot14_leadingMinors_hasse
