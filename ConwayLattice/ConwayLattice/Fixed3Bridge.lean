/-
  ConwayLattice/Fixed3Bridge.lean

  From a Conway adjacency matrix with an automorphism of order 3 fixing exactly three vertices
  to the data `ConwayLattice.Fx3.Fx3Data` of `ConwayLattice/Fixed3Disc.lean`.

  Representatives come from `ConwayOrbit.enumerateZ3Fixed3Orbits` (reps 0, 1, 2 are the fixed
  points, reps 3 … 34 the 32 free orbits).  With `fx i` the fixed points and `fr U` the free
  representatives, the map Fin 3 ⊕ (Fin 32 × Fin 3) → Fin 99, (i ↦ fx i, (U, b) ↦ g^b (fr U)),
  is a bijection (`Φ_bij`), which splits every sum over the 99 vertices (`split`).

    Q U V = Σ_s [fr U ~ g^s (fr V)],   a U i = [fr U ~ fx i],   M U V = Σ_s [fr U ~ g^s (fr V)] ω^s.

  `conway_no_z3_fixed3`: no Conway adjacency matrix has an automorphism of order 3 with exactly
  three fixed points.  PROVED (classical).
-/
import Conway.GrandClassification
import ConwayLattice.Fixed3Disc
import ConwayLattice.Bridge

namespace Matrix99

open ConwayOrbit ConwayLattice Matrix

/-- An automorphism of order 3 with exactly three fixed points, bundled. -/
structure F3Ctx where
  A : Matrix99 Nat
  hA : ConwayAdj A
  g : Fin 99 → Fin 99
  h3 : Function.iterate g 3 = id
  hpres : ∀ u v, A (g u) (g v) = A u v
  f1 : Fin 99
  f2 : Fin 99
  f3 : Fin 99
  h12 : f1 ≠ f2
  h23 : f2 ≠ f3
  h13 : f1 ≠ f3
  hf1 : g f1 = f1
  hf2 : g f2 = f2
  hf3 : g f3 = f3
  hfix : ∀ v, g v = v → v = f1 ∨ v = f2 ∨ v = f3

namespace F3Ctx

variable (c : F3Ctx)

def e : Z3Fixed3OrbitEnumeration c.g c.f1 c.f2 c.f3 :=
  enumerateZ3Fixed3Orbits c.g c.h3 c.f1 c.f2 c.f3 c.h12 c.h23 c.h13 c.hf1 c.hf2 c.hf3 c.hfix

/-- The fixed points. -/
def fx (i : Fin 3) : Fin 99 := c.e.rep ⟨i.val, by omega⟩

/-- Representatives of the free orbits. -/
def fr (U : Fin 32) : Fin 99 := c.e.rep ⟨U.val + 3, by omega⟩

/-- `g^b`. -/
def it (b : Fin 3) (x : Fin 99) : Fin 99 := Function.iterate c.g b.val x

lemma fx_fixed (i : Fin 3) : c.g (c.fx i) = c.fx i := by
  have h0 := c.e.fixed0; have h1 := c.e.fixed1; have h2 := c.e.fixed2
  fin_cases i
  · show c.g (c.e.rep 0) = c.e.rep 0; rw [h0]; exact c.hf1
  · show c.g (c.e.rep 1) = c.e.rep 1; rw [h1]; exact c.hf2
  · show c.g (c.e.rep 2) = c.e.rep 2; rw [h2]; exact c.hf3

lemma iter_fixed (i : Fin 3) : ∀ n : ℕ, Function.iterate c.g n (c.fx i) = c.fx i
  | 0 => rfl
  | n + 1 => by
    show c.g (Function.iterate c.g n (c.fx i)) = c.fx i
    rw [iter_fixed i n, c.fx_fixed i]

lemma it_fixed (b : Fin 3) (i : Fin 3) : c.it b (c.fx i) = c.fx i := c.iter_fixed i b.val

lemma rep_injective_val {k l : Fin 35} (h : c.e.rep k = c.e.rep l) : k.val = l.val :=
  congrArg Fin.val (c.e.injective k l h)

lemma fr_not_fixed (U : Fin 32) : c.g (c.fr U) ≠ c.fr U := by
  intro h
  have h0 := c.e.fixed0; have h1 := c.e.fixed1; have h2 := c.e.fixed2
  rcases c.hfix _ h with e | e | e
  · rw [← h0] at e; have := c.rep_injective_val e; simp at this
  · rw [← h1] at e; have := c.rep_injective_val e; simp at this
  · rw [← h2] at e; have := c.rep_injective_val e; simp at this

lemma label_it (b : Fin 3) (U : Fin 32) : orbitLabel 3 c.g (c.it b (c.fr U)) = c.fr U := by
  calc orbitLabel 3 c.g (c.it b (c.fr U)) = orbitLabel 3 c.g (c.fr U) :=
        (orbitLabel_eq_iff (by decide) c.g c.h3 _ _).mpr
          (sameOrbit_symm (by decide) c.h3 ⟨b, rfl⟩)
    _ = c.fr U := c.e.active _

lemma label_fx (i : Fin 3) : orbitLabel 3 c.g (c.fx i) = c.fx i := c.e.active _

/-- The parametrization of the 99 vertices. -/
def Φ : Fin 3 ⊕ (Fin 32 × Fin 3) → Fin 99
  | Sum.inl i => c.fx i
  | Sum.inr (U, b) => c.it b (c.fr U)

lemma it_cancel (U : Fin 32) (b b' : Fin 3) (h : c.it b (c.fr U) = c.it b' (c.fr U)) : b = b' := by
  have hfpf := c.fr_not_fixed U
  have hinj : ∀ k : ℕ, Function.Injective (Function.iterate c.g k) :=
    fun k => iterate_injective c.g (ConwayOrbit.iterate_bijective (by decide) c.g c.h3).1 k
  by_cases hbb : b.val ≤ b'.val
  · have h2 : Function.iterate c.g b.val (Function.iterate c.g (b'.val - b.val) (c.fr U)) =
        Function.iterate c.g b.val (c.fr U) := by
      rw [← iterate_add_apply, show b.val + (b'.val - b.val) = b'.val by omega]
      exact h.symm
    have hret := hinj b.val h2
    by_cases hd : b'.val - b.val = 0
    · exact Fin.ext (by omega)
    · exact absurd (cycle3_short_return c.g c.h3 _ (b'.val - b.val) (by omega) (by omega) hret) hfpf
  · have h2 : Function.iterate c.g b'.val (Function.iterate c.g (b.val - b'.val) (c.fr U)) =
        Function.iterate c.g b'.val (c.fr U) := by
      rw [← iterate_add_apply, show b'.val + (b.val - b'.val) = b.val by omega]
      exact h
    have hret := hinj b'.val h2
    by_cases hd : b.val - b'.val = 0
    · exact Fin.ext (by omega)
    · exact absurd (cycle3_short_return c.g c.h3 _ (b.val - b'.val) (by omega) (by omega) hret) hfpf

lemma Φ_injective : Function.Injective c.Φ := by
  intro x y h
  rcases x with i | ⟨U, b⟩ <;> rcases y with j | ⟨V, b'⟩
  · have := c.rep_injective_val h
    simp only at this
    exact congrArg Sum.inl (Fin.ext this)
  · exfalso
    have h1 := congrArg (orbitLabel 3 c.g) h
    simp only [Φ] at h1
    rw [c.label_fx, c.label_it] at h1
    have := c.rep_injective_val h1; simp at this; omega
  · exfalso
    have h1 := congrArg (orbitLabel 3 c.g) h
    simp only [Φ] at h1
    rw [c.label_fx, c.label_it] at h1
    have := c.rep_injective_val h1; simp at this; omega
  · have h1 := congrArg (orbitLabel 3 c.g) h
    simp only [Φ] at h1 h
    rw [c.label_it, c.label_it] at h1
    have hUV : U = V := by
      have := c.rep_injective_val h1; simp at this; exact Fin.ext this
    subst hUV
    rw [c.it_cancel U b b' h]

lemma Φ_surjective : Function.Surjective c.Φ := by
  intro w
  obtain ⟨k, hk⟩ := c.e.complete _ (orbitLabel_idempotent (by decide) c.g c.h3 w)
  obtain ⟨t, ht⟩ := orbitLabel_mem (by decide) c.g c.h3 w
  have hw : Function.iterate c.g ((3 - t.val) % 3) (c.e.rep k) = w := by
    rw [← iterate_mod_period 3 (by decide) c.g c.h3 (3 - t.val) (c.e.rep k), hk, ← ht,
      ← iterate_add_apply, show 3 - t.val + t.val = 3 by omega]
    exact congrFun c.h3 w
  by_cases hk3 : k.val < 3
  · refine ⟨Sum.inl ⟨k.val, hk3⟩, ?_⟩
    have hfx : c.fx ⟨k.val, hk3⟩ = c.e.rep k := rfl
    show c.fx ⟨k.val, hk3⟩ = w
    rw [← hw, hfx, ← hfx, c.iter_fixed]
  · refine ⟨Sum.inr (⟨k.val - 3, by omega⟩, ⟨(3 - t.val) % 3, by omega⟩), ?_⟩
    have hfr : c.fr ⟨k.val - 3, by omega⟩ = c.e.rep k := by
      show c.e.rep ⟨k.val - 3 + 3, _⟩ = c.e.rep k
      congr 1; ext; simp; omega
    show c.it _ (c.fr _) = w
    rw [hfr]; exact hw

lemma Φ_bij : Function.Bijective c.Φ := ⟨c.Φ_injective, c.Φ_surjective⟩

/-- Splitting a sum over the 99 vertices. -/
lemma split {M : Type*} [AddCommMonoid M] (F : Fin 99 → M) :
    ∑ w, F w = ∑ i : Fin 3, F (c.fx i) + ∑ U : Fin 32, ∑ b : Fin 3, F (c.it b (c.fr U)) := by
  rw [← Fintype.sum_bijective c.Φ c.Φ_bij (F ∘ c.Φ) F (fun _ => rfl), Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  rfl

/-- `fr U = g^s (fr V)` iff `U = V` and `s = 0`. -/
lemma fr_eq_it (U V : Fin 32) (s : Fin 3) : c.fr U = c.it s (c.fr V) ↔ U = V ∧ s = 0 := by
  constructor
  · intro h
    have := c.Φ_injective (a₁ := Sum.inr (U, 0)) (a₂ := Sum.inr (V, s)) h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at this
    exact ⟨this.1, this.2.symm⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma fr_ne_fx (U : Fin 32) (i : Fin 3) : c.fr U ≠ c.fx i := by
  intro h
  have := c.Φ_injective (a₁ := Sum.inr (U, 0)) (a₂ := Sum.inl i) h
  simp at this

/-! ### Adjacency facts -/

lemma hbin (x y : Fin 99) : c.A x y = 0 ∨ c.A x y = 1 := c.hA.2.2.1 x y

lemma A_symm (x y : Fin 99) : c.A x y = c.A y x := c.hA.2.1 x y

lemma A_shift (a b : Fin 3) (x y : Fin 99) :
    c.A (c.it a x) (c.it b y) = c.A x (c.it (b - a) y) :=
  Z3FpfGroupRing.adj_shift c.A c.g c.h3 c.hpres a b x y

lemma A_fx_it (i : Fin 3) (b : Fin 3) (y : Fin 99) : c.A (c.fx i) (c.it b y) = c.A (c.fx i) y := by
  have := iterate_preserves c.A c.g c.hpres b.val (c.fx i) y
  rw [c.iter_fixed] at this
  exact this

lemma A_it_fx (i : Fin 3) (b : Fin 3) (y : Fin 99) : c.A (c.it b y) (c.fx i) = c.A y (c.fx i) := by
  rw [c.A_symm, c.A_fx_it, c.A_symm]

/-- The strongly regular equation over ℤ. -/
lemma srgZ (x y : Fin 99) :
    ∑ w, (c.A x w : ℤ) * c.A w y + c.A x y = 12 * (if x = y then 1 else 0) + 2 := by
  have hN : ConwayOrbit.sumFin (fun w => c.A x w * c.A w y) + c.A x y =
      12 * (if x = y then 1 else 0) + 2 := by
    rw [sumFin_eq_foldl]
    exact (c.hA.2.2.2 _ _).trans (conway_target_formula _ _)
  rw [sumFin_eq] at hN
  have := congrArg (fun n : ℕ => (n : ℤ)) hN
  push_cast at this
  by_cases h : x = y <;> simp [h] at this ⊢ <;> linarith

lemma rowZ (x : Fin 99) : ∑ w, (c.A x w : ℤ) = 14 := by
  have h := conway_row_sum c.A c.hA x
  rw [sumFin_eq] at h
  exact_mod_cast h

/-! ### Shift data and its equations -/

def Sb (U V : Fin 32) (s : Fin 3) : Bool := decide (c.A (c.fr U) (c.it s (c.fr V)) = 1)
def ab (U : Fin 32) (i : Fin 3) : Bool := decide (c.A (c.fr U) (c.fx i) = 1)
def Fm (i j : Fin 3) : ℤ := (c.A (c.fx i) (c.fx j) : ℤ)
def Qm (U V : Fin 32) : ℤ := ∑ s : Fin 3, ConwayLattice.ind (c.Sb U V s)
def am (U : Fin 32) (i : Fin 3) : ℤ := ConwayLattice.ind (c.ab U i)

lemma ind_dec (x y : Fin 99) : ConwayLattice.ind (decide (c.A x y = 1)) = (c.A x y : ℤ) := by
  rcases c.hbin x y with h | h <;> simp [ConwayLattice.ind, h]

lemma ind_and (a b : Bool) : ConwayLattice.ind (a && b) = ConwayLattice.ind a * ConwayLattice.ind b := by
  cases a <;> cases b <;> rfl

lemma Sb_val (U V : Fin 32) (s : Fin 3) :
    ConwayLattice.ind (c.Sb U V s) = (c.A (c.fr U) (c.it s (c.fr V)) : ℤ) := c.ind_dec _ _

lemma ab_val (U : Fin 32) (i : Fin 3) : c.am U i = (c.A (c.fr U) (c.fx i) : ℤ) := c.ind_dec _ _

lemma it_zero (x : Fin 99) : c.it 0 x = x := rfl

lemma Sb_symm (U V : Fin 32) (s : Fin 3) : c.Sb V U s = c.Sb U V (-s) := by
  unfold Sb
  have : c.A (c.fr V) (c.it s (c.fr U)) = c.A (c.fr U) (c.it (-s) (c.fr V)) := by
    rw [c.A_symm, ← c.it_zero (c.fr V), c.A_shift, c.it_zero]
    congr 2
  rw [this]

/-- The group-ring equation of two free orbits, at shift `s`. -/
lemma eq_s (U V : Fin 32) (s : Fin 3) :
    (∑ W : Fin 32, ∑ u : Fin 3, ConwayLattice.ind (c.Sb U W u && c.Sb W V (s - u))) +
      (∑ i : Fin 3, ConwayLattice.ind (c.ab U i && c.ab V i)) + ConwayLattice.ind (c.Sb U V s) =
      2 + 12 * (if U = V ∧ s = 0 then 1 else 0) := by
  have h := c.srgZ (c.fr U) (c.it s (c.fr V))
  rw [c.split] at h
  have e1 : ∀ i : Fin 3, (c.A (c.fr U) (c.fx i) : ℤ) * c.A (c.fx i) (c.it s (c.fr V)) =
      ConwayLattice.ind (c.ab U i && c.ab V i) := by
    intro i
    rw [ind_and, show ConwayLattice.ind (c.ab U i) = c.am U i from rfl,
      show ConwayLattice.ind (c.ab V i) = c.am V i from rfl, c.ab_val, c.ab_val, c.A_fx_it,
      c.A_symm (c.fx i)]
  have e2 : ∀ (W : Fin 32) (u : Fin 3),
      (c.A (c.fr U) (c.it u (c.fr W)) : ℤ) * c.A (c.it u (c.fr W)) (c.it s (c.fr V)) =
      ConwayLattice.ind (c.Sb U W u && c.Sb W V (s - u)) := by
    intro W u
    rw [ind_and, c.Sb_val, c.Sb_val, c.A_shift]
  simp only [e1, e2] at h
  rw [← c.Sb_val] at h
  have hiff : (c.fr U = c.it s (c.fr V)) ↔ (U = V ∧ s = 0) := c.fr_eq_it U V s
  by_cases hc : U = V ∧ s = 0
  · rw [if_pos (hiff.mpr hc)] at h; rw [if_pos hc]; linarith
  · rw [if_neg (fun h' => hc (hiff.mp h'))] at h; rw [if_neg hc]; linarith

/-- A free orbit against a fixed point. -/
lemma eq_UF (U : Fin 32) (j : Fin 3) :
    ∑ W : Fin 32, c.Qm U W * c.am W j + ∑ i : Fin 3, c.am U i * c.Fm i j + c.am U j = 2 := by
  have h := c.srgZ (c.fr U) (c.fx j)
  rw [c.split, if_neg (c.fr_ne_fx U j)] at h
  have e2 : ∀ W : Fin 32, ∑ b : Fin 3,
      (c.A (c.fr U) (c.it b (c.fr W)) : ℤ) * c.A (c.it b (c.fr W)) (c.fx j) =
      c.Qm U W * c.am W j := by
    intro W
    rw [Qm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [c.Sb_val, c.ab_val, c.A_it_fx]
  simp only [e2, ← c.ab_val] at h
  simp only [Fm]
  linarith

/-- Two fixed points. -/
lemma eq_FF (i j : Fin 3) :
    ∑ W : Fin 32, 3 * (c.am W i * c.am W j) + ∑ m : Fin 3, c.Fm i m * c.Fm m j + c.Fm i j =
      12 * (if i = j then 1 else 0) + 2 := by
  have h := c.srgZ (c.fx i) (c.fx j)
  rw [c.split] at h
  have e2 : ∀ W : Fin 32, ∑ b : Fin 3,
      (c.A (c.fx i) (c.it b (c.fr W)) : ℤ) * c.A (c.it b (c.fr W)) (c.fx j) =
      3 * (c.am W i * c.am W j) := by
    intro W
    simp only [c.A_fx_it, c.A_it_fx, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, c.ab_val, c.A_symm (c.fx i) (c.fr W)]
    push_cast; ring
  simp only [e2] at h
  have hiff : c.fx i = c.fx j ↔ i = j := ⟨fun h' => by
    have := c.Φ_injective (a₁ := Sum.inl i) (a₂ := Sum.inl j) h'
    simpa using this, fun h' => h' ▸ rfl⟩
  simp only [Fm]
  by_cases hij : i = j
  · rw [if_pos (hiff.mpr hij)] at h; rw [if_pos hij]; linarith
  · rw [if_neg (fun h' => hij (hiff.mp h'))] at h; rw [if_neg hij]; linarith

lemma rowU (U : Fin 32) : ∑ V : Fin 32, c.Qm U V + ∑ i : Fin 3, c.am U i = 14 := by
  have h := c.rowZ (c.fr U)
  rw [c.split] at h
  simp only [Qm, c.Sb_val, c.ab_val]
  linarith

lemma rowF (i : Fin 3) : ∑ U : Fin 32, 3 * c.am U i + ∑ j : Fin 3, c.Fm i j = 14 := by
  have h := c.rowZ (c.fx i)
  rw [c.split] at h
  simp only [c.A_fx_it, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [c.ab_val, Fm, c.A_symm (c.fr _) (c.fx i)]
  push_cast at h ⊢
  linarith

lemma Fm_val (i j : Fin 3) : c.Fm i j = 0 ∨ c.Fm i j = 1 := by
  rcases c.hbin (c.fx i) (c.fx j) with h | h <;> simp [Fm, h]

lemma Fm_diag (i : Fin 3) : c.Fm i i = 0 := by simp [Fm, c.hA.1]

lemma Fm_symm (i j : Fin 3) : c.Fm i j = c.Fm j i := by simp [Fm, c.A_symm (c.fx i)]

lemma am_nonneg (U : Fin 32) (i : Fin 3) : 0 ≤ c.am U i := by
  unfold am ConwayLattice.ind; split <;> norm_num

/-- The three fixed points form a triangle. -/
lemma Fm_eq (i j : Fin 3) : c.Fm i j = if i = j then 0 else 1 := by
  by_cases hij : i = j
  · subst hij; simp [c.Fm_diag]
  rw [if_neg hij]
  have hX : 0 ≤ ∑ W : Fin 32, c.am W i * c.am W j :=
    Finset.sum_nonneg fun W _ => mul_nonneg (c.am_nonneg W i) (c.am_nonneg W j)
  have h := c.eq_FF i j
  rw [if_neg hij, ← Finset.mul_sum] at h
  rw [Fin.sum_univ_three] at h
  have d0 := c.Fm_diag 0; have d1 := c.Fm_diag 1; have d2 := c.Fm_diag 2
  rcases c.Fm_val 0 1 with a | a <;> rcases c.Fm_val 0 2 with b | b <;>
    rcases c.Fm_val 1 2 with c' | c' <;>
    rcases c.Fm_val i j with f | f <;>
    fin_cases i <;> fin_cases j <;> simp_all [c.Fm_symm 1 0, c.Fm_symm 2 0, c.Fm_symm 2 1] <;>
    omega

/-! ### The data `Fx3Data` -/

def Qz : _root_.Matrix (Fin 32) (Fin 32) ℤ := Matrix.of c.Qm
def az : _root_.Matrix (Fin 32) (Fin 3) ℤ := Matrix.of c.am
def Mz : _root_.Matrix (Fin 32) (Fin 32) Eis :=
  Matrix.of fun U V => ∑ s : Fin 3, (ConwayLattice.ind (c.Sb U V s) : Eis) * Eis.w ^ s.val

lemma Qm_symm (U V : Fin 32) : c.Qm V U = c.Qm U V := by
  simp only [Qm, Fin.sum_univ_three, c.Sb_symm U V, fin3_neg0, fin3_neg1, fin3_neg2]
  ring

lemma F3_eq (i j : Fin 3) : Fx3.F3 i j = c.Fm i j := by
  rw [c.Fm_eq]; rfl

lemma At_ll (U V : Fin 32) : Fx3.At c.Qz c.az (Sum.inl U) (Sum.inl V) = c.Qm U V := rfl
lemma At_lr (U : Fin 32) (j : Fin 3) : Fx3.At c.Qz c.az (Sum.inl U) (Sum.inr j) = c.am U j := rfl
lemma At_rl (i : Fin 3) (V : Fin 32) :
    Fx3.At c.Qz c.az (Sum.inr i) (Sum.inl V) = 3 * c.am V i := rfl
lemma At_rr (i j : Fin 3) : Fx3.At c.Qz c.az (Sum.inr i) (Sum.inr j) = c.Fm i j := by
  rw [← c.F3_eq]; rfl

lemma At_rows (k : Fx3.Ix) : ∑ m, Fx3.At c.Qz c.az k m = 14 := by
  rw [Fintype.sum_sum_type]
  rcases k with U | i
  · simp only [At_ll, At_lr]; exact c.rowU U
  · simp only [At_rl, At_rr]; exact c.rowF i

lemma row : Fx3.At c.Qz c.az * Fx3.Jw = (14 : ℤ) • Fx3.Jw := by
  ext k l
  simp only [Matrix.mul_apply, Fx3.Jw, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul, c.At_rows]

lemma conv_QQ (U V : Fin 32) :
    ∑ W : Fin 32, c.Qm U W * c.Qm W V =
      ∑ s : Fin 3, ∑ W : Fin 32, ∑ u : Fin 3, ConwayLattice.ind (c.Sb U W u && c.Sb W V (s - u)) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun W _ => conv_int (c.Sb U W) (c.Sb W V)

lemma rhs_apply (k l : Fx3.Ix) :
    ((12 : ℤ) • (1 : _root_.Matrix Fx3.Ix Fx3.Ix ℤ) + (2 : ℤ) • Fx3.Jw) k l =
      12 * (if k = l then 1 else 0) + 2 * Fx3.wt l := by
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [smul_eq_mul, Fx3.Jw, Matrix.of_apply]

lemma eqn : Fx3.At c.Qz c.az * Fx3.At c.Qz c.az + Fx3.At c.Qz c.az =
    (12 : ℤ) • (1 : _root_.Matrix Fx3.Ix Fx3.Ix ℤ) + (2 : ℤ) • Fx3.Jw := by
  ext k l
  rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, rhs_apply]
  rcases k with U | i <;> rcases l with V | j
  · simp only [At_ll, At_lr, At_rl, Sum.inl.injEq, Fx3.wt]
    have hsum := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) => c.eq_s U V s
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← c.conv_QQ] at hsum
    have hab : ∑ i : Fin 3, ConwayLattice.ind (c.ab U i && c.ab V i) =
        ∑ i : Fin 3, c.am U i * c.am V i :=
      Finset.sum_congr rfl fun i _ => ind_and _ _
    simp only [hab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hQ : ∑ s : Fin 3, ConwayLattice.ind (c.Sb U V s) = c.Qm U V := rfl
    rw [hQ] at hsum
    have hR : ∑ s : Fin 3, (2 + 12 * (if U = V ∧ s = 0 then (1 : ℤ) else 0)) =
        6 + 12 * (if U = V then 1 else 0) := by
      simp only [Fin.sum_univ_three]
      by_cases h : U = V <;> simp [h]
    rw [hR] at hsum
    have h3 : ∑ j : Fin 3, c.am U j * (3 * c.am V j) = 3 * ∑ i : Fin 3, c.am U i * c.am V i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3]
    push_cast at hsum
    linarith
  · simp only [At_ll, At_lr, At_rr, reduceCtorEq, if_false, Fx3.wt]
    have := c.eq_UF U j
    linarith
  · simp only [At_rl, At_rr, At_ll, reduceCtorEq, if_false, Fx3.wt]
    have := c.eq_UF V i
    have e1 : ∑ W : Fin 32, 3 * c.am W i * c.Qm W V = 3 * ∑ W : Fin 32, c.Qm V W * c.am W i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun W _ => by rw [c.Qm_symm]; ring
    have e2 : ∑ j : Fin 3, c.Fm i j * (3 * c.am V j) = 3 * ∑ j : Fin 3, c.am V j * c.Fm j i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [c.Fm_symm]; ring
    rw [e1, e2]
    linarith
  · simp only [At_rl, At_rr, At_lr, Sum.inr.injEq, Fx3.wt]
    have := c.eq_FF i j
    have e1 : ∑ W : Fin 32, 3 * c.am W i * c.am W j = ∑ W : Fin 32, 3 * (c.am W i * c.am W j) :=
      Finset.sum_congr rfl fun W _ => by ring
    rw [e1]
    linarith

lemma M_herm : (c.Mz)ᴴ = c.Mz := by
  ext1 U V
  simp only [Mz, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_three, star_add,
    star_mul', star_pow]
  rw [c.Sb_symm U V 0, c.Sb_symm U V 1, c.Sb_symm U V 2]
  simp only [fin3_neg0, fin3_neg1, fin3_neg2]
  have hs : ∀ b : Bool, star (ConwayLattice.ind b : Eis) = (ConwayLattice.ind b : Eis) := by
    intro b; cases b <;> rfl
  simp only [hs, Eis.star_w]
  cases c.Sb U V 0 <;> cases c.Sb U V 1 <;> cases c.Sb U V 2 <;> decide

lemma M_eq : c.Mz * c.Mz + c.Mz = (12 : ℤ) • (1 : _root_.Matrix (Fin 32) (Fin 32) Eis) := by
  ext1 U V
  have hconv : (c.Mz * c.Mz) U V = ∑ s : Fin 3, Eis.w ^ s.val *
      ∑ W, ∑ u : Fin 3, (ConwayLattice.ind (c.Sb U W u && c.Sb W V (s - u)) : Eis) := by
    rw [Matrix.mul_apply]
    simp only [Mz, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun W _ => conv_eis (c.Sb U W) (c.Sb W V), Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [Matrix.add_apply, hconv]
  have hM : c.Mz U V = ∑ s : Fin 3, Eis.w ^ s.val * (ConwayLattice.ind (c.Sb U V s) : Eis) := by
    simp only [Mz, Matrix.of_apply, mul_comm]
  rw [hM, ← Finset.sum_add_distrib]
  set C : ℤ := ∑ i : Fin 3, ConwayLattice.ind (c.ab U i && c.ab V i) with hC
  have hs : ∀ s : Fin 3,
      (∑ W, ∑ u : Fin 3, (ConwayLattice.ind (c.Sb U W u && c.Sb W V (s - u)) : Eis)) +
        (ConwayLattice.ind (c.Sb U V s) : Eis) =
      ((2 + 12 * (if U = V ∧ s = 0 then 1 else 0) - C : ℤ) : Eis) := by
    intro s
    have := c.eq_s U V s
    rw [← this, hC]; push_cast; ring
  simp only [← mul_add, hs]
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one, pow_two]
  have hw := Eis.one_add_w_add_w_sq
  by_cases h : U = V
  · simp only [h, true_and, if_true]
    simp only [show ((1 : Fin 3) = 0) = False from by decide,
      show ((2 : Fin 3) = 0) = False from by decide, if_false]
    push_cast
    linear_combination ((2 : Eis) - (C : Eis)) * hw
  · simp only [h, false_and, if_false]
    push_cast
    linear_combination ((2 : Eis) - (C : Eis)) * hw

lemma cong (U V : Fin 32) : Eis.rho (c.Mz U V) = ((c.Qz U V : ℤ) : ZMod 3) := by
  simp only [Mz, Qz, Qm, Matrix.of_apply, map_sum, map_mul, map_pow, Eis.rho_w, one_pow,
    _root_.mul_one, Eis.rho_intCast, Int.cast_sum]

def toFx3 : Fx3.Fx3Data where
  Q := c.Qz
  a := c.az
  M := c.Mz
  Q_symm := by ext U V; simp only [Qz, Matrix.transpose_apply, Matrix.of_apply, c.Qm_symm]
  row := c.row
  eqn := c.eqn
  M_herm := c.M_herm
  M_eq := c.M_eq
  cong := c.cong

end F3Ctx

#print axioms F3Ctx.Φ_bij
#print axioms F3Ctx.split
#print axioms F3Ctx.srgZ
#print axioms F3Ctx.eq_s
#print axioms F3Ctx.eq_UF
#print axioms F3Ctx.eq_FF
#print axioms F3Ctx.Fm_eq

/-- No Conway adjacency matrix has an automorphism of order 3 with exactly three fixed points.
    PROVED (classical): the weighted discriminant obstruction (`Fx3.no_Fx3Data`). -/
theorem conway_no_z3_fixed3 :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧
      ∃ (g : Fin 99 → Fin 99),
        (Function.CBijective g) ∧
        (Function.iterate g 3 = id) ∧
        (∃ (f1 f2 f3 : Fin 99), f1 ≠ f2 ∧ f2 ≠ f3 ∧ f1 ≠ f3 ∧
          g f1 = f1 ∧ g f2 = f2 ∧ g f3 = f3 ∧
          (∀ i, g i = i → i = f1 ∨ i = f2 ∨ i = f3)) ∧
        (∀ i j, A (g i) (g j) = A i j) := by
  rintro ⟨A, hA, g, _hb, h3, ⟨f1, f2, f3, h12, h23, h13, hf1, hf2, hf3, hfix⟩, hiso⟩
  exact Fx3.no_Fx3Data (F3Ctx.toFx3 ⟨A, hA, g, h3, hiso, f1, f2, f3, h12, h23, h13, hf1, hf2, hf3,
    hfix⟩)

#print axioms conway_no_z3_fixed3

end Matrix99
