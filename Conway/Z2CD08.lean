/-
  Conway/Z2CD08.lean

  Choice-free CD08 minimal-idempotent PSD and rank contradiction lemmas, together
  with the four idempotent matrices `M_sS`, `M_rS`, `M_sQ`, `M_rQ` of a
  `QuotientSystem Q S` (42 orbits, 7 matching edges).

  Generic results for any symmetric integer matrix `M : Mat n` with `M² = c M` (`c > 0`):
  * `psd_contra`: an integer vector `v` on any index map `I : Fin m → Fin n` with
    `vᵀ M_I v < 0` is impossible (`c · vᵀ M_I v = ‖M v‖² ≥ 0`).
  * `rank_contra`: if `tr M = c · r`, an index map `I : Fin (r + 1) → Fin n` together
    with a symmetric integer matrix `W` and `D > 0` satisfying `M_II W = D · Id` is
    impossible.
  * `lc_idem`: a linear combination of a basis with an integer product table satisfies
    `M² = c M` once the finite coefficient identity holds.

  Concrete identities derived from `QuotientSystem Q S`:
  * `M_sS = 12 I - G - 4 S`: `M_sS² = 28 M_sS`, `tr M_sS = 28 · 15`.
  * `M_rS = 12 I - G + 3 S`: `M_rS² = 21 M_rS`, `tr M_rS = 21 · 20`.
  * `M_sQ = 6 I + J - Mq - 2 Q`: `M_sQ² = 14 M_sQ`, `tr M_sQ = 14 · 15`.
  * `M_rQ = 60 I - 4 J - 3 Mq + 15 Q`: `M_rQ² = 105 M_rQ`, `tr M_rQ = 105 · 20`.
  * `no_sys_of_psd_{sS,rS,sQ,rQ}` and `no_sys_of_rank_{sS,sQ,rS,rQ}`: certificate
    interfaces refuting a `QuotientSystem` from a single PSD or rank witness.

  Independence: this module uses only `Conway.Z2QuotientSpectrum` and elementary integer
  summation; it is strictly independent of Djematene Dj2 §3 (no odd eigenlattices,
  7-adic, or Borcherds arguments).

  Status: every main theorem below is PROVED (choice-free), with `#print axioms`
  strictly a subset of `[propext, Quot.sound]`; see the `#print axioms` block at the end
  of the file.
-/
import Conway.Z2QuotientSpectrum

namespace Matrix99
namespace Z2CD08
open Z2Quotient Z2QuotientSpectrum ConwayOrbit

abbrev Mat (n : Nat) := Fin n → Fin n → Int

def Symm {n : Nat} (M : Mat n) : Prop := ∀ i j, M i j = M j i
def Idem {n : Nat} (M : Mat n) (c : Int) : Prop :=
  ∀ i j, sumI (fun k => M i k * M k j) = c * M i j

/-! ## Sum helpers -/

theorem list_sum_nonneg {α : Type} (l : List α) (f : α → Int) (h : ∀ x, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih => rw [List.map_cons, List.sum_cons]; exact Int.add_nonneg (h x) ih

theorem sumI_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ j, 0 ≤ f j) : 0 ≤ sumI f :=
  list_sum_nonneg _ f h

theorem sq_nonneg' (a : Int) : 0 ≤ a * a := by
  rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _

theorem smul_in {n : Nat} (c : Int) (f : Fin n → Int) : c * sumI f = sumI (fun j => c * f j) :=
  (sumI_mul_left c f).symm

theorem sum_smul {n : Nat} (f : Fin n → Int) (c : Int) : sumI f * c = sumI (fun j => f j * c) :=
  (sumI_mul_right f c).symm

theorem sum_mul_sum {m n : Nat} (f : Fin m → Int) (g : Fin n → Int) :
    sumI f * sumI g = sumI (fun a => sumI (fun b => f a * g b)) := by
  rw [sum_smul]
  exact sumI_congr (fun a => smul_in (f a) g)

/-- `Σ_a B a * (if b = a then D else 0) = B b * D`. -/
theorem pick_right {m : Nat} (B : Fin m → Int) (b : Fin m) (D : Int) :
    sumI (fun a => B a * (if b = a then D else 0)) = B b * D := by
  have h : ∀ a, B a * (if b = a then D else 0) = if a = b then B a * D else 0 := by
    intro a
    if hab : a = b then
      rw [if_pos hab.symm, if_pos hab]
    else
      rw [if_neg (fun e => hab e.symm), if_neg hab, Int.mul_zero]
  rw [sumI_congr h]
  exact sumI_pick b (fun a => B a * D)

/-! ## PSD from M² = c M -/

def quad {n m : Nat} (M : Mat n) (I : Fin m → Fin n) (v : Fin m → Int) : Int :=
  sumI (fun a => sumI (fun b => v a * v b * M (I a) (I b)))

def img {n m : Nat} (M : Mat n) (I : Fin m → Fin n) (v : Fin m → Int) (k : Fin n) : Int :=
  sumI (fun a => v a * M (I a) k)

/-- `c · vᵀ M_I v = ‖M v‖²`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem quad_mul {n m : Nat} {M : Mat n} {c : Int} (hs : Symm M) (hi : Idem M c)
    (I : Fin m → Fin n) (v : Fin m → Int) :
    c * quad M I v = sumI (fun k => img M I v k * img M I v k) := by
  unfold quad img
  rw [smul_in]
  have h1 : ∀ a, c * sumI (fun b => v a * v b * M (I a) (I b)) =
      sumI (fun b => sumI (fun k => (v a * M (I a) k) * (v b * M (I b) k))) := by
    intro a
    rw [smul_in]
    apply sumI_congr
    intro b
    have e : c * (v a * v b * M (I a) (I b)) = v a * v b * (c * M (I a) (I b)) := by ac_rfl
    rw [e, ← hi (I a) (I b), smul_in]
    apply sumI_congr
    intro k
    rw [hs k (I b)]
    ac_rfl
  rw [sumI_congr h1]
  have h2 : ∀ a, sumI (fun b => sumI (fun k => (v a * M (I a) k) * (v b * M (I b) k))) =
      sumI (fun k => sumI (fun b => (v a * M (I a) k) * (v b * M (I b) k))) :=
    fun a => sumI_swap _
  rw [sumI_congr h2, sumI_swap]
  apply sumI_congr
  intro k
  rw [sum_mul_sum]

/-- PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem quad_nonneg {n m : Nat} {M : Mat n} {c : Int} (hs : Symm M) (hi : Idem M c)
    (hc : 0 < c) (I : Fin m → Fin n) (v : Fin m → Int) : 0 ≤ quad M I v := by
  have h := quad_mul hs hi I v
  have h0 : 0 ≤ sumI (fun k => img M I v k * img M I v k) :=
    sumI_nonneg _ (fun k => sq_nonneg' _)
  rw [← h] at h0
  if hq : 0 ≤ quad M I v then exact hq
  else
    have hneg : quad M I v < 0 := Int.lt_of_not_ge hq
    have := Int.mul_neg_of_pos_of_neg hc hneg
    exact absurd h0 (Int.not_le.mpr this)

/-- PSD witness: `vᵀ M_I v < 0` is impossible when `M` is symmetric with `M² = c M` (`c > 0`).
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem psd_contra {n m : Nat} {M : Mat n} {c : Int} (hs : Symm M) (hi : Idem M c)
    (hc : 0 < c) (I : Fin m → Fin n) (v : Fin m → Int) (hneg : quad M I v < 0) : False :=
  absurd (quad_nonneg hs hi hc I v) (Int.not_le.mpr hneg)

/-! ## Rank from M² = c M and tr M = c r -/

section rank
variable {n m : Nat} (M : Mat n) (I : Fin m → Fin n) (W : Mat m)

def Bc (i : Fin n) (a : Fin m) : Int := M i (I a)
def Yc (i : Fin n) (b : Fin m) : Int := sumI (fun a => Bc M I i a * W a b)
def Pc (i k : Fin n) : Int := sumI (fun b => Yc M I W i b * Bc M I k b)

theorem L4 {c : Int} (hs : Symm M) (hi : Idem M c) (i : Fin n) :
    sumI (fun k => M i k * M i k) = c * M i i := by
  rw [← hi i i]
  exact sumI_congr (fun k => by rw [hs i k])

theorem gramB {c : Int} (hs : Symm M) (hi : Idem M c) (b d : Fin m) :
    sumI (fun k => Bc M I k b * Bc M I k d) = c * M (I b) (I d) := by
  rw [← hi (I b) (I d)]
  exact sumI_congr (fun k => by unfold Bc; rw [hs k (I b)])

theorem L1 {c : Int} (hi : Idem M c) (i : Fin n) :
    sumI (fun k => M i k * Pc M I W i k) = c * Pc M I W i i := by
  unfold Pc
  have e1 : ∀ k, M i k * sumI (fun b => Yc M I W i b * Bc M I k b) =
      sumI (fun b => Yc M I W i b * (M i k * M k (I b))) := by
    intro k
    rw [smul_in]
    exact sumI_congr (fun b => by unfold Bc; ac_rfl)
  rw [sumI_congr e1, sumI_swap, smul_in]
  apply sumI_congr
  intro b
  rw [sumI_mul_left, hi i (I b)]
  unfold Bc
  ac_rfl

theorem keyY (hWs : Symm W) (D : Int)
    (hW : ∀ a b, sumI (fun k => M (I a) (I k) * W k b) = if a = b then D else 0)
    (i : Fin n) (b : Fin m) :
    sumI (fun d => M (I b) (I d) * Yc M I W i d) = D * Bc M I i b := by
  unfold Yc
  have e1 : ∀ d, M (I b) (I d) * sumI (fun a => Bc M I i a * W a d) =
      sumI (fun a => Bc M I i a * (M (I b) (I d) * W d a)) := by
    intro d
    rw [smul_in]
    exact sumI_congr (fun a => by rw [hWs a d]; ac_rfl)
  rw [sumI_congr e1, sumI_swap]
  have e2 : ∀ a, sumI (fun d => Bc M I i a * (M (I b) (I d) * W d a)) =
      Bc M I i a * (if b = a then D else 0) := by
    intro a
    rw [sumI_mul_left, hW b a]
  rw [sumI_congr e2, pick_right, Int.mul_comm]

theorem L2 {c : Int} (hs : Symm M) (hi : Idem M c) (hWs : Symm W) (D : Int)
    (hW : ∀ a b, sumI (fun k => M (I a) (I k) * W k b) = if a = b then D else 0) (i : Fin n) :
    sumI (fun k => Pc M I W i k * Pc M I W i k) = c * D * Pc M I W i i := by
  unfold Pc
  have e1 : ∀ k, sumI (fun b => Yc M I W i b * Bc M I k b) *
      sumI (fun d => Yc M I W i d * Bc M I k d) =
      sumI (fun b => sumI (fun d => Yc M I W i b * Yc M I W i d * (Bc M I k b * Bc M I k d))) := by
    intro k
    rw [sum_mul_sum]
    exact sumI_congr (fun b => sumI_congr (fun d => by ac_rfl))
  rw [sumI_congr e1, sumI_swap]
  have e2 : ∀ b, sumI (fun k => sumI (fun d =>
      Yc M I W i b * Yc M I W i d * (Bc M I k b * Bc M I k d))) =
      c * D * (Yc M I W i b * Bc M I i b) := by
    intro b
    rw [sumI_swap]
    have e3 : ∀ d, sumI (fun k => Yc M I W i b * Yc M I W i d * (Bc M I k b * Bc M I k d)) =
        c * Yc M I W i b * (M (I b) (I d) * Yc M I W i d) := by
      intro d
      rw [sumI_mul_left, gramB M I hs hi b d]
      ac_rfl
    rw [sumI_congr e3, sumI_mul_left, keyY M I W hWs D hW i b]
    ac_rfl
  rw [sumI_congr e2, sumI_mul_left]

theorem L3 {c : Int} (hs : Symm M) (hi : Idem M c) (D : Int)
    (hW : ∀ a b, sumI (fun k => M (I a) (I k) * W k b) = if a = b then D else 0) :
    sumI (fun i => Pc M I W i i) = c * D * (m : Int) := by
  unfold Pc Yc
  have e1 : ∀ i, sumI (fun b => sumI (fun a => Bc M I i a * W a b) * Bc M I i b) =
      sumI (fun b => sumI (fun a => W a b * (Bc M I i a * Bc M I i b))) := by
    intro i
    apply sumI_congr
    intro b
    rw [sum_smul]
    exact sumI_congr (fun a => by ac_rfl)
  rw [sumI_congr e1, sumI_swap]
  have e2 : ∀ b, sumI (fun i => sumI (fun a => W a b * (Bc M I i a * Bc M I i b))) = c * D := by
    intro b
    rw [sumI_swap]
    have e3 : ∀ a, sumI (fun i => W a b * (Bc M I i a * Bc M I i b)) =
        c * (M (I b) (I a) * W a b) := by
      intro a
      rw [sumI_mul_left, gramB M I hs hi a b, hs (I a) (I b)]
      ac_rfl
    rw [sumI_congr e3, sumI_mul_left, hW b b, if_pos rfl]
  rw [sumI_congr e2, sumI_const, Int.mul_comm]

theorem sq_expand (D a p : Int) :
    (D * a - p) * (D * a - p) = D * D * (a * a) - 2 * (D * (a * p)) + p * p := by
  simp only [Int.sub_mul, Int.mul_sub]
  have e1 : D * a * (D * a) = D * D * (a * a) := by ac_rfl
  have e2 : p * (D * a) = D * (a * p) := by ac_rfl
  have e3 : D * a * p = D * (a * p) := by ac_rfl
  rw [e1, e2, e3]
  omega

/-- Rank witness: a principal `(r + 1)`-block with an integer quasi-inverse (`M_II W = D · Id`,
    `D > 0`) is impossible when `M² = c M` (`c > 0`) and `tr M = c r`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem rank_contra {c D : Int} (r : Nat) (hs : Symm M) (hi : Idem M c) (hc : 0 < c)
    (htr : sumI (fun i => M i i) = c * (r : Int)) (hm : m = r + 1)
    (hWs : Symm W) (hD : 0 < D)
    (hW : ∀ a b, sumI (fun k => M (I a) (I k) * W k b) = if a = b then D else 0) : False := by
  have row : ∀ i, sumI (fun k => (D * M i k - Pc M I W i k) * (D * M i k - Pc M I W i k)) =
      c * D * (D * M i i - Pc M I W i i) := by
    intro i
    rw [sumI_congr (fun k => sq_expand D (M i k) (Pc M I W i k)), sumI_add,
      Z2QuotientSpectrum.sumI_sub, sumI_mul_left, L4 M hs hi i, sumI_mul_left, sumI_mul_left,
      L1 M I W hi i, L2 M I W hs hi hWs D hW i]
    have e1 : D * D * (c * M i i) = c * D * (D * M i i) := by ac_rfl
    have e2 : 2 * (D * (c * Pc M I W i i)) = 2 * (c * D * Pc M I W i i) := by
      rw [show D * (c * Pc M I W i i) = c * D * Pc M I W i i by ac_rfl]
    rw [e1, e2, Int.mul_sub]
    omega
  have tot : 0 ≤ sumI (fun i => c * D * (D * M i i - Pc M I W i i)) := by
    rw [← sumI_congr row]
    exact sumI_nonneg _ (fun i => sumI_nonneg _ (fun k => sq_nonneg' _))
  rw [sumI_mul_left, Z2QuotientSpectrum.sumI_sub, sumI_mul_left, htr, L3 M I W hs hi D hW, hm]
    at tot
  have hcd : 0 < c * D := Int.mul_pos hc hD
  have e : D * (c * (r : Int)) - c * D * (((r + 1 : Nat)) : Int) = -(c * D) := by
    rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one,
      show D * (c * (r : Int)) = c * D * (r : Int) by ac_rfl]
    omega
  rw [e] at tot
  have hneg : c * D * -(c * D) < 0 := Int.mul_neg_of_pos_of_neg hcd (Int.neg_neg_of_pos hcd)
  exact absurd tot (Int.not_le.mpr hneg)

end rank

/-! ## Linear combinations with an integer product table -/

def lc {T n : Nat} (α : Fin T → Int) (X : Fin T → Mat n) : Mat n :=
  fun o o' => sumI (fun t => α t * X t o o')

theorem lc_sq {T n : Nat} (α : Fin T → Int) (X : Fin T → Mat n)
    (γ : Fin T → Fin T → Fin T → Int)
    (htab : ∀ s t o o', sumI (fun w => X s o w * X t w o') = sumI (fun u => γ s t u * X u o o'))
    (o o' : Fin n) :
    sumI (fun w => lc α X o w * lc α X w o') =
      sumI (fun u => sumI (fun s => sumI (fun t => α s * α t * γ s t u)) * X u o o') := by
  unfold lc
  have e1 : ∀ w, sumI (fun s => α s * X s o w) * sumI (fun t => α t * X t w o') =
      sumI (fun s => sumI (fun t => α s * α t * (X s o w * X t w o'))) := by
    intro w
    rw [sum_mul_sum]
    exact sumI_congr (fun s => sumI_congr (fun t => by ac_rfl))
  rw [sumI_congr e1, sumI_swap]
  have e2 : ∀ s, sumI (fun w => sumI (fun t => α s * α t * (X s o w * X t w o'))) =
      sumI (fun t => sumI (fun u => α s * α t * γ s t u * X u o o')) := by
    intro s
    rw [sumI_swap]
    apply sumI_congr
    intro t
    rw [sumI_mul_left, htab s t o o', smul_in]
    exact sumI_congr (fun u => by ac_rfl)
  rw [sumI_congr e2]
  have e3 : ∀ s, sumI (fun t => sumI (fun u => α s * α t * γ s t u * X u o o')) =
      sumI (fun u => sumI (fun t => α s * α t * γ s t u * X u o o')) := fun s => sumI_swap _
  rw [sumI_congr e3, sumI_swap]
  apply sumI_congr
  intro u
  rw [sum_smul]
  exact sumI_congr (fun s => by rw [sum_smul])

/-- PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem lc_idem {T n : Nat} (α : Fin T → Int) (X : Fin T → Mat n)
    (γ : Fin T → Fin T → Fin T → Int) (c : Int)
    (htab : ∀ s t o o', sumI (fun w => X s o w * X t w o') = sumI (fun u => γ s t u * X u o o'))
    (hcoef : ∀ u, sumI (fun s => sumI (fun t => α s * α t * γ s t u)) = c * α u) :
    Idem (lc α X) c := by
  intro o o'
  rw [lc_sq α X γ htab o o']
  unfold lc
  rw [smul_in]
  exact sumI_congr (fun u => by rw [hcoef u, Int.mul_assoc])

theorem lc_symm {T n : Nat} (α : Fin T → Int) (X : Fin T → Mat n) (h : ∀ t, Symm (X t)) :
    Symm (lc α X) := fun o o' => sumI_congr (fun t => by rw [h t o o'])

/-- PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem lc_trace {T n : Nat} (α : Fin T → Int) (X : Fin T → Mat n) :
    sumI (fun o => lc α X o o) = sumI (fun t => α t * sumI (fun o => X t o o)) := by
  unfold lc
  rw [sumI_swap]
  exact sumI_congr (fun t => sumI_mul_left _ _)

/-! ## The four CD08 matrices of a quotient system (m = 7, 42 orbits) -/

def dl : Mat 42 := fun o o' => if o = o' then 1 else 0
def Jm : Mat 42 := fun _ _ => 1
def Mi : Mat 42 := fun o o' => (Mq o o' : Int)
def Gm : Mat 42 := fun o o' => G o o'
def Qi (Q : Fin 42 → Fin 42 → Nat) : Mat 42 := fun o o' => (Q o o' : Int)

theorem sum4 (f : Fin 4 → Int) : sumI f = f 0 + (f 1 + (f 2 + (f 3 + 0))) := rfl
theorem sum3 (f : Fin 3 → Int) : sumI f = f 0 + (f 1 + (f 2 + 0)) := rfl

theorem fin4 (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
  match s with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))

theorem fin3 (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by
  match s with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

theorem dl_mul (X : Mat 42) (o o' : Fin 42) : sumI (fun w => dl o w * X w o') = X o o' := by
  have h : ∀ w, dl o w * X w o' = if w = o then X w o' else 0 := by
    intro w
    unfold dl
    if hw : w = o then rw [if_pos hw.symm, if_pos hw, Int.one_mul]
    else rw [if_neg (fun e => hw e.symm), if_neg hw, Int.zero_mul]
  rw [sumI_congr h]
  exact sumI_pick o (fun w => X w o')

theorem mul_dl (X : Mat 42) (o o' : Fin 42) : sumI (fun w => X o w * dl w o') = X o o' := by
  have h : ∀ w, X o w * dl w o' = if w = o' then X o w else 0 := by
    intro w
    unfold dl
    if hw : w = o' then rw [if_pos hw, if_pos hw, Int.mul_one]
    else rw [if_neg hw, if_neg hw, Int.mul_zero]
  rw [sumI_congr h]
  exact sumI_pick o' (fun w => X o w)

theorem dl_symm : Symm dl := by
  intro o o'
  unfold dl
  if h : o = o' then rw [if_pos h, if_pos h.symm] else rw [if_neg h, if_neg (fun e => h e.symm)]

theorem Mi_sum (o o' : Fin 42) : Mi o o' = sumI (fun v : Fin 7 => (E v o : Int) * E v o') :=
  sumI_prod (fun v => E v o) (fun v => E v o')

theorem Mi_symm : Symm Mi := by
  intro o o'
  rw [Mi_sum, Mi_sum]
  exact sumI_congr (fun v => Int.mul_comm _ _)

theorem Gm_symm : Symm Gm := fun _ _ => sumI_congr (fun _ => Int.mul_comm _ _)

def eColCheck (o : Fin 42) : Bool := sumI (fun v : Fin 7 => (E v o : Int)) == 2
theorem eCol_check : (List.finRange 42).all eColCheck = true := by decide +kernel
theorem eCol (o : Fin 42) : sumI (fun v : Fin 7 => (E v o : Int)) = 2 := by
  have hc : eColCheck o = true := all_of_mem eCol_check (List.mem_finRange o)
  exact beq_iff_eq.mp hc

def mRowCheck (o : Fin 42) : Bool := sumI (fun w => Mi o w) == 24
theorem mRow_check : (List.finRange 42).all mRowCheck = true := by decide +kernel
theorem mRow (o : Fin 42) : sumI (fun w => Mi o w) = 24 := by
  have hc : mRowCheck o = true := all_of_mem mRow_check (List.mem_finRange o)
  exact beq_iff_eq.mp hc

def emqCheck (v : Fin 7) (o' : Fin 42) : Bool :=
  sumI (fun w => (E v w : Int) * Mi w o') == 10 * (E v o' : Int) + 4
theorem emq_check :
    (List.finRange 7).all (fun v => (List.finRange 42).all (emqCheck v)) = true := by
  decide +kernel
theorem emq (v : Fin 7) (o' : Fin 42) :
    sumI (fun w => (E v w : Int) * Mi w o') = 10 * (E v o' : Int) + 4 := by
  have h0 := all_of_mem (p := fun v => (List.finRange 42).all (emqCheck v)) emq_check
    (List.mem_finRange v)
  exact beq_iff_eq.mp (all_of_mem (p := emqCheck v) h0 (List.mem_finRange o'))

/-! ### Products of the even basis δ, J, Mq, Q -/

section even
variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int} (h : QuotientSystem Q S)
include h

theorem Qi_symm : Symm (Qi Q) := fun o o' => by unfold Qi; rw [sys_Qsym h o o']

theorem qRow (o : Fin 42) : sumI (fun w => Qi Q o w) = 12 := by
  show sumI (fun w => (Q o w : Int)) = 12
  rw [sumI_coe, sys_row h o]
  rfl

theorem p_QQ (o o' : Fin 42) : sumI (fun w => Qi Q o w * Qi Q w o') =
    12 * dl o o' + (4 * Jm o o' + ((-1) * Mi o o' + ((-1) * Qi Q o o' + 0))) := by
  have hu := sys_U h o o'
  have hc : sumI (fun w => Qi Q o w * Qi Q w o') = (sumFin (fun w => Q o w * Q w o') : Int) :=
    (sumI_prod _ _).symm
  rw [hc]
  show _ = 12 * (if o = o' then 1 else 0) + (4 * 1 + ((-1) * (Mq o o' : Int) +
    ((-1) * (Q o o' : Int) + 0)))
  if hoo : o = o' then
    rw [if_pos hoo] at hu ⊢
    omega
  else
    rw [if_neg hoo] at hu ⊢
    omega

theorem p_QJ (o o' : Fin 42) : sumI (fun w => Qi Q o w * Jm w o') = 12 * Jm o o' := by
  show sumI (fun w => Qi Q o w * 1) = 12 * 1
  rw [sumI_congr (fun w => Int.mul_one (Qi Q o w)), qRow h o]
  rfl

theorem p_JQ (o o' : Fin 42) : sumI (fun w => Jm o w * Qi Q w o') = 12 * Jm o o' := by
  show sumI (fun w => 1 * Qi Q w o') = 12 * 1
  have e : ∀ w, (1 : Int) * Qi Q w o' = Qi Q o' w := fun w => by rw [Int.one_mul, Qi_symm h w o']
  rw [sumI_congr e, qRow h o']
  rfl

theorem p_QM (o o' : Fin 42) :
    sumI (fun w => Qi Q o w * Mi w o') = 8 * Jm o o' + (-2) * Mi o o' := by
  have e1 : ∀ w, Qi Q o w * Mi w o' =
      sumI (fun v : Fin 7 => (E v o' : Int) * ((E v w : Int) * Qi Q o w)) := by
    intro w
    rw [Mi_sum, smul_in]
    exact sumI_congr (fun v => by ac_rfl)
  rw [sumI_congr e1, sumI_swap]
  have e2 : ∀ v : Fin 7, sumI (fun w => (E v o' : Int) * ((E v w : Int) * Qi Q o w)) =
      4 * (E v o' : Int) - 2 * ((E v o : Int) * E v o') := by
    intro v
    rw [sumI_mul_left]
    have hu := sys_Ue h o v
    have hc : sumI (fun w => (E v w : Int) * Qi Q o w) =
        (sumFin (fun w => E v w * Q o w) : Int) := (sumI_prod _ _).symm
    rw [hc]
    have hz : (sumFin (fun w => E v w * Q o w) : Int) = 4 - 2 * (E v o : Int) := by omega
    rw [hz, Int.mul_sub]
    have e3 : (E v o' : Int) * (2 * (E v o : Int)) = 2 * ((E v o : Int) * E v o') := by ac_rfl
    rw [e3, Int.mul_comm (E v o' : Int) 4]
  rw [sumI_congr e2, Z2QuotientSpectrum.sumI_sub, sumI_mul_left, sumI_mul_left, eCol o',
    ← Mi_sum]
  show _ = 8 * 1 + (-2) * Mi o o'
  omega

theorem p_MQ (o o' : Fin 42) :
    sumI (fun w => Mi o w * Qi Q w o') = 8 * Jm o o' + (-2) * Mi o o' := by
  rw [sumI_congr (fun w => by rw [Mi_symm o w, Qi_symm h w o', Int.mul_comm]), p_QM h o' o,
    Mi_symm o' o]
  rfl

end even

theorem p_JJ (o o' : Fin 42) : sumI (fun w => Jm o w * Jm w o') = 42 * Jm o o' := by
  show sumI (fun _ : Fin 42 => (1 : Int) * 1) = 42 * 1
  rw [sumI_const]
  rfl

theorem p_MJ (o o' : Fin 42) : sumI (fun w => Mi o w * Jm w o') = 24 * Jm o o' := by
  show sumI (fun w => Mi o w * 1) = 24 * 1
  rw [sumI_congr (fun w => Int.mul_one (Mi o w)), mRow o]
  rfl

theorem p_JM (o o' : Fin 42) : sumI (fun w => Jm o w * Mi w o') = 24 * Jm o o' := by
  rw [sumI_congr (fun w => show Jm o w * Mi w o' = Mi o' w by
    unfold Jm; rw [Int.one_mul, Mi_symm w o']), mRow o']
  rfl

theorem p_MM (o o' : Fin 42) :
    sumI (fun w => Mi o w * Mi w o') = 8 * Jm o o' + 10 * Mi o o' := by
  have e1 : ∀ w, Mi o w * Mi w o' =
      sumI (fun v : Fin 7 => (E v o : Int) * ((E v w : Int) * Mi w o')) := by
    intro w
    rw [Mi_sum o w, sum_smul]
    exact sumI_congr (fun v => by ac_rfl)
  rw [sumI_congr e1, sumI_swap]
  have e2 : ∀ v : Fin 7, sumI (fun w => (E v o : Int) * ((E v w : Int) * Mi w o')) =
      10 * ((E v o : Int) * E v o') + 4 * (E v o : Int) := by
    intro v
    rw [sumI_mul_left, emq v o', Int.mul_add]
    have e3 : (E v o : Int) * (10 * (E v o' : Int)) = 10 * ((E v o : Int) * E v o') := by ac_rfl
    rw [e3, Int.mul_comm (E v o : Int) 4]
  rw [sumI_congr e2, sumI_add, sumI_mul_left, sumI_mul_left, eCol o, ← Mi_sum]
  show _ = 8 * 1 + 10 * Mi o o'
  omega

/-! ### Products of the odd basis δ, G, S -/

theorem p_GG (o o' : Fin 42) : sumI (fun w => Gm o w * Gm w o') = 12 * Gm o o' := by
  have e1 : ∀ w, Gm o w * Gm w o' = sumI (fun i : Fin 7 => g i o * (g i w * G w o')) := by
    intro w
    show G o w * G w o' = _
    rw [show G o w = sumI (fun i => g i o * g i w) from rfl, sum_smul]
    exact sumI_congr (fun i => by ac_rfl)
  rw [sumI_congr e1, sumI_swap]
  have e2 : ∀ i : Fin 7, sumI (fun w => g i o * (g i w * G w o')) = 12 * (g i o * g i o') := by
    intro i
    rw [sumI_mul_left]
    have e3 : sumI (fun w => g i w * G w o') = 12 * g i o' := by
      rw [← G_on_g i o']
      exact sumI_congr (fun w => by
        rw [Int.mul_comm]; exact congrArg (fun x => x * g i w) (Gm_symm w o'))
    rw [e3]
    ac_rfl
  rw [sumI_congr e2, sumI_mul_left]
  rfl

section odd
variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int} (h : QuotientSystem Q S)
include h

theorem S_symm : Symm S := fun o o' => sys_Ssym h o o'

theorem p_SG (o o' : Fin 42) : sumI (fun w => S o w * Gm w o') = 0 := SG_zero h o o'

theorem p_GS (o o' : Fin 42) : sumI (fun w => Gm o w * S w o') = 0 := by
  rw [sumI_congr (fun w => by rw [Gm_symm o w, S_symm h w o', Int.mul_comm])]
  exact SG_zero h o' o

theorem p_SS (o o' : Fin 42) : sumI (fun w => S o w * S w o') =
    12 * dl o o' + ((-1) * Gm o o' + ((-1) * S o o' + 0)) := by
  have hs := system_S h o o'
  show _ = 12 * (if o = o' then 1 else 0) + ((-1) * G o o' + ((-1) * S o o' + 0))
  if hoo : o = o' then
    rw [if_pos hoo] at hs ⊢
    omega
  else
    rw [if_neg hoo] at hs ⊢
    omega

end odd

/-! ### Bases, product tables, identities -/

def XQ (Q : Fin 42 → Fin 42 → Nat) (t : Fin 4) : Mat 42 :=
  match t.val with
  | 0 => dl
  | 1 => Jm
  | 2 => Mi
  | _ => Qi Q

def XS (S : Fin 42 → Fin 42 → Int) (t : Fin 3) : Mat 42 :=
  match t.val with
  | 0 => dl
  | 1 => Gm
  | _ => S

/-- Product table of `δ, J, Mq, Q`: row `s`, column `t`, coefficient list over the basis. -/
def γQtab : List (List (List Int)) :=
  [[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
   [[0, 1, 0, 0], [0, 42, 0, 0], [0, 24, 0, 0], [0, 12, 0, 0]],
   [[0, 0, 1, 0], [0, 24, 0, 0], [0, 8, 10, 0], [0, 8, -2, 0]],
   [[0, 0, 0, 1], [0, 12, 0, 0], [0, 8, -2, 0], [12, 4, -1, -1]]]
def γQ (s t u : Fin 4) : Int := ((γQtab.getD s.val []).getD t.val []).getD u.val 0

/-- Product table of `δ, G, S`. -/
def γStab : List (List (List Int)) :=
  [[[1, 0, 0], [0, 1, 0], [0, 0, 1]],
   [[0, 1, 0], [0, 12, 0], [0, 0, 0]],
   [[0, 0, 1], [0, 0, 0], [12, -1, -1]]]
def γS (s t u : Fin 3) : Int := ((γStab.getD s.val []).getD t.val []).getD u.val 0

theorem htabQ {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int} (h : QuotientSystem Q S)
    (s t : Fin 4) (o o' : Fin 42) :
    sumI (fun w => XQ Q s o w * XQ Q t w o') = sumI (fun u => γQ s t u * XQ Q u o o') := by
  rw [sum4]
  rcases fin4 s with rfl | rfl | rfl | rfl <;> rcases fin4 t with rfl | rfl | rfl | rfl
  · show sumI (fun w => dl o w * dl w o') = _; rw [dl_mul]; show _ = 1 * dl o o' + (0 * Jm o o' + (0 * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => dl o w * Jm w o') = _; rw [dl_mul]; show _ = 0 * dl o o' + (1 * Jm o o' + (0 * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => dl o w * Mi w o') = _; rw [dl_mul]; show _ = 0 * dl o o' + (0 * Jm o o' + (1 * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => dl o w * Qi Q w o') = _; rw [dl_mul]; show _ = 0 * dl o o' + (0 * Jm o o' + (0 * Mi o o' + (1 * Qi Q o o' + 0))); omega
  · show sumI (fun w => Jm o w * dl w o') = _; rw [mul_dl]; show _ = 0 * dl o o' + (1 * Jm o o' + (0 * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => Jm o w * Jm w o') = _; rw [p_JJ]; show _ = 0 * dl o o' + (42 * Jm o o' + (0 * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => Jm o w * Mi w o') = _; rw [p_JM]; show _ = 0 * dl o o' + (24 * Jm o o' + (0 * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => Jm o w * Qi Q w o') = _; rw [p_JQ h]; show _ = 0 * dl o o' + (12 * Jm o o' + (0 * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => Mi o w * dl w o') = _; rw [mul_dl]; show _ = 0 * dl o o' + (0 * Jm o o' + (1 * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => Mi o w * Jm w o') = _; rw [p_MJ]; show _ = 0 * dl o o' + (24 * Jm o o' + (0 * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => Mi o w * Mi w o') = _; rw [p_MM]; show _ = 0 * dl o o' + (8 * Jm o o' + (10 * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => Mi o w * Qi Q w o') = _; rw [p_MQ h]; show _ = 0 * dl o o' + (8 * Jm o o' + ((-2) * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => Qi Q o w * dl w o') = _; rw [mul_dl]; show _ = 0 * dl o o' + (0 * Jm o o' + (0 * Mi o o' + (1 * Qi Q o o' + 0))); omega
  · show sumI (fun w => Qi Q o w * Jm w o') = _; rw [p_QJ h]; show _ = 0 * dl o o' + (12 * Jm o o' + (0 * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => Qi Q o w * Mi w o') = _; rw [p_QM h]; show _ = 0 * dl o o' + (8 * Jm o o' + ((-2) * Mi o o' + (0 * Qi Q o o' + 0))); omega
  · show sumI (fun w => Qi Q o w * Qi Q w o') = _; rw [p_QQ h]; rfl

theorem htabS {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int} (h : QuotientSystem Q S)
    (s t : Fin 3) (o o' : Fin 42) :
    sumI (fun w => XS S s o w * XS S t w o') = sumI (fun u => γS s t u * XS S u o o') := by
  rw [sum3]
  rcases fin3 s with rfl | rfl | rfl <;> rcases fin3 t with rfl | rfl | rfl
  · show sumI (fun w => dl o w * dl w o') = _; rw [dl_mul]; show _ = 1 * dl o o' + (0 * Gm o o' + (0 * S o o' + 0)); omega
  · show sumI (fun w => dl o w * Gm w o') = _; rw [dl_mul]; show _ = 0 * dl o o' + (1 * Gm o o' + (0 * S o o' + 0)); omega
  · show sumI (fun w => dl o w * S w o') = _; rw [dl_mul]; show _ = 0 * dl o o' + (0 * Gm o o' + (1 * S o o' + 0)); omega
  · show sumI (fun w => Gm o w * dl w o') = _; rw [mul_dl]; show _ = 0 * dl o o' + (1 * Gm o o' + (0 * S o o' + 0)); omega
  · show sumI (fun w => Gm o w * Gm w o') = _; rw [p_GG]; show _ = 0 * dl o o' + (12 * Gm o o' + (0 * S o o' + 0)); omega
  · show sumI (fun w => Gm o w * S w o') = _; rw [p_GS h]; show _ = 0 * dl o o' + (0 * Gm o o' + (0 * S o o' + 0)); omega
  · show sumI (fun w => S o w * dl w o') = _; rw [mul_dl]; show _ = 0 * dl o o' + (0 * Gm o o' + (1 * S o o' + 0)); omega
  · show sumI (fun w => S o w * Gm w o') = _; rw [p_SG h]; show _ = 0 * dl o o' + (0 * Gm o o' + (0 * S o o' + 0)); omega
  · show sumI (fun w => S o w * S w o') = _; rw [p_SS h]; rfl

def αsS : Fin 3 → Int := fun t => [12, -1, -4].getD t.val 0
def αrS : Fin 3 → Int := fun t => [12, -1, 3].getD t.val 0
def αsQ : Fin 4 → Int := fun t => [6, 1, -1, -2].getD t.val 0
def αrQ : Fin 4 → Int := fun t => [60, -4, -3, 15].getD t.val 0

/-- `M_sS = 12 I - G - 4 S`, `M_rS = 12 I - G + 3 S`, `M_sQ = 6 I + J - Mq - 2 Q`,
    `M_rQ = 60 I - 4 J - 3 Mq + 15 Q`. -/
def MsS (S : Fin 42 → Fin 42 → Int) : Mat 42 := lc αsS (XS S)
def MrS (S : Fin 42 → Fin 42 → Int) : Mat 42 := lc αrS (XS S)
def MsQ (Q : Fin 42 → Fin 42 → Nat) : Mat 42 := lc αsQ (XQ Q)
def MrQ (Q : Fin 42 → Fin 42 → Nat) : Mat 42 := lc αrQ (XQ Q)

theorem coef_sS : ∀ u, sumI (fun s => sumI (fun t => αsS s * αsS t * γS s t u)) = 28 * αsS u := by
  decide
theorem coef_rS : ∀ u, sumI (fun s => sumI (fun t => αrS s * αrS t * γS s t u)) = 21 * αrS u := by
  decide
theorem coef_sQ : ∀ u, sumI (fun s => sumI (fun t => αsQ s * αsQ t * γQ s t u)) = 14 * αsQ u := by
  decide
theorem coef_rQ : ∀ u, sumI (fun s => sumI (fun t => αrQ s * αrQ t * γQ s t u)) =
    105 * αrQ u := by
  decide

section ids
variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int} (h : QuotientSystem Q S)
include h

/-- `M_sS² = 28 M_sS`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem idem_sS : Idem (MsS S) 28 := lc_idem _ _ _ _ (htabS h) coef_sS
/-- `M_rS² = 21 M_rS`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem idem_rS : Idem (MrS S) 21 := lc_idem _ _ _ _ (htabS h) coef_rS
/-- `M_sQ² = 14 M_sQ`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem idem_sQ : Idem (MsQ Q) 14 := lc_idem _ _ _ _ (htabQ h) coef_sQ
/-- `M_rQ² = 105 M_rQ`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem idem_rQ : Idem (MrQ Q) 105 := lc_idem _ _ _ _ (htabQ h) coef_rQ

theorem XS_symm (t : Fin 3) : Symm (XS S t) := by
  rcases fin3 t with rfl | rfl | rfl
  · exact dl_symm
  · exact Gm_symm
  · exact S_symm h

theorem XQ_symm (t : Fin 4) : Symm (XQ Q t) := by
  rcases fin4 t with rfl | rfl | rfl | rfl
  · exact dl_symm
  · exact fun _ _ => rfl
  · exact Mi_symm
  · exact Qi_symm h

theorem symm_sS : Symm (MsS S) := lc_symm _ _ (XS_symm h)
theorem symm_rS : Symm (MrS S) := lc_symm _ _ (XS_symm h)
theorem symm_sQ : Symm (MsQ Q) := lc_symm _ _ (XQ_symm h)
theorem symm_rQ : Symm (MrQ Q) := lc_symm _ _ (XQ_symm h)

omit h in
theorem tr_dl : sumI (fun o => dl o o) = 42 := by
  rw [sumI_congr (fun o => show dl o o = 1 from if_pos rfl), sumI_const]; rfl
omit h in
theorem tr_Jm : sumI (fun o => Jm o o) = 42 := by
  show sumI (fun _ : Fin 42 => (1 : Int)) = 42
  rw [sumI_const]; rfl
omit h in
theorem tr_Mi : sumI (fun o => Mi o o) = 84 := by
  rw [sumI_congr (fun o => show Mi o o = 2 by unfold Mi; rw [Mq_diag]; rfl), sumI_const]; rfl
theorem tr_Qi : sumI (fun o => Qi Q o o) = 0 := by
  rw [sumI_congr (fun o => show Qi Q o o = 0 by unfold Qi; rw [sys_Qdiag h o]; rfl), sumI_zero]

/-- `tr M_sS = 420 = 28 · 15`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem tr_sS : sumI (fun o => MsS S o o) = 28 * ((15 : Nat) : Int) := by
  unfold MsS
  rw [lc_trace, sum3]
  show 12 * sumI (fun o => dl o o) + (-1 * sumI (fun o => G o o) +
    (-4 * sumI (fun o => S o o) + 0)) = _
  rw [tr_dl, trace_G, trace_S h]; rfl
/-- `tr M_rS = 420 = 21 · 20`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem tr_rS : sumI (fun o => MrS S o o) = 21 * ((20 : Nat) : Int) := by
  unfold MrS
  rw [lc_trace, sum3]
  show 12 * sumI (fun o => dl o o) + (-1 * sumI (fun o => G o o) +
    (3 * sumI (fun o => S o o) + 0)) = _
  rw [tr_dl, trace_G, trace_S h]; rfl
/-- `tr M_sQ = 210 = 14 · 15`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem tr_sQ : sumI (fun o => MsQ Q o o) = 14 * ((15 : Nat) : Int) := by
  unfold MsQ
  rw [lc_trace, sum4]
  show 6 * sumI (fun o => dl o o) + (1 * sumI (fun o => Jm o o) +
    (-1 * sumI (fun o => Mi o o) + (-2 * sumI (fun o => Qi Q o o) + 0))) = _
  rw [tr_dl, tr_Jm, tr_Mi, tr_Qi h]; rfl
/-- `tr M_rQ = 2100 = 105 · 20`. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem tr_rQ : sumI (fun o => MrQ Q o o) = 105 * ((20 : Nat) : Int) := by
  unfold MrQ
  rw [lc_trace, sum4]
  show 60 * sumI (fun o => dl o o) + (-4 * sumI (fun o => Jm o o) +
    (-3 * sumI (fun o => Mi o o) + (15 * sumI (fun o => Qi Q o o) + 0))) = _
  rw [tr_dl, tr_Jm, tr_Mi, tr_Qi h]; rfl

/-! ### The certificate interface for a quotient system -/

/-- A PSD certificate on `M_sS` refutes the system. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem no_sys_of_psd_sS {m : Nat} (I : Fin m → Fin 42) (v : Fin m → Int)
    (hneg : quad (MsS S) I v < 0) : False :=
  psd_contra (symm_sS h) (idem_sS h) (by decide) I v hneg
/-- A PSD certificate on `M_rS` refutes the system. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem no_sys_of_psd_rS {m : Nat} (I : Fin m → Fin 42) (v : Fin m → Int)
    (hneg : quad (MrS S) I v < 0) : False :=
  psd_contra (symm_rS h) (idem_rS h) (by decide) I v hneg
/-- A PSD certificate on `M_sQ` refutes the system. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem no_sys_of_psd_sQ {m : Nat} (I : Fin m → Fin 42) (v : Fin m → Int)
    (hneg : quad (MsQ Q) I v < 0) : False :=
  psd_contra (symm_sQ h) (idem_sQ h) (by decide) I v hneg
/-- A PSD certificate on `M_rQ` refutes the system. PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem no_sys_of_psd_rQ {m : Nat} (I : Fin m → Fin 42) (v : Fin m → Int)
    (hneg : quad (MrQ Q) I v < 0) : False :=
  psd_contra (symm_rQ h) (idem_rQ h) (by decide) I v hneg

/-- A rank-16 certificate on `M_sS` (`rank ≤ 15`) refutes the system.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem no_sys_of_rank_sS (I : Fin 16 → Fin 42) (W : Mat 16) (D : Int) (hD : 0 < D)
    (hWs : Symm W)
    (hW : ∀ a b, sumI (fun k => MsS S (I a) (I k) * W k b) = if a = b then D else 0) : False :=
  rank_contra (MsS S) I W 15 (symm_sS h) (idem_sS h) (by decide) (tr_sS h) rfl hWs hD hW
/-- A rank-16 certificate on `M_sQ` (`rank ≤ 15`) refutes the system.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem no_sys_of_rank_sQ (I : Fin 16 → Fin 42) (W : Mat 16) (D : Int) (hD : 0 < D)
    (hWs : Symm W)
    (hW : ∀ a b, sumI (fun k => MsQ Q (I a) (I k) * W k b) = if a = b then D else 0) : False :=
  rank_contra (MsQ Q) I W 15 (symm_sQ h) (idem_sQ h) (by decide) (tr_sQ h) rfl hWs hD hW
/-- A rank-21 certificate on `M_rS` (`rank ≤ 20`) refutes the system.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem no_sys_of_rank_rS (I : Fin 21 → Fin 42) (W : Mat 21) (D : Int) (hD : 0 < D)
    (hWs : Symm W)
    (hW : ∀ a b, sumI (fun k => MrS S (I a) (I k) * W k b) = if a = b then D else 0) : False :=
  rank_contra (MrS S) I W 20 (symm_rS h) (idem_rS h) (by decide) (tr_rS h) rfl hWs hD hW
/-- A rank-21 certificate on `M_rQ` (`rank ≤ 20`) refutes the system.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem no_sys_of_rank_rQ (I : Fin 21 → Fin 42) (W : Mat 21) (D : Int) (hD : 0 < D)
    (hWs : Symm W)
    (hW : ∀ a b, sumI (fun k => MrQ Q (I a) (I k) * W k b) = if a = b then D else 0) : False :=
  rank_contra (MrQ Q) I W 20 (symm_rQ h) (idem_rQ h) (by decide) (tr_rQ h) rfl hWs hD hW

end ids

end Z2CD08
end Matrix99

open Matrix99.Z2CD08 in
#print axioms quad_mul
open Matrix99.Z2CD08 in
#print axioms quad_nonneg
open Matrix99.Z2CD08 in
#print axioms psd_contra
open Matrix99.Z2CD08 in
#print axioms rank_contra
open Matrix99.Z2CD08 in
#print axioms lc_idem
open Matrix99.Z2CD08 in
#print axioms lc_trace
open Matrix99.Z2CD08 in
#print axioms idem_sS
open Matrix99.Z2CD08 in
#print axioms idem_rS
open Matrix99.Z2CD08 in
#print axioms idem_sQ
open Matrix99.Z2CD08 in
#print axioms idem_rQ
open Matrix99.Z2CD08 in
#print axioms tr_sS
open Matrix99.Z2CD08 in
#print axioms tr_rS
open Matrix99.Z2CD08 in
#print axioms tr_sQ
open Matrix99.Z2CD08 in
#print axioms tr_rQ
open Matrix99.Z2CD08 in
#print axioms no_sys_of_psd_sS
open Matrix99.Z2CD08 in
#print axioms no_sys_of_psd_rS
open Matrix99.Z2CD08 in
#print axioms no_sys_of_psd_sQ
open Matrix99.Z2CD08 in
#print axioms no_sys_of_psd_rQ
open Matrix99.Z2CD08 in
#print axioms no_sys_of_rank_sS
open Matrix99.Z2CD08 in
#print axioms no_sys_of_rank_sQ
open Matrix99.Z2CD08 in
#print axioms no_sys_of_rank_rS
open Matrix99.Z2CD08 in
#print axioms no_sys_of_rank_rQ
