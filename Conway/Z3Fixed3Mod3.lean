/-
  Conway/Z3Fixed3Mod3.lean

  For an order-3 automorphism g with exactly three fixed points of a Conway
  adjacency matrix A, the induced 35 x 35 orbit matrix has trace 4.  This
  removes the branch tr B = 18 of `Z3Fixed3Trace.trace_cases'`.

  Let α₁ = Σ_x A x (g x) and K = Σ_x A x (g x) * [x < g x ∧ x < g² x]
  (the number of orbits {x, g x, g² x} that are triangles).

  * `alpha_eq`: α₁ = 3 K (`PrimeOrbits.orbit_count` for g).
  * `trace_alpha`: 3 tr B = 2 α₁ (the diagonal entry of a non-fixed orbit is 2
    or 0 according to x ~ g x).
  * `oriented_count`: 462 = 2 + 2 K + 3 S for some S.  The 462 objects are
    the oriented triangles (x, y, z) with x minimal (231 triangles, two
    orientations each).  The map t ↦ (rotation of (g x, g y, g z) with minimal
    first entry) has order 3 on them; its fixed points are the two
    orientations of the fixed triangle and of each triangle orbit.  Triples
    are encoded in `Fin 970299` to apply `PrimeOrbits.orbit_count`.
  * `induced_trace_four`: with tr B ∈ {4, 18} (`trace_cases'`) this forces
    K = 2 and tr B = 4.
  * `conway_no_z3_fixed3_of_cnf4`: hence `¬ Satisfiable (cnfFixed3 4).2`
    alone excludes order-3 automorphisms with three fixed points.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.Order3Fixed
import Conway.Z3Fixed3CNF
import Conway.Z3FpfTraceDichotomy

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_eq_single zero_fun_sumFin)

namespace Z3Fixed3Mod3
open PrimeOrbits

/-! ## Generic helpers -/

abbrev below2 := Z3FpfGroupRing.below2

theorem below2_cases (a b c : Nat) : below2 a b c = 0 ∨ below2 a b c = 1 := by
  show Z3FpfGroupRing.below2 a b c = 0 ∨ Z3FpfGroupRing.below2 a b c = 1
  unfold Z3FpfGroupRing.below2
  if h1 : a < b then
    rw [if_pos h1]
    if h2 : a < c then
      rw [if_pos h2]; exact Or.inr rfl
    else
      rw [if_neg h2]; exact Or.inl rfl
  else
    rw [if_neg h1]; exact Or.inl rfl

theorem below2_lt {a b c : Nat} (h : below2 a b c = 1) : a < b ∧ a < c := by
  change Z3FpfGroupRing.below2 a b c = 1 at h
  unfold Z3FpfGroupRing.below2 at h
  if h1 : a < b then
    if h2 : a < c then
      exact ⟨h1, h2⟩
    else
      rw [if_pos h1, if_neg h2] at h; exact absurd h (by decide)
  else
    rw [if_neg h1] at h; exact absurd h (by decide)

theorem below2_of {a b c : Nat} (h1 : a < b) (h2 : a < c) : below2 a b c = 1 := by
  show Z3FpfGroupRing.below2 a b c = 1
  unfold Z3FpfGroupRing.below2
  rw [if_pos h1, if_pos h2]

theorem below2_zero {a b c : Nat} (h : ¬ (a < b ∧ a < c)) : below2 a b c = 0 := by
  rcases below2_cases a b c with h0 | h1
  · exact h0
  · exact absurd (below2_lt h1) h

theorem below2_swap (a b c : Nat) : below2 a c b = below2 a b c := by
  if h : a < b ∧ a < c then
    rw [below2_of h.1 h.2, below2_of h.2 h.1]
  else
    rw [below2_zero h, below2_zero (fun h' => h ⟨h'.2, h'.1⟩)]

theorem mul_eq_one_right {m n : Nat} (hn : n ≤ 1) (h : m * n = 1) : m = 1 ∧ n = 1 := by
  rcases (by omega : n = 0 ∨ n = 1) with h0 | h1
  · rw [h0, Nat.mul_zero] at h; exact absurd h (by decide)
  · rw [h1, Nat.mul_one] at h; exact ⟨h, h1⟩

theorem sum_ite_out {n : Nat} (P : Prop) [Decidable P] (F : Fin n → Nat) :
    sumFin (fun j => if P then F j else 0) = if P then sumFin F else 0 := by
  if h : P then
    rw [if_pos h]; exact sumFin_congr (fun j => if_pos h)
  else
    rw [if_neg h]; exact zero_fun_sumFin (fun j => if_neg h)

/-- Σ_j [j = c] * H j = H c. -/
theorem ind_sum {n : Nat} (c : Fin n) (H : Fin n → Nat) :
    sumFin (fun j => (if j = c then 1 else 0) * H j) = H c := by
  have e : ∀ j, (if j = c then 1 else 0) * H j = if j = c then H j else 0 := by
    intro j
    if h : j = c then rw [if_pos h, if_pos h, Nat.one_mul]
    else rw [if_neg h, if_neg h, Nat.zero_mul]
  rw [sumFin_congr e]
  exact sumFin_eq_single c H

theorem ind_mul {P Q : Prop} [Decidable P] [Decidable Q] :
    (if P then 1 else 0) * (if Q then 1 else 0) = (if P ∧ Q then (1 : Nat) else 0) := by
  if hp : P then
    if hq : Q then rw [if_pos hp, if_pos hq, if_pos ⟨hp, hq⟩]
    else rw [if_pos hp, if_neg hq, if_neg (fun h : P ∧ Q => hq h.2)]
  else
    rw [if_neg hp, if_neg (fun h : P ∧ Q => hp h.1), Nat.zero_mul]

theorem ind_or3 {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (hpq : ¬ (P ∧ Q)) (hpr : ¬ (P ∧ R)) (hqr : ¬ (Q ∧ R)) :
    (if P ∨ Q ∨ R then (1 : Nat) else 0) =
      (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) := by
  if hp : P then
    rw [if_pos (Or.inl hp), if_pos hp, if_neg (fun hq : Q => hpq ⟨hp, hq⟩),
      if_neg (fun hr : R => hpr ⟨hp, hr⟩)]
  else if hq : Q then
    rw [if_pos (Or.inr (Or.inl hq)), if_neg hp, if_pos hq, if_neg (fun hr : R => hqr ⟨hq, hr⟩)]
  else if hr : R then
    rw [if_pos (Or.inr (Or.inr hr)), if_neg hp, if_neg hq, if_pos hr]
  else
    rw [if_neg (fun h : P ∨ Q ∨ R => h.elim hp (fun h' => h'.elim hq hr)), if_neg hp, if_neg hq,
      if_neg hr]

/-! ## Triple sums and the encoding `Fin 99 ^ 3 → Fin 970299` -/

abbrev T3 := Fin 99 × Fin 99 × Fin 99

def tsum3 (H : Fin 99 → Fin 99 → Fin 99 → Nat) : Nat :=
  sumFin fun x => sumFin fun y => sumFin fun z => H x y z

theorem tsum3_congr {H K : Fin 99 → Fin 99 → Fin 99 → Nat} (h : ∀ x y z, H x y z = K x y z) :
    tsum3 H = tsum3 K :=
  sumFin_congr fun x => sumFin_congr fun y => sumFin_congr fun z => h x y z

theorem tsum3_add (H K : Fin 99 → Fin 99 → Fin 99 → Nat) :
    tsum3 (fun x y z => H x y z + K x y z) = tsum3 H + tsum3 K := by
  unfold tsum3
  rw [← sumFin_add]
  apply sumFin_congr; intro x
  rw [← sumFin_add]
  apply sumFin_congr; intro y
  rw [← sumFin_add]

/-- Rotating the arguments does not change a triple sum. -/
theorem tsum3_rot (H : Fin 99 → Fin 99 → Fin 99 → Nat) :
    tsum3 (fun x y z => H y z x) = tsum3 H := by
  unfold tsum3
  calc (sumFin fun x : Fin 99 => sumFin fun y : Fin 99 => sumFin fun z : Fin 99 => H y z x)
      = sumFin fun y : Fin 99 => sumFin fun x : Fin 99 => sumFin fun z : Fin 99 => H y z x :=
        sumFin_swap (fun x y => sumFin fun z : Fin 99 => H y z x)
    _ = sumFin fun y : Fin 99 => sumFin fun z : Fin 99 => sumFin fun x : Fin 99 => H y z x :=
        sumFin_congr fun y => sumFin_swap (fun x z => H y z x)

def enc (x y z : Fin 99) : Fin 970299 :=
  ⟨x.val * 9801 + y.val * 99 + z.val, by
    have := x.isLt; have := y.isLt; have := z.isLt; omega⟩

def d1 (k : Fin 970299) : Fin 99 := ⟨k.val / 9801, by have := k.isLt; omega⟩
def d2 (k : Fin 970299) : Fin 99 := ⟨k.val / 99 % 99, by omega⟩
def d3 (k : Fin 970299) : Fin 99 := ⟨k.val % 99, by omega⟩

theorem d1_enc (x y z : Fin 99) : d1 (enc x y z) = x := by
  apply Fin.ext
  show (x.val * 9801 + y.val * 99 + z.val) / 9801 = x.val
  have := y.isLt; have := z.isLt
  omega

theorem d2_enc (x y z : Fin 99) : d2 (enc x y z) = y := by
  apply Fin.ext
  show (x.val * 9801 + y.val * 99 + z.val) / 99 % 99 = y.val
  have := y.isLt; have := z.isLt
  omega

theorem d3_enc (x y z : Fin 99) : d3 (enc x y z) = z := by
  apply Fin.ext
  show (x.val * 9801 + y.val * 99 + z.val) % 99 = z.val
  have := z.isLt
  omega

theorem enc_d (k : Fin 970299) : enc (d1 k) (d2 k) (d3 k) = k := by
  apply Fin.ext
  show k.val / 9801 * 9801 + k.val / 99 % 99 * 99 + k.val % 99 = k.val
  have := k.isLt
  omega

/-- A sum over `Fin 970299` is the triple sum over the digits. -/
theorem sum_enc (G : Fin 970299 → Nat) :
    sumFin G = tsum3 (fun x y z => G (enc x y z)) := by
  have hpt : ∀ k, G k = sumFin fun x : Fin 99 => sumFin fun y : Fin 99 =>
      sumFin fun z : Fin 99 => if k = enc x y z then G k else 0 := by
    intro k
    have hz : ∀ x y : Fin 99, sumFin (fun z : Fin 99 => if k = enc x y z then G k else 0) =
        if x = d1 k then (if y = d2 k then G k else 0) else 0 := by
      intro x y
      if hx : x = d1 k then
        if hy : y = d2 k then
          rw [if_pos hx, if_pos hy]
          have e : ∀ z : Fin 99, (if k = enc x y z then G k else 0) =
              if z = d3 k then G k else 0 := by
            intro z
            if hz : z = d3 k then
              rw [if_pos hz, if_pos (by rw [hx, hy, hz, enc_d])]
            else
              rw [if_neg hz, if_neg (fun h => hz (by rw [h, d3_enc]))]
          rw [sumFin_congr e]
          exact sumFin_eq_single (d3 k) (fun _ => G k)
        else
          rw [if_pos hx, if_neg hy]
          apply zero_fun_sumFin; intro z
          exact if_neg (fun h => hy (by rw [h, d2_enc]))
      else
        rw [if_neg hx]
        apply zero_fun_sumFin; intro z
        exact if_neg (fun h => hx (by rw [h, d1_enc]))
    have hy : ∀ x : Fin 99, sumFin (fun y : Fin 99 =>
        if x = d1 k then (if y = d2 k then G k else 0) else 0) =
        if x = d1 k then G k else 0 := by
      intro x
      if hx : x = d1 k then
        rw [if_pos hx]
        have e : ∀ y : Fin 99, (if x = d1 k then (if y = d2 k then G k else 0) else 0) =
            if y = d2 k then G k else 0 := fun y => if_pos hx
        rw [sumFin_congr e]
        exact sumFin_eq_single (d2 k) (fun _ => G k)
      else
        rw [if_neg hx]
        apply zero_fun_sumFin; intro y; exact if_neg hx
    rw [sumFin_congr (fun x => sumFin_congr (fun y => hz x y)), sumFin_congr hy]
    exact (sumFin_eq_single (d1 k) (fun _ => G k)).symm
  rw [sumFin_congr hpt]
  unfold tsum3
  rw [sumFin_swap_rect]
  apply sumFin_congr; intro x
  rw [sumFin_swap_rect]
  apply sumFin_congr; intro y
  rw [sumFin_swap_rect]
  apply sumFin_congr; intro z
  exact sumFin_eq_single (enc x y z) G

def dec (k : Fin 970299) : T3 := (d1 k, d2 k, d3 k)

def encT (t : T3) : Fin 970299 := enc t.1 t.2.1 t.2.2

theorem dec_encT (t : T3) : dec (encT t) = t := by
  show (d1 (enc t.1 t.2.1 t.2.2), d2 (enc t.1 t.2.1 t.2.2), d3 (enc t.1 t.2.1 t.2.2)) = t
  rw [d1_enc, d2_enc, d3_enc]

theorem encT_dec (k : Fin 970299) : encT (dec k) = k := enc_d k

/-! ## Oriented triangles and the canonical rotation -/

def b2 (x y z : Fin 99) : Nat := below2 x.val y.val z.val

/-- Indicator of the oriented triangle (x, y, z) with x minimal. -/
def FwC (A : Matrix99 Nat) (x y z : Fin 99) : Nat := A x y * A y z * A z x * b2 x y z

def Fw (A : Matrix99 Nat) (t : T3) : Nat := FwC A t.1 t.2.1 t.2.2

def bt (t : T3) : Nat := b2 t.1 t.2.1 t.2.2

def rot (t : T3) : T3 := (t.2.1, t.2.2, t.1)

def gm (g : Fin 99 → Fin 99) (t : T3) : T3 := (g t.1, g t.2.1, g t.2.2)

/-- The rotation of `t` whose first entry is minimal. -/
def canon (t : T3) : T3 :=
  if t.1.val < t.2.1.val then
    (if t.1.val < t.2.2.val then t else rot (rot t))
  else
    (if t.2.1.val < t.2.2.val then rot t else rot (rot t))

def Tri (A : Matrix99 Nat) (t : T3) : Prop :=
  A t.1 t.2.1 = 1 ∧ A t.2.1 t.2.2 = 1 ∧ A t.2.2 t.1 = 1

def Dist (t : T3) : Prop :=
  t.1.val ≠ t.2.1.val ∧ t.2.1.val ≠ t.2.2.val ∧ t.2.2.val ≠ t.1.val

theorem Dist_rot {t : T3} (h : Dist t) : Dist (rot t) := ⟨h.2.1, h.2.2, h.1⟩

theorem canon_self {t : T3} (h1 : t.1.val < t.2.1.val) (h2 : t.1.val < t.2.2.val) :
    canon t = t := by
  unfold canon; rw [if_pos h1, if_pos h2]

theorem canon_rot1 {t : T3} (h1 : t.2.1.val < t.2.2.val) (h2 : t.2.1.val < t.1.val) :
    canon t = rot t := by
  unfold canon; rw [if_neg (show ¬ t.1.val < t.2.1.val by omega), if_pos h1]

theorem canon_rot2 {t : T3} (h1 : t.2.2.val < t.1.val) (h2 : t.2.2.val < t.2.1.val) :
    canon t = rot (rot t) := by
  unfold canon
  if h : t.1.val < t.2.1.val then
    rw [if_pos h, if_neg (show ¬ t.1.val < t.2.2.val by omega)]
  else
    rw [if_neg h, if_neg (show ¬ t.2.1.val < t.2.2.val by omega)]

theorem canon_cases {t : T3} (hd : Dist t) :
    (canon t = t ∧ bt t = 1) ∨ (canon t = rot t ∧ bt (rot t) = 1) ∨
      (canon t = rot (rot t) ∧ bt (rot (rot t)) = 1) := by
  obtain ⟨n1, n2, n3⟩ := hd
  if h1 : t.1.val < t.2.1.val then
    if h2 : t.1.val < t.2.2.val then
      exact Or.inl ⟨canon_self h1 h2, below2_of h1 h2⟩
    else
      have e1 : t.2.2.val < t.1.val := by omega
      have e2 : t.2.2.val < t.2.1.val := by omega
      exact Or.inr (Or.inr ⟨canon_rot2 e1 e2, below2_of e1 e2⟩)
  else
    if h3 : t.2.1.val < t.2.2.val then
      have e2 : t.2.1.val < t.1.val := by omega
      exact Or.inr (Or.inl ⟨canon_rot1 h3 e2, below2_of h3 e2⟩)
    else
      have e1 : t.2.2.val < t.1.val := by omega
      have e2 : t.2.2.val < t.2.1.val := by omega
      exact Or.inr (Or.inr ⟨canon_rot2 e1 e2, below2_of e1 e2⟩)

theorem canon_rot {t : T3} (hd : Dist t) : canon (rot t) = canon t := by
  obtain ⟨n1, n2, n3⟩ := hd
  if h1 : t.1.val < t.2.1.val then
    if h2 : t.1.val < t.2.2.val then
      rw [canon_self h1 h2]
      exact canon_rot2 (t := rot t) h1 h2
    else
      have e1 : t.2.2.val < t.1.val := by omega
      have e2 : t.2.2.val < t.2.1.val := by omega
      rw [canon_rot2 e1 e2]
      exact canon_rot1 (t := rot t) e1 e2
  else
    have e0 : t.2.1.val < t.1.val := by omega
    if h3 : t.2.1.val < t.2.2.val then
      rw [canon_rot1 h3 e0]
      exact canon_self (t := rot t) h3 e0
    else
      have e1 : t.2.2.val < t.1.val := by omega
      have e2 : t.2.2.val < t.2.1.val := by omega
      rw [canon_rot2 e1 e2]
      exact canon_rot1 (t := rot t) e1 e2

theorem canon_of_bt {t : T3} (h : bt t = 1) : canon t = t :=
  canon_self (below2_lt h).1 (below2_lt h).2

section graph
variable {A : Matrix99 Nat} {g : Fin 99 → Fin 99}
open Order3Fixed (ne_of_adj isPrime_three orbit3_distinct)

theorem adj_le (hA : ConwayAdj A) (u v : Fin 99) : A u v ≤ 1 := by
  rcases binary_of hA u v with h | h <;> omega

theorem b2_le (x y z : Fin 99) : b2 x y z ≤ 1 := by
  unfold b2
  rcases below2_cases x.val y.val z.val with h | h <;> omega

theorem FwC_le (hA : ConwayAdj A) (x y z : Fin 99) : FwC A x y z ≤ 1 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (adj_le hA x y) (adj_le hA y z))
    (adj_le hA z x)) (b2_le x y z)

theorem FwC_one (hA : ConwayAdj A) {x y z : Fin 99} (h : FwC A x y z = 1) :
    A x y = 1 ∧ A y z = 1 ∧ A z x = 1 ∧ b2 x y z = 1 := by
  unfold FwC at h
  obtain ⟨h', hb⟩ := mul_eq_one_right (b2_le x y z) h
  obtain ⟨h'', hzx⟩ := mul_eq_one_right (adj_le hA z x) h'
  obtain ⟨hxy, hyz⟩ := mul_eq_one_right (adj_le hA y z) h''
  exact ⟨hxy, hyz, hzx, hb⟩

theorem Tri_of_Fw (hA : ConwayAdj A) {t : T3} (h : Fw A t = 1) : Tri A t ∧ bt t = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := FwC_one hA h
  exact ⟨⟨h1, h2, h3⟩, h4⟩

theorem Dist_of_Tri (hA : ConwayAdj A) {t : T3} (h : Tri A t) : Dist t :=
  ⟨fun e => ne_of_adj hA h.1 (Fin.ext e), fun e => ne_of_adj hA h.2.1 (Fin.ext e),
    fun e => ne_of_adj hA h.2.2 (Fin.ext e)⟩

theorem Tri_gm (hpres : ∀ u v, A (g u) (g v) = A u v) {t : T3} (h : Tri A t) :
    Tri A (gm g t) :=
  ⟨(hpres _ _).trans h.1, (hpres _ _).trans h.2.1, (hpres _ _).trans h.2.2⟩

theorem Fw_canon (hA : ConwayAdj A) {u : T3} (hu : Tri A u) : Fw A (canon u) = 1 := by
  obtain ⟨h1, h2, h3⟩ := hu
  rcases canon_cases (Dist_of_Tri hA ⟨h1, h2, h3⟩) with ⟨hc, hb⟩ | ⟨hc, hb⟩ | ⟨hc, hb⟩
  · rw [hc]
    show A u.1 u.2.1 * A u.2.1 u.2.2 * A u.2.2 u.1 * bt u = 1
    rw [h1, h2, h3, hb]
  · rw [hc]
    show A u.2.1 u.2.2 * A u.2.2 u.1 * A u.1 u.2.1 * bt (rot u) = 1
    rw [h1, h2, h3, hb]
  · rw [hc]
    show A u.2.2 u.1 * A u.1 u.2.1 * A u.2.1 u.2.2 * bt (rot (rot u)) = 1
    rw [h1, h2, h3, hb]

theorem canon_gm_canon (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    {u : T3} (hu : Tri A u) : canon (gm g (canon u)) = canon (gm g u) := by
  have hdg := Dist_of_Tri hA (Tri_gm hpres hu)
  rcases canon_cases (Dist_of_Tri hA hu) with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
  · rw [hc]
  · rw [hc]
    show canon (rot (gm g u)) = canon (gm g u)
    exact canon_rot hdg
  · rw [hc]
    show canon (rot (rot (gm g u))) = canon (gm g u)
    rw [canon_rot (Dist_rot hdg), canon_rot hdg]

/-- The order-3 map on oriented triangles with minimal first vertex. -/
def s3 (A : Matrix99 Nat) (g : Fin 99 → Fin 99) (t : T3) : T3 :=
  if Fw A t = 1 then canon (gm g t) else t

theorem gm3 (h3 : g^[3] = id) (t : T3) : gm g (gm g (gm g t)) = t := by
  have e3 : ∀ a, g (g (g a)) = a := fun a => congrFun h3 a
  show (g (g (g t.1)), g (g (g t.2.1)), g (g (g t.2.2))) = t
  rw [e3, e3, e3]

theorem Fw_s3 (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v) (t : T3) :
    Fw A (s3 A g t) = Fw A t := by
  unfold s3
  if h : Fw A t = 1 then
    rw [if_pos h, h]
    exact Fw_canon hA (Tri_gm hpres (Tri_of_Fw hA h).1)
  else
    rw [if_neg h]

theorem s3_cube (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) (t : T3) : s3 A g (s3 A g (s3 A g t)) = t := by
  if hF : Fw A t = 1 then
    obtain ⟨hT, hb⟩ := Tri_of_Fw hA hF
    have hT1 : Tri A (gm g t) := Tri_gm hpres hT
    have hT2 : Tri A (gm g (gm g t)) := Tri_gm hpres hT1
    have e1 : s3 A g t = canon (gm g t) := by unfold s3; rw [if_pos hF]
    have e2 : s3 A g (canon (gm g t)) = canon (gm g (gm g t)) := by
      unfold s3
      rw [if_pos (Fw_canon hA hT1)]
      exact canon_gm_canon hA hpres hT1
    have e3 : s3 A g (canon (gm g (gm g t))) = t := by
      unfold s3
      rw [if_pos (Fw_canon hA hT2), canon_gm_canon hA hpres hT2, gm3 h3]
      exact canon_of_bt hb
    rw [e1, e2, e3]
  else
    have e : s3 A g t = t := by unfold s3; rw [if_neg hF]
    rw [e, e, e]

/-- `s3` transported to `Fin 970299`. -/
def sN (A : Matrix99 Nat) (g : Fin 99 → Fin 99) (k : Fin 970299) : Fin 970299 :=
  encT (s3 A g (dec k))

def fN (A : Matrix99 Nat) (k : Fin 970299) : Nat := Fw A (dec k)

theorem sN_cube (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) : (sN A g)^[3] = id := by
  funext k
  show sN A g (sN A g (sN A g k)) = k
  unfold sN
  rw [dec_encT, dec_encT, s3_cube hA hpres h3, encT_dec]

theorem fN_sN (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v) (k : Fin 970299) :
    fN A (sN A g k) = fN A k := by
  unfold fN sN
  rw [dec_encT]
  exact Fw_s3 hA hpres _

/-! ## Counting: 462 oriented triangles -/

theorem rot_mul (a b c : Nat) : b * c * a = a * b * c := by
  rw [Nat.mul_comm (b * c) a, Nat.mul_assoc]

theorem rot_mul2 (a b c : Nat) : c * a * b = a * b * c :=
  (rot_mul b c a).trans (rot_mul a b c)

theorem tri_count (hA : ConwayAdj A) :
    tsum3 (fun x y z => A x y * A y z * A z x) = 1386 := by
  have hin : ∀ x y, sumFin (fun z => A x y * A y z * A z x) = A x y := by
    intro x y
    have e : ∀ z, A x y * A y z * A z x = A x y * (A y z * A z x) :=
      fun z => Nat.mul_assoc _ _ _
    rw [sumFin_congr e, sumFin_mul_left]
    rcases binary_of hA x y with h | h
    · rw [h, Nat.zero_mul]
    · rw [h, Nat.one_mul]
      exact common_sum_adj hA (by rw [hA.2.1 y x]; exact h)
  unfold tsum3
  rw [sumFin_congr (fun x => sumFin_congr (fun y => hin x y))]
  rw [sumFin_congr (fun x => conway_row_sum A hA x), sumFin_const]

theorem oriented_total (hA : ConwayAdj A) : tsum3 (FwC A) = 462 := by
  have hpt : ∀ x y z, A x y * A y z * A z x =
      FwC A x y z + FwC A y z x + FwC A z x y := by
    intro x y z
    unfold FwC
    rw [rot_mul (A x y) (A y z) (A z x), rot_mul2 (A x y) (A y z) (A z x),
      ← Nat.mul_add, ← Nat.mul_add]
    rcases binary_of hA x y with h1 | h1
    · rw [h1, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    rcases binary_of hA y z with h2 | h2
    · rw [h2, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul]
    rcases binary_of hA z x with h3 | h3
    · rw [h3, Nat.mul_zero, Nat.zero_mul]
    have n1 : x.val ≠ y.val := fun e => ne_of_adj hA h1 (Fin.ext e)
    have n2 : y.val ≠ z.val := fun e => ne_of_adj hA h2 (Fin.ext e)
    have n3 : z.val ≠ x.val := fun e => ne_of_adj hA h3 (Fin.ext e)
    have hm : b2 x y z + b2 y z x + b2 z x y = 1 :=
      Z3FpfGroupRing.min3_unique x.val y.val z.val n1 n2 n3
    rw [h1, h2, h3, hm]
  have h := tri_count hA
  rw [tsum3_congr hpt, tsum3_add, tsum3_add] at h
  have r1 : tsum3 (fun x y z => FwC A y z x) = tsum3 (FwC A) := tsum3_rot (FwC A)
  have r2 : tsum3 (fun x y z => FwC A z x y) = tsum3 (FwC A) :=
    (tsum3_rot (fun x y z => FwC A y z x)).trans r1
  rw [r1, r2] at h
  omega

theorem sum_fN (hA : ConwayAdj A) : sumFin (fN A) = 462 := by
  rw [sum_enc]
  have e : ∀ x y z, fN A (enc x y z) = FwC A x y z := by
    intro x y z
    show Fw A (dec (encT (x, y, z))) = Fw A (x, y, z)
    rw [dec_encT]
  rw [tsum3_congr e]
  exact oriented_total hA

/-! ## Fixed points of the order-3 map -/

def fx (g : Fin 99 → Fin 99) (v : Fin 99) : Nat := if g v = v then 1 else 0

def Om (A : Matrix99 Nat) (g : Fin 99 → Fin 99) (x y z : Fin 99) : Nat :=
  fx g x * (fx g y * (fx g z * FwC A x y z))

def E1 (A : Matrix99 Nat) (g : Fin 99 → Fin 99) (x y z : Fin 99) : Nat :=
  (if y = g x then 1 else 0) * ((if z = g (g x) then 1 else 0) * FwC A x y z)

def E2 (A : Matrix99 Nat) (g : Fin 99 → Fin 99) (x y z : Fin 99) : Nat :=
  (if y = g (g x) then 1 else 0) * ((if z = g x then 1 else 0) * FwC A x y z)

/-- Number of triangle orbits {x, g x, g² x}, counted at their minimal vertex. -/
def Kc (A : Matrix99 Nat) (g : Fin 99 → Fin 99) : Nat :=
  sumFin (fun x => A x (g x) * b2 x (g x) (g (g x)))

theorem fix_iff (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) {x y z : Fin 99} (hF : FwC A x y z = 1) :
    canon (gm g (x, y, z)) = (x, y, z) ↔
      ((g x = x ∧ g y = y ∧ g z = z) ∨ (y = g x ∧ z = g (g x)) ∨
        (y = g (g x) ∧ z = g x)) := by
  obtain ⟨hxy, hyz, hzx, hb⟩ := FwC_one hA hF
  have hT : Tri A (x, y, z) := ⟨hxy, hyz, hzx⟩
  have hd : Dist (x, y, z) := Dist_of_Tri hA hT
  have hdg := Dist_of_Tri hA (Tri_gm hpres hT)
  have e3 : ∀ a, g (g (g a)) = a := fun a => congrFun h3 a
  have hcan : canon ((x, y, z) : T3) = (x, y, z) := canon_of_bt hb
  constructor
  · intro h
    rcases canon_cases hdg with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
    · rw [hc] at h
      exact Or.inl ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h,
        congrArg (fun p => p.2.2) h⟩
    · rw [hc] at h
      have a2 : g z = y := congrArg (fun p => p.2.1) h
      have a3 : g x = z := congrArg (fun p => p.2.2) h
      refine Or.inr (Or.inr ⟨?_, a3.symm⟩)
      rw [a3, a2]
    · rw [hc] at h
      have a2 : g x = y := congrArg (fun p => p.2.1) h
      have a3 : g y = z := congrArg (fun p => p.2.2) h
      refine Or.inr (Or.inl ⟨a2.symm, ?_⟩)
      rw [a2, a3]
  · intro h
    rcases h with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have e : gm g ((x, y, z) : T3) = (x, y, z) := by
        show (g x, g y, g z) = (x, y, z)
        rw [a1, a2, a3]
      rw [e]; exact hcan
    · have e : gm g ((x, y, z) : T3) = rot (x, y, z) := by
        show (g x, g y, g z) = (y, z, x)
        rw [a1, a2, e3 x]
      rw [e, canon_rot hd]; exact hcan
    · have e : gm g ((x, y, z) : T3) = rot (rot (x, y, z)) := by
        show (g x, g y, g z) = (z, x, y)
        rw [a1, a2, e3 x]
      rw [e, canon_rot (Dist_rot hd), canon_rot hd]; exact hcan

theorem fixed_point_id (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) (x y z : Fin 99) :
    (if s3 A g (x, y, z) = (x, y, z) then FwC A x y z else 0) =
      Om A g x y z + E1 A g x y z + E2 A g x y z := by
  unfold Om E1 E2 fx
  have hc := FwC_le hA x y z
  if hF : FwC A x y z = 1 then
    obtain ⟨hxy, hyz, _, _⟩ := FwC_one hA hF
    have nxy : x ≠ y := ne_of_adj hA hxy
    have e3 : ∀ a, g (g (g a)) = a := fun a => congrFun h3 a
    have hs : s3 A g (x, y, z) = canon (gm g (x, y, z)) := by
      unfold s3; rw [if_pos (show Fw A (x, y, z) = 1 from hF)]
    rw [hs, hF, ite_congr_iff (fix_iff hA hpres h3 hF) 1 0, Nat.mul_one, Nat.mul_one,
      Nat.mul_one, ind_mul (P := g y = y), ind_mul (P := g x = x), ind_mul (P := y = g x),
      ind_mul (P := y = g (g x))]
    apply ind_or3
    · rintro ⟨⟨h1, _, _⟩, h2, _⟩
      exact nxy (by rw [h2, h1])
    · rintro ⟨⟨h1, _, _⟩, h2, _⟩
      exact nxy (by rw [h2, h1, h1])
    · rintro ⟨⟨h1, _⟩, h2, _⟩
      have e : g x = g (g x) := h1.symm.trans h2
      have e' : g (g (g x)) = g (g (g (g x))) := congrArg (fun w => g (g w)) e
      rw [e3 x] at e'
      exact nxy (e'.trans h1.symm)
  else
    have h0 : FwC A x y z = 0 := by omega
    rw [h0]
    simp only [Nat.mul_zero, ite_self, Nat.add_zero]

theorem fsum (hfix : ∀ v, g v = v → v = f1 ∨ v = f2 ∨ v = f3)
    (hf1 : g f1 = f1) (hf2 : g f2 = f2) (hf3 : g f3 = f3)
    (h12 : f1 ≠ f2) (h23 : f2 ≠ f3) (h13 : f1 ≠ f3) (H : Fin 99 → Nat) :
    sumFin (fun v => fx g v * H v) = H f1 + H f2 + H f3 := by
  have hpt : ∀ v, fx g v * H v = (if v = f1 then H v else 0) + (if v = f2 then H v else 0) +
      (if v = f3 then H v else 0) := by
    intro v
    unfold fx
    if hv : g v = v then
      rw [if_pos hv, Nat.one_mul]
      rcases hfix v hv with e | e | e
      · rw [e, if_pos rfl, if_neg h12, if_neg h13]
        omega
      · rw [e, if_neg (Ne.symm h12), if_pos rfl, if_neg h23]
        omega
      · rw [e, if_neg (Ne.symm h13), if_neg (Ne.symm h23), if_pos rfl]
        omega
    else
      have n1 : ¬ v = f1 := fun e => hv (by rw [e]; exact hf1)
      have n2 : ¬ v = f2 := fun e => hv (by rw [e]; exact hf2)
      have n3 : ¬ v = f3 := fun e => hv (by rw [e]; exact hf3)
      rw [if_neg hv, Nat.zero_mul, if_neg n1, if_neg n2, if_neg n3]
  rw [sumFin_congr hpt, sumFin_add, sumFin_add, sumFin_eq_single f1 H,
    sumFin_eq_single f2 H, sumFin_eq_single f3 H]

section fixed
variable {f1 f2 f3 : Fin 99}

theorem fixed_adj (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) (hfix : ∀ v, g v = v → v = f1 ∨ v = f2 ∨ v = f3)
    (hf1 : g f1 = f1) (hf2 : g f2 = f2) (hf3 : g f3 = f3)
    (h12 : f1 ≠ f2) (h23 : f2 ≠ f3) (h13 : f1 ≠ f3) :
    A f1 f2 = 1 ∧ A f1 f3 = 1 ∧ A f2 f3 = 1 := by
  have hnb : ∀ a, fixedNbrs A g a = A a f1 + A a f2 + A a f3 := by
    intro a
    rw [← fsum hfix hf1 hf2 hf3 h12 h23 h13 (A a)]
    unfold fixedNbrs
    apply sumFin_congr; intro x
    unfold fx
    if hx : g x = x then rw [if_pos hx, if_pos hx, Nat.one_mul]
    else rw [if_neg hx, if_neg hx, Nat.zero_mul]
  obtain ⟨K1, hK1⟩ := fixed_nbr_count_eq hA hpres isPrime_three h3 hf1
  obtain ⟨K2, hK2⟩ := fixed_nbr_count_eq hA hpres isPrime_three h3 hf2
  rw [hnb, hA.1 f1] at hK1
  rw [hnb, hA.1 f2] at hK2
  have b12 := adj_le hA f1 f2
  have b13 := adj_le hA f1 f3
  have b21 := adj_le hA f2 f1
  have b23 := adj_le hA f2 f3
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem sum_Om (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) (hfix : ∀ v, g v = v → v = f1 ∨ v = f2 ∨ v = f3)
    (hf1 : g f1 = f1) (hf2 : g f2 = f2) (hf3 : g f3 = f3)
    (h12 : f1 ≠ f2) (h23 : f2 ≠ f3) (h13 : f1 ≠ f3) :
    tsum3 (Om A g) = 2 := by
  obtain ⟨a12, a13, a23⟩ := fixed_adj hA hpres h3 hfix hf1 hf2 hf3 h12 h23 h13
  have a21 : A f2 f1 = 1 := (hA.2.1 f2 f1).trans a12
  have a31 : A f3 f1 = 1 := (hA.2.1 f3 f1).trans a13
  have a32 : A f3 f2 = 1 := (hA.2.1 f3 f2).trans a23
  have FS := fsum hfix hf1 hf2 hf3 h12 h23 h13
  have hz : ∀ x y, sumFin (fun z => Om A g x y z) =
      fx g x * (fx g y * (FwC A x y f1 + FwC A x y f2 + FwC A x y f3)) := by
    intro x y
    show sumFin (fun z => fx g x * (fx g y * (fx g z * FwC A x y z))) = _
    rw [sumFin_mul_left, sumFin_mul_left, FS (FwC A x y)]
  have hy : ∀ x, sumFin (fun y => fx g x * (fx g y *
      (FwC A x y f1 + FwC A x y f2 + FwC A x y f3))) =
      fx g x * ((FwC A x f1 f1 + FwC A x f1 f2 + FwC A x f1 f3) +
        (FwC A x f2 f1 + FwC A x f2 f2 + FwC A x f2 f3) +
        (FwC A x f3 f1 + FwC A x f3 f2 + FwC A x f3 f3)) := by
    intro x
    rw [sumFin_mul_left, FS (fun y => FwC A x y f1 + FwC A x y f2 + FwC A x y f3)]
  unfold tsum3
  rw [sumFin_congr (fun x => sumFin_congr (fun y => hz x y)), sumFin_congr hy,
    FS (fun x => (FwC A x f1 f1 + FwC A x f1 f2 + FwC A x f1 f3) +
        (FwC A x f2 f1 + FwC A x f2 f2 + FwC A x f2 f3) +
        (FwC A x f3 f1 + FwC A x f3 f2 + FwC A x f3 f3))]
  simp only [FwC, hA.1 f1, hA.1 f2, hA.1 f3, a12, a13, a23, a21, a31, a32, Nat.zero_mul,
    Nat.mul_zero, Nat.one_mul, Nat.zero_add, Nat.add_zero]
  have n12 : f1.val ≠ f2.val := fun e => h12 (Fin.ext e)
  have n23 : f2.val ≠ f3.val := fun e => h23 (Fin.ext e)
  have n31 : f3.val ≠ f1.val := fun e => h13 (Fin.ext e).symm
  have hm : b2 f1 f2 f3 + b2 f2 f3 f1 + b2 f3 f1 f2 = 1 :=
    Z3FpfGroupRing.min3_unique f1.val f2.val f3.val n12 n23 n31
  have s1 : b2 f1 f3 f2 = b2 f1 f2 f3 := below2_swap _ _ _
  have s2 : b2 f2 f1 f3 = b2 f2 f3 f1 := below2_swap _ _ _
  have s3' : b2 f3 f2 f1 = b2 f3 f1 f2 := below2_swap _ _ _
  omega

end fixed

theorem FwC_orbit1 (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) (x : Fin 99) :
    FwC A x (g x) (g (g x)) = A x (g x) * b2 x (g x) (g (g x)) := by
  have e3 : ∀ a, g (g (g a)) = a := fun a => congrFun h3 a
  have e1 : A (g x) (g (g x)) = A x (g x) := hpres x (g x)
  have e2 : A (g (g x)) x = A x (g x) := by
    have h := hpres (g x) (g (g x))
    rw [e3 x] at h
    rw [h, e1]
  unfold FwC
  rw [e1, e2]
  rcases binary_of hA x (g x) with h | h <;> rw [h] <;> simp only [Nat.zero_mul, Nat.one_mul]

theorem FwC_orbit2 (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) (x : Fin 99) :
    FwC A x (g (g x)) (g x) = A x (g x) * b2 x (g x) (g (g x)) := by
  have e3 : ∀ a, g (g (g a)) = a := fun a => congrFun h3 a
  have e1 : A x (g (g x)) = A x (g x) := by
    have h1 := hpres (g (g x)) (g x)
    have h2 := hpres (g x) x
    rw [e3 x] at h1
    rw [h1, h2, hA.2.1 (g x) x]
  have e2 : A (g (g x)) (g x) = A x (g x) := by
    rw [hpres (g x) x, hA.2.1 (g x) x]
  have e4 : A (g x) x = A x (g x) := hA.2.1 (g x) x
  have e5 : b2 x (g (g x)) (g x) = b2 x (g x) (g (g x)) := below2_swap _ _ _
  unfold FwC
  rw [e1, e2, e4, e5]
  rcases binary_of hA x (g x) with h | h <;> rw [h] <;> simp only [Nat.zero_mul, Nat.one_mul]

theorem sum_E1 (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) : tsum3 (E1 A g) = Kc A g := by
  have hz : ∀ x y, sumFin (fun z => E1 A g x y z) =
      (if y = g x then 1 else 0) * FwC A x y (g (g x)) := by
    intro x y
    show sumFin (fun z => (if y = g x then 1 else 0) *
      ((if z = g (g x) then 1 else 0) * FwC A x y z)) = _
    rw [sumFin_mul_left, ind_sum (g (g x)) (FwC A x y)]
  have hy : ∀ x, sumFin (fun y => (if y = g x then 1 else 0) * FwC A x y (g (g x))) =
      A x (g x) * b2 x (g x) (g (g x)) := by
    intro x
    rw [ind_sum (g x) (fun y => FwC A x y (g (g x)))]
    exact FwC_orbit1 hA hpres h3 x
  unfold tsum3 Kc
  rw [sumFin_congr (fun x => sumFin_congr (fun y => hz x y)), sumFin_congr hy]

theorem sum_E2 (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) : tsum3 (E2 A g) = Kc A g := by
  have hz : ∀ x y, sumFin (fun z => E2 A g x y z) =
      (if y = g (g x) then 1 else 0) * FwC A x y (g x) := by
    intro x y
    show sumFin (fun z => (if y = g (g x) then 1 else 0) *
      ((if z = g x then 1 else 0) * FwC A x y z)) = _
    rw [sumFin_mul_left, ind_sum (g x) (FwC A x y)]
  have hy : ∀ x, sumFin (fun y => (if y = g (g x) then 1 else 0) * FwC A x y (g x)) =
      A x (g x) * b2 x (g x) (g (g x)) := by
    intro x
    rw [ind_sum (g (g x)) (fun y => FwC A x y (g x))]
    exact FwC_orbit2 hA hpres h3 x
  unfold tsum3 Kc
  rw [sumFin_congr (fun x => sumFin_congr (fun y => hz x y)), sumFin_congr hy]

/-! ## The congruence 462 ≡ 2 + 2 K (mod 3) -/

section final
variable {f1 f2 f3 : Fin 99}

theorem fixed_part (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) (hfix : ∀ v, g v = v → v = f1 ∨ v = f2 ∨ v = f3)
    (hf1 : g f1 = f1) (hf2 : g f2 = f2) (hf3 : g f3 = f3)
    (h12 : f1 ≠ f2) (h23 : f2 ≠ f3) (h13 : f1 ≠ f3) :
    sumFin (fun k => if sN A g k = k then fN A k else 0) = 2 + 2 * Kc A g := by
  rw [sum_enc]
  have hpt : ∀ x y z, (if sN A g (enc x y z) = enc x y z then fN A (enc x y z) else 0) =
      Om A g x y z + E1 A g x y z + E2 A g x y z := by
    intro x y z
    have hd : dec (enc x y z) = (x, y, z) := dec_encT (x, y, z)
    have hs : sN A g (enc x y z) = encT (s3 A g (x, y, z)) := by
      show encT (s3 A g (dec (enc x y z))) = encT (s3 A g (x, y, z))
      rw [hd]
    have hf : fN A (enc x y z) = FwC A x y z := by
      show Fw A (dec (enc x y z)) = Fw A (x, y, z)
      rw [hd]
    rw [hs, hf, ← fixed_point_id hA hpres h3 x y z]
    apply ite_congr_iff
    constructor
    · intro h
      have e := congrArg dec h
      rw [dec_encT, hd] at e
      exact e
    · intro h
      show encT (s3 A g (x, y, z)) = encT (x, y, z)
      rw [h]
  rw [tsum3_congr hpt, tsum3_add, tsum3_add,
    sum_Om hA hpres h3 hfix hf1 hf2 hf3 h12 h23 h13, sum_E1 hA hpres h3, sum_E2 hA hpres h3]
  omega

theorem oriented_count (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) (hfix : ∀ v, g v = v → v = f1 ∨ v = f2 ∨ v = f3)
    (hf1 : g f1 = f1) (hf2 : g f2 = f2) (hf3 : g f3 = f3)
    (h12 : f1 ≠ f2) (h23 : f2 ≠ f3) (h13 : f1 ≠ f3) :
    ∃ S, 462 = 2 + 2 * Kc A g + 3 * S := by
  have h := orbit_count isPrime_three (sN_cube hA hpres h3) (fN A) (fun k => fN_sN hA hpres k)
  rw [sum_fN hA, fixed_part hA hpres h3 hfix hf1 hf2 hf3 h12 h23 h13] at h
  exact ⟨_, h⟩

end final

/-! ## α₁ = 3 K -/

theorem alpha_eq (hA : ConwayAdj A) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (h3 : g^[3] = id) : sumFin (fun x => A x (g x)) = 3 * Kc A g := by
  have h := orbit_count isPrime_three h3 (fun x => A x (g x)) (fun x => hpres x (g x))
  have hz : sumFin (fun x => if g x = x then A x (g x) else 0) = 0 := by
    apply zero_fun_sumFin
    intro x
    if hx : g x = x then
      rw [if_pos hx, hx, hA.1 x]
    else
      rw [if_neg hx]
  have hm : ∀ x, A x (g x) * omin g 3 x = A x (g x) * b2 x (g x) (g (g x)) := by
    intro x
    rcases binary_of hA x (g x) with hP | hP
    · rw [hP, Nat.zero_mul, Nat.zero_mul]
    · rw [hP, Nat.one_mul, Nat.one_mul]
      have hne : g x ≠ x := fun e => ne_of_adj hA hP e.symm
      have hne2 : g (g x) ≠ x := (orbit3_distinct h3 hne).1
      have n1 : x.val ≠ (g x).val := fun e => hne (Fin.ext e).symm
      have n2 : x.val ≠ (g (g x)).val := fun e => hne2 (Fin.ext e).symm
      unfold omin
      rw [if_neg hne]
      if hmin : isMin g 3 x = true then
        rw [if_pos hmin]
        have hall := isMin_iff.mp hmin
        have l1 : x.val ≤ (g x).val := hall ⟨1, by decide⟩
        have l2 : x.val ≤ (g (g x)).val := hall ⟨2, by decide⟩
        exact (below2_of (by omega) (by omega)).symm
      else
        rw [if_neg hmin]
        symm
        apply below2_zero
        intro hlt
        apply hmin
        apply isMin_iff.mpr
        intro j
        match j with
        | ⟨0, _⟩ => exact Nat.le_refl _
        | ⟨1, _⟩ => exact Nat.le_of_lt hlt.1
        | ⟨2, _⟩ => exact Nat.le_of_lt hlt.2
        | ⟨k + 3, hk⟩ => exact absurd hk (by omega)
  rw [hz, sumFin_congr hm] at h
  unfold Kc
  omega

/-! ## 3 tr B = 2 α₁ -/

theorem trace_alpha (hA : ConwayAdj A) (h3 : g^[3] = id)
    (hpres : ∀ u v, A (g u) (g v) = A u v)
    (r : OrbitIndexing (cyclicEquitableData 3 (by decide) A g h3 hpres) 35) :
    3 * sumFin (fun i => r.matrix i i) = 2 * sumFin (fun x => A x (g x)) := by
  let q := cyclicEquitableData 3 (by decide) A g h3 hpres
  have e3 : ∀ a, g (g (g a)) = a := fun a => congrFun h3 a
  have ginj : ∀ a b, g a = g b → a = b := by
    intro a b h
    have h' : g (g (g a)) = g (g (g b)) := congrArg (fun w => g (g w)) h
    rw [e3, e3] at h'
    exact h'
  have gsurj : ∀ y, ∃ x, g x = y := fun y => ⟨g (g y), e3 y⟩
  -- step 1: reindex the diagonal over all labels
  have s1 : sumFin (fun i => r.matrix i i) = sumFin (fun v => q.entry v v) := by
    apply sumFin_reindex_support r.rep r.injective (fun v => q.entry v v)
    intro v hv
    show (if q.label v = v then fiberSum q.label (A v) v else 0) = 0
    if hl : q.label v = v then
      obtain ⟨i, hi⟩ := r.complete v hl
      exact absurd hi (hv i)
    else
      rw [if_neg hl]
  -- step 2: Σ_v entry v v = Σ_u A (label u) u
  have s2 : sumFin (fun v => q.entry v v) = sumFin (fun u => A (q.label u) u) := by
    have he : ∀ v, q.entry v v = sumFin (fun u =>
        if q.label v = v then (if q.label u = v then A v u else 0) else 0) := by
      intro v
      show (if q.label v = v then fiberSum q.label (A v) v else 0) = _
      rw [sum_ite_out]
      rfl
    rw [sumFin_congr he, sumFin_swap]
    apply sumFin_congr; intro u
    have hpt : ∀ v, (if q.label v = v then (if q.label u = v then A v u else 0) else 0) =
        if v = q.label u then A v u else 0 := by
      intro v
      if hv : v = q.label u then
        have hl : q.label v = v := by rw [hv]; exact q.idempotent u
        rw [if_pos hl, if_pos hv.symm, if_pos hv]
      else
        if hl : q.label v = v then
          rw [if_pos hl, if_neg (fun h => hv h.symm), if_neg hv]
        else
          rw [if_neg hl, if_neg hv]
    rw [sumFin_congr hpt]
    exact sumFin_eq_single (q.label u) (fun v => A v u)
  -- step 3: per vertex, A (L u) u + A (L u) (g u) + A (L u) (g² u) = 2 A u (g u)
  have hsym : ∀ a b, A a b = A b a := hA.2.1
  have key : ∀ u, A (q.label u) u + A (q.label u) (g u) + A (q.label u) (g (g u)) =
      2 * A u (g u) := by
    intro u
    obtain ⟨k, hk⟩ := orbitLabel_mem (by decide : 0 < 3) g h3 u
    change g^[k.val] u = q.label u at hk
    have hk3 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by have := k.isLt; omega
    rcases hk3 with h0 | h1 | h2
    · rw [h0] at hk
      change u = q.label u at hk
      rw [← hk, hA.1 u]
      have : A u (g (g u)) = A u (g u) := by
        have h := hpres (g u) (g (g u))
        rw [e3 u] at h
        rw [hsym u (g (g u)), h, hpres u (g u)]
      rw [this]; omega
    · rw [h1] at hk
      change g u = q.label u at hk
      rw [← hk, hA.1 (g u), hsym (g u) u, hpres u (g u)]
      omega
    · rw [h2] at hk
      change g (g u) = q.label u at hk
      rw [← hk, hA.1 (g (g u))]
      have a1 : A (g (g u)) u = A u (g u) := by
        have h := hpres (g u) (g (g u))
        rw [e3 u] at h
        rw [h, hpres u (g u)]
      have a2 : A (g (g u)) (g u) = A u (g u) := by
        rw [hsym (g (g u)) (g u), hpres u (g u)]
      rw [a1, a2]; omega
  -- step 4: the shifted sums agree with Σ A (L u) u
  have hsucc : ∀ u, q.label (g u) = q.label u := fun u => orbitLabel_succ (by decide) g h3 u
  have t1 : sumFin (fun u => A (q.label u) (g u)) = sumFin (fun u => A (q.label u) u) := by
    have e : ∀ u, A (q.label u) (g u) = A (q.label (g u)) (g u) := fun u => by rw [hsucc u]
    rw [sumFin_congr e]
    exact sumFin_comp_eq g ginj gsurj (fun w => A (q.label w) w)
  have t2 : sumFin (fun u => A (q.label u) (g (g u))) = sumFin (fun u => A (q.label u) u) := by
    have e : ∀ u, A (q.label u) (g (g u)) = A (q.label (g u)) (g (g u)) :=
      fun u => by rw [hsucc u]
    rw [sumFin_congr e]
    exact (sumFin_comp_eq g ginj gsurj (fun w => A (q.label w) (g w))).trans t1
  have hall : sumFin (fun u => A (q.label u) u + A (q.label u) (g u) +
      A (q.label u) (g (g u))) = sumFin (fun u => 2 * A u (g u)) := sumFin_congr key
  rw [sumFin_add, sumFin_add, t1, t2, sumFin_mul_left] at hall
  rw [s1, s2]
  omega

end graph

/-! ## tr B = 4 -/

/-- The induced 35 x 35 orbit matrix of an order-3 automorphism with three
    fixed points has trace 4. -/
theorem induced_trace_four (A : Matrix99 Nat) (hA : ConwayAdj A) (g : Fin 99 → Fin 99)
    (h3 : g^[3] = id) (hpres : ∀ u v, A (g u) (g v) = A u v)
    (f1 f2 f3 : Fin 99) (h12 : f1 ≠ f2) (h23 : f2 ≠ f3) (h13 : f1 ≠ f3)
    (hf1 : g f1 = f1) (hf2 : g f2 = f2) (hf3 : g f3 = f3)
    (hfix : ∀ i, g i = i → i = f1 ∨ i = f2 ∨ i = f3) :
    topologicalTrace35
      (z3Fixed3InducedMatrix A hA g h3 hpres f1 f2 f3 h12 h23 h13 hf1 hf2 hf3 hfix).B = 4 := by
  have hc := Z3Fixed3OrbitMatrix.trace_cases'
    (z3Fixed3InducedMatrix A hA g h3 hpres f1 f2 f3 h12 h23 h13 hf1 hf2 hf3 hfix)
  have hsf := Z3Fixed3OrbitMatrix.trace_sf
    (z3Fixed3InducedMatrix A hA g h3 hpres f1 f2 f3 h12 h23 h13 hf1 hf2 hf3 hfix)
  have hta := trace_alpha hA h3 hpres
    (z3Fixed3OrbitIndexing A g h3 hpres f1 f2 f3 h12 h23 h13 hf1 hf2 hf3 hfix)
  have hMB : sumFin (fun i =>
      (z3Fixed3InducedMatrix A hA g h3 hpres f1 f2 f3 h12 h23 h13 hf1 hf2 hf3 hfix).B i i) =
      sumFin (fun i =>
        (z3Fixed3OrbitIndexing A g h3 hpres f1 f2 f3 h12 h23 h13 hf1 hf2 hf3 hfix).matrix i i) :=
    rfl
  have hal := alpha_eq hA hpres h3
  obtain ⟨S, hS⟩ := oriented_count hA hpres h3 hfix hf1 hf2 hf3 h12 h23 h13
  omega

/-- hF3 reduced to the single CNF `cnfFixed3 4`. -/
theorem conway_no_z3_fixed3_of_cnf4
    (h4 : ¬ ConwayCNF.Satisfiable (Z3Fixed3OrbitMatrix.Cnf.cnfFixed3 4).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧
      ∃ (g : Fin 99 → Fin 99),
        (Function.CBijective g) ∧
        (g^[3] = id) ∧
        (∃ (f1 f2 f3 : Fin 99), f1 ≠ f2 ∧ f2 ≠ f3 ∧ f1 ≠ f3 ∧
          g f1 = f1 ∧ g f2 = f2 ∧ g f3 = f3 ∧
          (∀ i, g i = i → i = f1 ∨ i = f2 ∨ i = f3)) ∧
        (∀ i j, A (g i) (g j) = A i j) := by
  rintro ⟨A, hA, g, _hb, h3, ⟨f1, f2, f3, h12, h23, h13, hf1, hf2, hf3, hfix⟩, hiso⟩
  exact h4 (Z3Fixed3OrbitMatrix.Cnf.cnfFixed3_sound _ 4
    (induced_trace_four A hA g h3 hiso f1 f2 f3 h12 h23 h13 hf1 hf2 hf3 hfix))

#print axioms sum_enc
#print axioms tsum3_rot
#print axioms canon_rot
#print axioms s3_cube
#print axioms sN_cube
#print axioms oriented_total
#print axioms fixed_point_id
#print axioms sum_Om
#print axioms sum_E1
#print axioms sum_E2
#print axioms oriented_count
#print axioms alpha_eq
#print axioms trace_alpha
#print axioms induced_trace_four
#print axioms conway_no_z3_fixed3_of_cnf4

end Z3Fixed3Mod3
end Matrix99
