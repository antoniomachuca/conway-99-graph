/-
  Conway/CharIntegrality.lean

  Higman-style character integrality for automorphisms of a Conway 99-graph
  (Makhnev–Minakova 2004, the value χ₂(g) = (4 α₀ + α₁ − 18) / 7 on the
  54-dimensional eigenspace is an integer).

  For every bijection g preserving a Conway adjacency matrix A,
    α₁ + 4 α₀ ≡ 4 (mod 7),
  where α₀ = #{x : g x = x} and α₁ = #{x : x ~ g x}.

  Proof: H = 11 A + 44 I + 5 J satisfies H² = 7 (121 A + 484 I + 671 J).
  With X i k = H i (g k) (that is, H P for the permutation matrix P of g),
  (X²) i k = (H²) i (g (g k)) ≡ 0 (mod 7), so `SquareZero.sqzero_trace`
  gives 7 ∣ tr X = 11 α₁ + 44 α₀ + 495.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.SquareZeroTrace
import Conway.OrbitQuotient
import Conway.Z3FpfCounting

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_eq_single)

namespace CharInt

variable (A : Matrix99 Nat)

def dl (u v : Fin 99) : Nat := if u = v then 1 else 0

/-- `H = 11 A + 44 I + 5 J`. -/
def H (u v : Fin 99) : Nat := 11 * A u v + 44 * dl u v + 5

theorem poly_H (p q r a d b e : Nat) :
    (p * a + q * d + r) * (p * b + q * e + r) =
      p * p * (a * b) + p * q * (a * e) + p * r * a + q * p * (d * b) + q * q * (d * e)
        + q * r * d + r * p * b + r * q * e + r * r := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem sum_mul_dl_right (c : Fin 99 → Nat) (v : Fin 99) :
    sumFin (fun w => c w * dl w v) = c v := by
  have hpt : ∀ w, c w * dl w v = if w = v then c w else 0 := by
    intro w
    unfold dl
    if h : w = v then rw [if_pos h, if_pos h, Nat.mul_one] else rw [if_neg h, if_neg h, Nat.mul_zero]
  rw [sumFin_congr hpt]
  exact sumFin_eq_single v c

theorem sum_mul_dl_left (u : Fin 99) (c : Fin 99 → Nat) :
    sumFin (fun w => dl u w * c w) = c u := by
  have hpt : ∀ w, dl u w * c w = c w * dl w u := by
    intro w
    unfold dl
    if h : u = w then
      subst h
      rw [if_pos rfl, Nat.one_mul, Nat.mul_one]
    else
      rw [if_neg h, if_neg (fun h' => h h'.symm), Nat.zero_mul, Nat.mul_zero]
  rw [sumFin_congr hpt]
  exact sum_mul_dl_right c u

theorem sum_const (c : Nat) : sumFin (fun _ : Fin 99 => c) = 99 * c := by
  have h : sumFin (fun _ : Fin 99 => c) = sumFin (fun _ : Fin 99 => (1 : Nat)) * c := by
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro _
    exact (Nat.one_mul c).symm
  have h99 : sumFin (fun _ : Fin 99 => (1 : Nat)) = 99 := by decide
  rw [h, h99]

variable {A}

theorem sq_eq (hA : ConwayAdj A) (u v : Fin 99) :
    sumFin (fun w => A u w * A w v) + A u v = 12 * dl u v + 2 := by
  have h := (hA.2.2.2 u v).trans (conway_target_formula u v)
  unfold mul at h
  rw [← sumFin_eq_foldl] at h
  exact h

theorem col_sum (hA : ConwayAdj A) (v : Fin 99) : sumFin (fun w => A w v) = 14 := by
  have hpt : ∀ w, A w v = A v w := fun w => hA.2.1 w v
  rw [sumFin_congr hpt]
  exact conway_row_sum A hA v

/-- `H² = 7 (121 A + 484 I + 671 J)`. -/
theorem H_sq (hA : ConwayAdj A) (u v : Fin 99) :
    sumFin (fun w => H A u w * H A w v) = 7 * (121 * A u v + 484 * dl u v + 671) := by
  have hpt : ∀ w, H A u w * H A w v =
      11 * 11 * (A u w * A w v) + 11 * 44 * (A u w * dl w v) + 11 * 5 * A u w
        + 44 * 11 * (dl u w * A w v) + 44 * 44 * (dl u w * dl w v) + 44 * 5 * dl u w
        + 5 * 11 * A w v + 5 * 44 * dl w v + 5 * 5 :=
    fun w => poly_H 11 44 5 _ _ _ _
  rw [sumFin_congr hpt]
  simp only [sumFin_add, sumFin_mul_left]
  rw [sum_mul_dl_right, sum_mul_dl_left, sum_mul_dl_left (u := u) (c := fun w => dl w v),
    sum_const]
  have hrow : sumFin (fun w => A u w) = 14 := conway_row_sum A hA u
  have hcol := col_sum hA v
  have hdu : sumFin (fun w => dl u w) = 1 := by
    have := sum_mul_dl_left u (fun _ => 1)
    simp only [Nat.mul_one] at this
    exact this
  have hdv : sumFin (fun w => dl w v) = 1 := by
    have := sum_mul_dl_right (fun _ => 1) v
    simp only [Nat.one_mul] at this
    exact this
  have hsq := sq_eq hA u v
  rw [hrow, hcol, hdu, hdv]
  omega

theorem dl_inv {g : Fin 99 → Fin 99} (hinj : ∀ a b, g a = g b → a = b) (u v : Fin 99) :
    dl (g u) (g v) = dl u v := by
  unfold dl
  if h : u = v then
    subst h
    rw [if_pos rfl, if_pos rfl]
  else
    rw [if_neg h, if_neg (fun e => h (hinj u v e))]

theorem H_inv {g : Fin 99 → Fin 99} (hinj : ∀ a b, g a = g b → a = b)
    (hiso : ∀ i j, A (g i) (g j) = A i j) (u v : Fin 99) :
    H A (g u) (g v) = H A u v := by
  unfold H
  rw [hiso, dl_inv hinj]

/-- `X = H P`: X i k = H i (g k). Its square is ≡ 0 (mod 7). -/
theorem X_sq (hA : ConwayAdj A) {g : Fin 99 → Fin 99} (hbij : Function.CBijective g)
    (hiso : ∀ i j, A (g i) (g j) = A i j) (i k : Fin 99) :
    sumFin (fun l => H A i (g l) * H A l (g k)) =
      7 * (121 * A i (g (g k)) + 484 * dl i (g (g k)) + 671) := by
  have hinj : ∀ a b, g a = g b → a = b := fun a b h => hbij.1 h
  have hsurj : ∀ y, ∃ x, g x = y := fun y => hbij.2 y
  have hpt : ∀ l, H A i (g l) * H A l (g k) = H A i (g l) * H A (g l) (g (g k)) := by
    intro l
    rw [H_inv hinj hiso l (g k)]
  rw [sumFin_congr hpt]
  rw [sumFin_comp_eq g hinj hsurj (fun m => H A i m * H A m (g (g k)))]
  exact H_sq hA i (g (g k))

section intcast
open SquareZero

def allMask99 : Fin 99 → Bool := fun _ => true

theorem lsum_natCast99 {α : Type} (l : List α) (f : α → Nat) :
    lsum l (fun x => ((f x : Nat) : Int)) = (((l.map f).sum : Nat) : Int) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [lsum_cons, ih, List.map_cons, List.sum_cons]
    omega

theorem msum_natCast99 (f : Fin 99 → Nat) :
    msum allMask99 (fun l => ((f l : Nat) : Int)) = ((sumFin f : Nat) : Int) := by
  have h : msum allMask99 (fun l => ((f l : Nat) : Int)) =
      lsum (List.finRange 99) (fun l => ((f l : Nat) : Int)) := lsum_congr _ (fun _ => rfl)
  rw [h, lsum_natCast99]
  rfl

end intcast

/-- Character integrality (Makhnev–Minakova χ₂ ∈ ℤ): α₁ + 4 α₀ ≡ 4 (mod 7). -/
theorem char_integrality (hA : ConwayAdj A) (g : Fin 99 → Fin 99)
    (hbij : Function.CBijective g) (hiso : ∀ i j, A (g i) (g j) = A i j) :
    (sumFin (fun x => A x (g x)) + 4 * sumFin (fun x => if g x = x then 1 else 0)) % 7 = 4 := by
  let X : Fin 99 → Fin 99 → Int := fun i k => ((H A i (g k) : Nat) : Int)
  have hsq : SquareZero.SqZero allMask99 X := by
    intro i k _ _
    have hpt : ∀ l, X i l * X l k = ((H A i (g l) * H A l (g k) : Nat) : Int) :=
      fun l => (Int.natCast_mul _ _).symm
    rw [SquareZero.msum_congr allMask99 (fun l _ => hpt l), msum_natCast99, X_sq hA hbij hiso]
    exact ⟨((121 * A i (g (g k)) + 484 * dl i (g (g k)) + 671 : Nat) : Int), by omega⟩
  have htr := SquareZero.sqzero_trace allMask99 X hsq
  have hX : SquareZero.msum allMask99 (fun i => X i i) = ((sumFin (fun i => H A i (g i)) : Nat) : Int) :=
    msum_natCast99 (fun i => H A i (g i))
  rw [hX] at htr
  have hsplit : sumFin (fun i => H A i (g i)) =
      11 * sumFin (fun x => A x (g x)) + 44 * sumFin (fun x => if g x = x then 1 else 0) + 495 := by
    have hpt : ∀ i, H A i (g i) =
        11 * A i (g i) + 44 * (if g i = i then 1 else 0) + 5 := by
      intro i
      unfold H dl
      if h : g i = i then
        rw [if_pos h.symm, if_pos h]
      else
        rw [if_neg (fun e => h e.symm), if_neg h]
    rw [sumFin_congr hpt, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left, sum_const]
  rw [hsplit] at htr
  omega

#print axioms H_sq
#print axioms X_sq
#print axioms char_integrality

end CharInt
end Matrix99
