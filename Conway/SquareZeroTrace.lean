/-
  Conway/SquareZeroTrace.lean

  A square-zero matrix over F_7 has trace zero, stated over `Int` with
  divisibility by 7 and restricted to an index mask `d : Fin N → Bool`:

    (∀ i k ∈ d, 7 ∣ Σ_{l ∈ d} X i l * X l k)  →  7 ∣ Σ_{i ∈ d} X i i.

  Proof: induction on the mask size.  If every entry on the mask is ≡ 0 the
  claim is immediate.  Otherwise pick a pivot X p j ≢ 0, an inverse c with
  7 ∣ c * X p j - 1, and pass to the rank-one update
    Y i k = X i k - c * X i j * X p k
  on the mask with p removed.  Y is again square-zero there and has the same
  trace mod 7.  Every algebraic step is a polynomial identity over `Int`.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/

namespace SquareZero

/-! ### List sums over `Int` -/

def lsum {α : Type} (l : List α) (f : α → Int) : Int := (l.map f).sum

theorem lsum_nil {α : Type} (f : α → Int) : lsum [] f = 0 := rfl

theorem lsum_cons {α : Type} (x : α) (l : List α) (f : α → Int) :
    lsum (x :: l) f = f x + lsum l f := rfl

theorem lsum_congr {α : Type} (l : List α) {f g : α → Int} (h : ∀ x, f x = g x) :
    lsum l f = lsum l g := by
  have : f = g := funext h
  rw [this]

theorem lsum_add {α : Type} (l : List α) (f g : α → Int) :
    lsum l (fun x => f x + g x) = lsum l f + lsum l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [lsum_cons, lsum_cons, lsum_cons, ih]
    omega

theorem lsum_sub {α : Type} (l : List α) (f g : α → Int) :
    lsum l (fun x => f x - g x) = lsum l f - lsum l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [lsum_cons, lsum_cons, lsum_cons, ih]
    omega

theorem lsum_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    lsum l (fun x => c * f x) = c * lsum l f := by
  induction l with
  | nil => exact (Int.mul_zero c).symm
  | cons x l ih =>
    rw [lsum_cons, lsum_cons, ih, Int.mul_add]

theorem lsum_zero {α : Type} (l : List α) {f : α → Int} (h : ∀ x, f x = 0) :
    lsum l f = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [lsum_cons, ih, h x]
    rfl

theorem lsum_nonneg {α : Type} (l : List α) {f : α → Int} (h : ∀ x, 0 ≤ f x) :
    0 ≤ lsum l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x l ih =>
    rw [lsum_cons]
    have := h x
    omega

theorem lsum_dvd {α : Type} (m : Int) (l : List α) {f : α → Int}
    (h : ∀ x, m ∣ f x) : m ∣ lsum l f := by
  induction l with
  | nil => exact Int.dvd_zero m
  | cons x l ih =>
    rw [lsum_cons]
    exact Int.dvd_add (h x) ih

theorem lsum_zero_of_not_mem {α : Type} [DecidableEq α] (p : α) (a : Int) :
    ∀ (l : List α), p ∉ l → lsum l (fun x => if x = p then a else 0) = 0
  | [], _ => rfl
  | z :: zs, hp => by
    rw [lsum_cons]
    have hzp : z ≠ p := fun h => hp (h ▸ List.mem_cons_self)
    rw [if_neg hzp, lsum_zero_of_not_mem p a zs (fun h => hp (List.mem_cons_of_mem z h))]
    rfl

theorem lsum_single {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (p : α), p ∈ l → ∀ (a : Int),
      lsum l (fun x => if x = p then a else 0) = a
  | [], _, _, hp, _ => absurd hp (List.not_mem_nil)
  | y :: ys, hnd, p, hp, a => by
    have hy : y ∉ ys := (List.nodup_cons.mp hnd).1
    have hys : ys.Nodup := (List.nodup_cons.mp hnd).2
    rw [lsum_cons]
    if hyp : y = p then
      subst hyp
      rw [if_pos rfl, lsum_zero_of_not_mem y a ys hy]
      exact Int.add_zero a
    else
      rw [if_neg hyp]
      have hp' : p ∈ ys := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h.symm hyp
        · exact h
      rw [lsum_single ys hys p hp' a]
      exact Int.zero_add a

theorem dvd_mul_of_dvd_right {m b : Int} (h : m ∣ b) (c : Int) : m ∣ c * b :=
  Int.dvd_trans h (Int.dvd_mul_left c b)

theorem dvd_mul_of_dvd_left {m b : Int} (h : m ∣ b) (c : Int) : m ∣ b * c :=
  Int.dvd_trans h (Int.dvd_mul_right b c)

/-! ### Masked sums over `Fin N` -/

/-- Sum of `f` over the indices selected by the mask `d`. -/
def msum {N : Nat} (d : Fin N → Bool) (f : Fin N → Int) : Int :=
  lsum (List.finRange N) (fun l => if d l = true then f l else 0)

/-- The mask `d` with the index `p` removed. -/
def erase {N : Nat} (d : Fin N → Bool) (p : Fin N) : Fin N → Bool :=
  fun l => d l && !(decide (l = p))

theorem erase_true {N : Nat} {d : Fin N → Bool} {p l : Fin N} (h : erase d p l = true) :
    d l = true ∧ l ≠ p := by
  unfold erase at h
  cases hd : d l
  · rw [hd] at h
    exact absurd h Bool.false_ne_true
  · rw [hd] at h
    refine ⟨rfl, fun hlp => ?_⟩
    rw [decide_eq_true hlp] at h
    exact absurd h Bool.false_ne_true

theorem erase_of {N : Nat} {d : Fin N → Bool} {p l : Fin N} (hd : d l = true) (hlp : l ≠ p) :
    erase d p l = true := by
  unfold erase
  rw [hd, decide_eq_false hlp]
  rfl

theorem erase_self {N : Nat} (d : Fin N → Bool) (p : Fin N) : erase d p p = false := by
  unfold erase
  rw [decide_eq_true rfl]
  cases d p <;> rfl

theorem msum_add {N : Nat} (d : Fin N → Bool) (f g : Fin N → Int) :
    msum d (fun l => f l + g l) = msum d f + msum d g := by
  unfold msum
  rw [← lsum_add]
  apply lsum_congr
  intro l
  cases d l
  · rfl
  · rfl

theorem msum_sub {N : Nat} (d : Fin N → Bool) (f g : Fin N → Int) :
    msum d (fun l => f l - g l) = msum d f - msum d g := by
  unfold msum
  rw [← lsum_sub]
  apply lsum_congr
  intro l
  cases d l
  · rfl
  · rfl

theorem msum_mul_left {N : Nat} (d : Fin N → Bool) (c : Int) (f : Fin N → Int) :
    msum d (fun l => c * f l) = c * msum d f := by
  unfold msum
  rw [← lsum_mul_left]
  apply lsum_congr
  intro l
  cases d l
  · exact (Int.mul_zero c).symm
  · rfl

theorem msum_congr {N : Nat} (d : Fin N → Bool) {f g : Fin N → Int}
    (h : ∀ l, d l = true → f l = g l) : msum d f = msum d g := by
  unfold msum
  apply lsum_congr
  intro l
  cases hd : d l
  · rfl
  · exact h l hd

theorem msum_dvd {N : Nat} (m : Int) (d : Fin N → Bool) {f : Fin N → Int}
    (h : ∀ l, d l = true → m ∣ f l) : m ∣ msum d f := by
  unfold msum
  apply lsum_dvd
  intro l
  cases hd : d l
  · exact Int.dvd_zero m
  · exact h l hd

theorem msum_nonneg {N : Nat} (d : Fin N → Bool) {f : Fin N → Int}
    (h : ∀ l, 0 ≤ f l) : 0 ≤ msum d f := by
  unfold msum
  apply lsum_nonneg
  intro l
  cases d l
  · exact Int.le_refl 0
  · exact h l

theorem msum_empty {N : Nat} (d : Fin N → Bool) (f : Fin N → Int)
    (h : ∀ l, d l = false) : msum d f = 0 := by
  unfold msum
  apply lsum_zero
  intro l
  rw [h l]
  rfl

/-- Splitting off one selected index. -/
theorem msum_split {N : Nat} (d : Fin N → Bool) (p : Fin N) (hp : d p = true)
    (f : Fin N → Int) : msum d f = f p + msum (erase d p) f := by
  have hpt : ∀ l, (if d l = true then f l else 0) =
      (if l = p then f p else 0) + (if erase d p l = true then f l else 0) := by
    intro l
    if hlp : l = p then
      subst hlp
      rw [if_pos hp, if_pos rfl, erase_self]
      exact (Int.add_zero _).symm
    else
      rw [if_neg hlp, Int.zero_add]
      cases hd : d l
      · have he : erase d p l = false := by
          cases he : erase d p l
          · rfl
          · rw [(erase_true he).1] at hd
            exact absurd hd Bool.noConfusion
        rw [he]
      · rw [erase_of hd hlp]
  unfold msum
  rw [lsum_congr _ hpt, lsum_add]
  rw [lsum_single (List.finRange N) (List.nodup_finRange N) p (List.mem_finRange p) (f p)]

/-! ### Polynomial identities (atoms only, no numerals inside products) -/

theorem poly_trace (S Xd A c w q : Int) (hY : S = Xd - c * A) :
    q + Xd = S + c * (A + q * w) - (c * w - 1) * q := by
  subst hY
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem poly_square (A1 A2 A3 A4 a b c e q w : Int) :
    A1 - c * b * A2 - c * e * A3 + c * c * e * b * A4 =
      (A1 + a * b) - c * b * (A2 + a * w) - c * e * (A3 + q * b)
        + c * c * e * b * (A4 + q * w) + (c * w - 1) * (a * b - c * e * q * b) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem poly_point (xil xlk xij xpl xlj xpk c : Int) :
    (xil - c * xij * xpl) * (xlk - c * xlj * xpk) =
      xil * xlk - (c * xpk) * (xil * xlj) - (c * xij) * (xpl * xlk)
        + (c * c * xij * xpk) * (xpl * xlj) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-! ### Inverses mod 7 -/

def inv7 (r : Int) : Int :=
  if r = 1 then 1 else if r = 2 then 4 else if r = 3 then 5 else
  if r = 4 then 2 else if r = 5 then 3 else 6

theorem inv7_spec (x : Int) (hx : ¬ (7 : Int) ∣ x) : (7 : Int) ∣ inv7 (x % 7) * x - 1 := by
  have hr0 : 0 ≤ x % 7 := Int.emod_nonneg x (by decide)
  have hr7 : x % 7 < 7 := Int.emod_lt_of_pos x (by decide)
  have hdiv : x = 7 * (x / 7) + x % 7 := (Int.mul_ediv_add_emod x 7).symm
  have hne : x % 7 ≠ 0 := fun h => hx (Int.dvd_of_emod_eq_zero h)
  generalize hq : x / 7 = q at hdiv
  generalize hr : x % 7 = r at hr0 hr7 hdiv hne
  have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hcases with h | h | h | h | h | h <;> subst h <;> subst hdiv
  · rw [show inv7 1 = 1 from by decide]; exact ⟨q, by omega⟩
  · rw [show inv7 2 = 4 from by decide]; exact ⟨4 * q + 1, by omega⟩
  · rw [show inv7 3 = 5 from by decide]; exact ⟨5 * q + 2, by omega⟩
  · rw [show inv7 4 = 2 from by decide]; exact ⟨2 * q + 1, by omega⟩
  · rw [show inv7 5 = 3 from by decide]; exact ⟨3 * q + 2, by omega⟩
  · rw [show inv7 6 = 6 from by decide]; exact ⟨6 * q + 5, by omega⟩

/-! ### Pivot search -/

theorem pivot_or_zero {N : Nat} (d : Fin N → Bool) (X : Fin N → Fin N → Int) :
    (∃ p j, d p = true ∧ d j = true ∧ ¬ (7 : Int) ∣ X p j) ∨
    (∀ p j, d p = true → d j = true → (7 : Int) ∣ X p j) := by
  let P : Fin N → Fin N → Bool := fun p j => d p && d j && (X p j % 7 != 0)
  cases h : (List.finRange N).any (fun p => (List.finRange N).any (fun j => P p j))
  · right
    intro p j hp hj
    have hall := List.any_eq_false.mp h p (List.mem_finRange p)
    have hj' := List.any_eq_false.mp (Bool.not_eq_true _ ▸ hall) j (List.mem_finRange j)
    have hPf : P p j = false := Bool.not_eq_true _ ▸ hj'
    simp only [P, hp, hj, Bool.true_and] at hPf
    have hm : X p j % 7 = 0 := by
      cases hc : (X p j % 7 == 0)
      · rw [bne, hc] at hPf
        exact absurd hPf Bool.noConfusion
      · exact beq_iff_eq.mp hc
    exact Int.dvd_of_emod_eq_zero hm
  · left
    obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hp
    simp only [P] at hj
    cases hdp : d p
    · rw [hdp] at hj
      exact absurd hj Bool.noConfusion
    cases hdj : d j
    · rw [hdp, hdj] at hj
      exact absurd hj Bool.noConfusion
    rw [hdp, hdj, Bool.true_and, Bool.true_and] at hj
    refine ⟨p, j, hdp, hdj, fun hdv => ?_⟩
    have hm : X p j % 7 = 0 := Int.emod_eq_zero_of_dvd hdv
    rw [bne, hm] at hj
    exact absurd hj Bool.noConfusion

theorem mask_or_empty {N : Nat} (d : Fin N → Bool) :
    (∃ p, d p = true) ∨ (∀ p, d p = false) := by
  cases h : (List.finRange N).any d
  · right
    intro p
    exact Bool.not_eq_true _ ▸ List.any_eq_false.mp h p (List.mem_finRange p)
  · left
    obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
    exact ⟨p, hp⟩

/-! ### Main lemma -/

def SqZero {N : Nat} (d : Fin N → Bool) (X : Fin N → Fin N → Int) : Prop :=
  ∀ i k, d i = true → d k = true → (7 : Int) ∣ msum d (fun l => X i l * X l k)

theorem sqzero_trace_aux {N : Nat} :
    ∀ (n : Nat) (d : Fin N → Bool) (X : Fin N → Fin N → Int),
      msum d (fun _ => 1) ≤ n → SqZero d X → (7 : Int) ∣ msum d (fun i => X i i)
  | 0, d, X, hn, _ => by
    rcases mask_or_empty d with ⟨p, hp⟩ | hempty
    · have hs : msum d (fun _ => (1 : Int)) = 1 + msum (erase d p) (fun _ => 1) :=
        msum_split d p hp (fun _ => 1)
      have hnn := msum_nonneg (erase d p) (f := fun _ => (1 : Int)) (fun _ => by decide)
      omega
    · rw [msum_empty d _ hempty]
      exact Int.dvd_zero 7
  | n + 1, d, X, hn, hsq => by
    rcases pivot_or_zero d X with ⟨p, j, hp, hj, hpj⟩ | hzero
    · let c := inv7 (X p j % 7)
      have hc : (7 : Int) ∣ c * X p j - 1 := inv7_spec (X p j) hpj
      let d' := erase d p
      let Y : Fin N → Fin N → Int := fun i k => X i k - c * X i j * X p k
      have hcnt : msum d' (fun _ => 1) ≤ n := by
        have hs : msum d (fun _ => (1 : Int)) = 1 + msum d' (fun _ => 1) :=
          msum_split d p hp (fun _ => 1)
        omega
      -- removing p from a sum over d
      have hrem : ∀ f : Fin N → Int, msum d' f = msum d f - f p := by
        intro f
        have hs : msum d f = f p + msum d' f := msum_split d p hp f
        omega
      -- Y is square-zero on d'
      have hsqY : SqZero d' Y := by
        intro i k hi hk
        have hi' := (erase_true hi).1
        have hk' := (erase_true hk).1
        have hpt : ∀ l, Y i l * Y l k =
            X i l * X l k - (c * X p k) * (X i l * X l j) - (c * X i j) * (X p l * X l k)
              + (c * c * X i j * X p k) * (X p l * X l j) := by
          intro l
          exact poly_point (X i l) (X l k) (X i j) (X p l) (X l j) (X p k) c
        have hexp : msum d' (fun l => Y i l * Y l k) =
            msum d' (fun l => X i l * X l k) - c * X p k * msum d' (fun l => X i l * X l j)
              - c * X i j * msum d' (fun l => X p l * X l k)
              + c * c * X i j * X p k * msum d' (fun l => X p l * X l j) := by
          rw [msum_congr d' (fun l _ => hpt l)]
          rw [msum_add, msum_sub, msum_sub, msum_mul_left, msum_mul_left, msum_mul_left]
        rw [hexp, poly_square _ _ _ _ (X i p) (X p k) c (X i j) (X p p) (X p j)]
        rw [hrem, hrem, hrem, hrem]
        have e1 : msum d (fun l => X i l * X l k) - X i p * X p k + X i p * X p k =
            msum d (fun l => X i l * X l k) := by omega
        have e2 : msum d (fun l => X i l * X l j) - X i p * X p j + X i p * X p j =
            msum d (fun l => X i l * X l j) := by omega
        have e3 : msum d (fun l => X p l * X l k) - X p p * X p k + X p p * X p k =
            msum d (fun l => X p l * X l k) := by omega
        have e4 : msum d (fun l => X p l * X l j) - X p p * X p j + X p p * X p j =
            msum d (fun l => X p l * X l j) := by omega
        rw [e1, e2, e3, e4]
        apply Int.dvd_add
        apply Int.dvd_add
        apply Int.dvd_sub
        apply Int.dvd_sub
        · exact hsq i k hi' hk'
        · exact dvd_mul_of_dvd_right (hsq i j hi' hj) _
        · exact dvd_mul_of_dvd_right (hsq p k hp hk') _
        · exact dvd_mul_of_dvd_right (hsq p j hp hj) _
        · exact dvd_mul_of_dvd_left hc _
      have ih := sqzero_trace_aux n d' Y hcnt hsqY
      -- relate the traces
      have hYtr : msum d' (fun i => Y i i) =
          msum d' (fun i => X i i) - c * msum d' (fun i => X p i * X i j) := by
        have hpt : ∀ i, Y i i = X i i - c * (X p i * X i j) := by
          intro i
          show X i i - c * X i j * X p i = X i i - c * (X p i * X i j)
          rw [Int.mul_assoc, Int.mul_comm (X i j) (X p i)]
        rw [msum_congr d' (fun i _ => hpt i), msum_sub, msum_mul_left]
      have hsplit := msum_split d p hp (fun i => X i i)
      have hkey := poly_trace (msum d' (fun i => Y i i)) (msum d' (fun i => X i i))
        (msum d' (fun i => X p i * X i j)) c (X p j) (X p p) hYtr
      have hA : msum d' (fun i => X p i * X i j) + X p p * X p j =
          msum d (fun i => X p i * X i j) := by
        rw [hrem]
        omega
      rw [hA] at hkey
      show (7 : Int) ∣ msum d (fun i => X i i)
      rw [hsplit]
      show (7 : Int) ∣ X p p + msum d' (fun i => X i i)
      rw [hkey]
      apply Int.dvd_sub
      · exact Int.dvd_add ih (dvd_mul_of_dvd_right (hsq p j hp hj) _)
      · exact dvd_mul_of_dvd_left hc _
    · apply msum_dvd
      intro i hi
      exact hzero i i hi hi

/-- A square-zero matrix modulo 7 (on a mask) has trace ≡ 0 mod 7. -/
theorem sqzero_trace {N : Nat} (d : Fin N → Bool) (X : Fin N → Fin N → Int)
    (h : SqZero d X) : (7 : Int) ∣ msum d (fun i => X i i) := by
  have hb : msum d (fun _ => (1 : Int)) ≤ (msum d (fun _ => (1 : Int))).toNat := by
    omega
  exact sqzero_trace_aux _ d X hb h

#print axioms lsum_single
#print axioms msum_split
#print axioms poly_square
#print axioms inv7_spec
#print axioms pivot_or_zero
#print axioms sqzero_trace

end SquareZero
