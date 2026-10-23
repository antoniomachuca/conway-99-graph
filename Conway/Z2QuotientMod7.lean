/-
  Conway/Z2QuotientMod7.lean

  Entrywise arithmetic of a `QuotientSystem` modulo 7.  The only input from the
  system is the (S) equation

    Σ_w S o w * S w o' + S o o' = (if o = o' then 12 else 0) - G o o'.

  Over `Int`, (S - 3 I)(S + 4 I) = S² + S - 12 I = -G.  The two shifts differ by
  7 I, and 7 ∣ 7, so S + 4 I ≡ S - 3 I (mod 7).  Right-multiplication by S - 3 I
  gives (S - 3 I)² ≡ -G (mod 7).

  G = Σ_i g_i g_iᵀ.  The Gram matrix on the seven rows is the 7×7 identity
  `sum_o g i o * g j o = if i = j then 12 else 0` (not `kg_check`).  Since
  12 * 3 = 36 ≡ 1 (mod 7), the rows are linearly independent over divisibility
  by 7, they span the image of G, and each row lies in that image.  That is the
  content of rank_7(G) = 7; no rank function is defined.  The same seven rows
  lie in the image of S - 3 I, so that image also contains seven independent
  vectors (rank at least 7).

  The bound holds for every `QuotientSystem`.  A residual in any of the twelve
  subcases `Z2Block.remainingSubcases10` would be a `QuotientSystem`, so the
  bound does not refute those subcases.  No rank drop is derived from their
  partner equations.  hZ2 stays PENDING.  `noInvolution_of_noQuotient` is
  one-directional.

  Status: PROVED (choice-free).  `lake env lean -M2048 -j1` on this file exits 0.
  Every `#print axioms` line below is a subset of [propext, Quot.sound].
  No `sorryAx`, no `Classical.choice`.
-/
import Conway.Z2Quotient
import Conway.Z2TwinBridge

namespace Matrix99
open Z2Quotient
open Z2Block

namespace Z2QuotientMod7

/-! ## List sums over `Int` -/

theorem listSum_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons, ih]
    omega

theorem listSum_sub {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons, ih]
    omega

theorem listSum_mul {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil, List.map_nil, List.sum_nil]
    exact (Int.mul_zero c).symm
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem listSum_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    (l.map f).sum * c = (l.map (fun x => f x * c)).sum := by
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, Int.zero_mul]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Int.add_mul, ih]

theorem listSum_neg {α : Type} (l : List α) (f : α → Int) :
    (l.map (fun x => -f x)).sum = -((l.map f).sum) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, Int.neg_zero]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Int.neg_add]

theorem listSum_dvd {α : Type} (m : Int) (l : List α) {f : α → Int}
    (h : ∀ x, m ∣ f x) : m ∣ (l.map f).sum := by
  induction l with
  | nil => exact Int.dvd_zero m
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact Int.dvd_add (h x) ih

theorem listSum_congr {α : Type} (l : List α) {f g : α → Int} (h : ∀ x, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  have : f = g := funext h
  rw [this]

theorem listSum_zero_of_not_mem {α : Type} [DecidableEq α] (p : α) (a : Int) :
    ∀ (l : List α), p ∉ l → (l.map (fun x => if x = p then a else 0)).sum = 0
  | [], _ => rfl
  | z :: zs, hp => by
    rw [List.map_cons, List.sum_cons]
    have hzp : z ≠ p := fun h => hp (h ▸ List.mem_cons_self)
    rw [if_neg hzp,
      listSum_zero_of_not_mem p a zs (fun h => hp (List.mem_cons_of_mem z h)),
      Int.zero_add]

theorem listSum_single {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (p : α), p ∈ l → ∀ (a : Int),
      (l.map (fun x => if x = p then a else 0)).sum = a
  | [], _, _, hp, _ => absurd hp List.not_mem_nil
  | y :: ys, hnd, p, hp, a => by
    have hy : y ∉ ys := (List.nodup_cons.mp hnd).1
    have hys : ys.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.map_cons, List.sum_cons]
    if hyp : y = p then
      subst hyp
      rw [if_pos rfl, listSum_zero_of_not_mem y a ys hy]
      exact Int.add_zero a
    else
      rw [if_neg hyp]
      have hp' : p ∈ ys := by
        cases List.mem_cons.mp hp with
        | inl h => exact absurd h.symm hyp
        | inr h => exact h
      rw [listSum_single ys hys p hp' a]
      exact Int.zero_add a

theorem listSum_swap {α β : Type} (l : List α) (m : List β) (f : α → β → Int) :
    (l.map (fun a => (m.map (f a)).sum)).sum =
      (m.map (fun b => (l.map (fun a => f a b)).sum)).sum := by
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    induction m with
    | nil => rfl
    | cons b bs ih =>
      rw [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Int.zero_add, ih]
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hinner : ∀ b, ((a :: as).map (fun a => f a b)).sum =
        f a b + (as.map (fun a => f a b)).sum := by
      intro b
      rw [List.map_cons, List.sum_cons]
    rw [listSum_congr m hinner,
      listSum_add m (fun b => f a b) (fun b => (as.map (fun a => f a b)).sum)]

/-! ## Sums over `Fin` -/

theorem sumI_add {n : Nat} (f g : Fin n → Int) :
    sumI (fun j => f j + g j) = sumI f + sumI g :=
  listSum_add (List.finRange n) f g

theorem sumI_subInt {n : Nat} (f g : Fin n → Int) :
    sumI (fun j => f j - g j) = sumI f - sumI g :=
  listSum_sub (List.finRange n) f g

theorem sumI_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumI (fun j => c * f j) = c * sumI f :=
  listSum_mul (List.finRange n) c f

theorem sumI_mul_out {n : Nat} (f : Fin n → Int) (c : Int) :
    sumI f * c = sumI (fun j => f j * c) :=
  listSum_mul_right (List.finRange n) f c

theorem sumI_neg {n : Nat} (f : Fin n → Int) :
    sumI (fun j => -f j) = -sumI f :=
  listSum_neg (List.finRange n) f

theorem sumI_dvd {n : Nat} (m : Int) {f : Fin n → Int} (h : ∀ j, m ∣ f j) :
    m ∣ sumI f :=
  listSum_dvd m (List.finRange n) h

theorem sumI_single {n : Nat} (p : Fin n) (a : Int) :
    sumI (fun j => if j = p then a else 0) = a :=
  listSum_single (List.finRange n) (List.nodup_finRange n) p (List.mem_finRange p) a

theorem sumI_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumI (fun a => sumI (fun b => f a b)) = sumI (fun b => sumI (fun a => f a b)) := by
  unfold sumI
  exact listSum_swap (List.finRange m) (List.finRange n) f

theorem sumI_add4 {n : Nat} (a b c d : Fin n → Int) :
    sumI (fun j => a j + b j + c j + d j) = sumI a + sumI b + sumI c + sumI d := by
  rw [sumI_add (fun j => a j + b j + c j) d, sumI_add (fun j => a j + b j) c, sumI_add a b]

/-- `uᵀ (A c) = cᵀ (Aᵀ u)`, with `A` given by its rows `cols`. -/
theorem sumI_bilinear {m n : Nat} (u : Fin n → Int) (a : Fin m → Int)
    (cols : Fin m → Fin n → Int) :
    sumI (fun t => u t * sumI (fun i => a i * cols i t)) =
      sumI (fun i => a i * sumI (fun t => u t * cols i t)) := by
  have hpull : ∀ t, u t * sumI (fun i => a i * cols i t) =
      sumI (fun i => u t * (a i * cols i t)) := by
    intro t
    exact (sumI_mul_left (u t) (fun i => a i * cols i t)).symm
  rw [sumI_congr hpull, sumI_swap]
  apply sumI_congr
  intro i
  have hassoc : ∀ t, u t * (a i * cols i t) = a i * (u t * cols i t) :=
    fun t => Int.mul_left_comm (u t) (a i) (cols i t)
  rw [sumI_congr hassoc, sumI_mul_left]

/-! ## Shifts of `S` -/

def δ {n : Nat} (o o' : Fin n) : Int := if o = o' then 1 else 0

def shift (k : Int) (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) : Int :=
  S o o' + k * δ o o'

/-- `S - 3 I`. -/
def Sm (S : Fin 42 → Fin 42 → Int) : Fin 42 → Fin 42 → Int := shift (-3) S

/-- `S + 4 I`. -/
def Sp (S : Fin 42 → Fin 42 → Int) : Fin 42 → Fin 42 → Int := shift 4 S

def mulM (A B : Fin 42 → Fin 42 → Int) (o o' : Fin 42) : Int :=
  sumI (fun w => A o w * B w o')

def mulV (A : Fin 42 → Fin 42 → Int) (v : Fin 42 → Int) (o : Fin 42) : Int :=
  sumI (fun w => A o w * v w)

def dot42 (u v : Fin 42 → Int) : Int := sumI (fun o => u o * v o)

/-- Linear combination `Σ_i c i · g i` of the seven rows of `G`. -/
def lin7 (c : Fin 7 → Int) (o : Fin 42) : Int := sumI (fun i => c i * g i o)

def congV (u v : Fin 42 → Int) : Prop := ∀ o, (7 : Int) ∣ u o - v o

/-- The (S) equation of an arbitrary quotient system.
    PROVED (choice-free), axioms [propext]. -/
theorem sys_S {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    sumI (fun w => S o w * S w o') + S o o' =
      (if o = o' then 12 else 0) - G o o' :=
  h.2.2.2.2.2.2.2.2.1 o o'

theorem entry_expand (a b d e p q : Int) :
    (a + p * d) * (b + q * e) =
      a * b + q * (a * e) + p * (d * b) + (p * q) * (d * e) := by
  simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

theorem pq_neg12 : (-3 : Int) * 4 = -12 := by decide

theorem sum_right_δ (f : Fin 42 → Int) (p : Fin 42) :
    sumI (fun w => f w * δ w p) = f p := by
  have h : sumI (fun w => f w * δ w p) =
      sumI (fun w => if w = p then f p else 0) := by
    apply sumI_congr
    intro w
    unfold δ
    if hw : w = p then
      rw [if_pos hw, if_pos hw, Int.mul_one, hw]
    else
      rw [if_neg hw, if_neg hw, Int.mul_zero]
  rw [h]
  exact sumI_single p (f p)

theorem sum_left_δ (f : Fin 42 → Int) (p : Fin 42) :
    sumI (fun w => δ p w * f w) = f p := by
  have h : sumI (fun w => δ p w * f w) =
      sumI (fun w => if w = p then f p else 0) := by
    apply sumI_congr
    intro w
    unfold δ
    if hw : p = w then
      have hw' : w = p := hw.symm
      rw [if_pos hw, if_pos hw', Int.one_mul, hw']
    else
      have hw' : w ≠ p := fun e => hw e.symm
      rw [if_neg hw, if_neg hw', Int.zero_mul]
  rw [h]
  exact sumI_single p (f p)

theorem sum_δδ (o o' : Fin 42) : sumI (fun w => δ o w * δ w o') = δ o o' := by
  have h : sumI (fun w => δ o w * δ w o') =
      sumI (fun w => if w = o then δ o o' else 0) := by
    apply sumI_congr
    intro w
    if hw : w = o then
      rw [if_pos hw]
      have hδ : δ o w = 1 := by
        unfold δ
        rw [if_pos hw.symm]
      rw [hδ, Int.one_mul, hw]
    else
      rw [if_neg hw]
      have hδ : δ o w = 0 := by
        unfold δ
        rw [if_neg (fun e => hw e.symm)]
      rw [hδ, Int.zero_mul]
  rw [h]
  exact sumI_single o (δ o o')

/-- `(S - 3 I)(S + 4 I) = S² + S - 12 I`, entrywise over `Int`. -/
theorem shifts_prod (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    mulM (Sm S) (Sp S) o o' =
      sumI (fun w => S o w * S w o') + S o o' - 12 * δ o o' := by
  unfold mulM Sm Sp shift
  have hex : ∀ w, (S o w + (-3) * δ o w) * (S w o' + 4 * δ w o') =
      S o w * S w o' + 4 * (S o w * δ w o') + (-3) * (δ o w * S w o') +
        (-12) * (δ o w * δ w o') := by
    intro w
    have h := entry_expand (S o w) (S w o') (δ o w) (δ w o') (-3) 4
    rw [pq_neg12] at h
    exact h
  rw [sumI_congr hex, sumI_add4]
  rw [sumI_mul_left 4, sum_right_δ (fun w => S o w) o']
  rw [sumI_mul_left (-3), sum_left_δ (fun w => S w o') o]
  rw [sumI_mul_left (-12), sum_δδ o o']
  omega

/-- `S² + S - 12 I = -G` for every quotient system, hence
    `(S - 3 I)(S + 4 I) = -G` over `Int`. -/
theorem prod_eq_negG {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    mulM (Sm S) (Sp S) o o' = -G o o' := by
  rw [shifts_prod]
  have hS := sys_S h o o'
  unfold δ
  if he : o = o' then
    rw [if_pos he] at hS
    rw [if_pos he]
    omega
  else
    rw [if_neg he] at hS
    rw [if_neg he]
    omega

/-- The two shifts differ by `7 I`. -/
theorem shift_gap (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    Sp S o o' - Sm S o o' = 7 * δ o o' := by
  unfold Sp Sm shift
  omega

theorem seven_dvd_seven : (7 : Int) ∣ 7 := Int.dvd_refl 7

/-- `S + 4 I ≡ S - 3 I` (mod 7).  On the diagonal the difference is 7, and 7 ∣ 7. -/
theorem shift_cong (S : Fin 42 → Fin 42 → Int) (o o' : Fin 42) :
    (7 : Int) ∣ Sp S o o' - Sm S o o' := by
  rw [shift_gap]
  unfold δ
  if h : o = o' then
    rw [if_pos h, show (7 : Int) * 1 = 7 by omega]
    exact seven_dvd_seven
  else
    rw [if_neg h, Int.mul_zero]
    exact Int.dvd_zero 7

theorem dvd_mul_left_of {m b c : Int} (h : m ∣ b) : m ∣ c * b :=
  Int.dvd_trans h (Int.dvd_mul_left c b)

theorem mulM_cong_right (M A B : Fin 42 → Fin 42 → Int)
    (h : ∀ p q, (7 : Int) ∣ A p q - B p q) (o o' : Fin 42) :
    (7 : Int) ∣ mulM M A o o' - mulM M B o o' := by
  unfold mulM
  rw [← sumI_subInt]
  apply sumI_dvd
  intro w
  have hsub : M o w * A w o' - M o w * B w o' = M o w * (A w o' - B w o') := by
    rw [Int.mul_sub]
  rw [hsub]
  exact dvd_mul_left_of (h w o')

/-- `(S - 3 I)² ≡ -G` (mod 7), entrywise. -/
theorem square_cong_negG {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o o' : Fin 42) :
    (7 : Int) ∣ mulM (Sm S) (Sm S) o o' - (-G o o') := by
  have hAB := mulM_cong_right (Sm S) (Sp S) (Sm S) (shift_cong S) o o'
  have hprod := prod_eq_negG h o o'
  obtain ⟨k, hk⟩ := hAB
  refine ⟨-k, ?_⟩
  omega

/-! ## The seven rows of `G` -/

def gramCheck (i j : Fin 7) : Bool :=
  sumI (fun o : Fin 42 => g i o * g j o) == (if i == j then 12 else 0)

/-- The 7×7 Gram identity.  This is not `kg_check`.
    PROVED (choice-free), axioms [propext]. -/
theorem gram_check :
    (List.finRange 7).all (fun i => (List.finRange 7).all (gramCheck i)) = true := by
  decide +kernel

/-- `Σ_o g i o * g j o = 12` on the diagonal and `0` off it. -/
theorem gram (i j : Fin 7) :
    sumI (fun o : Fin 42 => g i o * g j o) = if i = j then 12 else 0 := by
  have h0 := all_of_mem (p := fun c => (List.finRange 7).all (gramCheck c)) gram_check
    (List.mem_finRange i)
  have h : gramCheck i j = true := all_of_mem (p := gramCheck i) h0 (List.mem_finRange j)
  unfold gramCheck at h
  have hb : (if (i == j) = true then (12 : Int) else 0) = if i = j then 12 else 0 := by
    if hh : i = j then
      rw [if_pos (beq_iff_eq.mpr hh), if_pos hh]
    else
      rw [if_neg (fun e => hh (beq_iff_eq.mp e)), if_neg hh]
  rw [← hb]
  exact beq_iff_eq.mp h

/-- `12 * 3 = 36 ≡ 1` (mod 7).
    PROVED (choice-free), axioms [propext]. -/
theorem twelve_inv7 : (7 : Int) ∣ 12 * 3 - 1 := by decide

theorem mulV_G (v : Fin 42 → Int) (o : Fin 42) :
    mulV G v o = sumI (fun i : Fin 7 => g i o * dot42 (g i) v) := by
  unfold mulV dot42
  have hG : ∀ w, G o w = sumI (fun i => g i o * g i w) := fun _ => rfl
  rw [sumI_congr (fun w => by rw [hG w])]
  have hpull : ∀ w, sumI (fun i => g i o * g i w) * v w =
      sumI (fun i => (g i o * g i w) * v w) := fun w =>
    sumI_mul_out (fun i => g i o * g i w) (v w)
  rw [sumI_congr hpull]
  have hswap := sumI_swap (fun w i => (g i o * g i w) * v w)
  rw [hswap]
  apply sumI_congr
  intro i
  have hassoc : ∀ w, (g i o * g i w) * v w = g i o * (g i w * v w) := by
    intro w
    exact Int.mul_assoc _ _ _
  rw [sumI_congr hassoc, sumI_mul_left]

/-- `G v = Σ_i (g i · v) g i` over `Int`.  The image of `G` lies in the span of the seven rows. -/
theorem G_span (v : Fin 42 → Int) (o : Fin 42) :
    mulV G v o = lin7 (fun i => dot42 (g i) v) o := by
  rw [mulV_G, lin7]
  apply sumI_congr
  intro i
  exact Int.mul_comm _ _

theorem dot_scaled (i j : Fin 7) :
    dot42 (g i) (fun w => 3 * g j w) = 3 * (if i = j then 12 else 0) := by
  unfold dot42
  have h : ∀ w, g i w * (3 * g j w) = 3 * (g i w * g j w) :=
    fun w => Int.mul_left_comm (g i w) 3 (g j w)
  rw [sumI_congr h, sumI_mul_left, gram]

/-- `G (3 g_j) = 36 g_j` over `Int`. -/
theorem G_on_g (j : Fin 7) (o : Fin 42) :
    mulV G (fun w => 3 * g j w) o = 36 * g j o := by
  rw [mulV_G]
  have hdot : ∀ i, dot42 (g i) (fun w => 3 * g j w) = 3 * (if i = j then 12 else 0) :=
    fun i => dot_scaled i j
  rw [sumI_congr (fun i => by rw [hdot i])]
  have hpick : ∀ i, g i o * (3 * (if i = j then 12 else 0)) =
      if i = j then 36 * g j o else 0 := by
    intro i
    if hij : i = j then
      rw [if_pos hij, if_pos hij, hij]
      have h36 : (3 : Int) * 12 = 36 := by decide
      rw [h36]
      exact Int.mul_comm _ _
    else
      rw [if_neg hij, if_neg hij]
      exact Int.mul_zero (g i o)
  rw [sumI_congr hpick]
  exact sumI_single j (36 * g j o)

/-- Each row `g j` lies in the image of `G`: `G (3 g_j) ≡ g_j` (mod 7). -/
theorem g_in_image_G (j : Fin 7) :
    congV (mulV G (fun w => 3 * g j w)) (g j) := by
  intro o
  rw [G_on_g]
  refine ⟨5 * g j o, ?_⟩
  omega

theorem dot_lin (c : Fin 7 → Int) (j : Fin 7) :
    dot42 (g j) (lin7 c) = 12 * c j := by
  unfold dot42 lin7
  have hb := sumI_bilinear (g j) c (fun i o => g i o)
  rw [hb]
  have hgram : ∀ i, sumI (fun o => g j o * g i o) = if i = j then 12 else 0 := by
    intro i
    have hcomm : ∀ o, g j o * g i o = g i o * g j o := fun o => Int.mul_comm _ _
    rw [sumI_congr hcomm]
    exact gram i j
  rw [sumI_congr (fun i => by rw [hgram i])]
  have hpick : ∀ i, c i * (if i = j then 12 else 0) =
      if i = j then 12 * c j else 0 := by
    intro i
    if hij : i = j then
      rw [if_pos hij, if_pos hij, hij]
      exact Int.mul_comm _ _
    else
      rw [if_neg hij, if_neg hij, Int.mul_zero]
  rw [sumI_congr hpick, sumI_single]

theorem dot_dvd {u v : Fin 42 → Int} (h : congV v (fun _ => 0)) :
    (7 : Int) ∣ dot42 u v := by
  unfold dot42
  apply sumI_dvd
  intro o
  have ho : (7 : Int) ∣ v o - 0 := h o
  have hz : v o - 0 = v o := by omega
  rw [hz] at ho
  exact dvd_mul_left_of ho

/-- The seven rows are linearly independent over divisibility by 7. -/
theorem g_indep (c : Fin 7 → Int) (h : congV (lin7 c) (fun _ => 0)) (j : Fin 7) :
    (7 : Int) ∣ c j := by
  have hdot : (7 : Int) ∣ dot42 (g j) (lin7 c) := dot_dvd h
  rw [dot_lin] at hdot
  obtain ⟨k, hk⟩ := hdot
  refine ⟨3 * k - 5 * c j, ?_⟩
  omega

/-- Seven independent vectors of the coordinate space, named as a lower bound.
    No rank function. -/
def SevenInImage (A : Fin 42 → Fin 42 → Int) : Prop :=
  (∀ c : Fin 7 → Int, congV (lin7 c) (fun _ => (0 : Int)) → ∀ j : Fin 7, (7 : Int) ∣ c j) ∧
  (∀ j : Fin 7, ∃ v : Fin 42 → Int, congV (mulV A v) (fun o => g j o))

theorem mulV_lincomb (A : Fin 42 → Fin 42 → Int) (c : Fin 7 → Int)
    (cols : Fin 7 → Fin 42 → Int) (o : Fin 42) :
    mulV A (fun w => sumI (fun i => c i * cols i w)) o =
      sumI (fun i => c i * mulV A (cols i) o) := by
  unfold mulV
  have hb := sumI_bilinear (fun w => A o w) c cols
  have hcomm : ∀ w i, A o w * (c i * cols i w) = c i * (A o w * cols i w) :=
    fun w i => Int.mul_left_comm (A o w) (c i) (cols i w)
  have hL : sumI (fun w => A o w * sumI (fun i => c i * cols i w)) =
      sumI (fun w => sumI (fun i => A o w * (c i * cols i w))) := by
    apply sumI_congr
    intro w
    exact (sumI_mul_left (A o w) (fun i => c i * cols i w)).symm
  rw [hL]
  have hswap := sumI_swap (fun w i => A o w * (c i * cols i w))
  rw [hswap]
  apply sumI_congr
  intro i
  rw [sumI_congr (fun w => hcomm w i), sumI_mul_left]

/-- Every linear combination of the seven rows lies in the image of `G` modulo 7.
    Together with `G_span` and `g_indep`, the image of `G` is exactly that
    7-dimensional span.  This is rank_7(G) = 7, with no rank function. -/
theorem span_in_image_G (c : Fin 7 → Int) :
    ∃ v : Fin 42 → Int, congV (mulV G v) (lin7 c) := by
  let cols : Fin 7 → Fin 42 → Int := fun i w => 3 * g i w
  refine ⟨fun w => sumI (fun i => c i * cols i w), ?_⟩
  intro o
  have hmul := mulV_lincomb G c cols o
  have hcol : ∀ i, mulV G (cols i) o = 36 * g i o := fun i => G_on_g i o
  rw [hmul]
  rw [sumI_congr (fun i => by rw [hcol i])]
  unfold lin7
  rw [← sumI_subInt]
  apply sumI_dvd
  intro i
  have hdiff : c i * (36 * g i o) - c i * g i o = (7 * 5) * (c i * g i o) := by
    have e36 : (36 : Int) = 7 * 5 + 1 := by decide
    rw [e36, Int.add_mul, Int.one_mul, Int.mul_add]
    have hcancel : c i * ((7 * 5) * g i o) + c i * g i o - c i * g i o =
        c i * ((7 * 5) * g i o) := by omega
    rw [hcancel, Int.mul_left_comm]
  rw [hdiff]
  refine ⟨5 * (c i * g i o), Int.mul_assoc 7 5 (c i * g i o)⟩

theorem sevenInImage_G : SevenInImage G := by
  refine ⟨g_indep, ?_⟩
  intro j
  exact ⟨fun w => 3 * g j w, g_in_image_G j⟩

/-! ## The same seven vectors lie in the image of `S - 3 I` -/

theorem mulV_assoc (A B : Fin 42 → Fin 42 → Int) (v : Fin 42 → Int) (o : Fin 42) :
    mulV (mulM A B) v o = mulV A (mulV B v) o := by
  unfold mulV mulM
  have hpull : ∀ w, sumI (fun u => A o u * B u w) * v w =
      sumI (fun u => (A o u * B u w) * v w) := fun w =>
    sumI_mul_out (fun u => A o u * B u w) (v w)
  rw [sumI_congr hpull]
  have hswap := sumI_swap (fun w u => (A o u * B u w) * v w)
  rw [hswap]
  apply sumI_congr
  intro u
  have hassoc : ∀ w, (A o u * B u w) * v w = A o u * (B u w * v w) := fun w =>
    Int.mul_assoc _ _ _
  rw [sumI_congr hassoc, sumI_mul_left]

theorem mulV_cong (A B : Fin 42 → Fin 42 → Int) (v : Fin 42 → Int)
    (h : ∀ p q, (7 : Int) ∣ A p q - B p q) : congV (mulV A v) (mulV B v) := by
  intro o
  unfold mulV
  rw [← sumI_subInt]
  apply sumI_dvd
  intro w
  have hsub : A o w * v w - B o w * v w = (A o w - B o w) * v w := by
    rw [Int.sub_mul]
  rw [hsub]
  exact Int.dvd_trans (h o w) (Int.dvd_mul_right (A o w - B o w) (v w))

theorem congV_symm {u v : Fin 42 → Int} (h : congV u v) : congV v u := by
  intro o
  obtain ⟨k, hk⟩ := h o
  refine ⟨-k, ?_⟩
  omega

theorem congV_trans {a b c : Fin 42 → Int} (h1 : congV a b) (h2 : congV b c) : congV a c := by
  intro o
  obtain ⟨k, hk⟩ := h1 o
  obtain ⟨m, hm⟩ := h2 o
  refine ⟨k + m, ?_⟩
  omega

theorem congV_of_common {a b c : Fin 42 → Int} (h1 : congV a b) (h2 : congV a c) :
    congV b c :=
  congV_trans (congV_symm h1) h2

theorem square_mat_cong {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (p q : Fin 42) :
    (7 : Int) ∣ mulM (Sm S) (Sm S) p q - (fun o o' => -G o o') p q :=
  square_cong_negG h p q

/-- `G v ≡ (S - 3 I) (- (S - 3 I) v)` (mod 7), so the image of `G` is contained
    in the image of `S - 3 I`. -/
theorem image_G_in_Sm {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (v : Fin 42 → Int) :
    congV (mulV G v)
      (mulV (Sm S) (fun o => -mulV (Sm S) v o)) := by
  have hsq : congV (mulV (mulM (Sm S) (Sm S)) v) (mulV (fun o o' => -G o o') v) :=
    mulV_cong _ _ v (square_mat_cong h)
  have hassoc : congV (mulV (Sm S) (mulV (Sm S) v)) (mulV (fun o o' => -G o o') v) := by
    have heq : ∀ o, mulV (mulM (Sm S) (Sm S)) v o = mulV (Sm S) (mulV (Sm S) v) o :=
      fun o => mulV_assoc (Sm S) (Sm S) v o
    intro o
    rw [← heq o]
    exact hsq o
  have hnegG : ∀ o, mulV (fun o o' => -G o o') v o = -mulV G v o := by
    intro o
    unfold mulV
    rw [← sumI_neg]
    apply sumI_congr
    intro w
    exact Int.neg_mul (G o w) (v w)
  have hnegSm : ∀ o, mulV (Sm S) (fun t => -mulV (Sm S) v t) o =
      -mulV (Sm S) (mulV (Sm S) v) o := by
    intro o
    unfold mulV
    rw [← sumI_neg]
    apply sumI_congr
    intro w
    exact Int.mul_neg (Sm S o w) (mulV (Sm S) v w)
  intro o
  have h1 := hassoc o
  rw [hnegG o] at h1
  obtain ⟨k, hk⟩ := h1
  refine ⟨k, ?_⟩
  rw [hnegSm o]
  omega

theorem g_in_image_Sm {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (j : Fin 7) :
    ∃ v : Fin 42 → Int, congV (mulV (Sm S) v) (fun o => g j o) := by
  let v3 : Fin 42 → Int := fun w => 3 * g j w
  refine ⟨fun o => -mulV (Sm S) v3 o, ?_⟩
  exact congV_symm (congV_of_common (g_in_image_G j) (image_G_in_Sm h v3))

/-- Rank of `S - 3 I` over divisibility by 7 is at least 7: the seven independent
    rows of `G` lie in its image. -/
theorem sevenInImage_Sm {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) : SevenInImage (Sm S) :=
  ⟨g_indep, g_in_image_Sm h⟩

/-! ## The twelve subcases

The bound is a property of every `QuotientSystem`.  The partner equations of
`remainingSubcases10` (the case-1 triples `Z2_c1_s{3,4,24,25,26,44,60}` and the
case-0 triples `Z2_c0_s{2,6,45,46,72}`) fix two adjacency entries of a residual.
They are not an input to `sevenInImage_Sm`.  Any such residual is a quotient
system by `quotient_forward`, so the same seven vectors lie in the image of its
`Sg - 3 I`.  The bound does not refute any of the twelve subcases.  hZ2 stays
PENDING.
-/

theorem subcase10_not_refuted
    (c : Fin 84 × Fin 84 × Fin 84)
    (_hc : c ∈ remainingSubcases10)
    {X : Matrix 84 84} (hC : FlipConway X)
    (_hp : PartnerAt X c.1)
    (_hq : PairAt X c.2.1 c.2.2) :
    SevenInImage (Sm (Sg X)) :=
  sevenInImage_Sm (quotient_forward hC.1 hC.2)

/-! ## Axiom audit -/

#print axioms listSum_add
#print axioms listSum_sub
#print axioms listSum_mul
#print axioms listSum_mul_right
#print axioms listSum_neg
#print axioms listSum_dvd
#print axioms listSum_congr
#print axioms listSum_zero_of_not_mem
#print axioms listSum_single
#print axioms listSum_swap
#print axioms sumI_add
#print axioms sumI_subInt
#print axioms sumI_mul_left
#print axioms sumI_mul_out
#print axioms sumI_neg
#print axioms sumI_dvd
#print axioms sumI_single
#print axioms sumI_swap
#print axioms sumI_add4
#print axioms sumI_bilinear
#print axioms sys_S
#print axioms entry_expand
#print axioms pq_neg12
#print axioms sum_right_δ
#print axioms sum_left_δ
#print axioms sum_δδ
#print axioms shifts_prod
#print axioms prod_eq_negG
#print axioms shift_gap
#print axioms seven_dvd_seven
#print axioms shift_cong
#print axioms dvd_mul_left_of
#print axioms mulM_cong_right
#print axioms square_cong_negG
#print axioms gram_check
#print axioms gram
#print axioms twelve_inv7
#print axioms mulV_G
#print axioms G_span
#print axioms dot_scaled
#print axioms G_on_g
#print axioms g_in_image_G
#print axioms dot_lin
#print axioms dot_dvd
#print axioms g_indep
#print axioms mulV_lincomb
#print axioms span_in_image_G
#print axioms sevenInImage_G
#print axioms mulV_assoc
#print axioms mulV_cong
#print axioms congV_symm
#print axioms congV_trans
#print axioms congV_of_common
#print axioms square_mat_cong
#print axioms image_G_in_Sm
#print axioms g_in_image_Sm
#print axioms sevenInImage_Sm
#print axioms subcase10_not_refuted

end Z2QuotientMod7
end Matrix99
