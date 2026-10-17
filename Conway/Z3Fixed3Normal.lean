/-
  Conway/Z3Fixed3Normal.lean

  Symmetry breaking for the 35 x 35 fixed-3 orbit matrix (`Z3Fixed3OrbitMatrix`).

  * `relabel`: relabelling the orbits by a permutation that fixes the three
    fixed points 0, 1, 2 gives another `Z3Fixed3OrbitMatrix` with the same
    trace (`trace_relabel`).
  * `permOfList`: such a permutation from a duplicate-free list of the 32
    non-fixed orbits.
  * `exists_blockNormal`: every matrix can be relabelled so that the
    neighbour orbits of the fixed point a ∈ {0, 1, 2} are 3 + 4a, ..., 6 + 4a
    (`BlockNormal`); the 20 remaining orbits 15, ..., 34 have no fixed
    neighbour.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.Z3Fixed3Trace

namespace Matrix99
open ConwayOrbit

namespace Z3Fixed3OrbitMatrix
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_eq_single zero_fun_sumFin)

/-! ## Relabelling -/

/-- A permutation of the 35 orbits fixing the fixed points 0, 1, 2. -/
structure Perm35 where
  π : Fin 35 → Fin 35
  inj : ∀ a b, π a = π b → a = b
  surj : ∀ y, ∃ x, π x = y
  fix : ∀ i : Fin 35, i.val < 3 → π i = i

theorem Perm35.lt3_iff (σ : Perm35) (i : Fin 35) : (σ.π i).val < 3 ↔ i.val < 3 := by
  constructor
  · intro h
    have e : σ.π i = i := σ.inj _ _ (σ.fix (σ.π i) h)
    rw [← e]; exact h
  · intro h; rw [σ.fix i h]; exact h

theorem Perm35.size (σ : Perm35) (i : Fin 35) :
    z3Fixed3OrbitSizes (σ.π i) = z3Fixed3OrbitSizes i := by
  unfold z3Fixed3OrbitSizes
  if h : i.val < 3 then
    rw [if_pos h, if_pos ((σ.lt3_iff i).mpr h)]
  else
    rw [if_neg h, if_neg (fun h' => h ((σ.lt3_iff i).mp h'))]

theorem foldl35_eq (f : Fin 35 → Nat) :
    (List.finRange 35).foldl (fun acc j => acc + f j) 0 = sumFin f :=
  (sumFin_eq_foldl f).symm

/-- Relabel the orbits: `B' i j = B (π i) (π j)`. -/
def relabel (M : Z3Fixed3OrbitMatrix) (σ : Perm35) : Z3Fixed3OrbitMatrix where
  B := fun i j => M.B (σ.π i) (σ.π j)
  row_sum := fun i => by
    show (List.finRange 35).foldl (fun acc j => acc + M.B (σ.π i) (σ.π j)) 0 = 14
    rw [foldl35_eq (fun j => M.B (σ.π i) (σ.π j)),
      sumFin_comp_eq σ.π σ.inj σ.surj (fun j => M.B (σ.π i) j)]
    exact row_sf M (σ.π i)
  degree_symmetry := fun i j => by
    show z3Fixed3OrbitSizes i * M.B (σ.π i) (σ.π j) =
      z3Fixed3OrbitSizes j * M.B (σ.π j) (σ.π i)
    rw [← σ.size i, ← σ.size j]
    exact M.degree_symmetry (σ.π i) (σ.π j)
  srg_equation := fun i j => by
    show (List.finRange 35).foldl
        (fun acc k => acc + M.B (σ.π i) (σ.π k) * M.B (σ.π k) (σ.π j)) 0 +
        M.B (σ.π i) (σ.π j) = 12 * delta35 i j + 2 * z3Fixed3OrbitSizes j
    rw [foldl35_eq (fun k => M.B (σ.π i) (σ.π k) * M.B (σ.π k) (σ.π j)),
      sumFin_comp_eq σ.π σ.inj σ.surj (fun k => M.B (σ.π i) k * M.B k (σ.π j)),
      srg_sf M (σ.π i) (σ.π j), σ.size j]
    unfold delta35
    if hij : i = j then
      rw [if_pos (congrArg σ.π hij), if_pos hij]
    else
      rw [if_neg (fun e => hij (σ.inj i j e)), if_neg hij]
  diag_parity := fun i => M.diag_parity (σ.π i)
  diag_fixed := fun i hi => M.diag_fixed (σ.π i) ((σ.lt3_iff i).mpr hi)
  entry_bound := fun i j => by
    show M.B (σ.π i) (σ.π j) ≤ z3Fixed3OrbitSizes j
    rw [← σ.size j]
    exact M.entry_bound (σ.π i) (σ.π j)

theorem relabel_B (M : Z3Fixed3OrbitMatrix) (σ : Perm35) (i j : Fin 35) :
    (M.relabel σ).B i j = M.B (σ.π i) (σ.π j) := rfl

theorem trace_relabel (M : Z3Fixed3OrbitMatrix) (σ : Perm35) :
    topologicalTrace35 (M.relabel σ).B = topologicalTrace35 M.B := by
  rw [trace_sf, trace_sf]
  exact sumFin_comp_eq σ.π σ.inj σ.surj (fun k => M.B k k)

/-! ## Permutations from lists of the non-fixed orbits -/

theorem getElem_inj_of_nodup {α : Type} : ∀ (l : List α), l.Nodup →
    ∀ (m n : Nat) (hm : m < l.length) (hn : n < l.length), l[m] = l[n] → m = n
  | [], _, m, _, hm, _, _ => absurd hm (by simp)
  | x :: xs, _, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, n + 1, _, hn, h => by
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hn' : n < xs.length := by simp only [List.length_cons] at hn; omega
    have : x = xs[n] := h
    exact absurd (this ▸ List.getElem_mem hn') hx
  | x :: xs, hnd, m + 1, 0, hm, _, h => by
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hm' : m < xs.length := by simp only [List.length_cons] at hm; omega
    have : xs[m] = x := h
    exact absurd (this ▸ List.getElem_mem hm') hx
  | x :: xs, hnd, m + 1, n + 1, hm, hn, h => by
    have hm' : m < xs.length := by simp only [List.length_cons] at hm; omega
    have hn' : n < xs.length := by simp only [List.length_cons] at hn; omega
    have := getElem_inj_of_nodup xs (List.nodup_cons.mp hnd).2 m n hm' hn' h
    omega

/-- The permutation sending orbit `3 + t` to `L[t]`. -/
def permOfList (L : List (Fin 35)) (hlen : L.length = 32) (hnd : L.Nodup)
    (hge : ∀ a ∈ L, 3 ≤ a.val) (hall : ∀ a : Fin 35, 3 ≤ a.val → a ∈ L) : Perm35 where
  π := fun i => if h : i.val < 3 then i else L[i.val - 3]'(by have := i.isLt; omega)
  inj := by
    intro a b hab
    if ha : a.val < 3 then
      if hb : b.val < 3 then
        rw [dif_pos ha, dif_pos hb] at hab; exact hab
      else
        rw [dif_pos ha, dif_neg hb] at hab
        have := hge (L[b.val - 3]'(by have := b.isLt; omega)) (List.getElem_mem _)
        rw [← hab] at this; omega
    else
      if hb : b.val < 3 then
        rw [dif_neg ha, dif_pos hb] at hab
        have := hge (L[a.val - 3]'(by have := a.isLt; omega)) (List.getElem_mem _)
        rw [hab] at this; omega
      else
        rw [dif_neg ha, dif_neg hb] at hab
        have := getElem_inj_of_nodup L hnd _ _ _ _ hab
        apply Fin.ext; omega
  surj := by
    intro y
    if hy : y.val < 3 then
      exact ⟨y, dif_pos hy⟩
    else
      obtain ⟨n, hn, hget⟩ := List.getElem_of_mem (hall y (by omega))
      refine ⟨⟨n + 3, by omega⟩, ?_⟩
      show (if h : n + 3 < 3 then _ else L[n + 3 - 3]'_) = y
      rw [dif_neg (by omega)]
      simp only [Nat.add_sub_cancel]
      exact hget
  fix := fun i hi => dif_pos hi

theorem permOfList_apply (L : List (Fin 35)) (hlen : L.length = 32) (hnd : L.Nodup)
    (hge : ∀ a ∈ L, 3 ≤ a.val) (hall : ∀ a : Fin 35, 3 ≤ a.val → a ∈ L)
    (i : Fin 35) (hi : 3 ≤ i.val) :
    (permOfList L hlen hnd hge hall).π i = L[i.val - 3]'(by have := i.isLt; omega) := by
  show (if h : i.val < 3 then i else L[i.val - 3]'_) = _
  rw [dif_neg (by omega)]

/-! ## List helpers -/

theorem filter_len {n : Nat} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = sumFin (fun k => if p k = true then 1 else 0) := by
  unfold sumFin
  have key : ∀ l : List (Fin n), (l.filter p).length =
      (l.map (fun k => if p k = true then 1 else 0)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      if h : p x = true then
        rw [if_pos h, if_pos h, List.length_cons, ih]; omega
      else
        rw [if_neg h, if_neg h, ih]; omega
  exact key _

theorem nodup_app {α : Type} (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hd : ∀ x, x ∈ l1 → x ∈ l2 → False) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    have hxs : xs.Nodup := (List.nodup_cons.mp h1).2
    have hx : x ∉ xs := (List.nodup_cons.mp h1).1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hxs (fun a ha hb => hd a (List.mem_cons_of_mem _ ha) hb)⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hx h
    · exact hd x List.mem_cons_self h

theorem getElem_app_left {α : Type} : ∀ (l1 l2 : List α) (t : Nat)
    (h : t < (l1 ++ l2).length), t < l1.length → (l1 ++ l2)[t] ∈ l1
  | [], _, _, _, ht => absurd ht (by simp)
  | x :: xs, l2, 0, _, _ => List.mem_cons_self
  | x :: xs, l2, t + 1, h, ht => by
    have h' : t < (xs ++ l2).length := by
      simp only [List.cons_append, List.length_cons] at h; omega
    have ht' : t < xs.length := by simp only [List.length_cons] at ht; omega
    exact List.mem_cons_of_mem _ (getElem_app_left xs l2 t h' ht')

theorem getElem_app_right {α : Type} : ∀ (l1 l2 : List α) (t : Nat)
    (h : t < (l1 ++ l2).length), l1.length ≤ t → (l1 ++ l2)[t] ∈ l2
  | [], l2, t, h, _ => List.getElem_mem h
  | x :: xs, l2, 0, _, ht => absurd ht (by simp)
  | x :: xs, l2, t + 1, h, ht => by
    have h' : t < (xs ++ l2).length := by
      simp only [List.cons_append, List.length_cons] at h; omega
    have ht' : xs.length ≤ t := by simp only [List.length_cons] at ht; omega
    exact getElem_app_right xs l2 t h' ht'

/-! ## Block layout of the neighbour orbits -/

/-- 0, 1, 2: the orbit is a neighbour orbit of that fixed point; 3: none. -/
def blockId (M : Z3Fixed3OrbitMatrix) (k : Fin 35) : Nat :=
  if M.B 0 k = 3 then 0 else if M.B 1 k = 3 then 1 else if M.B 2 k = 3 then 2 else 3

/-- Target block of position `k`. -/
def bpos (k : Fin 35) : Nat :=
  if k.val < 7 then 0 else if k.val < 11 then 1 else if k.val < 15 then 2 else 3

def BlockNormal (M : Z3Fixed3OrbitMatrix) : Prop :=
  ∀ k : Fin 35, 3 ≤ k.val → blockId M k = bpos k

theorem blockId_relabel (M : Z3Fixed3OrbitMatrix) (σ : Perm35) (k : Fin 35) :
    blockId (M.relabel σ) k = blockId M (σ.π k) := by
  unfold blockId
  rw [relabel_B, relabel_B, relabel_B, σ.fix 0 (by decide), σ.fix 1 (by decide),
    σ.fix 2 (by decide)]

theorem blockId_le (M : Z3Fixed3OrbitMatrix) (k : Fin 35) : blockId M k ≤ 3 := by
  unfold blockId
  if h0 : M.B 0 k = 3 then rw [if_pos h0]; omega
  else if h1 : M.B 1 k = 3 then rw [if_neg h0, if_pos h1]; omega
  else if h2 : M.B 2 k = 3 then rw [if_neg h0, if_neg h1, if_pos h2]; omega
  else rw [if_neg h0, if_neg h1, if_neg h2]; exact Nat.le_refl 3

def blk (M : Z3Fixed3OrbitMatrix) (c : Nat) : List (Fin 35) :=
  (List.finRange 35).filter (fun k => decide (3 ≤ k.val ∧ blockId M k = c))

theorem mem_blk (M : Z3Fixed3OrbitMatrix) (c : Nat) (k : Fin 35) :
    k ∈ blk M c ↔ 3 ≤ k.val ∧ blockId M k = c := by
  unfold blk
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange k, h⟩⟩

theorem blk_nodup (M : Z3Fixed3OrbitMatrix) (c : Nat) : (blk M c).Nodup :=
  (List.nodup_finRange 35).filter _

/-- Indicator of block `c` among the non-fixed orbits. -/
theorem blk_len_eq (M : Z3Fixed3OrbitMatrix) (c : Nat) :
    (blk M c).length = sumFin (fun k : Fin 35 =>
      if 3 ≤ k.val ∧ blockId M k = c then 1 else 0) := by
  unfold blk
  rw [filter_len]
  apply sumFin_congr; intro k
  if h : 3 ≤ k.val ∧ blockId M k = c then
    rw [if_pos (decide_eq_true h), if_pos h]
  else
    rw [if_neg (fun e => h (of_decide_eq_true e)), if_neg h]

theorem blk_len_fixed (M : Z3Fixed3OrbitMatrix) (a : Fin 35) (ha : a.val < 3) :
    (blk M a.val).length = 4 := by
  rw [blk_len_eq, ← nbr_count M ha]
  unfold tail
  apply sumFin_congr; intro k
  if hk : k.val < 3 then
    rw [if_pos hk, if_neg (fun h => by omega)]
  else
    rw [if_neg hk]
    have hnb := nb_le_one M hk
    unfold nb at hnb
    have a0 := adj3_le_one M 0 k; have a1 := adj3_le_one M 1 k; have a2 := adj3_le_one M 2 k
    unfold adj3 at hnb a0 a1 a2 ⊢
    have hc : a = 0 ∨ a = 1 ∨ a = 2 := by
      have : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    unfold blockId
    rcases hc with rfl | rfl | rfl
    · if h0 : M.B 0 k = 3 then
        rw [if_pos h0, if_pos ⟨by omega, rfl⟩, if_pos h0]
      else
        rw [if_neg h0, if_neg h0]
        if h1 : M.B 1 k = 3 then rw [if_pos h1, if_neg (fun h => by omega)]
        else
          rw [if_neg h1]
          if h2 : M.B 2 k = 3 then rw [if_pos h2, if_neg (fun h => by omega)]
          else rw [if_neg h2, if_neg (fun h => by omega)]
    · if h0 : M.B 0 k = 3 then
        have n1 : ¬ M.B 1 k = 3 := fun h1 => by rw [if_pos h0, if_pos h1] at hnb; omega
        rw [if_pos h0, if_neg (fun h => by omega), if_neg n1]
      else
        rw [if_neg h0]
        if h1 : M.B 1 k = 3 then rw [if_pos h1, if_pos ⟨by omega, rfl⟩, if_pos h1]
        else
          rw [if_neg h1, if_neg h1]
          if h2 : M.B 2 k = 3 then rw [if_pos h2, if_neg (fun h => by omega)]
          else rw [if_neg h2, if_neg (fun h => by omega)]
    · if h0 : M.B 0 k = 3 then
        have n2 : ¬ M.B 2 k = 3 := fun h2 => by rw [if_pos h0, if_pos h2] at hnb; omega
        rw [if_pos h0, if_neg (fun h => by omega), if_neg n2]
      else
        rw [if_neg h0]
        if h1 : M.B 1 k = 3 then
          have n2 : ¬ M.B 2 k = 3 := fun h2 => by rw [if_pos h1, if_pos h2] at hnb; omega
          rw [if_pos h1, if_neg (fun h => by omega), if_neg n2]
        else
          rw [if_neg h1]
          if h2 : M.B 2 k = 3 then rw [if_pos h2, if_pos ⟨by omega, rfl⟩, if_pos h2]
          else rw [if_neg h2, if_neg (fun h => by omega), if_neg h2]

theorem ite_and_pos {P Q : Prop} [Decidable P] [Decidable Q] (h : P) (a b : Nat) :
    (if P ∧ Q then a else b) = (if Q then a else b) := by
  if hq : Q then rw [if_pos ⟨h, hq⟩, if_pos hq]
  else rw [if_neg (fun e => hq e.2), if_neg hq]

theorem blk_len_total (M : Z3Fixed3OrbitMatrix) :
    (blk M 0).length + (blk M 1).length + (blk M 2).length + (blk M 3).length = 32 := by
  rw [blk_len_eq, blk_len_eq, blk_len_eq, blk_len_eq, ← sumFin_add, ← sumFin_add,
    ← sumFin_add]
  have hpt : ∀ k : Fin 35, ((if 3 ≤ k.val ∧ blockId M k = 0 then 1 else 0) +
      (if 3 ≤ k.val ∧ blockId M k = 1 then 1 else 0) +
      (if 3 ≤ k.val ∧ blockId M k = 2 then 1 else 0) +
      (if 3 ≤ k.val ∧ blockId M k = 3 then 1 else 0)) =
      (if k.val < 3 then 0 else 1) := by
    intro k
    have hb := blockId_le M k
    if hk : k.val < 3 then
      rw [if_pos hk, if_neg (fun h => by omega), if_neg (fun h => by omega),
        if_neg (fun h => by omega), if_neg (fun h => by omega)]
    else
      have hk' : 3 ≤ k.val := by omega
      rw [if_neg hk, ite_and_pos hk', ite_and_pos hk', ite_and_pos hk', ite_and_pos hk']
      have hc : blockId M k = 0 ∨ blockId M k = 1 ∨ blockId M k = 2 ∨ blockId M k = 3 := by
        omega
      rcases hc with h | h | h | h <;> rw [h] <;> decide
  rw [sumFin_congr hpt]
  decide

/-- The non-fixed orbits sorted into the four blocks. -/
def blockList (M : Z3Fixed3OrbitMatrix) : List (Fin 35) :=
  blk M 0 ++ blk M 1 ++ blk M 2 ++ blk M 3

theorem blockList_len (M : Z3Fixed3OrbitMatrix) : (blockList M).length = 32 := by
  unfold blockList
  rw [List.length_append, List.length_append, List.length_append]
  exact blk_len_total M

theorem blockList_mem (M : Z3Fixed3OrbitMatrix) (a : Fin 35) :
    a ∈ blockList M ↔ 3 ≤ a.val := by
  unfold blockList
  rw [List.mem_append, List.mem_append, List.mem_append, mem_blk, mem_blk, mem_blk, mem_blk]
  have hb := blockId_le M a
  constructor
  · rintro (((h | h) | h) | h) <;> exact h.1
  · intro h
    have hc : blockId M a = 0 ∨ blockId M a = 1 ∨ blockId M a = 2 ∨ blockId M a = 3 := by
      omega
    rcases hc with e | e | e | e
    · exact Or.inl (Or.inl (Or.inl ⟨h, e⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h, e⟩))
    · exact Or.inl (Or.inr ⟨h, e⟩)
    · exact Or.inr ⟨h, e⟩

theorem blockList_nodup (M : Z3Fixed3OrbitMatrix) : (blockList M).Nodup := by
  unfold blockList
  have d : ∀ c c' : Nat, c ≠ c' → ∀ x, x ∈ blk M c → x ∈ blk M c' → False := by
    intro c c' hcc x h1 h2
    exact hcc (((mem_blk M c x).mp h1).2.symm.trans ((mem_blk M c' x).mp h2).2)
  apply nodup_app _ _ _ (blk_nodup M 3)
  · intro x hx h3
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact d 0 3 (by decide) x hx h3
      · exact d 1 3 (by decide) x hx h3
    · exact d 2 3 (by decide) x hx h3
  apply nodup_app _ _ _ (blk_nodup M 2)
  · intro x hx h2
    rcases List.mem_append.mp hx with hx | hx
    · exact d 0 2 (by decide) x hx h2
    · exact d 1 2 (by decide) x hx h2
  exact nodup_app _ _ (blk_nodup M 0) (blk_nodup M 1) (d 0 1 (by decide))

theorem blk_len_c (M : Z3Fixed3OrbitMatrix) (c : Nat) (hc : c < 3) : (blk M c).length = 4 :=
  blk_len_fixed M ⟨c, by omega⟩ hc

theorem get4 {α : Type} (b0 b1 b2 b3 : List α) (h0 : b0.length = 4) (h1 : b1.length = 4)
    (h2 : b2.length = 4) (t : Nat) (ht : t < (b0 ++ b1 ++ b2 ++ b3).length) :
    ((b0 ++ b1 ++ b2 ++ b3)[t] ∈ b0 ∧ t < 4) ∨
    ((b0 ++ b1 ++ b2 ++ b3)[t] ∈ b1 ∧ 4 ≤ t ∧ t < 8) ∨
    ((b0 ++ b1 ++ b2 ++ b3)[t] ∈ b2 ∧ 8 ≤ t ∧ t < 12) ∨
    ((b0 ++ b1 ++ b2 ++ b3)[t] ∈ b3 ∧ 12 ≤ t) := by
  have l01 : (b0 ++ b1).length = 8 := by rw [List.length_append, h0, h1]
  have l012 : (b0 ++ b1 ++ b2).length = 12 := by rw [List.length_append, l01, h2]
  if t12 : t < 12 then
    rw [List.getElem_append_left (by rw [l012]; exact t12)]
    if t8 : t < 8 then
      rw [List.getElem_append_left (by rw [l01]; exact t8)]
      if t4 : t < 4 then
        rw [List.getElem_append_left (by rw [h0]; exact t4)]
        exact Or.inl ⟨List.getElem_mem _, t4⟩
      else
        rw [List.getElem_append_right (by rw [h0]; omega)]
        exact Or.inr (Or.inl ⟨List.getElem_mem _, by omega, t8⟩)
    else
      rw [List.getElem_append_right (by rw [l01]; omega)]
      exact Or.inr (Or.inr (Or.inl ⟨List.getElem_mem _, by omega, t12⟩))
  else
    rw [List.getElem_append_right (by rw [l012]; omega)]
    exact Or.inr (Or.inr (Or.inr ⟨List.getElem_mem _, by omega⟩))

/-- Position `3 + t` of the block layout lies in block `bpos`. -/
theorem blockList_get (M : Z3Fixed3OrbitMatrix) (k : Fin 35) (hk : 3 ≤ k.val) :
    blockId M ((blockList M)[k.val - 3]'(by rw [blockList_len]; have := k.isLt; omega)) =
      bpos k := by
  have hk35 := k.isLt
  have hg := get4 (blk M 0) (blk M 1) (blk M 2) (blk M 3) (blk_len_c M 0 (by decide))
    (blk_len_c M 1 (by decide)) (blk_len_c M 2 (by decide)) (k.val - 3)
    (by have := blockList_len M; unfold blockList at this; omega)
  unfold bpos
  rcases hg with ⟨hm, ht⟩ | ⟨hm, ht⟩ | ⟨hm, ht⟩ | ⟨hm, ht⟩
  · rw [if_pos (by omega)]; exact ((mem_blk M 0 _).mp hm).2
  · rw [if_neg (by omega), if_pos (by omega)]; exact ((mem_blk M 1 _).mp hm).2
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact ((mem_blk M 2 _).mp hm).2
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ((mem_blk M 3 _).mp hm).2

theorem exists_blockNormal (M : Z3Fixed3OrbitMatrix) :
    ∃ M' : Z3Fixed3OrbitMatrix,
      topologicalTrace35 M'.B = topologicalTrace35 M.B ∧ BlockNormal M' := by
  let σ := permOfList (blockList M) (blockList_len M) (blockList_nodup M)
    (fun a ha => (blockList_mem M a).mp ha) (fun a ha => (blockList_mem M a).mpr ha)
  refine ⟨M.relabel σ, trace_relabel M σ, ?_⟩
  intro k hk
  rw [blockId_relabel, permOfList_apply _ _ _ _ _ k hk]
  exact blockList_get M k hk

/-! ## Insertion sort (ascending by a key) -/

section sort
variable {α : Type} (f : α → Nat)

def insAsc (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if f x ≤ f y then x :: y :: ys else y :: insAsc x ys

def sortAsc : List α → List α
  | [] => []
  | x :: xs => insAsc f x (sortAsc xs)

def SortedAsc : List α → Prop
  | x :: y :: ys => f x ≤ f y ∧ SortedAsc (y :: ys)
  | _ => True

theorem mem_insAsc (x a : α) : ∀ l : List α, a ∈ insAsc f x l ↔ a = x ∨ a ∈ l
  | [] => by
    show a ∈ [x] ↔ a = x ∨ a ∈ []
    rw [List.mem_singleton]
    exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' List.not_mem_nil)⟩
  | y :: ys => by
    unfold insAsc
    if hy : f x ≤ f y then
      rw [if_pos hy, List.mem_cons]
    else
      rw [if_neg hy, List.mem_cons, mem_insAsc x a ys, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem length_insAsc (x : α) : ∀ l : List α, (insAsc f x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    unfold insAsc
    if hy : f x ≤ f y then
      rw [if_pos hy]; rfl
    else
      rw [if_neg hy, List.length_cons, length_insAsc x ys, List.length_cons]

theorem nodup_insAsc (x : α) : ∀ l : List α, x ∉ l → l.Nodup → (insAsc f x l).Nodup
  | [], _, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | y :: ys, hx, hnd => by
    unfold insAsc
    have hy : y ∉ ys := (List.nodup_cons.mp hnd).1
    have hys : ys.Nodup := (List.nodup_cons.mp hnd).2
    if hfy : f x ≤ f y then
      rw [if_pos hfy]
      exact List.nodup_cons.mpr ⟨hx, hnd⟩
    else
      rw [if_neg hfy]
      have hx' : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
      refine List.nodup_cons.mpr ⟨?_, nodup_insAsc x ys hx' hys⟩
      intro hmem
      rcases (mem_insAsc f x y ys).mp hmem with h | h
      · exact hx (h ▸ List.mem_cons_self)
      · exact hy h

theorem insAsc_head (x : α) :
    ∀ (l : List α) (z : α) (zs : List α), insAsc f x l = z :: zs → z = x ∨ ∃ t, l = z :: t
  | [], z, zs, h => by
    have : [x] = z :: zs := h
    exact Or.inl (List.head_eq_of_cons_eq this.symm)
  | y :: ys, z, zs, h => by
    unfold insAsc at h
    if hy : f x ≤ f y then
      rw [if_pos hy] at h
      exact Or.inl (List.head_eq_of_cons_eq h.symm)
    else
      rw [if_neg hy] at h
      exact Or.inr ⟨ys, by rw [List.head_eq_of_cons_eq h]⟩

theorem sorted_insAsc (x : α) : ∀ l : List α, SortedAsc f l → SortedAsc f (insAsc f x l)
  | [], _ => trivial
  | y :: ys, hs => by
    unfold insAsc
    if hy : f x ≤ f y then
      rw [if_pos hy]
      exact ⟨hy, hs⟩
    else
      rw [if_neg hy]
      have hxy : f y ≤ f x := by omega
      have hsys : SortedAsc f ys := by
        cases ys with
        | nil => trivial
        | cons w ws => exact hs.2
      have hrec := sorted_insAsc x ys hsys
      cases hins : insAsc f x ys with
      | nil =>
        have := length_insAsc f x ys
        rw [hins, List.length_nil] at this
        exact absurd this.symm (Nat.succ_ne_zero _)
      | cons z zs =>
        rw [hins] at hrec
        refine ⟨?_, hrec⟩
        rcases insAsc_head f x ys z zs hins with hz | ⟨t, ht⟩
        · rw [hz]; exact hxy
        · rw [ht] at hs; exact hs.1

theorem sorted_sortAsc : ∀ l : List α, SortedAsc f (sortAsc f l)
  | [] => trivial
  | x :: xs => sorted_insAsc f x (sortAsc f xs) (sorted_sortAsc xs)

theorem mem_sortAsc (a : α) : ∀ l : List α, a ∈ sortAsc f l ↔ a ∈ l
  | [] => Iff.rfl
  | x :: xs => by
    show a ∈ insAsc f x (sortAsc f xs) ↔ a ∈ x :: xs
    rw [mem_insAsc, mem_sortAsc a xs, List.mem_cons]

theorem length_sortAsc : ∀ l : List α, (sortAsc f l).length = l.length
  | [] => rfl
  | x :: xs => by
    show (insAsc f x (sortAsc f xs)).length = (x :: xs).length
    rw [length_insAsc, length_sortAsc xs, List.length_cons]

theorem nodup_sortAsc : ∀ l : List α, l.Nodup → (sortAsc f l).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    show (insAsc f x (sortAsc f xs)).Nodup
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    apply nodup_insAsc f x (sortAsc f xs)
    · exact fun h => hx ((mem_sortAsc f x xs).mp h)
    · exact nodup_sortAsc xs (List.nodup_cons.mp hnd).2

theorem sorted_getElem : ∀ (l : List α), SortedAsc f l →
    ∀ (n : Nat) (h : n + 1 < l.length), f (l[n]'(Nat.lt_of_succ_lt h)) ≤ f (l[n + 1])
  | [], _, n, h => absurd h (by simp)
  | [_], _, n, h => absurd h (by simp)
  | x :: y :: ys, hs, 0, _ => hs.1
  | x :: y :: ys, hs, n + 1, h => by
    have h' : n + 1 < (y :: ys).length := by
      simp only [List.length_cons] at h ⊢
      omega
    exact sorted_getElem (y :: ys) hs.2 n h'

theorem sorted_le (l : List α) (hs : SortedAsc f l) :
    ∀ (d m : Nat) (h : m + d < l.length), f (l[m]'(by omega)) ≤ f (l[m + d])
  | 0, m, h => Nat.le_refl _
  | d + 1, m, h => by
    have h1 := sorted_le l hs d m (by omega)
    have h2 := sorted_getElem f l hs (m + d) (by omega)
    exact Nat.le_trans h1 h2

end sort

/-! ## Sorting one block of positions -/

def rng (lo hi : Nat) : List (Fin 35) :=
  (List.finRange 35).filter (fun k => decide (lo ≤ k.val ∧ k.val < hi))

theorem mem_rng (lo hi : Nat) (k : Fin 35) : k ∈ rng lo hi ↔ lo ≤ k.val ∧ k.val < hi := by
  unfold rng
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange k, h⟩⟩

/-- The sorted block `[lo, hi)`. -/
def sblk (lo hi : Nat) (key : Fin 35 → Nat) : List (Fin 35) := sortAsc key (rng lo hi)

theorem sblk_len (lo hi : Nat) (key : Fin 35 → Nat) (hlen : (rng lo hi).length = hi - lo) :
    (sblk lo hi key).length = hi - lo := by
  unfold sblk; rw [length_sortAsc, hlen]

theorem mem_sblk (lo hi : Nat) (key : Fin 35 → Nat) (k : Fin 35) :
    k ∈ sblk lo hi key ↔ lo ≤ k.val ∧ k.val < hi := by
  unfold sblk; rw [mem_sortAsc, mem_rng]

theorem sblk_nodup (lo hi : Nat) (key : Fin 35 → Nat) : (sblk lo hi key).Nodup :=
  nodup_sortAsc key _ ((List.nodup_finRange 35).filter _)

/-- Sort positions `lo ≤ i < hi` by `key`, fixing all other positions. -/
def blockPerm (lo hi : Nat) (hlo : 3 ≤ lo) (hhi : hi ≤ 35) (hlen : (rng lo hi).length = hi - lo)
    (key : Fin 35 → Nat) : Perm35 where
  π := fun i => if h : lo ≤ i.val ∧ i.val < hi then
      (sblk lo hi key)[i.val - lo]'(by rw [sblk_len lo hi key hlen]; omega) else i
  inj := by
    intro a b hab
    have mem : ∀ (i : Fin 35) (h : lo ≤ i.val ∧ i.val < hi),
        lo ≤ ((sblk lo hi key)[i.val - lo]'(by rw [sblk_len lo hi key hlen]; omega)).val ∧
        ((sblk lo hi key)[i.val - lo]'(by rw [sblk_len lo hi key hlen]; omega)).val < hi :=
      fun i h => (mem_sblk lo hi key _).mp (List.getElem_mem _)
    if ha : lo ≤ a.val ∧ a.val < hi then
      if hb : lo ≤ b.val ∧ b.val < hi then
        rw [dif_pos ha, dif_pos hb] at hab
        have := getElem_inj_of_nodup _ (sblk_nodup lo hi key) _ _ _ _ hab
        apply Fin.ext; omega
      else
        rw [dif_pos ha, dif_neg hb] at hab
        have := mem a ha
        rw [hab] at this
        exact absurd this hb
    else
      if hb : lo ≤ b.val ∧ b.val < hi then
        rw [dif_neg ha, dif_pos hb] at hab
        have := mem b hb
        rw [← hab] at this
        exact absurd this ha
      else
        rw [dif_neg ha, dif_neg hb] at hab; exact hab
  surj := by
    intro y
    if hy : lo ≤ y.val ∧ y.val < hi then
      obtain ⟨n, hn, hget⟩ := List.getElem_of_mem ((mem_sblk lo hi key y).mpr hy)
      have hn' : n < hi - lo := by rw [← sblk_len lo hi key hlen]; exact hn
      refine ⟨⟨n + lo, by omega⟩, ?_⟩
      show (if h : lo ≤ n + lo ∧ n + lo < hi then _ else _) = y
      rw [dif_pos ⟨by omega, by omega⟩]
      simp only [Nat.add_sub_cancel]
      exact hget
    else
      exact ⟨y, dif_neg hy⟩
  fix := fun i hi3 => dif_neg (fun h => by omega)

theorem blockPerm_out (lo hi : Nat) (hlo : 3 ≤ lo) (hhi : hi ≤ 35) (hlen : (rng lo hi).length = hi - lo)
    (key : Fin 35 → Nat) (i : Fin 35) (h : ¬ (lo ≤ i.val ∧ i.val < hi)) :
    (blockPerm lo hi hlo hhi hlen key).π i = i := dif_neg h

theorem blockPerm_get (lo hi : Nat) (hlo : 3 ≤ lo) (hhi : hi ≤ 35) (hlen : (rng lo hi).length = hi - lo)
    (key : Fin 35 → Nat) (i : Fin 35) (h : lo ≤ i.val ∧ i.val < hi) :
    (blockPerm lo hi hlo hhi hlen key).π i =
      (sblk lo hi key)[i.val - lo]'(by rw [sblk_len lo hi key hlen]; omega) := dif_pos h

theorem blockPerm_in (lo hi : Nat) (hlo : 3 ≤ lo) (hhi : hi ≤ 35) (hlen : (rng lo hi).length = hi - lo)
    (key : Fin 35 → Nat) (i : Fin 35) (h : lo ≤ i.val ∧ i.val < hi) :
    lo ≤ ((blockPerm lo hi hlo hhi hlen key).π i).val ∧
      ((blockPerm lo hi hlo hhi hlen key).π i).val < hi := by
  rw [blockPerm_get lo hi hlo hhi hlen key i h]
  exact (mem_sblk lo hi key _).mp (List.getElem_mem _)

/-- Keys are non-decreasing along the block. -/
theorem blockPerm_mono (lo hi : Nat) (hlo : 3 ≤ lo) (hhi : hi ≤ 35) (hlen : (rng lo hi).length = hi - lo)
    (key : Fin 35 → Nat) (i j : Fin 35) (hi1 : lo ≤ i.val) (hij : i.val ≤ j.val)
    (hj : j.val < hi) :
    key ((blockPerm lo hi hlo hhi hlen key).π i) ≤ key ((blockPerm lo hi hlo hhi hlen key).π j) := by
  rw [blockPerm_get lo hi hlo hhi hlen key i ⟨hi1, by omega⟩,
    blockPerm_get lo hi hlo hhi hlen key j ⟨by omega, hj⟩]
  have hs := sorted_le key (sblk lo hi key) (sorted_sortAsc key _) (j.val - i.val) (i.val - lo)
    (by rw [sblk_len lo hi key hlen]; omega)
  have e : i.val - lo + (j.val - i.val) = j.val - lo := by omega
  simp only [e] at hs
  exact hs

/-- Every orbit of the block is the image of a position of the block. -/
theorem blockPerm_hit (lo hi : Nat) (hlo : 3 ≤ lo) (hhi : hi ≤ 35) (hlen : (rng lo hi).length = hi - lo)
    (key : Fin 35 → Nat) (y : Fin 35) (hy : lo ≤ y.val ∧ y.val < hi) :
    ∃ x : Fin 35, (lo ≤ x.val ∧ x.val < hi) ∧ (blockPerm lo hi hlo hhi hlen key).π x = y := by
  obtain ⟨x, hx⟩ := (blockPerm lo hi hlo hhi hlen key).surj y
  refine ⟨x, ?_, hx⟩
  if h : lo ≤ x.val ∧ x.val < hi then exact h
  else
    rw [blockPerm_out lo hi hlo hhi hlen key x h] at hx
    rw [← hx] at hy; exact absurd hy h

/-! ## Block facts for a block-normal matrix -/

theorem sum4 (F : Fin 35 → Nat) (p0 p1 p2 p3 : Fin 35) (lo : Nat) (h0 : p0.val = lo)
    (h1 : p1.val = lo + 1) (h2 : p2.val = lo + 2) (h3 : p3.val = lo + 3)
    (hz : ∀ k : Fin 35, ¬ (lo ≤ k.val ∧ k.val < lo + 4) → F k = 0) :
    sumFin F = F p0 + F p1 + F p2 + F p3 := by
  have hpt : ∀ k, F k = (if k = p0 then F k else 0) + (if k = p1 then F k else 0) +
      (if k = p2 then F k else 0) + (if k = p3 then F k else 0) := by
    intro k
    have n0 : k = p0 ↔ k.val = lo := ⟨fun e => by rw [e]; exact h0, fun e => Fin.ext (by omega)⟩
    have n1 : k = p1 ↔ k.val = lo + 1 :=
      ⟨fun e => by rw [e]; exact h1, fun e => Fin.ext (by omega)⟩
    have n2 : k = p2 ↔ k.val = lo + 2 :=
      ⟨fun e => by rw [e]; exact h2, fun e => Fin.ext (by omega)⟩
    have n3 : k = p3 ↔ k.val = lo + 3 :=
      ⟨fun e => by rw [e]; exact h3, fun e => Fin.ext (by omega)⟩
    if e0 : k.val = lo then
      rw [if_pos (n0.mpr e0), if_neg (fun h => by have := n1.mp h; omega),
        if_neg (fun h => by have := n2.mp h; omega), if_neg (fun h => by have := n3.mp h; omega)]
      omega
    else if e1 : k.val = lo + 1 then
      rw [if_neg (fun h => e0 (n0.mp h)), if_pos (n1.mpr e1),
        if_neg (fun h => by have := n2.mp h; omega), if_neg (fun h => by have := n3.mp h; omega)]
      omega
    else if e2 : k.val = lo + 2 then
      rw [if_neg (fun h => e0 (n0.mp h)), if_neg (fun h => e1 (n1.mp h)), if_pos (n2.mpr e2),
        if_neg (fun h => by have := n3.mp h; omega)]
      omega
    else if e3 : k.val = lo + 3 then
      rw [if_neg (fun h => e0 (n0.mp h)), if_neg (fun h => e1 (n1.mp h)),
        if_neg (fun h => e2 (n2.mp h)), if_pos (n3.mpr e3)]
      omega
    else
      rw [if_neg (fun h => e0 (n0.mp h)), if_neg (fun h => e1 (n1.mp h)),
        if_neg (fun h => e2 (n2.mp h)), if_neg (fun h => e3 (n3.mp h)), hz k (by omega)]
  rw [sumFin_congr hpt, sumFin_add, sumFin_add, sumFin_add, sumFin_eq_single p0 F,
    sumFin_eq_single p1 F, sumFin_eq_single p2 F, sumFin_eq_single p3 F]

/-- For a non-fixed orbit, `blockId = b` iff the fixed point `b` is adjacent. -/
theorem blockId_iff (M : Z3Fixed3OrbitMatrix) {k : Fin 35} (hk : ¬ k.val < 3) {b : Fin 35}
    (hb : b.val < 3) : blockId M k = b.val ↔ M.B b k = 3 := by
  have hnb := nb_le_one M hk
  unfold nb adj3 at hnb
  unfold blockId
  rcases fixed_cases b hb with rfl | rfl | rfl
  · show (if M.B 0 k = 3 then 0 else if M.B 1 k = 3 then 1 else if M.B 2 k = 3 then 2 else 3)
      = 0 ↔ M.B 0 k = 3
    if h0 : M.B 0 k = 3 then rw [if_pos h0]; exact ⟨fun _ => h0, fun _ => rfl⟩
    else
      rw [if_neg h0]
      if h1 : M.B 1 k = 3 then rw [if_pos h1]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h0⟩
      else
        rw [if_neg h1]
        if h2 : M.B 2 k = 3 then rw [if_pos h2]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h0⟩
        else rw [if_neg h2]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h0⟩
  · show (if M.B 0 k = 3 then 0 else if M.B 1 k = 3 then 1 else if M.B 2 k = 3 then 2 else 3)
      = 1 ↔ M.B 1 k = 3
    if h0 : M.B 0 k = 3 then
      have n1 : ¬ M.B 1 k = 3 := fun h1 => by rw [if_pos h0, if_pos h1] at hnb; omega
      rw [if_pos h0]; exact ⟨fun e => absurd e (by decide), fun e => absurd e n1⟩
    else
      rw [if_neg h0]
      if h1 : M.B 1 k = 3 then rw [if_pos h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
      else
        rw [if_neg h1]
        if h2 : M.B 2 k = 3 then rw [if_pos h2]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h1⟩
        else rw [if_neg h2]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h1⟩
  · show (if M.B 0 k = 3 then 0 else if M.B 1 k = 3 then 1 else if M.B 2 k = 3 then 2 else 3)
      = 2 ↔ M.B 2 k = 3
    if h0 : M.B 0 k = 3 then
      have n2 : ¬ M.B 2 k = 3 := fun h2 => by rw [if_pos h0, if_pos h2] at hnb; omega
      rw [if_pos h0]; exact ⟨fun e => absurd e (by decide), fun e => absurd e n2⟩
    else
      rw [if_neg h0]
      if h1 : M.B 1 k = 3 then
        have n2 : ¬ M.B 2 k = 3 := fun h2 => by rw [if_pos h1, if_pos h2] at hnb; omega
        rw [if_pos h1]; exact ⟨fun e => absurd e (by decide), fun e => absurd e n2⟩
      else
        rw [if_neg h1]
        if h2 : M.B 2 k = 3 then rw [if_pos h2]; exact ⟨fun _ => h2, fun _ => rfl⟩
        else rw [if_neg h2]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h2⟩

theorem adj3_bn (M : Z3Fixed3OrbitMatrix) (hBN : BlockNormal M) {k : Fin 35} (hk : 3 ≤ k.val)
    {b : Fin 35} (hb : b.val < 3) : adj3 M b k = if bpos k = b.val then 1 else 0 := by
  unfold adj3
  have hi := blockId_iff M (show ¬ k.val < 3 by omega) hb
  rw [hBN k hk] at hi
  if h : bpos k = b.val then rw [if_pos (hi.mp h), if_pos h]
  else rw [if_neg (fun e => h (hi.mpr e)), if_neg h]

/-- Fixed-point entries of a block-normal matrix. -/
theorem fixedB_bn (M : Z3Fixed3OrbitMatrix) (hBN : BlockNormal M) {k : Fin 35} (hk : 3 ≤ k.val)
    {b : Fin 35} (hb : b.val < 3) : M.B b k = if bpos k = b.val then 3 else 0 := by
  have hm := fixed_row_mul3 M hb (show ¬ k.val < 3 by omega)
  have he := M.entry_bound b k
  rw [size_orbit (show ¬ k.val < 3 by omega)] at he
  have hi := blockId_iff M (show ¬ k.val < 3 by omega) hb
  rw [hBN k hk] at hi
  if h : bpos k = b.val then rw [if_pos h]; exact hi.mp h
  else
    rw [if_neg h]
    have : M.B b k ≠ 3 := fun e => h (hi.mpr e)
    omega

theorem nb_bn (M : Z3Fixed3OrbitMatrix) (hBN : BlockNormal M) {k : Fin 35} (hk : 3 ≤ k.val) :
    nb M k = if bpos k < 3 then 1 else 0 := by
  unfold nb
  rw [adj3_bn M hBN hk (b := 0) (by decide), adj3_bn M hBN hk (b := 1) (by decide),
    adj3_bn M hBN hk (b := 2) (by decide)]
  have : bpos k ≤ 3 := by
    unfold bpos
    if h1 : k.val < 7 then rw [if_pos h1]; omega
    else if h2 : k.val < 11 then rw [if_neg h1, if_pos h2]; omega
    else if h3 : k.val < 15 then rw [if_neg h1, if_neg h2, if_pos h3]; omega
    else rw [if_neg h1, if_neg h2, if_neg h3]; exact Nat.le_refl 3
  show (if bpos k = 0 then 1 else 0) + (if bpos k = 1 then 1 else 0) +
    (if bpos k = 2 then 1 else 0) = _
  have hc : bpos k = 0 ∨ bpos k = 1 ∨ bpos k = 2 ∨ bpos k = 3 := by omega
  rcases hc with h | h | h | h <;> rw [h] <;> rfl

/-- Row `j` restricted to the neighbour block of the fixed point `b`
    (positions `3 + 4 b … 6 + 4 b`). -/
theorem rowBlock (M : Z3Fixed3OrbitMatrix) (hBN : BlockNormal M) {j : Fin 35} (hj : 3 ≤ j.val)
    {b : Fin 35} (hb : b.val < 3) (p0 p1 p2 p3 : Fin 35) (h0 : p0.val = 3 + 4 * b.val)
    (h1 : p1.val = 4 + 4 * b.val) (h2 : p2.val = 5 + 4 * b.val) (h3 : p3.val = 6 + 4 * b.val) :
    M.B j p0 + M.B j p1 + M.B j p2 + M.B j p3 + (if bpos j < 3 then 1 else 0) = 2 := by
  have hc := fixed_col_count M (show ¬ j.val < 3 by omega) hb
  rw [nb_bn M hBN hj] at hc
  have hbp : ∀ k : Fin 35, 3 ≤ k.val → (bpos k = b.val ↔
      3 + 4 * b.val ≤ k.val ∧ k.val < 3 + 4 * b.val + 4) := by
    intro k hk3
    unfold bpos
    have hb3 := hb
    if e1 : k.val < 7 then
      rw [if_pos e1]; exact ⟨fun _ => ⟨by omega, by omega⟩, fun ⟨_, _⟩ => by omega⟩
    else if e2 : k.val < 11 then
      rw [if_neg e1, if_pos e2]; exact ⟨fun _ => ⟨by omega, by omega⟩, fun ⟨_, _⟩ => by omega⟩
    else if e3 : k.val < 15 then
      rw [if_neg e1, if_neg e2, if_pos e3]; exact ⟨fun _ => ⟨by omega, by omega⟩, fun ⟨_, _⟩ => by omega⟩
    else
      rw [if_neg e1, if_neg e2, if_neg e3]; exact ⟨fun _ => ⟨by omega, by omega⟩, fun ⟨_, _⟩ => by omega⟩
  have hs := sum4 (fun k => if k.val < 3 then 0 else M.B j k * adj3 M b k) p0 p1 p2 p3
    (3 + 4 * b.val) h0 (by omega) (by omega) (by omega) (by
      intro k hk
      if hk3 : k.val < 3 then rw [if_pos hk3]
      else
        rw [if_neg hk3, adj3_bn M hBN (by omega) hb, if_neg (fun e => hk ((hbp k (by omega)).mp e)),
          Nat.mul_zero])
  have hq : ∀ q : Fin 35, 3 + 4 * b.val ≤ q.val → q.val < 3 + 4 * b.val + 4 →
      (if q.val < 3 then 0 else M.B j q * adj3 M b q) = M.B j q := by
    intro q hq1 hq2
    rw [if_neg (by omega), adj3_bn M hBN (by omega) hb, if_pos ((hbp q (by omega)).mpr ⟨hq1, hq2⟩),
      Nat.mul_one]
  rw [hq p0 (by omega) (by omega), hq p1 (by omega) (by omega), hq p2 (by omega) (by omega),
    hq p3 (by omega) (by omega)] at hs
  unfold tail at hc
  rw [hs] at hc
  exact hc

theorem sum_ge_two {n : Nat} (f : Fin n → Nat) {x y : Fin n} (hxy : x ≠ y) :
    f x + f y ≤ sumFin f := by
  have hpt : ∀ i, (if i = x then f i else 0) + (if i = y then f i else 0) ≤ f i := by
    intro i
    if hix : i = x then
      rw [if_pos hix, if_neg (fun e => hxy (hix.symm.trans e))]; omega
    else if hiy : i = y then
      rw [if_neg hix, if_pos hiy]; omega
    else
      rw [if_neg hix, if_neg hiy]; omega
  have h := Z3FpfOrbitMatrix.sumFin_le hpt
  rw [sumFin_add, sumFin_eq_single x f, sumFin_eq_single y f] at h
  exact h

/-- A block sort inside a single block keeps the block layout. -/
theorem blockNormal_blockPerm (M : Z3Fixed3OrbitMatrix) (hBN : BlockNormal M)
    (lo hi : Nat) (hlo : 3 ≤ lo) (hhi : hi ≤ 35) (hlen : (rng lo hi).length = hi - lo)
    (key : Fin 35 → Nat) (c : Nat) (hc : ∀ q : Fin 35, lo ≤ q.val ∧ q.val < hi → bpos q = c) :
    BlockNormal (M.relabel (blockPerm lo hi hlo hhi hlen key)) := by
  intro k hk
  have hk' : 3 ≤ ((blockPerm lo hi hlo hhi hlen key).π k).val := by
    have h3 : ¬ ((blockPerm lo hi hlo hhi hlen key).π k).val < 3 :=
      fun h => by have := ((blockPerm lo hi hlo hhi hlen key).lt3_iff k).mp h; omega
    omega
  rw [blockId_relabel, hBN _ hk']
  if h : lo ≤ k.val ∧ k.val < hi then
    rw [hc _ (blockPerm_in lo hi hlo hhi hlen key k h), hc k h]
  else
    rw [blockPerm_out lo hi hlo hhi hlen key k h]

/-! ## Step B: the matching inside the first neighbour block -/

def keyB (M : Z3Fixed3OrbitMatrix) (k : Fin 35) : Nat :=
  if k.val = 3 then 0 else if M.B 3 k = 1 then 1 else 2 + k.val

def NormalB (M : Z3Fixed3OrbitMatrix) : Prop := BlockNormal M ∧ M.B 3 4 = 1

theorem keyB_three (M : Z3Fixed3OrbitMatrix) {k : Fin 35} (h : k.val = 3) : keyB M k = 0 := by
  unfold keyB; rw [if_pos h]

theorem keyB_ge (M : Z3Fixed3OrbitMatrix) {k : Fin 35} (h : k.val ≠ 3) : 1 ≤ keyB M k := by
  unfold keyB
  rw [if_neg h]
  if h' : M.B 3 k = 1 then rw [if_pos h']; exact Nat.le_refl 1 else rw [if_neg h']; omega

theorem keyB_le_one (M : Z3Fixed3OrbitMatrix) {k : Fin 35} (h : k.val ≠ 3) (h1 : keyB M k ≤ 1) :
    M.B 3 k = 1 := by
  unfold keyB at h1
  rw [if_neg h] at h1
  if h' : M.B 3 k = 1 then exact h' else rw [if_neg h'] at h1; omega

theorem keyB_partner (M : Z3Fixed3OrbitMatrix) {k : Fin 35} (h : k.val ≠ 3) (h1 : M.B 3 k = 1) :
    keyB M k = 1 := by
  unfold keyB; rw [if_neg h, if_pos h1]

theorem rng37 : (rng 3 7).length = 7 - 3 := by decide

theorem exists_normalB (M : Z3Fixed3OrbitMatrix) :
    ∃ M' : Z3Fixed3OrbitMatrix,
      topologicalTrace35 M'.B = topologicalTrace35 M.B ∧ NormalB M' := by
  obtain ⟨M1, htr1, hBN1⟩ := exists_blockNormal M
  have hlo : 3 ≤ 3 := Nat.le_refl 3
  have hhi : 7 ≤ 35 := by decide
  refine ⟨M1.relabel (blockPerm 3 7 hlo hhi rng37 (keyB M1)), ?_, ?_, ?_⟩
  · rw [trace_relabel, htr1]
  · exact blockNormal_blockPerm M1 hBN1 3 7 hlo hhi rng37 _ 0
      (fun q hq => by unfold bpos; rw [if_pos hq.2])
  -- σ 3 = 3
  have h33 : (blockPerm 3 7 hlo hhi rng37 (keyB M1)).π 3 = 3 := by
    obtain ⟨x, hx, hxe⟩ := blockPerm_hit 3 7 hlo hhi rng37 (keyB M1) 3 ⟨by decide, by decide⟩
    have hm := blockPerm_mono 3 7 hlo hhi rng37 (keyB M1) 3 x (by decide) hx.1 hx.2
    rw [hxe, keyB_three M1 (k := 3) (by decide)] at hm
    apply Fin.ext
    if h : ((blockPerm 3 7 hlo hhi rng37 (keyB M1)).π 3).val = 3 then exact h
    else
      have := keyB_ge M1 h
      omega
  -- the partner of orbit 3
  have hrow := rowBlock M1 hBN1 (j := 3) (by decide) (b := 0) (by decide) 3 4 5 6
    (by decide) (by decide) (by decide) (by decide)
  have hb3 : (if bpos (3 : Fin 35) < 3 then 1 else 0) = 1 := by decide
  rw [hb3] at hrow
  have h03 : M1.B 0 3 = 3 := by
    rw [fixedB_bn M1 hBN1 (k := 3) (by decide) (b := 0) (by decide)]; decide
  have hd : M1.B 3 3 = 0 := nbr_diag_zero M1 (a := 0) (by decide) (by decide) h03
  have hp : ∃ p : Fin 35, 4 ≤ p.val ∧ p.val < 7 ∧ M1.B 3 p = 1 := by
    if e4 : M1.B 3 4 = 1 then exact ⟨4, by decide, by decide, e4⟩
    else if e5 : M1.B 3 5 = 1 then exact ⟨5, by decide, by decide, e5⟩
    else exact ⟨6, by decide, by decide, by omega⟩
  obtain ⟨p, hp4, hp7, hp1⟩ := hp
  obtain ⟨x', hx', hx'e⟩ := blockPerm_hit 3 7 hlo hhi rng37 (keyB M1) p ⟨by omega, hp7⟩
  have hx'3 : x'.val ≠ 3 := by
    intro e
    rw [show x' = 3 from Fin.ext e, h33] at hx'e
    rw [← hx'e] at hp4
    exact absurd hp4 (by decide)
  have hm := blockPerm_mono 3 7 hlo hhi rng37 (keyB M1) 4 x' (by decide) (by omega) hx'.2
  rw [hx'e] at hm
  rw [keyB_partner M1 (show p.val ≠ 3 by omega) hp1] at hm
  have h4ne : ((blockPerm 3 7 hlo hhi rng37 (keyB M1)).π 4).val ≠ 3 := by
    intro e
    have e' : (blockPerm 3 7 hlo hhi rng37 (keyB M1)).π 4 =
        (blockPerm 3 7 hlo hhi rng37 (keyB M1)).π 3 := by
      rw [h33]; exact Fin.ext e
    exact absurd ((blockPerm 3 7 hlo hhi rng37 (keyB M1)).inj _ _ e') (by decide)
  have hB : M1.B 3 ((blockPerm 3 7 hlo hhi rng37 (keyB M1)).π 4) = 1 :=
    keyB_le_one M1 h4ne hm
  show M1.B ((blockPerm 3 7 hlo hhi rng37 (keyB M1)).π 3)
    ((blockPerm 3 7 hlo hhi rng37 (keyB M1)).π 4) = 1
  rw [h33]; exact hB

/-! ## Step C: the second and third neighbour blocks follow the first -/

/-- Index `t` of the unique first-block orbit `3 + t` adjacent to `k`. -/
def keyC (M : Z3Fixed3OrbitMatrix) (k : Fin 35) : Nat := M.B 4 k + 2 * M.B 5 k + 3 * M.B 6 k

/-- Column `k` of a later neighbour block meets the first block exactly once. -/
theorem colFirst (M : Z3Fixed3OrbitMatrix) (hBN : BlockNormal M) {k : Fin 35} (hk : 7 ≤ k.val)
    (hk2 : k.val < 15) : M.B 3 k + M.B 4 k + M.B 5 k + M.B 6 k = 1 := by
  have hr := rowBlock M hBN (j := k) (by omega) (b := 0) (by decide) 3 4 5 6
    (by decide) (by decide) (by decide) (by decide)
  have hb : bpos k < 3 := by
    unfold bpos
    rw [if_neg (by omega)]
    if h : k.val < 11 then rw [if_pos h]; decide
    else rw [if_neg h, if_pos hk2]; decide
  rw [if_pos hb] at hr
  have nk : ¬ k.val < 3 := by omega
  rw [sym3 M (j := 3) (k := k) (by decide) nk, sym3 M (j := 4) (k := k) (by decide) nk,
    sym3 M (j := 5) (k := k) (by decide) nk, sym3 M (j := 6) (k := k) (by decide) nk] at hr
  omega

/-- Row `t` of the first block meets the block `b ∈ {1, 2}` exactly once. -/
theorem rowFirst (M : Z3Fixed3OrbitMatrix) (hBN : BlockNormal M) {t : Fin 35} (ht : 3 ≤ t.val)
    (ht7 : t.val < 7) {b : Fin 35} (hb : b.val < 3) (p0 p1 p2 p3 : Fin 35)
    (h0 : p0.val = 3 + 4 * b.val) (h1 : p1.val = 4 + 4 * b.val) (h2 : p2.val = 5 + 4 * b.val)
    (h3 : p3.val = 6 + 4 * b.val) : M.B t p0 + M.B t p1 + M.B t p2 + M.B t p3 = 1 := by
  have hr := rowBlock M hBN ht hb p0 p1 p2 p3 h0 h1 h2 h3
  have hb' : bpos t < 3 := by unfold bpos; rw [if_pos ht7]; decide
  rw [if_pos hb'] at hr
  omega

theorem keyC_spec (M : Z3Fixed3OrbitMatrix) (hBN : BlockNormal M) {k : Fin 35} (hk : 7 ≤ k.val)
    (hk2 : k.val < 15) :
    keyC M k ≤ 3 ∧ (keyC M k = 0 → M.B 3 k = 1) ∧ (keyC M k = 1 → M.B 4 k = 1) ∧
      (keyC M k = 2 → M.B 5 k = 1) ∧ (keyC M k = 3 → M.B 6 k = 1) := by
  have hc := colFirst M hBN hk hk2
  unfold keyC
  refine ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- Distinct orbits of the same later block have distinct keys. -/
theorem keyC_inj (M : Z3Fixed3OrbitMatrix) (hBN : BlockNormal M) {b : Fin 35} (hb1 : 1 ≤ b.val)
    (hb : b.val < 3) {k k' : Fin 35} (hk : 3 + 4 * b.val ≤ k.val) (hk2 : k.val < 7 + 4 * b.val)
    (hk' : 3 + 4 * b.val ≤ k'.val) (hk2' : k'.val < 7 + 4 * b.val) (hne : k ≠ k')
    (heq : keyC M k = keyC M k') : False := by
  have sk := keyC_spec M hBN (k := k) (by omega) (by omega)
  have sk' := keyC_spec M hBN (k := k') (by omega) (by omega)
  -- the first-block row `r` with `B r k = B r k' = 1`
  have hrow : ∃ r : Fin 35, 3 ≤ r.val ∧ r.val < 7 ∧ M.B r k = 1 ∧ M.B r k' = 1 := by
    have hk3 := sk.1
    if e0 : keyC M k = 0 then exact ⟨3, by decide, by decide, sk.2.1 e0, sk'.2.1 (by omega)⟩
    else if e1 : keyC M k = 1 then
      exact ⟨4, by decide, by decide, sk.2.2.1 e1, sk'.2.2.1 (by omega)⟩
    else if e2 : keyC M k = 2 then
      exact ⟨5, by decide, by decide, sk.2.2.2.1 e2, sk'.2.2.2.1 (by omega)⟩
    else
      exact ⟨6, by decide, by decide, sk.2.2.2.2 (by omega), sk'.2.2.2.2 (by omega)⟩
  obtain ⟨r, hr3, hr7, hrk, hrk'⟩ := hrow
  -- row `r` restricted to block `b` sums to 1
  let F : Fin 35 → Nat := fun q =>
    if 3 + 4 * b.val ≤ q.val ∧ q.val < 3 + 4 * b.val + 4 then M.B r q else 0
  have hp : ∀ u : Nat, u < 4 → 3 + 4 * b.val + u < 35 := fun u hu => by omega
  have hsum : sumFin F = 1 := by
    rw [sum4 F ⟨3 + 4 * b.val + 0, hp 0 (by decide)⟩ ⟨3 + 4 * b.val + 1, hp 1 (by decide)⟩
      ⟨3 + 4 * b.val + 2, hp 2 (by decide)⟩ ⟨3 + 4 * b.val + 3, hp 3 (by decide)⟩
      (3 + 4 * b.val) rfl rfl rfl rfl (fun q hq => if_neg hq)]
    have e : ∀ u : Nat, (hu : u < 4) →
        F ⟨3 + 4 * b.val + u, hp u hu⟩ = M.B r ⟨3 + 4 * b.val + u, hp u hu⟩ :=
      fun u hu => if_pos ⟨by show 3 + 4 * b.val ≤ 3 + 4 * b.val + u; omega,
        by show 3 + 4 * b.val + u < 3 + 4 * b.val + 4; omega⟩
    rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
    exact rowFirst M hBN hr3 hr7 hb _ _ _ _ rfl
      (by show 3 + 4 * b.val + 1 = 4 + 4 * b.val; omega)
      (by show 3 + 4 * b.val + 2 = 5 + 4 * b.val; omega)
      (by show 3 + 4 * b.val + 3 = 6 + 4 * b.val; omega)
  have h2 := sum_ge_two F hne
  have fk : F k = 1 := by
    show (if 3 + 4 * b.val ≤ k.val ∧ k.val < 3 + 4 * b.val + 4 then M.B r k else 0) = 1
    rw [if_pos ⟨hk, by omega⟩]; exact hrk
  have fk' : F k' = 1 := by
    show (if 3 + 4 * b.val ≤ k'.val ∧ k'.val < 3 + 4 * b.val + 4 then M.B r k' else 0) = 1
    rw [if_pos ⟨hk', by omega⟩]; exact hrk'
  omega

def NormalC (M : Z3Fixed3OrbitMatrix) : Prop :=
  NormalB M ∧ ∀ t q : Fin 35, 3 ≤ t.val → t.val < 7 →
    (q.val = t.val + 4 ∨ q.val = t.val + 8) → M.B t q = 1

/-- After sorting block `b ∈ {1, 2}` by `keyC`, position `t + 4 b` holds the partner of
    the first-block orbit `t`. -/
theorem stepC_block (M : Z3Fixed3OrbitMatrix) (hBN : BlockNormal M) (b : Fin 35)
    (hb1 : 1 ≤ b.val) (hb : b.val < 3)
    (hlen : (rng (3 + 4 * b.val) (7 + 4 * b.val)).length = 7 + 4 * b.val - (3 + 4 * b.val))
    (t q : Fin 35) (ht : 3 ≤ t.val) (ht7 : t.val < 7) (hq : q.val = t.val + 4 * b.val) :
    M.B t ((blockPerm (3 + 4 * b.val) (7 + 4 * b.val) (by omega) (by omega) hlen
      (keyC M)).π q) = 1 := by
  have hlo : 3 ≤ 3 + 4 * b.val := by omega
  have hhi : 7 + 4 * b.val ≤ 35 := by omega
  have hP : ∀ u : Nat, u < 4 → 3 + 4 * b.val + u < 35 := fun u hu => by omega
  let P : (u : Nat) → u < 4 → Fin 35 := fun u hu => ⟨3 + 4 * b.val + u, hP u hu⟩
  let c : (u : Nat) → u < 4 → Nat := fun u hu =>
    keyC M ((blockPerm (3 + 4 * b.val) (7 + 4 * b.val) hlo hhi hlen (keyC M)).π (P u hu))
  have hin : ∀ u (hu : u < 4), 3 + 4 * b.val ≤
      ((blockPerm (3 + 4 * b.val) (7 + 4 * b.val) hlo hhi hlen (keyC M)).π (P u hu)).val ∧
      ((blockPerm (3 + 4 * b.val) (7 + 4 * b.val) hlo hhi hlen (keyC M)).π (P u hu)).val <
        7 + 4 * b.val :=
    fun u hu => blockPerm_in _ _ hlo hhi hlen (keyC M) (P u hu)
      ⟨by show 3 + 4 * b.val ≤ 3 + 4 * b.val + u; omega,
       by show 3 + 4 * b.val + u < 7 + 4 * b.val; omega⟩
  have hle3 : ∀ u (hu : u < 4), c u hu ≤ 3 := fun u hu =>
    (keyC_spec M hBN (by have := hin u hu; omega) (by have := hin u hu; omega)).1
  have hlt : ∀ u v (hu : u < 4) (hv : v < 4), u < v → c u hu < c v hv := by
    intro u v hu hv huv
    have hm := blockPerm_mono _ _ hlo hhi hlen (keyC M) (P u hu) (P v hv)
      (by show 3 + 4 * b.val ≤ 3 + 4 * b.val + u; omega)
      (by show 3 + 4 * b.val + u ≤ 3 + 4 * b.val + v; omega)
      (by show 3 + 4 * b.val + v < 7 + 4 * b.val; omega)
    have hne : (blockPerm (3 + 4 * b.val) (7 + 4 * b.val) hlo hhi hlen (keyC M)).π (P u hu) ≠
        (blockPerm (3 + 4 * b.val) (7 + 4 * b.val) hlo hhi hlen (keyC M)).π (P v hv) := by
      intro e
      have := congrArg Fin.val
        ((blockPerm (3 + 4 * b.val) (7 + 4 * b.val) hlo hhi hlen (keyC M)).inj _ _ e)
      change 3 + 4 * b.val + u = 3 + 4 * b.val + v at this
      omega
    have hneq : c u hu ≠ c v hv := fun e =>
      keyC_inj M hBN hb1 hb (hin u hu).1 (hin u hu).2 (hin v hv).1 (hin v hv).2 hne e
    show c u hu < c v hv
    have : c u hu ≤ c v hv := hm
    omega
  have c01 := hlt 0 1 (by decide) (by decide) (by decide)
  have c12 := hlt 1 2 (by decide) (by decide) (by decide)
  have c23 := hlt 2 3 (by decide) (by decide) (by decide)
  have c3 := hle3 3 (by decide)
  have hu : t.val - 3 < 4 := by omega
  have hqP : q = P (t.val - 3) hu := Fin.ext (by show q.val = 3 + 4 * b.val + (t.val - 3); omega)
  have hspec := keyC_spec M hBN (k := (blockPerm (3 + 4 * b.val) (7 + 4 * b.val) hlo hhi hlen
    (keyC M)).π (P (t.val - 3) hu)) (by have := hin _ hu; omega) (by have := hin _ hu; omega)
  rw [hqP]
  have ht4 : t.val = 3 ∨ t.val = 4 ∨ t.val = 5 ∨ t.val = 6 := by omega
  rcases ht4 with e | e | e | e
  · have hc : c (t.val - 3) hu = 0 := by
      have : c 0 (by decide) = 0 := by omega
      simp only [e] at this ⊢; exact this
    have fin := hspec.2.1 hc
    have te : t = 3 := Fin.ext e
    subst te
    exact fin
  · have hc : c (t.val - 3) hu = 1 := by
      have : c 1 (by decide) = 1 := by omega
      simp only [e] at this ⊢; exact this
    have fin := hspec.2.2.1 hc
    have te : t = 4 := Fin.ext e
    subst te
    exact fin
  · have hc : c (t.val - 3) hu = 2 := by
      have : c 2 (by decide) = 2 := by omega
      simp only [e] at this ⊢; exact this
    have fin := hspec.2.2.2.1 hc
    have te : t = 5 := Fin.ext e
    subst te
    exact fin
  · have hc : c (t.val - 3) hu = 3 := by
      have : c 3 (by decide) = 3 := by omega
      simp only [e] at this ⊢; exact this
    have fin := hspec.2.2.2.2 hc
    have te : t = 6 := Fin.ext e
    subst te
    exact fin

theorem rng711 : (rng (3 + 4 * (1 : Fin 35).val) (7 + 4 * (1 : Fin 35).val)).length =
    7 + 4 * (1 : Fin 35).val - (3 + 4 * (1 : Fin 35).val) := by decide

theorem rng1115 : (rng (3 + 4 * (2 : Fin 35).val) (7 + 4 * (2 : Fin 35).val)).length =
    7 + 4 * (2 : Fin 35).val - (3 + 4 * (2 : Fin 35).val) := by decide

theorem exists_normalC (M : Z3Fixed3OrbitMatrix) :
    ∃ M' : Z3Fixed3OrbitMatrix,
      topologicalTrace35 M'.B = topologicalTrace35 M.B ∧ NormalC M' := by
  obtain ⟨M2, htr2, hBN2, h34⟩ := exists_normalB M
  -- sort block 1 (positions 7..10)
  have lo1 : 3 ≤ 3 + 4 * (1 : Fin 35).val := by decide
  have hi1 : 7 + 4 * (1 : Fin 35).val ≤ 35 := by decide
  let σ1 := blockPerm _ _ lo1 hi1 rng711 (keyC M2)
  have hBN3 : BlockNormal (M2.relabel σ1) :=
    blockNormal_blockPerm M2 hBN2 _ _ lo1 hi1 rng711 _ 1 (fun q hq => by
      have h1 := hq.1; have h2 := hq.2
      change 7 ≤ q.val at h1; change q.val < 11 at h2
      unfold bpos; rw [if_neg (by omega), if_pos h2])
  have out1 : ∀ i : Fin 35, i.val < 7 → σ1.π i = i := fun i hi =>
    blockPerm_out _ _ lo1 hi1 rng711 _ i (fun h => by have := h.1; change 7 ≤ i.val at this; omega)
  let M3 := M2.relabel σ1
  -- sort block 2 (positions 11..14)
  have lo2 : 3 ≤ 3 + 4 * (2 : Fin 35).val := by decide
  have hi2 : 7 + 4 * (2 : Fin 35).val ≤ 35 := by decide
  let σ2 := blockPerm _ _ lo2 hi2 rng1115 (keyC M3)
  have out2 : ∀ i : Fin 35, i.val < 11 → σ2.π i = i := fun i hi =>
    blockPerm_out _ _ lo2 hi2 rng1115 _ i (fun h => by have := h.1; change 11 ≤ i.val at this; omega)
  refine ⟨M3.relabel σ2, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [trace_relabel, trace_relabel, htr2]
  · exact blockNormal_blockPerm M3 hBN3 _ _ lo2 hi2 rng1115 _ 2 (fun q hq => by
      have h1 := hq.1; have h2 := hq.2
      change 11 ≤ q.val at h1; change q.val < 15 at h2
      unfold bpos; rw [if_neg (by omega), if_neg (by omega), if_pos h2])
  · show M2.B (σ1.π (σ2.π 3)) (σ1.π (σ2.π 4)) = 1
    rw [out2 3 (by decide), out2 4 (by decide), out1 3 (by decide), out1 4 (by decide)]
    exact h34
  · intro t q ht ht7 hq
    show M2.B (σ1.π (σ2.π t)) (σ1.π (σ2.π q)) = 1
    rw [out2 t (by omega), out1 t (by omega)]
    rcases hq with hq | hq
    · rw [out2 q (by omega)]
      exact stepC_block M2 hBN2 1 (by decide) (by decide) rng711 t q ht ht7 (by
        show q.val = t.val + 4 * 1; omega)
    · have hσ2 := stepC_block M3 hBN3 2 (by decide) (by decide) rng1115 t q ht ht7 (by
        show q.val = t.val + 4 * 2; omega)
      have hin := blockPerm_in _ _ lo2 hi2 rng1115 (keyC M3) q ⟨by change 11 ≤ q.val; omega,
        by change q.val < 15; omega⟩
      change 11 ≤ (σ2.π q).val ∧ (σ2.π q).val < 15 at hin
      change M2.B (σ1.π t) (σ1.π (σ2.π q)) = 1 at hσ2
      rw [out1 t (by omega)] at hσ2
      exact hσ2

/-! ## Entries fixed by the normal form -/

theorem fin_cases4 (i : Fin 35) (h1 : 3 ≤ i.val) (h2 : i.val < 7) :
    i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  have : i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases this with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

theorem fin_cases8 (j : Fin 35) (h1 : 7 ≤ j.val) (h2 : j.val < 15) :
    j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by
  have : j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨
      j.val = 13 ∨ j.val = 14 := by omega
  rcases this with h | h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))))

/-- The first neighbour block is the matching {3, 4}, {5, 6}. -/
theorem nf_first (M : Z3Fixed3OrbitMatrix) (hN : NormalC M) (i j : Fin 35) (hi : 3 ≤ i.val)
    (hi7 : i.val < 7) (hj : 3 ≤ j.val) (hj7 : j.val < 7) :
    M.B i j = if (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) ∨
      (i.val = 5 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 5) then 1 else 0 := by
  have hBN := hN.1.1
  have h34 := hN.1.2
  have r3 := rowBlock M hBN (j := 3) (by decide) (b := 0) (by decide) 3 4 5 6
    (by decide) (by decide) (by decide) (by decide)
  have r4 := rowBlock M hBN (j := 4) (by decide) (b := 0) (by decide) 3 4 5 6
    (by decide) (by decide) (by decide) (by decide)
  have r5 := rowBlock M hBN (j := 5) (by decide) (b := 0) (by decide) 3 4 5 6
    (by decide) (by decide) (by decide) (by decide)
  have r6 := rowBlock M hBN (j := 6) (by decide) (b := 0) (by decide) 3 4 5 6
    (by decide) (by decide) (by decide) (by decide)
  have b3 : (if bpos (3 : Fin 35) < 3 then 1 else 0) = 1 := by decide
  have b4 : (if bpos (4 : Fin 35) < 3 then 1 else 0) = 1 := by decide
  have b5 : (if bpos (5 : Fin 35) < 3 then 1 else 0) = 1 := by decide
  have b6 : (if bpos (6 : Fin 35) < 3 then 1 else 0) = 1 := by decide
  rw [b3] at r3; rw [b4] at r4; rw [b5] at r5; rw [b6] at r6
  have dz : ∀ r : Fin 35, 3 ≤ r.val → r.val < 7 → M.B r r = 0 := by
    intro r h1 h2
    apply nbr_diag_zero M (a := 0) (by decide) (by omega)
    rw [fixedB_bn M hBN h1 (b := 0) (by decide)]
    unfold bpos; rw [if_pos h2]; rfl
  have d3 := dz 3 (by decide) (by decide)
  have d4 := dz 4 (by decide) (by decide)
  have d5 := dz 5 (by decide) (by decide)
  have d6 := dz 6 (by decide) (by decide)
  have s34 := sym3 M (j := 3) (k := 4) (by decide) (by decide)
  have s35 := sym3 M (j := 3) (k := 5) (by decide) (by decide)
  have s36 := sym3 M (j := 3) (k := 6) (by decide) (by decide)
  have s45 := sym3 M (j := 4) (k := 5) (by decide) (by decide)
  have s46 := sym3 M (j := 4) (k := 6) (by decide) (by decide)
  have s56 := sym3 M (j := 5) (k := 6) (by decide) (by decide)
  rcases fin_cases4 i hi hi7 with rfl | rfl | rfl | rfl <;>
    rcases fin_cases4 j hj hj7 with rfl | rfl | rfl | rfl <;>
    first
    | (rw [if_pos (by decide)]; omega)
    | (rw [if_neg (by decide)]; omega)

/-- The first block versus the second and third: identity matchings. -/
theorem nf_cross (M : Z3Fixed3OrbitMatrix) (hN : NormalC M) (i j : Fin 35) (hi : 3 ≤ i.val)
    (hi7 : i.val < 7) (hj : 7 ≤ j.val) (hj15 : j.val < 15) :
    M.B i j = if j.val = i.val + 4 ∨ j.val = i.val + 8 then 1 else 0 := by
  have hBN := hN.1.1
  have hd := hN.2
  have r31 := rowFirst M hBN (t := 3) (by decide) (by decide) (b := 1) (by decide) 7 8 9 10
    (by decide) (by decide) (by decide) (by decide)
  have r41 := rowFirst M hBN (t := 4) (by decide) (by decide) (b := 1) (by decide) 7 8 9 10
    (by decide) (by decide) (by decide) (by decide)
  have r51 := rowFirst M hBN (t := 5) (by decide) (by decide) (b := 1) (by decide) 7 8 9 10
    (by decide) (by decide) (by decide) (by decide)
  have r61 := rowFirst M hBN (t := 6) (by decide) (by decide) (b := 1) (by decide) 7 8 9 10
    (by decide) (by decide) (by decide) (by decide)
  have r32 := rowFirst M hBN (t := 3) (by decide) (by decide) (b := 2) (by decide) 11 12 13 14
    (by decide) (by decide) (by decide) (by decide)
  have r42 := rowFirst M hBN (t := 4) (by decide) (by decide) (b := 2) (by decide) 11 12 13 14
    (by decide) (by decide) (by decide) (by decide)
  have r52 := rowFirst M hBN (t := 5) (by decide) (by decide) (b := 2) (by decide) 11 12 13 14
    (by decide) (by decide) (by decide) (by decide)
  have r62 := rowFirst M hBN (t := 6) (by decide) (by decide) (b := 2) (by decide) 11 12 13 14
    (by decide) (by decide) (by decide) (by decide)
  have e37 := hd 3 7 (by decide) (by decide) (Or.inl (by decide))
  have e48 := hd 4 8 (by decide) (by decide) (Or.inl (by decide))
  have e59 := hd 5 9 (by decide) (by decide) (Or.inl (by decide))
  have e610 := hd 6 10 (by decide) (by decide) (Or.inl (by decide))
  have e311 := hd 3 11 (by decide) (by decide) (Or.inr (by decide))
  have e412 := hd 4 12 (by decide) (by decide) (Or.inr (by decide))
  have e513 := hd 5 13 (by decide) (by decide) (Or.inr (by decide))
  have e614 := hd 6 14 (by decide) (by decide) (Or.inr (by decide))
  rcases fin_cases4 i hi hi7 with rfl | rfl | rfl | rfl <;>
    rcases fin_cases8 j hj hj15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (rw [if_pos (by decide)]; omega)
    | (rw [if_neg (by decide)]; omega)

#print axioms relabel
#print axioms trace_relabel
#print axioms permOfList
#print axioms exists_blockNormal
#print axioms blockPerm
#print axioms blockPerm_mono
#print axioms exists_normalB
#print axioms exists_normalC
#print axioms nf_first
#print axioms nf_cross

end Z3Fixed3OrbitMatrix
end Matrix99
