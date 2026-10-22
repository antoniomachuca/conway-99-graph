/-
  Conway/Z11Relabel.lean

  Symmetry breaking for the order-11 orbit matrix (`Z11OrbitMatrix`, 9 x 9).

  * `Z11OrbitMatrix.relabel`: relabelling the 9 orbits by a bijection of `Fin 9` gives
    another `Z11OrbitMatrix`.
  * `exists_rowZeroSorted`: every `Z11OrbitMatrix` can be relabelled, fixing orbit 0, so that
    the off-diagonal part of row 0 is non-increasing (B 0 1 ≥ B 0 2 ≥ ... ≥ B 0 8).
  * `no_z11_of_no_sorted`, `conway_no_order11_fpf_of_no_sorted`: non-existence of a
    `Z11OrbitMatrix` (and hence of a fixed-point-free automorphism of order 11) follows
    from non-existence of one with row 0 sorted.

  The sorting permutation comes from an insertion sort on `Fin 9` written here, so that
  no core sorting lemma (and no `Classical.choice`) is needed.

  What remains is to exclude row-0-sorted matrices.  A kernel-checked search was measured
  (2026-10-16, Lean 4.33.1, `decide +kernel`) and is not practical here: 60 000 base-8 dot
  products took 17 s and 3.7 GB; generating one 6104-row candidate domain did not finish in
  10 min (List form: 2.6 GB and growing; Nat-coded form: stopped under memory pressure).
  A compiled search (`#eval`) needs ~1.2 M pairwise checks and finds no solution.  The
  recommended route is a Lean-exported 9 x 9 CNF with row 0 sorted plus a DRAT refutation.

  Note: in `sorted_insDesc`, closing `0 = ys.length + 1` (obtained by `rw ... at`) with
  `omega` introduced `Classical.choice`; `Nat.succ_ne_zero` does not.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.Z11OrbitMatrix

namespace Matrix99
open ConwayOrbit

namespace Z11OrbitMatrix

/-- Relabelling the orbits by a bijection `π` of `Fin 9`. -/
def relabel (M : Z11OrbitMatrix) (π : Fin 9 → Fin 9) (hinj : ∀ a b, π a = π b → a = b)
    (hsurj : ∀ y, ∃ x, π x = y) : Z11OrbitMatrix where
  B := fun i j => M.B (π i) (π j)
  row_sum := fun i => by
    have h := sumFin_comp_eq π hinj hsurj (fun j => M.B (π i) j)
    show sumFin (fun j => M.B (π i) (π j)) = 14
    rw [h]
    exact M.row_sum (π i)
  symm := fun i j => M.symm (π i) (π j)
  srg_equation := fun i j => by
    have h := sumFin_comp_eq π hinj hsurj (fun k => M.B (π i) k * M.B k (π j))
    show sumFin (fun k => M.B (π i) (π k) * M.B (π k) (π j)) + M.B (π i) (π j) =
      12 * (if i = j then 1 else 0) + 22
    rw [h, M.srg_equation (π i) (π j)]
    if hij : i = j then
      rw [if_pos (congrArg π hij), if_pos hij]
    else
      rw [if_neg (fun e => hij (hinj i j e)), if_neg hij]
  diag_even := fun i => M.diag_even (π i)
  entry_bound := fun i j => M.entry_bound (π i) (π j)

/-- Row 0 is non-increasing on the off-diagonal positions 1..8. -/
def RowZeroSorted (M : Z11OrbitMatrix) : Prop :=
  ∀ a b : Fin 9, b.val = a.val + 1 → 1 ≤ a.val → M.B 0 b ≤ M.B 0 a

end Z11OrbitMatrix

/-! ## Insertion sort on `Fin 9` (descending by a key) -/

namespace Z11Sort

variable (f : Fin 9 → Nat)

def insDesc (x : Fin 9) : List (Fin 9) → List (Fin 9)
  | [] => [x]
  | y :: ys => if f y ≤ f x then x :: y :: ys else y :: insDesc x ys

def sortDesc : List (Fin 9) → List (Fin 9)
  | [] => []
  | x :: xs => insDesc f x (sortDesc xs)

/-- Adjacent entries are non-increasing under `f`. -/
def SortedDesc : List (Fin 9) → Prop
  | x :: y :: ys => f y ≤ f x ∧ SortedDesc (y :: ys)
  | _ => True

theorem mem_insDesc (x a : Fin 9) : ∀ l : List (Fin 9), a ∈ insDesc f x l ↔ a = x ∨ a ∈ l
  | [] => by
    show a ∈ [x] ↔ a = x ∨ a ∈ []
    rw [List.mem_singleton]
    exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' List.not_mem_nil)⟩
  | y :: ys => by
    unfold insDesc
    if hy : f y ≤ f x then
      rw [if_pos hy, List.mem_cons]
    else
      rw [if_neg hy, List.mem_cons, mem_insDesc x a ys, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem length_insDesc (x : Fin 9) : ∀ l : List (Fin 9), (insDesc f x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    unfold insDesc
    if hy : f y ≤ f x then
      rw [if_pos hy]
      rfl
    else
      rw [if_neg hy, List.length_cons, length_insDesc x ys, List.length_cons]

theorem nodup_insDesc (x : Fin 9) :
    ∀ l : List (Fin 9), x ∉ l → l.Nodup → (insDesc f x l).Nodup
  | [], _, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | y :: ys, hx, hnd => by
    unfold insDesc
    have hy : y ∉ ys := (List.nodup_cons.mp hnd).1
    have hys : ys.Nodup := (List.nodup_cons.mp hnd).2
    if hfy : f y ≤ f x then
      rw [if_pos hfy]
      exact List.nodup_cons.mpr ⟨hx, hnd⟩
    else
      rw [if_neg hfy]
      have hx' : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
      refine List.nodup_cons.mpr ⟨?_, nodup_insDesc x ys hx' hys⟩
      intro hmem
      rcases (mem_insDesc f x y ys).mp hmem with h | h
      · exact hx (h ▸ List.mem_cons_self)
      · exact hy h

/-- The head of `insDesc x l` is `x` or the head of `l`. -/
theorem insDesc_head (x : Fin 9) :
    ∀ (l : List (Fin 9)) (z : Fin 9) (zs : List (Fin 9)), insDesc f x l = z :: zs →
      z = x ∨ ∃ t, l = z :: t
  | [], z, zs, h => by
    have : [x] = z :: zs := h
    exact Or.inl (List.head_eq_of_cons_eq this.symm)
  | y :: ys, z, zs, h => by
    unfold insDesc at h
    if hy : f y ≤ f x then
      rw [if_pos hy] at h
      exact Or.inl (List.head_eq_of_cons_eq h.symm)
    else
      rw [if_neg hy] at h
      exact Or.inr ⟨ys, by rw [List.head_eq_of_cons_eq h]⟩

theorem sorted_insDesc (x : Fin 9) :
    ∀ l : List (Fin 9), SortedDesc f l → SortedDesc f (insDesc f x l)
  | [], _ => trivial
  | y :: ys, hs => by
    unfold insDesc
    if hy : f y ≤ f x then
      rw [if_pos hy]
      exact ⟨hy, hs⟩
    else
      rw [if_neg hy]
      have hxy : f x ≤ f y := by omega
      have hsys : SortedDesc f ys := by
        cases ys with
        | nil => trivial
        | cons w ws => exact hs.2
      have hrec := sorted_insDesc x ys hsys
      cases hins : insDesc f x ys with
      | nil =>
        have := length_insDesc f x ys
        rw [hins, List.length_nil] at this
        exact absurd this.symm (Nat.succ_ne_zero _)
      | cons z zs =>
        rw [hins] at hrec
        refine ⟨?_, hrec⟩
        rcases insDesc_head f x ys z zs hins with hz | ⟨t, ht⟩
        · rw [hz]
          exact hxy
        · rw [ht] at hs
          exact hs.1

theorem sorted_sortDesc : ∀ l : List (Fin 9), SortedDesc f (sortDesc f l)
  | [] => trivial
  | x :: xs => sorted_insDesc f x (sortDesc f xs) (sorted_sortDesc xs)

theorem mem_sortDesc (a : Fin 9) : ∀ l : List (Fin 9), a ∈ sortDesc f l ↔ a ∈ l
  | [] => Iff.rfl
  | x :: xs => by
    show a ∈ insDesc f x (sortDesc f xs) ↔ a ∈ x :: xs
    rw [mem_insDesc, mem_sortDesc a xs, List.mem_cons]

theorem length_sortDesc : ∀ l : List (Fin 9), (sortDesc f l).length = l.length
  | [] => rfl
  | x :: xs => by
    show (insDesc f x (sortDesc f xs)).length = (x :: xs).length
    rw [length_insDesc, length_sortDesc xs, List.length_cons]

theorem nodup_sortDesc : ∀ l : List (Fin 9), l.Nodup → (sortDesc f l).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    show (insDesc f x (sortDesc f xs)).Nodup
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    apply nodup_insDesc f x (sortDesc f xs)
    · exact fun h => hx ((mem_sortDesc f x xs).mp h)
    · exact nodup_sortDesc xs (List.nodup_cons.mp hnd).2

/-- Adjacent getElem form of `SortedDesc`. -/
theorem sorted_getElem : ∀ (l : List (Fin 9)), SortedDesc f l →
    ∀ (n : Nat) (h : n + 1 < l.length), f (l[n + 1]) ≤ f (l[n]'(Nat.lt_of_succ_lt h))
  | [], _, n, h => absurd h (by simp)
  | [_], _, n, h => absurd h (by simp)
  | x :: y :: ys, hs, 0, _ => hs.1
  | x :: y :: ys, hs, n + 1, h => by
    have h' : n + 1 < (y :: ys).length := by
      simp only [List.length_cons] at h ⊢
      omega
    exact sorted_getElem (y :: ys) hs.2 n h'

/-- In a duplicate-free list, `getElem` is injective. -/
theorem getElem_inj_of_nodup : ∀ (l : List (Fin 9)), l.Nodup →
    ∀ (m n : Nat) (hm : m < l.length) (hn : n < l.length), l[m] = l[n] → m = n
  | [], _, m, _, hm, _, _ => absurd hm (by simp)
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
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

end Z11Sort

/-! ## The sorting relabelling -/

namespace Z11OrbitMatrix
open Z11Sort

/-- The orbits 1..8 as a list. -/
def tail8 : List (Fin 9) := [1, 2, 3, 4, 5, 6, 7, 8]

theorem tail8_nodup : tail8.Nodup := by decide

theorem mem_tail8 (a : Fin 9) : a ∈ tail8 ↔ a ≠ 0 := by
  revert a
  decide

theorem exists_rowZeroSorted (M : Z11OrbitMatrix) : ∃ M' : Z11OrbitMatrix, RowZeroSorted M' := by
  let f : Fin 9 → Nat := fun j => M.B 0 j
  let L := sortDesc f tail8
  have hlen : L.length = 8 := length_sortDesc f tail8
  have hnd : L.Nodup := nodup_sortDesc f tail8 tail8_nodup
  have hmemL : ∀ a, a ∈ L ↔ a ≠ 0 := fun a => (mem_sortDesc f a tail8).trans (mem_tail8 a)
  let π : Fin 9 → Fin 9 := fun i =>
    if h : i.val = 0 then 0 else L[i.val - 1]'(by have := i.isLt; omega)
  have hπ0 : π 0 = 0 := rfl
  have hπs : ∀ i : Fin 9, ∀ h : i.val ≠ 0, π i = L[i.val - 1]'(by have := i.isLt; omega) := by
    intro i h
    show (if h : i.val = 0 then 0 else L[i.val - 1]'(by have := i.isLt; omega)) = _
    rw [dif_neg h]
  have hnz : ∀ i : Fin 9, i.val ≠ 0 → π i ≠ 0 := by
    intro i h e
    rw [hπs i h] at e
    exact (hmemL _).mp (List.getElem_mem _) e
  have hinj : ∀ a b, π a = π b → a = b := by
    intro a b hab
    if ha : a.val = 0 then
      if hb : b.val = 0 then
        exact Fin.ext (ha.trans hb.symm)
      else
        have hza : π a = 0 := by rw [show a = 0 from Fin.ext ha]; exact hπ0
        exact absurd (hab ▸ hza) (hnz b hb)
    else
      if hb : b.val = 0 then
        have hzb : π b = 0 := by rw [show b = 0 from Fin.ext hb]; exact hπ0
        exact absurd (hab.trans hzb) (hnz a ha)
      else
        rw [hπs a ha, hπs b hb] at hab
        have := getElem_inj_of_nodup L hnd _ _ _ _ hab
        apply Fin.ext
        omega
  have hsurj : ∀ y, ∃ x, π x = y := by
    intro y
    if hy : y = 0 then
      exact ⟨0, hy ▸ hπ0⟩
    else
      obtain ⟨n, hn, hget⟩ := List.getElem_of_mem ((hmemL y).mpr hy)
      refine ⟨⟨n + 1, by omega⟩, ?_⟩
      rw [hπs ⟨n + 1, by omega⟩ (by simp)]
      exact hget
  refine ⟨M.relabel π hinj hsurj, ?_⟩
  intro a b hab ha
  show M.B (π 0) (π b) ≤ M.B (π 0) (π a)
  rw [hπ0]
  have hb0 : b.val ≠ 0 := by omega
  have ha0 : a.val ≠ 0 := by omega
  rw [hπs b hb0, hπs a ha0]
  have hs := sorted_getElem f L (sorted_sortDesc f tail8) (a.val - 1) (by have := b.isLt; omega)
  have hidx : b.val - 1 = a.val - 1 + 1 := by omega
  simp only [hidx]
  exact hs

/-- Non-existence of a `Z11OrbitMatrix` reduces to the row-0-sorted case. -/
theorem no_z11_of_no_sorted (h : ∀ M : Z11OrbitMatrix, ¬ RowZeroSorted M) :
    ¬ Nonempty Z11OrbitMatrix := by
  rintro ⟨M⟩
  obtain ⟨M', hM'⟩ := exists_rowZeroSorted M
  exact h M' hM'

end Z11OrbitMatrix

/-- Graph-level form: a fixed-point-free automorphism of order 11 is impossible once the
    row-0-sorted orbit matrices are excluded.  Same shape as `no_order11_fpf`. -/
theorem conway_no_order11_fpf_of_no_sorted
    (h : ∀ M : Z11OrbitMatrix, ¬ Z11OrbitMatrix.RowZeroSorted M)
    {A : Matrix99 Nat} (hA : ConwayAdj A) (g : Fin 99 → Fin 99) (hbij : Function.CBijective g)
    (hiso : ∀ i j, A (g i) (g j) = A i j) (h11 : g^[11] = id) (hfpf : ∀ i, g i ≠ i) : False :=
  Z11OrbitMatrix.no_z11_of_no_sorted h (order11_fpf_induces_orbit_matrix hA g hbij hiso h11 hfpf)

#print axioms Z11OrbitMatrix.relabel
#print axioms Z11Sort.mem_insDesc
#print axioms Z11Sort.sorted_insDesc
#print axioms Z11Sort.nodup_sortDesc
#print axioms Z11Sort.sorted_getElem
#print axioms Z11Sort.getElem_inj_of_nodup
#print axioms Z11OrbitMatrix.tail8_nodup
#print axioms Z11OrbitMatrix.mem_tail8
#print axioms Z11OrbitMatrix.exists_rowZeroSorted
#print axioms Z11OrbitMatrix.no_z11_of_no_sorted
#print axioms conway_no_order11_fpf_of_no_sorted

end Matrix99
