import Conway.Z3FpfRelabel
import Conway.Z3FpfGroupRing
import Conway.Z3FpfT6Counting

/-!
# Normalization of the Z3 fixed-point-free group-ring frame at t = 6

Copy of the relabelling machinery of `Conway/Z3FpfT27.lean` with the
constants of the t = 6 branch (6 triangle orbits, `nI = 27`): orbit 0 is a
triangle orbit `k0`, its triangle neighbours sit on positions `1 … nT`, the
other triangle orbits on `nT+1 … 5`, its non-triangle neighbours on
`6 … 6 + xT k0 - 1` and the remaining non-triangle orbits after them.
-/

namespace Matrix99
open ConwayOrbit
namespace Z3FpfGroupRing
open Z3FpfOrbitMatrix
namespace T6

/-! ### Generic list/counting infrastructure -/

theorem list_sum_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a, a ∈ l → f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.Mem.head _)) (ih (fun a ha => h a (List.Mem.tail _ ha)))

theorem sumFin_mono {n : Nat} (f g : Fin n → Nat) (h : ∀ j, f j ≤ g j) :
    sumFin f ≤ sumFin g := by
  unfold sumFin
  apply list_sum_le
  intro a _
  exact h a

theorem filter_length_sumFin {n : Nat} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length =
    sumFin (fun j => if p j = true then (1 : Nat) else 0) := by
  unfold sumFin
  have key : ∀ l : List (Fin n), (l.filter p).length =
      (l.map (fun j => if p j = true then 1 else 0)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filter_cons]
      by_cases h : p x = true
      · rw [if_pos h, List.map_cons, List.sum_cons, List.length_cons, if_pos h, ih]
        omega
      · rw [if_neg h, List.map_cons, List.sum_cons, if_neg h, ih]
        omega
  exact key _

theorem nodup_append {α : Type} [DecidableEq α] (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hd : ∀ x, x ∈ l1 → x ∈ l2 → False) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons x xs ih =>
    have hxs : xs.Nodup := (List.nodup_cons.mp h1).2
    have hx : x ∉ xs := (List.nodup_cons.mp h1).1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hxs (fun a ha hb => hd a (List.Mem.tail _ ha) hb)⟩
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · exact hx h
    · exact hd x (List.Mem.head _) h

theorem filter_nodup {n : Nat} (p : Fin n → Bool) :
    ((List.finRange n).filter p).Nodup :=
  (List.nodup_finRange n).filter p

theorem mem_filter {α : Type} [DecidableEq α] (p : α → Bool) (l : List α) (a : α) :
    a ∈ l.filter p ↔ a ∈ l ∧ p a = true :=
  List.mem_filter

/-- Every index of a filtered `finRange` satisfies the predicate. -/
theorem mem_of_mem_filter {n : Nat} (p : Fin n → Bool) {a : Fin n}
    (h : a ∈ (List.finRange n).filter p) : p a = true :=
  (List.mem_filter.mp h).2

theorem list_getElem_mem {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l[i] ∈ l :=
  List.getElem_mem h

variable (G : Z3FpfGroupRing) (k0 : Fin 33)

/-- Triangle neighbours of `k0`. -/
def triNbrList : List (Fin 33) :=
  (List.finRange 33).filter
    (fun j => decide (G.toOrbitMatrix.B j j = 2 ∧ G.toOrbitMatrix.B k0 j = 1))

/-- Other triangle orbits (not `k0`, not neighbours). -/
def triRestList : List (Fin 33) :=
  (List.finRange 33).filter
    (fun j => decide (G.toOrbitMatrix.B j j = 2 ∧ j ≠ k0 ∧ G.toOrbitMatrix.B k0 j ≠ 1))

/-- Non-triangle neighbours of `k0`. -/
def nonNbrList : List (Fin 33) :=
  (List.finRange 33).filter
    (fun j => decide (G.toOrbitMatrix.B j j = 0 ∧ G.toOrbitMatrix.B k0 j = 1))

/-- Remaining non-triangle orbits. -/
def nonRestList : List (Fin 33) :=
  (List.finRange 33).filter
    (fun j => decide (G.toOrbitMatrix.B j j = 0 ∧ G.toOrbitMatrix.B k0 j ≠ 1))

/-- The relabeling order: `k0`, triangle neighbours, other triangle orbits,
    non-triangle neighbours, other non-triangle orbits. -/
def relabelList : List (Fin 33) :=
  [k0] ++ (triNbrList G) k0 ++ (triRestList G) k0 ++ (nonNbrList G) k0 ++ (nonRestList G) k0

variable {G k0}

/-- `B i i = 2` iff `S i i 1` (the diagonal set is `{1, 2}` or empty). -/
theorem B_diag2_iff (G : Z3FpfGroupRing) (i : Fin 33) :
    G.toOrbitMatrix.B i i = 2 ↔ G.S i i 1 = true := by
  have hd := G.diag i
  have hl := G.loopless i
  have h := sumFin_fin3 (fun s : Fin 3 => if G.S i i s = true then (1 : Nat) else 0)
  rw [hl] at h
  have hB : G.toOrbitMatrix.B i i =
      (if G.S i i 1 = true then (1 : Nat) else 0) +
      (if G.S i i 2 = true then 1 else 0) := by
    rw [Z3FpfGroupRing.toOrbitMatrix_B, h,
        if_neg (by decide : ¬ ((false : Bool) = true))]
    omega
  rw [hB]
  by_cases h1 : G.S i i 1 = true
  · have h2 : G.S i i 2 = true := by rw [← hd]; exact h1
    rw [if_pos h1, if_pos h2]
    simp [h1]
  · have h1f : G.S i i 1 = false := by cases hb : G.S i i 1 <;> simp_all
    have h2 : G.S i i 2 = false := by rw [← hd]; exact h1f
    rw [if_neg (by intro c; rw [h1f] at c; exact Bool.noConfusion c),
        if_neg (by intro c; rw [h2] at c; exact Bool.noConfusion c)]
    constructor
    · intro hx
      omega
    · intro hx
      rw [hx] at h1f
      exact Bool.noConfusion h1f

/-- `B i i = 0` iff `S i i 1 = false`. -/
theorem B_diag0_iff (G : Z3FpfGroupRing) (i : Fin 33) :
    G.toOrbitMatrix.B i i = 0 ↔ G.S i i 1 = false := by
  have h2 := B_diag2_iff G i
  cases hb : G.S i i 1
  · -- S i i 1 = false: need B ≠ 2
    have hn2 : ¬ (G.toOrbitMatrix.B i i = 2) := by
      intro hB2
      have := h2.mp hB2
      rw [hb] at this
      exact Bool.noConfusion this
    have hp := G.toOrbitMatrix.diag_parity i
    constructor
    · intro _
      rfl
    · intro _
      rcases hp with h | h
      · exact h
      · exact absurd h hn2
  · -- S i i 1 = true: B = 2
    have hB : G.toOrbitMatrix.B i i = 2 := h2.mpr hb
    constructor
    · intro h0
      omega
    · intro hf
      exact Bool.noConfusion hf

/-- `xT k0 ≤ nI` pointwise: the I-entries of a triangle row are `0` or `1`. -/
theorem xT_le_nI (G : Z3FpfGroupRing) (k0 : Fin 33) (hk0 : G.toOrbitMatrix.B k0 k0 = 2) :
    G.toOrbitMatrix.xT k0 ≤ G.toOrbitMatrix.nI := by
  apply sumFin_mono
  intro j
  by_cases h : G.toOrbitMatrix.B j j = 0
  · rw [if_pos h, if_pos h]
    by_cases hjk : j = k0
    · subst hjk
      omega
    · exact Z3FpfOrbitMatrix.tri_offdiag_le_one _ k0 j hk0 hjk
  · rw [if_neg h, if_neg h]
    omega

/-- Triangle-orbit count: 6 diagonal entries equal `2`. -/
theorem tri_count (G : Z3FpfGroupRing) (hn : G.toOrbitMatrix.nI = 27) :
    sumFin (fun j => if G.toOrbitMatrix.B j j = 2 then (1 : Nat) else 0) = 6 := by
  have htot : sumFin (fun _ : Fin 33 => (1 : Nat)) = 33 := by decide
  have hsplit : sumFin (fun j => if G.toOrbitMatrix.B j j = 2 then (1 : Nat) else 0) +
      sumFin (fun j => if G.toOrbitMatrix.B j j = 0 then (1 : Nat) else 0) =
      sumFin (fun _ : Fin 33 => (1 : Nat)) := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro j
    rcases G.toOrbitMatrix.diag_parity j with h | h
    · rw [if_neg (by omega : ¬ (G.toOrbitMatrix.B j j = 2)), if_pos h]
    · rw [if_pos h, if_neg (by omega : ¬ (G.toOrbitMatrix.B j j = 0))]
  have hn' : sumFin (fun j => if G.toOrbitMatrix.B j j = 0 then (1 : Nat) else 0) = 27 := hn
  omega

/-- Non-triangle neighbour count equals `xT k0`. -/
theorem nonNbr_count (G : Z3FpfGroupRing) (k0 : Fin 33)
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) :
    sumFin (fun j => if G.toOrbitMatrix.B j j = 0 ∧ G.toOrbitMatrix.B k0 j = 1
        then (1 : Nat) else 0) = G.toOrbitMatrix.xT k0 := by
  apply sumFin_congr
  intro j
  by_cases h0 : G.toOrbitMatrix.B j j = 0
  · by_cases h1 : G.toOrbitMatrix.B k0 j = 1
    · rw [if_pos h0, if_pos ⟨h0, h1⟩]
      omega
    · rw [if_pos h0, if_neg (fun c => h1 c.2)]
      by_cases hjk : j = k0
      · subst hjk
        omega
      · have hle := Z3FpfOrbitMatrix.tri_offdiag_le_one _ k0 j hk0 hjk
        omega
  · rw [if_neg h0, if_neg (fun c => h0 c.1)]

/-- Triangle-neighbour count: `12 − xT k0`. -/
theorem triNbr_count (G : Z3FpfGroupRing) (k0 : Fin 33)
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) :
    sumFin (fun j => if G.toOrbitMatrix.B j j = 2 ∧ G.toOrbitMatrix.B k0 j = 1
        then (1 : Nat) else 0) = 12 - G.toOrbitMatrix.xT k0 := by
  have hone := Z3FpfOrbitMatrix.tri_ones _ k0 hk0
  have hxI := nonNbr_count G k0 hk0
  have hsplit : sumFin (fun j => if G.toOrbitMatrix.B j j = 2 ∧ G.toOrbitMatrix.B k0 j = 1
      then (1 : Nat) else 0) +
      sumFin (fun j => if G.toOrbitMatrix.B j j = 0 ∧ G.toOrbitMatrix.B k0 j = 1
        then (1 : Nat) else 0) = 12 := by
    rw [← hone, ← sumFin_add]
    apply sumFin_congr
    intro j
    rcases G.toOrbitMatrix.diag_parity j with hd | hd
    · -- B j j = 0
      rw [if_neg (fun c => by omega :
            ¬ (G.toOrbitMatrix.B j j = 2 ∧ G.toOrbitMatrix.B k0 j = 1))]
      by_cases h1 : G.toOrbitMatrix.B k0 j = 1
      · rw [if_pos ⟨hd, h1⟩,
            if_pos ⟨(fun e => by subst e; omega : j ≠ k0), h1⟩]
      · rw [if_neg (fun c => h1 c.2), if_neg (fun c => h1 c.2)]
    · -- B j j = 2
      rw [if_neg (fun c => by omega :
            ¬ (G.toOrbitMatrix.B j j = 0 ∧ G.toOrbitMatrix.B k0 j = 1))]
      by_cases h1 : G.toOrbitMatrix.B k0 j = 1
      · rw [if_pos ⟨hd, h1⟩,
            if_pos ⟨(fun e => by subst e; omega : j ≠ k0), h1⟩]
      · rw [if_neg (fun c => h1 c.2), if_neg (fun c => h1 c.2)]
  have hxle := xT_le_nI G k0 hk0
  omega

/-- Other-triangle-orbit count: `xT k0 - 7` (assuming `nI = 27`). -/
theorem triRest_count (G : Z3FpfGroupRing) (k0 : Fin 33)
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27) :
    sumFin (fun j => if G.toOrbitMatrix.B j j = 2 ∧ j ≠ k0 ∧ G.toOrbitMatrix.B k0 j ≠ 1
        then (1 : Nat) else 0) = G.toOrbitMatrix.xT k0 - 7 := by
  have hge7 := Z3FpfOrbitMatrix.xT_ge_seven G.toOrbitMatrix hn k0 hk0
  have hT := tri_count G hn
  have hN := triNbr_count G k0 hk0
  have hsplit : sumFin (fun j => if G.toOrbitMatrix.B j j = 2 then (1 : Nat) else 0) =
      sumFin (fun j => if G.toOrbitMatrix.B j j = 2 ∧ G.toOrbitMatrix.B k0 j = 1
          then (1 : Nat) else 0) +
      sumFin (fun j => if G.toOrbitMatrix.B j j = 2 ∧ j ≠ k0 ∧ G.toOrbitMatrix.B k0 j ≠ 1
          then (1 : Nat) else 0) + 1 := by
    have hpt : ∀ j, (if G.toOrbitMatrix.B j j = 2 then (1 : Nat) else 0) =
        (if G.toOrbitMatrix.B j j = 2 ∧ G.toOrbitMatrix.B k0 j = 1 then 1 else 0) +
        (if G.toOrbitMatrix.B j j = 2 ∧ j ≠ k0 ∧ G.toOrbitMatrix.B k0 j ≠ 1 then 1 else 0) +
        (if j = k0 then 1 else 0) := by
      intro j
      rcases G.toOrbitMatrix.diag_parity j with hd | hd
      · -- B j j = 0
        rw [if_neg (by omega : ¬ (G.toOrbitMatrix.B j j = 2)),
            if_neg (fun c => by omega :
              ¬ (G.toOrbitMatrix.B j j = 2 ∧ G.toOrbitMatrix.B k0 j = 1)),
            if_neg (fun c => by omega :
              ¬ (G.toOrbitMatrix.B j j = 2 ∧ j ≠ k0 ∧ G.toOrbitMatrix.B k0 j ≠ 1))]
        by_cases hjk : j = k0
        · subst hjk
          rw [if_pos rfl]
          omega
        · rw [if_neg hjk]
      · -- B j j = 2
        rw [if_pos hd]
        by_cases hjk : j = k0
        · rw [hjk]
          rw [if_pos rfl,
              if_neg (fun c => by omega :
                ¬ (G.toOrbitMatrix.B k0 k0 = 2 ∧ k0 ≠ k0 ∧ G.toOrbitMatrix.B k0 k0 ≠ 1)),
              if_neg (fun c => by omega :
                ¬ (G.toOrbitMatrix.B k0 k0 = 2 ∧ G.toOrbitMatrix.B k0 k0 = 1))]
        · rw [if_neg hjk]
          by_cases h1 : G.toOrbitMatrix.B k0 j = 1
          · rw [if_pos ⟨hd, h1⟩, if_neg (fun c => c.2.2 h1)]
          · rw [if_neg (fun c => h1 c.2), if_pos ⟨hd, hjk, h1⟩]
    rw [sumFin_congr hpt, sumFin_add, sumFin_add]
    have hK : sumFin (fun j => if j = k0 then (1 : Nat) else 0) = 1 :=
      sumFin_eq_single k0 (fun _ => (1 : Nat))
    omega
  have hxle := xT_le_nI G k0 hk0
  have hge7 := Z3FpfOrbitMatrix.xT_ge_seven G.toOrbitMatrix hn k0 hk0
  have hle12 := Z3FpfOrbitMatrix.xT_le_twelve G.toOrbitMatrix k0 hk0
  omega

/-- Remaining non-triangle-orbit count: `27 − xT k0`. -/
theorem nonRest_count (G : Z3FpfGroupRing) (k0 : Fin 33)
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27) :
    sumFin (fun j => if G.toOrbitMatrix.B j j = 0 ∧ G.toOrbitMatrix.B k0 j ≠ 1
        then (1 : Nat) else 0) = 27 - G.toOrbitMatrix.xT k0 := by
  have hI : sumFin (fun j => if G.toOrbitMatrix.B j j = 0 then (1 : Nat) else 0) = 27 := hn
  have hN := nonNbr_count G k0 hk0
  have hsplit : sumFin (fun j => if G.toOrbitMatrix.B j j = 0 then (1 : Nat) else 0) =
      sumFin (fun j => if G.toOrbitMatrix.B j j = 0 ∧ G.toOrbitMatrix.B k0 j = 1
          then (1 : Nat) else 0) +
      sumFin (fun j => if G.toOrbitMatrix.B j j = 0 ∧ G.toOrbitMatrix.B k0 j ≠ 1
          then (1 : Nat) else 0) := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro j
    rcases G.toOrbitMatrix.diag_parity j with hd | hd
    · rw [if_pos hd]
      by_cases h1 : G.toOrbitMatrix.B k0 j = 1
      · rw [if_pos ⟨hd, h1⟩, if_neg (fun c => c.2 h1)]
      · rw [if_neg (fun c => h1 c.2), if_pos ⟨hd, h1⟩]
    · rw [if_neg (by omega : ¬ (G.toOrbitMatrix.B j j = 0)),
          if_neg (fun c => by omega :
            ¬ (G.toOrbitMatrix.B j j = 0 ∧ G.toOrbitMatrix.B k0 j = 1)),
          if_neg (fun c => by omega :
            ¬ (G.toOrbitMatrix.B j j = 0 ∧ G.toOrbitMatrix.B k0 j ≠ 1))]
  have hxle := xT_le_nI G k0 hk0
  have hge7 := Z3FpfOrbitMatrix.xT_ge_seven G.toOrbitMatrix hn k0 hk0
  have hle12 := Z3FpfOrbitMatrix.xT_le_twelve G.toOrbitMatrix k0 hk0
  omega

/-! ### The relabeling list: membership, nodup, length, completeness -/

/-- All triangle-orbit indices of `G`, in relabeling order. -/
def triPart (G : Z3FpfGroupRing) (k0 : Fin 33) : List (Fin 33) :=
  [k0] ++ (triNbrList G) k0 ++ (triRestList G) k0

/-- All non-triangle-orbit indices of `G`, in relabeling order. -/
def nonPart (G : Z3FpfGroupRing) (k0 : Fin 33) : List (Fin 33) :=
  (nonNbrList G) k0 ++ (nonRestList G) k0

theorem relabelList_eq (G : Z3FpfGroupRing) (k0 : Fin 33) :
    (relabelList G) k0 = (triPart G) k0 ++ (nonPart G) k0 := by
  simp only [relabelList, triPart, nonPart, List.append_assoc]

theorem mem_triNbrList {G : Z3FpfGroupRing} {k0 j : Fin 33} :
    j ∈ (triNbrList G) k0 ↔
      G.toOrbitMatrix.B j j = 2 ∧ G.toOrbitMatrix.B k0 j = 1 := by
  unfold triNbrList
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, h⟩
    exact of_decide_eq_true h
  · intro h
    exact ⟨List.mem_finRange j, decide_eq_true h⟩

theorem mem_triRestList {G : Z3FpfGroupRing} {k0 j : Fin 33} :
    j ∈ (triRestList G) k0 ↔
      G.toOrbitMatrix.B j j = 2 ∧ j ≠ k0 ∧ G.toOrbitMatrix.B k0 j ≠ 1 := by
  unfold triRestList
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, h⟩
    exact of_decide_eq_true h
  · intro h
    exact ⟨List.mem_finRange j, decide_eq_true h⟩

theorem mem_nonNbrList {G : Z3FpfGroupRing} {k0 j : Fin 33} :
    j ∈ (nonNbrList G) k0 ↔
      G.toOrbitMatrix.B j j = 0 ∧ G.toOrbitMatrix.B k0 j = 1 := by
  unfold nonNbrList
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, h⟩
    exact of_decide_eq_true h
  · intro h
    exact ⟨List.mem_finRange j, decide_eq_true h⟩

theorem mem_nonRestList {G : Z3FpfGroupRing} {k0 j : Fin 33} :
    j ∈ (nonRestList G) k0 ↔
      G.toOrbitMatrix.B j j = 0 ∧ G.toOrbitMatrix.B k0 j ≠ 1 := by
  unfold nonRestList
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, h⟩
    exact of_decide_eq_true h
  · intro h
    exact ⟨List.mem_finRange j, decide_eq_true h⟩

theorem mem_triPart {G : Z3FpfGroupRing} {k0 j : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) :
    j ∈ (triPart G) k0 ↔ G.toOrbitMatrix.B j j = 2 := by
  unfold triPart
  rw [List.mem_append, List.mem_append, List.mem_singleton,
      mem_triNbrList, mem_triRestList]
  constructor
  · rintro ((rfl | h) | h)
    · exact hk0
    · exact h.1
    · exact h.1
  · intro h
    by_cases hjk : j = k0
    · exact Or.inl (Or.inl hjk)
    · by_cases h1 : G.toOrbitMatrix.B k0 j = 1
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr ⟨h, hjk, h1⟩

theorem mem_nonPart {G : Z3FpfGroupRing} {k0 j : Fin 33} :
    j ∈ (nonPart G) k0 ↔ G.toOrbitMatrix.B j j = 0 := by
  unfold nonPart
  rw [List.mem_append, mem_nonNbrList, mem_nonRestList]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro h
    by_cases h1 : G.toOrbitMatrix.B k0 j = 1
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, h1⟩

/-- Every index occurs in the relabeling list. -/
theorem mem_relabelList {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (j : Fin 33) :
    j ∈ (relabelList G) k0 := by
  rw [relabelList_eq, List.mem_append]
  rcases G.toOrbitMatrix.diag_parity j with h | h
  · exact Or.inr (mem_nonPart.mpr h)
  · exact Or.inl ((mem_triPart hk0).mpr h)

theorem triPart_nodup {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) :
    ((triPart G) k0).Nodup := by
  unfold triPart
  apply nodup_append
  · apply nodup_append
    · simp
    · exact filter_nodup _
    · intro x hx hxTN
      rw [List.mem_singleton] at hx
      subst hx
      have := (mem_triNbrList.mp hxTN).2
      omega
  · exact filter_nodup _
  · intro x hx hxTR
    have hx2 : G.toOrbitMatrix.B x x = 2 := by
      rw [List.mem_append, List.mem_singleton, mem_triNbrList] at hx
      rcases hx with (rfl | h)
      · exact hk0
      · exact h.1
    have hxTR' := mem_triRestList.mp hxTR
    rw [List.mem_append, List.mem_singleton, mem_triNbrList] at hx
    rcases hx with (rfl | h)
    · exact hxTR'.2.1 rfl
    · exact hxTR'.2.2 h.2

theorem nonPart_nodup {G : Z3FpfGroupRing} {k0 : Fin 33} :
    ((nonPart G) k0).Nodup := by
  unfold nonPart
  apply nodup_append
  · exact filter_nodup _
  · exact filter_nodup _
  · intro x hx hxNR
    exact (mem_nonRestList.mp hxNR).2 (mem_nonNbrList.mp hx).2

theorem relabelList_nodup {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) :
    ((relabelList G) k0).Nodup := by
  rw [relabelList_eq]
  apply nodup_append
  · exact triPart_nodup hk0
  · exact nonPart_nodup
  · intro x hxT hxN
    have h2 := (mem_triPart hk0).mp hxT
    have h0 := mem_nonPart.mp hxN
    omega

/-- Bridge `if decide P = true` to `if P`. -/
theorem if_decide_true {P : Prop} [Decidable P] (a b : Nat) :
    (if decide P = true then a else b) = if P then a else b := by
  by_cases h : P
  · rw [if_pos h, if_pos (decide_eq_true h)]
  · rw [if_neg h, if_neg (fun c => h (of_decide_eq_true c))]

theorem triNbrList_length {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) :
    ((triNbrList G) k0).length = 12 - G.toOrbitMatrix.xT k0 := by
  unfold triNbrList
  rw [filter_length_sumFin,
      sumFin_congr (fun j => if_decide_true (1 : Nat) 0)]
  exact triNbr_count G k0 hk0

theorem triRestList_length {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27) :
    ((triRestList G) k0).length = G.toOrbitMatrix.xT k0 - 7 := by
  unfold triRestList
  rw [filter_length_sumFin,
      sumFin_congr (fun j => if_decide_true (1 : Nat) 0)]
  exact triRest_count G k0 hk0 hn

theorem nonNbrList_length {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) :
    ((nonNbrList G) k0).length = G.toOrbitMatrix.xT k0 := by
  unfold nonNbrList
  rw [filter_length_sumFin,
      sumFin_congr (fun j => if_decide_true (1 : Nat) 0)]
  exact nonNbr_count G k0 hk0

theorem nonRestList_length {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27) :
    ((nonRestList G) k0).length = 27 - G.toOrbitMatrix.xT k0 := by
  unfold nonRestList
  rw [filter_length_sumFin,
      sumFin_congr (fun j => if_decide_true (1 : Nat) 0)]
  exact nonRest_count G k0 hk0 hn

theorem triPart_length {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27) :
    ((triPart G) k0).length = 6 := by
  unfold triPart
  rw [List.length_append, List.length_append, List.length_singleton,
      triNbrList_length hk0, triRestList_length hk0 hn]
  have hge7 := Z3FpfOrbitMatrix.xT_ge_seven G.toOrbitMatrix hn k0 hk0
  have hle12 := Z3FpfOrbitMatrix.xT_le_twelve G.toOrbitMatrix k0 hk0
  omega

theorem nonPart_length {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27) :
    ((nonPart G) k0).length = 27 := by
  unfold nonPart
  rw [List.length_append, nonNbrList_length hk0, nonRestList_length hk0 hn]
  have hxle := xT_le_nI G k0 hk0
  rw [hn] at hxle
  have hge7 := Z3FpfOrbitMatrix.xT_ge_seven G.toOrbitMatrix hn k0 hk0
  have hle12 := Z3FpfOrbitMatrix.xT_le_twelve G.toOrbitMatrix k0 hk0
  omega

theorem relabelList_length {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27) :
    ((relabelList G) k0).length = 33 := by
  rw [relabelList_eq, List.length_append, triPart_length hk0 hn, nonPart_length hk0 hn]

/-- Choice-free `List.idxOf_lt_length_of_mem` (the core lemma needs `EquivBEq`,
whose `Fin 33` instance uses `Classical.choice`). -/
theorem idxOf_lt_length_of_mem_d {α : Type u} [BEq α] [LawfulBEq α]
    (l : List α) (a : α) (h : a ∈ l) : l.idxOf a < l.length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      rw [List.idxOf_cons]
      cases hb : (x == a)
      · rw [cond_false]
        have hne : a ≠ x := by
          intro hax
          rw [hax, beq_self_eq_true] at hb
          exact Bool.noConfusion hb
        exact Nat.succ_lt_succ (ih ((List.mem_cons.mp h).resolve_left hne))
      · rw [cond_true]
        exact Nat.zero_lt_succ _

/-! ### The relabeling permutation and its inverse -/

/-- Position `i` ↦ orbit index occupying it: `π i = L[i]`. -/
def relabelPi (G : Z3FpfGroupRing) (k0 : Fin 33)
    (hlen : ((relabelList G) k0).length = 33) : Fin 33 → Fin 33 :=
  fun i => ((relabelList G) k0).get ⟨i.val, hlen.symm ▸ i.isLt⟩

/-- Orbit index ↦ its position: `σ j = ⟨L.idxOf j, _⟩`. -/
def relabelSigma (G : Z3FpfGroupRing) (k0 : Fin 33)
    (hmem : ∀ j : Fin 33, j ∈ (relabelList G) k0)
    (hlen : ((relabelList G) k0).length = 33) : Fin 33 → Fin 33 :=
  fun j => ⟨((relabelList G) k0).idxOf j,
    by have h := idxOf_lt_length_of_mem_d _ _ (hmem j)
       rw [hlen] at h
       exact h⟩

theorem relabel_left {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hnodup : ((relabelList G) k0).Nodup)
    (hmem : ∀ j : Fin 33, j ∈ (relabelList G) k0)
    (hlen : ((relabelList G) k0).length = 33) :
    ∀ i, (relabelSigma G) k0 hmem hlen ((relabelPi G) k0 hlen i) = i := by
  intro i
  apply Fin.ext
  show ((relabelList G) k0).idxOf
      (((relabelList G) k0).get ⟨i.val, hlen.symm ▸ i.isLt⟩) = i.val
  exact hnodup.idxOf_getElem i.val _

theorem relabel_right {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hmem : ∀ j : Fin 33, j ∈ (relabelList G) k0)
    (hlen : ((relabelList G) k0).length = 33) :
    ∀ j, (relabelPi G) k0 hlen ((relabelSigma G) k0 hmem hlen j) = j := by
  intro j
  show ((relabelList G) k0).get ⟨((relabelList G) k0).idxOf j, _⟩ = j
  exact List.getElem_idxOf _

/-- `idxOf (π i) = i.val`. -/
theorem idxOf_pi {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hnodup : ((relabelList G) k0).Nodup)
    (hmem : ∀ j : Fin 33, j ∈ (relabelList G) k0)
    (hlen : ((relabelList G) k0).length = 33) (i : Fin 33) :
    ((relabelList G) k0).idxOf ((relabelPi G) k0 hlen i) = i.val :=
  congrArg Fin.val (relabel_left hnodup hmem hlen i)

/-- Choice-free variant of `idxOf_append_d` (the core lemma uses
`Classical.choice`, which violates this project's foundation gate). -/
theorem idxOf_append_d {α : Type u} [BEq α] [LawfulBEq α] (l₁ l₂ : List α) (a : α) :
    (l₁ ++ l₂).idxOf a = if a ∈ l₁ then l₁.idxOf a else l₂.idxOf a + l₁.length := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
      rw [List.cons_append, List.idxOf_cons]
      cases hb : (x == a)
      · rw [cond_false]
        have hne : a ≠ x := by
          intro hax
          rw [hax, beq_self_eq_true] at hb
          exact Bool.noConfusion hb
        by_cases hin : a ∈ xs
        · rw [if_pos (show a ∈ x :: xs from List.Mem.tail x hin),
              List.idxOf_cons, hb, cond_false]
          rw [if_pos hin] at ih
          rw [ih]
        · have hin' : a ∉ x :: xs := fun hm => by
            rcases List.mem_cons.mp hm with hax | haxs
            · exact hne hax
            · exact hin haxs
          rw [if_neg hin']
          rw [if_neg hin] at ih
          rw [ih]
          rfl
      · rw [cond_true]
        have hxa : x = a := beq_iff_eq.mp hb
        subst hxa
        rw [if_pos (show x ∈ x :: xs from List.Mem.head _),
            List.idxOf_cons, beq_self_eq_true, cond_true]

/-- `σ k0 = 0` since `k0` is the head of the list. -/
theorem idxOf_k0 {G : Z3FpfGroupRing} {k0 : Fin 33} :
    ((relabelList G) k0).idxOf k0 = 0 := by
  rw [relabelList_eq, idxOf_append_d]
  rw [if_pos]
  · unfold triPart
    rw [idxOf_append_d, if_pos (List.mem_append_left _ (List.mem_singleton_self k0)),
        List.singleton_append, List.idxOf_cons,
        show (k0 == k0) = true from beq_iff_eq.mpr rfl, cond_true]
  · unfold triPart
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self k0))

theorem sigma_k0 {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hmem : ∀ j : Fin 33, j ∈ (relabelList G) k0)
    (hlen : ((relabelList G) k0).length = 33) :
    (relabelSigma G) k0 hmem hlen k0 = 0 :=
  Fin.ext idxOf_k0

/-- `π i = k0` iff `i = 0` (π is injective and `π 0 = k0`). -/
theorem pi_eq_k0_iff {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hnodup : ((relabelList G) k0).Nodup)
    (hmem : ∀ j : Fin 33, j ∈ (relabelList G) k0)
    (hlen : ((relabelList G) k0).length = 33) (i : Fin 33) :
    (relabelPi G) k0 hlen i = k0 ↔ i = 0 := by
  constructor
  · intro h
    have hσ := relabel_left hnodup hmem hlen i
    rw [h, sigma_k0 hmem hlen] at hσ
    exact hσ.symm
  · rintro rfl
    have hσ := relabel_right hmem hlen k0
    rw [sigma_k0 hmem hlen] at hσ
    exact hσ

/-! ### Positional characterization of the relabeling list -/

theorem idxOf_triNbr_eq {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) {x : Fin 33}
    (hx : x ∈ (triNbrList G) k0) :
    ((relabelList G) k0).idxOf x = ((triNbrList G) k0).idxOf x + 1 := by
  have hxT : x ∈ (triPart G) k0 :=
    List.mem_append_left _ (List.mem_append_right _ hx)
  have hxkTN : x ∈ [k0] ++ (triNbrList G) k0 := List.mem_append_right _ hx
  have hxk : x ∉ [k0] := by
    intro h
    rw [List.mem_singleton] at h
    have hb := (mem_triNbrList.mp hx).2
    rw [h] at hb
    omega
  rw [relabelList_eq, idxOf_append_d, if_pos hxT]
  unfold triPart
  rw [idxOf_append_d, if_pos hxkTN, idxOf_append_d, if_neg hxk,
      List.length_singleton]

theorem idxOf_triRest_eq {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) {x : Fin 33}
    (hx : x ∈ (triRestList G) k0) :
    ((relabelList G) k0).idxOf x =
      ((triRestList G) k0).idxOf x + 1 + ((triNbrList G) k0).length := by
  have hxT : x ∈ (triPart G) k0 := List.mem_append_right _ hx
  have hxkTN : x ∉ [k0] ++ (triNbrList G) k0 := by
    intro c
    rw [List.mem_append, List.mem_singleton] at c
    rcases c with h | h
    · subst h
      exact (mem_triRestList.mp hx).2.1 rfl
    · exact (mem_triRestList.mp hx).2.2 (mem_triNbrList.mp h).2
  rw [relabelList_eq, idxOf_append_d, if_pos hxT]
  unfold triPart
  rw [idxOf_append_d, if_neg hxkTN, List.length_append, List.length_singleton]
  omega

theorem idxOf_nonNbr_eq {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27)
    {x : Fin 33} (hx : x ∈ (nonNbrList G) k0) :
    ((relabelList G) k0).idxOf x = ((nonNbrList G) k0).idxOf x + 6 := by
  have hxN : x ∈ (nonPart G) k0 := List.mem_append_left _ hx
  have hxT : x ∉ (triPart G) k0 := by
    intro c
    have h2 := (mem_triPart hk0).mp c
    have h0 := (mem_nonNbrList.mp hx).1
    omega
  rw [relabelList_eq, idxOf_append_d, if_neg hxT, triPart_length hk0 hn]
  unfold nonPart
  rw [idxOf_append_d, if_pos hx]

theorem idxOf_nonRest_eq {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27)
    {x : Fin 33} (hx : x ∈ (nonRestList G) k0) :
    ((relabelList G) k0).idxOf x =
      ((nonRestList G) k0).idxOf x + (6 + ((nonNbrList G) k0).length) := by
  have hxN : x ∈ (nonPart G) k0 := List.mem_append_right _ hx
  have hxT : x ∉ (triPart G) k0 := by
    intro c
    have h2 := (mem_triPart hk0).mp c
    have h0 := (mem_nonRestList.mp hx).1
    omega
  have hxNN : x ∉ (nonNbrList G) k0 := by
    intro c
    exact (mem_nonRestList.mp hx).2 (mem_nonNbrList.mp c).2
  rw [relabelList_eq, idxOf_append_d, if_neg hxT, triPart_length hk0 hn]
  unfold nonPart
  rw [idxOf_append_d, if_neg hxNN]
  omega

/-- Positions of triangle orbits are `< 6`. -/
theorem idxOf_triPart_lt6 {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27)
    {x : Fin 33} (hx : x ∈ (triPart G) k0) :
    ((relabelList G) k0).idxOf x < 6 := by
  unfold triPart at hx
  rw [List.mem_append, List.mem_append, List.mem_singleton] at hx
  rcases hx with (h | h) | h
  · subst h
    rw [idxOf_k0]
    decide
  · rw [idxOf_triNbr_eq hk0 h]
    have := idxOf_lt_length_of_mem_d _ _ h
    have hl := triNbrList_length hk0
    have hxle := xT_le_nI G k0 hk0
    rw [hn] at hxle
    have hge7 := Z3FpfOrbitMatrix.xT_ge_seven G.toOrbitMatrix hn k0 hk0
    have hle12 := Z3FpfOrbitMatrix.xT_le_twelve G.toOrbitMatrix k0 hk0
    omega
  · rw [idxOf_triRest_eq hk0 h]
    have := idxOf_lt_length_of_mem_d _ _ h
    have hl1 := triNbrList_length hk0
    have hl2 := triRestList_length hk0 hn
    have hxle := xT_le_nI G k0 hk0
    rw [hn] at hxle
    have hge7 := Z3FpfOrbitMatrix.xT_ge_seven G.toOrbitMatrix hn k0 hk0
    have hle12 := Z3FpfOrbitMatrix.xT_le_twelve G.toOrbitMatrix k0 hk0
    omega

/-- Positions of non-triangle orbits are `≥ 6`. -/
theorem idxOf_nonPart_ge6 {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27)
    {x : Fin 33} (hx : x ∈ (nonPart G) k0) :
    6 ≤ ((relabelList G) k0).idxOf x := by
  unfold nonPart at hx
  rw [List.mem_append] at hx
  rcases hx with h | h
  · rw [idxOf_nonNbr_eq hk0 hn h]
    omega
  · rw [idxOf_nonRest_eq hk0 hn h]
    omega

/-- `x ∈ triPart` iff its position is `< 6`. -/
theorem triPart_iff_idxLt6 {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27)
    (x : Fin 33) :
    x ∈ (triPart G) k0 ↔ ((relabelList G) k0).idxOf x < 6 := by
  constructor
  · exact idxOf_triPart_lt6 hk0 hn
  · intro h
    have hmem := mem_relabelList hk0 x
    rw [relabelList_eq, List.mem_append] at hmem
    rcases hmem with hT | hN
    · exact hT
    · have := idxOf_nonPart_ge6 hk0 hn hN
      omega

/-- `x ∈ nonPart` iff its position is `≥ 6`. -/
theorem nonPart_iff_idxGe6 {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27)
    (x : Fin 33) :
    x ∈ (nonPart G) k0 ↔ 6 ≤ ((relabelList G) k0).idxOf x := by
  constructor
  · exact idxOf_nonPart_ge6 hk0 hn
  · intro h
    have hmem := mem_relabelList hk0 x
    rw [relabelList_eq, List.mem_append] at hmem
    rcases hmem with hT | hN
    · have := idxOf_triPart_lt6 hk0 hn hT
      omega
    · exact hN

/-- Position bounds characterize `triNbrList`. -/
theorem triNbr_iff_idxBounds {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27)
    (x : Fin 33) :
    x ∈ (triNbrList G) k0 ↔
      1 ≤ ((relabelList G) k0).idxOf x ∧
        ((relabelList G) k0).idxOf x < 1 + ((triNbrList G) k0).length := by
  constructor
  · intro hx
    rw [idxOf_triNbr_eq hk0 hx]
    constructor
    · omega
    · have := idxOf_lt_length_of_mem_d _ _ hx
      omega
  · rintro ⟨h1, h2⟩
    have hlt6 : ((relabelList G) k0).idxOf x < 6 := by
      have hl := triNbrList_length hk0
      have hxle := xT_le_nI G k0 hk0
      rw [hn] at hxle
      have hge7 := Z3FpfOrbitMatrix.xT_ge_seven G.toOrbitMatrix hn k0 hk0
      have hle12 := Z3FpfOrbitMatrix.xT_le_twelve G.toOrbitMatrix k0 hk0
      omega
    have hxT := (triPart_iff_idxLt6 hk0 hn x).mpr hlt6
    unfold triPart at hxT
    rw [List.mem_append, List.mem_append, List.mem_singleton] at hxT
    rcases hxT with (h | h) | h
    · subst h
      rw [idxOf_k0] at h1
      omega
    · exact h
    · rw [idxOf_triRest_eq hk0 h] at h2
      omega

/-- Position bounds characterize `nonNbrList`. -/
theorem nonNbr_iff_idxBounds {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27)
    (x : Fin 33) :
    x ∈ (nonNbrList G) k0 ↔
      6 ≤ ((relabelList G) k0).idxOf x ∧
        ((relabelList G) k0).idxOf x < 6 + ((nonNbrList G) k0).length := by
  constructor
  · intro hx
    rw [idxOf_nonNbr_eq hk0 hn hx]
    constructor
    · have := nonNbrList_length hk0
      have hxle := xT_le_nI G k0 hk0
      rw [hn] at hxle
      have hge7 := Z3FpfOrbitMatrix.xT_ge_seven G.toOrbitMatrix hn k0 hk0
      have hle12 := Z3FpfOrbitMatrix.xT_le_twelve G.toOrbitMatrix k0 hk0
      omega
    · have := idxOf_lt_length_of_mem_d _ _ hx
      omega
  · rintro ⟨h1, h2⟩
    have hxN := (nonPart_iff_idxGe6 hk0 hn x).mpr h1
    unfold nonPart at hxN
    rw [List.mem_append] at hxN
    rcases hxN with h | h
    · exact h
    · rw [idxOf_nonRest_eq hk0 hn h] at h2
      omega

/-! ### The row-0 shift -/

theorem fin3_eq012 (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by
  obtain ⟨v, hv⟩ := s
  by_cases h0 : v = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : v = 1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (Fin.ext (by omega : v = 2)))

theorem fin3_sub_zero : ∀ a : Fin 3, a - 0 = a := by decide

theorem fin3_add_eq_right : ∀ s a : Fin 3, s + a = a ↔ s = 0 := by decide

/-- Every summand is bounded by the total. -/
theorem sumFin_term_le {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ sumFin f := by
  unfold sumFin
  have key : ∀ l : List (Fin n), i ∈ l → f i ≤ (l.map f).sum := by
    intro l hmem
    induction l with
    | nil => cases hmem
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | h
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  exact key _ (List.mem_finRange i)

/-- Dropping a zero term from a filtered sum. -/
theorem sumFin_excl_ne {n : Nat} (a : Fin n) (P : Fin n → Prop)
    [∀ k, Decidable (P k)] (f : Fin n → Nat) (h0 : f a = 0) :
    sumFin (fun k => if P k ∧ k ≠ a then f k else 0) =
      sumFin (fun k => if P k then f k else 0) := by
  apply sumFin_congr
  intro k
  by_cases hk : k = a
  · rw [hk]
    rw [if_neg (fun c => c.2 rfl)]
    by_cases hp : P a
    · rw [if_pos hp, h0]
    · rw [if_neg hp]
  · by_cases hp : P k
    · rw [if_pos ⟨hp, hk⟩, if_pos hp]
    · rw [if_neg (fun c => hp c.1), if_neg hp]

/-- The unique member of a unit shift set `{s}`. -/
def normPick (G₁ : Z3FpfGroupRing) (j : Fin 33) : Fin 3 :=
  if G₁.S 0 j 1 = true then 1 else if G₁.S 0 j 2 = true then 2 else 0

/-- The per-orbit shift normalizing row 0: `c 0 = 0`, `c j =` the unique
    shift for neighbours of orbit 0, `0` elsewhere. -/
def normShiftC (G₁ : Z3FpfGroupRing) : Fin 33 → Fin 3 :=
  fun j => if j = 0 then 0 else normPick G₁ j

theorem normShiftC_zero (G₁ : Z3FpfGroupRing) : normShiftC G₁ 0 = 0 :=
  if_pos rfl

theorem normShiftC_ne {G₁ : Z3FpfGroupRing} {j : Fin 33} (hj : j ≠ 0) :
    normShiftC G₁ j = normPick G₁ j :=
  if_neg hj

/-- On a unit shift set, `normPick` is the unique member. -/
theorem normPick_spec (G₁ : Z3FpfGroupRing) (j : Fin 33)
    (h : G₁.toOrbitMatrix.B 0 j = 1) (s : Fin 3) :
    G₁.S 0 j s = true ↔ s = normPick G₁ j := by
  rw [toOrbitMatrix_B, sumFin_fin3] at h
  rcases fin3_eq012 s with rfl | rfl | rfl <;>
    cases h0 : G₁.S 0 j 0 <;>
    cases h1 : G₁.S 0 j 1 <;>
    cases h2 : G₁.S 0 j 2 <;>
    simp_all [normPick]

/-- On an empty shift set, every shift is false. -/
theorem normShift_all_false (G₁ : Z3FpfGroupRing) (j : Fin 33)
    (h : G₁.toOrbitMatrix.B 0 j = 0) (t : Fin 3) :
    G₁.S 0 j t = false := by
  rw [toOrbitMatrix_B] at h
  have hle := sumFin_term_le (fun u : Fin 3 =>
    if G₁.S 0 j u = true then (1 : Nat) else 0) t
  rw [h] at hle
  have : (if G₁.S 0 j t = true then (1 : Nat) else 0) = 0 := Nat.le_zero.mp hle
  by_cases ht : G₁.S 0 j t = true
  · rw [if_pos ht] at this
    exact absurd this (by decide : (1 : Nat) ≠ 0)
  · exact Bool.eq_false_iff.mpr ht

/-- After the normalizing shift, a row-0 unit set `{s₀}` becomes `{0}`. -/
theorem normShift_row0_eq (G₁ : Z3FpfGroupRing) (j : Fin 33)
    (hj : j ≠ 0) (hB : G₁.toOrbitMatrix.B 0 j = 1) (s : Fin 3) :
    (G₁.shift (normShiftC G₁)).S 0 j s = true ↔ s = 0 := by
  show G₁.S 0 j (s + normShiftC G₁ j - normShiftC G₁ 0) = true ↔ s = 0
  rw [normShiftC_ne hj, normShiftC_zero, fin3_sub_zero]
  exact (normPick_spec G₁ j hB (s + normPick G₁ j)).trans
    (fin3_add_eq_right s (normPick G₁ j))

/-! ### The two position characterizations on `π` -/

/-- `B (π i) (π i) = 2` iff `i < 6`. -/
theorem pi_diag_iff {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hnodup : ((relabelList G) k0).Nodup)
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27)
    (hmem : ∀ j : Fin 33, j ∈ (relabelList G) k0)
    (hlen : ((relabelList G) k0).length = 33) (i : Fin 33) :
    G.toOrbitMatrix.B ((relabelPi G) k0 hlen i) ((relabelPi G) k0 hlen i) = 2 ↔
      i.val < 6 := by
  have e1 : G.toOrbitMatrix.B ((relabelPi G) k0 hlen i) ((relabelPi G) k0 hlen i) = 2 ↔
      (relabelPi G) k0 hlen i ∈ (triPart G) k0 := (mem_triPart hk0).symm
  have e2 := triPart_iff_idxLt6 hk0 hn ((relabelPi G) k0 hlen i)
  rw [idxOf_pi hnodup hmem hlen i] at e2
  exact e1.trans e2

/-- `B k0 (π j) = 1` iff `j` lies in the two neighbour position ranges. -/
theorem pi_nbr_iff {G : Z3FpfGroupRing} {k0 : Fin 33}
    (hnodup : ((relabelList G) k0).Nodup)
    (hk0 : G.toOrbitMatrix.B k0 k0 = 2) (hn : G.toOrbitMatrix.nI = 27)
    (hmem : ∀ j : Fin 33, j ∈ (relabelList G) k0)
    (hlen : ((relabelList G) k0).length = 33) (j : Fin 33) :
    G.toOrbitMatrix.B k0 ((relabelPi G) k0 hlen j) = 1 ↔
      (1 ≤ j.val ∧ j.val ≤ 12 - G.toOrbitMatrix.xT k0) ∨
        (6 ≤ j.val ∧ j.val < 6 + G.toOrbitMatrix.xT k0) := by
  have hTNlen := triNbrList_length hk0
  have hNNlen := nonNbrList_length hk0
  rw [← hTNlen, ← hNNlen]
  constructor
  · intro hB1
    have hxk : (relabelPi G) k0 hlen j ≠ k0 := by
      intro e
      rw [e] at hB1
      omega
    rcases G.toOrbitMatrix.diag_parity ((relabelPi G) k0 hlen j) with hd | hd
    · have hxN : (relabelPi G) k0 hlen j ∈ (nonPart G) k0 := mem_nonPart.mpr hd
      unfold nonPart at hxN
      rw [List.mem_append] at hxN
      rcases hxN with hNN | hNR
      · right
        have hb := (nonNbr_iff_idxBounds hk0 hn _).mp hNN
        rw [idxOf_pi hnodup hmem hlen j] at hb
        exact ⟨by omega, by omega⟩
      · exact absurd hB1 (mem_nonRestList.mp hNR).2
    · have hxT : (relabelPi G) k0 hlen j ∈ (triPart G) k0 := (mem_triPart hk0).mpr hd
      unfold triPart at hxT
      rw [List.mem_append, List.mem_append, List.mem_singleton] at hxT
      rcases hxT with (h | h) | h
      · exact absurd h hxk
      · left
        have hb := (triNbr_iff_idxBounds hk0 hn _).mp h
        rw [idxOf_pi hnodup hmem hlen j] at hb
        exact ⟨by omega, by omega⟩
      · exact absurd hB1 (mem_triRestList.mp h).2.2
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hb : 1 ≤ ((relabelList G) k0).idxOf ((relabelPi G) k0 hlen j) ∧
          ((relabelList G) k0).idxOf ((relabelPi G) k0 hlen j) <
            1 + ((triNbrList G) k0).length := by
        rw [idxOf_pi hnodup hmem hlen j]
        exact ⟨by omega, by omega⟩
      exact (mem_triNbrList.mp ((triNbr_iff_idxBounds hk0 hn _).mpr hb)).2
    · have hb : 6 ≤ ((relabelList G) k0).idxOf ((relabelPi G) k0 hlen j) ∧
          ((relabelList G) k0).idxOf ((relabelPi G) k0 hlen j) <
            6 + ((nonNbrList G) k0).length := by
        rw [idxOf_pi hnodup hmem hlen j]
        exact ⟨by omega, by omega⟩
      exact (mem_nonNbrList.mp ((nonNbr_iff_idxBounds hk0 hn _).mpr hb)).2



/-! ### The t = 6 normal form -/

/-- Triangle orbits sit on indices `< 6`. -/
def Tri6 (G : Z3FpfGroupRing) : Prop := ∀ i : Fin 33, G.S i i 1 = true ↔ i.val < 6

/-- Row 0: `S_0j = {0}` exactly on positions `1 … n` (triangle neighbours) and
    `6 … 6 + (12 - n) - 1` (non-triangle neighbours). -/
def Row0T6 (n : Nat) (G : Z3FpfGroupRing) : Prop :=
  ∀ j : Fin 33, 1 ≤ j.val → ∀ s : Fin 3, G.S 0 j s = true ↔
    (s = 0 ∧ ((1 ≤ j.val ∧ j.val ≤ n) ∨ (6 ≤ j.val ∧ j.val < 6 + (12 - n))))

/-- Mass of row `k` on the non-triangle positions `≥ 6` other than `k`. -/
def imass (G : Z3FpfGroupRing) (k : Fin 33) : Nat :=
  sumFin (fun j : Fin 33 => if 6 ≤ j.val ∧ j ≠ k then G.toOrbitMatrix.B k j else 0)

/-- Sum of the masses of the triangle rows (`E` of the counting notes). -/
def emass (G : Z3FpfGroupRing) : Nat :=
  sumFin (fun k : Fin 33 => if k.val < 6 then imass G k else 0)

/-- Counting cuts, all consequences of `Conway/Z3FpfT6Counting.lean`:
    every triangle row has mass `≥ 12 - n` (orbit 0 has the fewest
    non-triangle neighbours), every non-triangle row has mass `≥ 8`
    (`aI ≥ 4`), `E ≥ 54`, and Eq A₀ of orbit 0 in mass form. -/
def CountT6 (n : Nat) (G : Z3FpfGroupRing) : Prop :=
  (∀ k : Fin 33, k.val < 6 → 12 - n ≤ imass G k) ∧
  (∀ j : Fin 33, 6 ≤ j.val → 8 ≤ imass G j) ∧
  54 ≤ emass G ∧
  sumFin (fun k : Fin 33 => if 1 ≤ k.val ∧ k.val ≤ n then imass G k else 0) +
    sumFin (fun k : Fin 33 => if 6 ≤ k.val ∧ k.val < 6 + (12 - n) then imass G k else 0) =
    162 - 3 * (12 - n)

/-- The t = 6 system at level `n` (number of triangle neighbours of orbit 0). -/
def SysT6 (n : Nat) (G : Z3FpfGroupRing) : Prop :=
  Tri6 G ∧ G.Gauge ∧ Row0T6 n G ∧ CountT6 n G

/-! ### A triangle orbit with the fewest non-triangle neighbours -/

theorem list_exists_min {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ l : List α, (∃ x ∈ l, p x = true) →
      ∃ m ∈ l, p m = true ∧ ∀ y ∈ l, p y = true → f m ≤ f y
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | x :: xs, hex => by
    cases hxs : xs.any p
    · -- no witness in xs: x is the only one
      have hnone : ∀ y ∈ xs, p y = false := fun y hy =>
        Bool.not_eq_true _ ▸ List.any_eq_false.mp hxs y hy
      have hpx : p x = true := by
        obtain ⟨z, hz, hpz⟩ := hex
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hpz
        · rw [hnone z hz'] at hpz; exact absurd hpz Bool.false_ne_true
      refine ⟨x, List.mem_cons_self, hpx, fun y hy hpy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Nat.le_refl _
      · rw [hnone y hy'] at hpy; exact absurd hpy Bool.false_ne_true
    · obtain ⟨z, hz, hpz⟩ := List.any_eq_true.mp hxs
      obtain ⟨m, hm, hpm, hmin⟩ := list_exists_min p f xs ⟨z, hz, hpz⟩
      cases hpx : p x
      · refine ⟨m, List.mem_cons_of_mem x hm, hpm, fun y hy hpy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · rw [hpx] at hpy; exact absurd hpy Bool.false_ne_true
        · exact hmin y hy' hpy
      · if hle : f x ≤ f m then
          refine ⟨x, List.mem_cons_self, hpx, fun y hy hpy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Nat.le_refl _
          · exact Nat.le_trans hle (hmin y hy' hpy)
        else
          refine ⟨m, List.mem_cons_of_mem x hm, hpm, fun y hy hpy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Nat.le_of_lt (Nat.lt_of_not_le hle)
          · exact hmin y hy' hpy

theorem exists_min_tri (G : Z3FpfGroupRing) (hn : G.toOrbitMatrix.nI = 27) :
    ∃ k0 : Fin 33, G.toOrbitMatrix.B k0 k0 = 2 ∧
      ∀ k : Fin 33, G.toOrbitMatrix.B k k = 2 →
        G.toOrbitMatrix.xT k0 ≤ G.toOrbitMatrix.xT k := by
  have hc := tri_count G hn
  have hex : ∃ x ∈ List.finRange 33, decide (G.toOrbitMatrix.B x x = 2) = true := by
    cases hany : (List.finRange 33).any (fun k => decide (G.toOrbitMatrix.B k k = 2))
    · exfalso
      have h0 : sumFin (fun j : Fin 33 =>
          if G.toOrbitMatrix.B j j = 2 then (1 : Nat) else 0) = 0 := by
        apply zero_fun_sumFin
        intro j
        have hj := Bool.not_eq_true _ ▸ List.any_eq_false.mp hany j (List.mem_finRange j)
        exact if_neg (of_decide_eq_false hj)
      omega
    · exact List.any_eq_true.mp hany
  obtain ⟨m, _, hpm, hmin⟩ := list_exists_min (fun k => decide (G.toOrbitMatrix.B k k = 2))
    (fun k => G.toOrbitMatrix.xT k) _ hex
  exact ⟨m, of_decide_eq_true hpm, fun k hk =>
    hmin k (List.mem_finRange k) (decide_eq_true hk)⟩

/-! ### Reindexing conditional sums along the relabelling -/

theorem sum_reindex_cond (π : Fin 33 → Fin 33)
    (hinj : ∀ a b, π a = π b → a = b) (hsurj : ∀ y, ∃ x, π x = y)
    (P Q : Fin 33 → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ i, P i ↔ Q (π i)) (g : Fin 33 → Nat) :
    sumFin (fun i => if P i then g (π i) else 0) =
      sumFin (fun k => if Q k then g k else 0) := by
  have hpt : ∀ i, (if P i then g (π i) else 0) =
      (fun k => if Q k then g k else 0) (π i) := by
    intro i
    show (if P i then g (π i) else 0) = (if Q (π i) then g (π i) else 0)
    exact if_congr_prop (hPQ i) _ _
  rw [sumFin_congr hpt]
  exact sumFin_comp_eq π hinj hsurj (fun k => if Q k then g k else 0)

/-- Mass of a row of the relabelled frame is `xT` of the original row. -/
theorem imass_relabel (G G' : Z3FpfGroupRing) (π : Fin 33 → Fin 33)
    (hinj : ∀ a b, π a = π b → a = b) (hsurj : ∀ y, ∃ x, π x = y)
    (hB' : ∀ i j, G'.toOrbitMatrix.B i j = G.toOrbitMatrix.B (π i) (π j))
    (hdiag0 : ∀ j : Fin 33, G.toOrbitMatrix.B (π j) (π j) = 0 ↔ 6 ≤ j.val)
    (i : Fin 33) : imass G' i = G.toOrbitMatrix.xT (π i) := by
  unfold imass
  have hpt : ∀ j, (if 6 ≤ j.val ∧ j ≠ i then G'.toOrbitMatrix.B i j else 0) =
      (if (6 ≤ j.val ∧ j ≠ i) then G.toOrbitMatrix.B (π i) (π j) else 0) := by
    intro j
    rw [hB' i j]
  rw [sumFin_congr hpt]
  have hPQ : ∀ j, (6 ≤ j.val ∧ j ≠ i) ↔
      (fun k => G.toOrbitMatrix.B k k = 0 ∧ k ≠ π i) (π j) := by
    intro j
    show (6 ≤ j.val ∧ j ≠ i) ↔ (G.toOrbitMatrix.B (π j) (π j) = 0 ∧ π j ≠ π i)
    rw [hdiag0 j]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun e => h2 (hinj _ _ e)⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun e => h2 (congrArg π e)⟩⟩
  rw [sum_reindex_cond π hinj hsurj (fun j => 6 ≤ j.val ∧ j ≠ i)
    (fun k => G.toOrbitMatrix.B k k = 0 ∧ k ≠ π i) hPQ (fun k => G.toOrbitMatrix.B (π i) k)]
  unfold Z3FpfOrbitMatrix.xT
  apply sumFin_congr
  intro k
  if hk : k = π i then
    subst hk
    rw [if_neg (fun c => c.2 rfl)]
    if h0 : G.toOrbitMatrix.B (π i) (π i) = 0 then
      rw [if_pos h0, h0]
    else
      rw [if_neg h0]
  else
    if h0 : G.toOrbitMatrix.B k k = 0 then
      rw [if_pos ⟨h0, hk⟩, if_pos h0]
    else
      rw [if_neg (fun c => h0 c.1), if_neg h0]



/-! ### Normalization -/

/-- Every group-ring frame with `nI = 27` and a triangle orbit `k0` with the
    fewest non-triangle neighbours relabels and shifts to a frame satisfying
    `SysT6 (12 - xT k0)`. -/
theorem normalize_t6 (G : Z3FpfGroupRing) (hn : G.toOrbitMatrix.nI = 27)
    (k0 : Fin 33) (hk0 : G.toOrbitMatrix.B k0 k0 = 2)
    (hmin : ∀ k : Fin 33, G.toOrbitMatrix.B k k = 2 →
      G.toOrbitMatrix.xT k0 ≤ G.toOrbitMatrix.xT k) :
    ∃ G' : Z3FpfGroupRing, SysT6 (12 - G.toOrbitMatrix.xT k0) G' := by
  have hmem : ∀ j : Fin 33, j ∈ (relabelList G) k0 := mem_relabelList hk0
  have hlen : ((relabelList G) k0).length = 33 := relabelList_length hk0 hn
  have hnodup : ((relabelList G) k0).Nodup := relabelList_nodup hk0
  have hlr : ∀ i, (relabelSigma G) k0 hmem hlen ((relabelPi G) k0 hlen i) = i :=
    fun i => relabel_left hnodup hmem hlen i
  have hrr : ∀ j, (relabelPi G) k0 hlen ((relabelSigma G) k0 hmem hlen j) = j :=
    fun j => relabel_right hmem hlen j
  have πinj : ∀ a b : Fin 33,
      (relabelPi G) k0 hlen a = (relabelPi G) k0 hlen b → a = b := by
    intro a b h
    exact (hlr a).symm.trans ((congrArg _ h).trans (hlr b))
  have πsurj : ∀ y : Fin 33, ∃ x, (relabelPi G) k0 hlen x = y :=
    fun y => ⟨_, hrr y⟩
  have hπ0 : (relabelPi G) k0 hlen 0 = k0 :=
    (pi_eq_k0_iff hnodup hmem hlen 0).mpr rfl
  have hge7 := Z3FpfOrbitMatrix.xT_ge_seven G.toOrbitMatrix hn k0 hk0
  have hle12 := Z3FpfOrbitMatrix.xT_le_twelve G.toOrbitMatrix k0 hk0
  let π := (relabelPi G) k0 hlen
  let G₁ := G.perm π ((relabelSigma G) k0 hmem hlen) hlr hrr
  let G' := G₁.shift (normShiftC G₁)
  have hB' : ∀ i j : Fin 33, G'.toOrbitMatrix.B i j =
      G.toOrbitMatrix.B (π i) (π j) := by
    intro i j
    exact (shift_B G₁ _ i j).trans (perm_B G _ _ hlr hrr i j)
  have hB0j : ∀ j : Fin 33, G₁.toOrbitMatrix.B 0 j =
      G.toOrbitMatrix.B k0 (π j) := by
    intro j
    exact (perm_B G _ _ hlr hrr 0 j).trans (by rw [hπ0])
  have hB0le : ∀ j : Fin 33, j ≠ 0 → G₁.toOrbitMatrix.B 0 j ≤ 1 := by
    intro j hj
    rw [hB0j j]
    exact Z3FpfOrbitMatrix.tri_offdiag_le_one G.toOrbitMatrix k0 _ hk0
      (fun e => hj ((pi_eq_k0_iff hnodup hmem hlen j).mp e))
  have hdiag2 : ∀ i : Fin 33, G.toOrbitMatrix.B (π i) (π i) = 2 ↔ i.val < 6 :=
    fun i => pi_diag_iff hnodup hk0 hn hmem hlen i
  have hdiag0 : ∀ i : Fin 33, G.toOrbitMatrix.B (π i) (π i) = 0 ↔ 6 ≤ i.val := by
    intro i
    have h2 := hdiag2 i
    rcases G.toOrbitMatrix.diag_parity (π i) with h | h
    · refine ⟨fun _ => ?_, fun _ => h⟩
      have hn6 : ¬ i.val < 6 := fun hlt => by
        have := h2.mpr hlt
        omega
      omega
    · refine ⟨fun h' => by omega, fun hge => ?_⟩
      have := h2.mp h
      omega
  have hnbr : ∀ j : Fin 33, G.toOrbitMatrix.B k0 (π j) = 1 ↔
      (1 ≤ j.val ∧ j.val ≤ 12 - G.toOrbitMatrix.xT k0) ∨
        (6 ≤ j.val ∧ j.val < 6 + G.toOrbitMatrix.xT k0) :=
    fun j => pi_nbr_iff hnodup hk0 hn hmem hlen j
  have himass : ∀ i, imass G' i = G.toOrbitMatrix.xT (π i) :=
    imass_relabel G G' π πinj πsurj hB' hdiag0
  have h12 : 12 - (12 - G.toOrbitMatrix.xT k0) = G.toOrbitMatrix.xT k0 := by omega
  refine ⟨G', ⟨?_, ?_, ?_, ?_⟩⟩
  · -- Tri6
    intro i
    have e1 : G'.S i i 1 = G₁.S i i 1 := by
      show G₁.S i i (1 + normShiftC G₁ i - normShiftC G₁ i) = G₁.S i i 1
      rw [fin3_add_sub_cancel]
    have e2 : G₁.S i i 1 = G.S (π i) (π i) 1 := rfl
    rw [e1, e2, ← B_diag2_iff]
    exact hdiag2 i
  · -- Gauge
    intro j hj h
    have hj0 : j ≠ 0 := fun e => by
      have : j.val = 0 := congrArg Fin.val e
      omega
    have hf : ∀ s : Fin 3, G'.S 0 j s = true → s = 0 := by
      intro s hs
      have hle := hB0le j hj0
      have hBj : G₁.toOrbitMatrix.B 0 j = 0 ∨ G₁.toOrbitMatrix.B 0 j = 1 := by
        omega
      rcases hBj with h0 | h1
      · have hsf : G'.S 0 j s = false := by
          show G₁.S 0 j (s + normShiftC G₁ j - normShiftC G₁ 0) = false
          rw [normShiftC_ne hj0, normShiftC_zero, fin3_sub_zero]
          exact normShift_all_false G₁ j h0 _
        rw [hsf] at hs
        exact Bool.noConfusion hs
      · exact (normShift_row0_eq G₁ j hj0 h1 s).mp hs
    rcases h with h1 | h2
    · exact absurd (hf 1 h1) (by decide : (1 : Fin 3) ≠ 0)
    · exact absurd (hf 2 h2) (by decide : (2 : Fin 3) ≠ 0)
  · -- Row0T6
    intro j hj s
    have hj0 : j ≠ 0 := fun e => by
      have : j.val = 0 := congrArg Fin.val e
      omega
    rw [h12]
    have hR := (hnbr j).symm
    have hle : G.toOrbitMatrix.B k0 (π j) ≤ 1 := by
      have := hB0le j hj0
      rw [hB0j j] at this
      exact this
    if hB1 : G.toOrbitMatrix.B k0 (π j) = 1 then
      have hR' := hR.mpr hB1
      have hspec : G'.S 0 j s = true ↔ s = 0 := by
        have hB1' : G₁.toOrbitMatrix.B 0 j = 1 := by
          rw [hB0j j]
          exact hB1
        exact normShift_row0_eq G₁ j hj0 hB1' s
      exact ⟨fun h => ⟨hspec.mp h, hR'⟩, fun ⟨hs, _⟩ => hspec.mpr hs⟩
    else
      have hB0 : G.toOrbitMatrix.B k0 (π j) = 0 := by omega
      have hR' := fun hR'' => hB1 (hR.mp hR'')
      have hB0' : G₁.toOrbitMatrix.B 0 j = 0 := by
        rw [hB0j j]
        exact hB0
      have hsf : G'.S 0 j s = false := by
        show G₁.S 0 j (s + normShiftC G₁ j - normShiftC G₁ 0) = false
        rw [normShiftC_ne hj0, normShiftC_zero, fin3_sub_zero]
        exact normShift_all_false G₁ j hB0' _
      rw [hsf]
      exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hR''⟩ => absurd hR'' hR'⟩
  · -- CountT6
    unfold CountT6
    rw [h12]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [himass k]
      exact hmin (π k) ((hdiag2 k).mpr hk)
    · intro j hj
      rw [himass j]
      have hI : G.toOrbitMatrix.B (π j) (π j) = 0 := (hdiag0 j).mpr hj
      have ha := Z3FpfOrbitMatrix.aI_ge_four G.toOrbitMatrix hn (π j) hI
      have hx := Z3FpfOrbitMatrix.xT_eq_of_I G.toOrbitMatrix (π j) hI
      omega
    · unfold emass
      have hpt : ∀ k, (if k.val < 6 then imass G' k else 0) =
          (if k.val < 6 then G.toOrbitMatrix.xT (π k) else 0) := by
        intro k
        rw [himass k]
      rw [sumFin_congr hpt, sum_reindex_cond π πinj πsurj (fun k => k.val < 6)
        (fun k => G.toOrbitMatrix.B k k = 2) (fun k => (hdiag2 k).symm)
        (fun k => G.toOrbitMatrix.xT k)]
      exact Z3FpfOrbitMatrix.t6_E_ge G.toOrbitMatrix hn
    · have hA := Z3FpfOrbitMatrix.eqA0_t6 G.toOrbitMatrix hn k0 hk0
      have hT : sumFin (fun k : Fin 33 =>
          if 1 ≤ k.val ∧ k.val ≤ 12 - G.toOrbitMatrix.xT k0 then imass G' k else 0) =
          sumFin (fun k => if G.toOrbitMatrix.B k0 k = 1 ∧ G.toOrbitMatrix.B k k = 2
            then G.toOrbitMatrix.xT k else 0) := by
        have hpt : ∀ k, (if 1 ≤ k.val ∧ k.val ≤ 12 - G.toOrbitMatrix.xT k0
            then imass G' k else 0) =
            (if 1 ≤ k.val ∧ k.val ≤ 12 - G.toOrbitMatrix.xT k0
              then G.toOrbitMatrix.xT (π k) else 0) := by
          intro k
          rw [himass k]
        rw [sumFin_congr hpt]
        apply sum_reindex_cond π πinj πsurj
        intro k
        show (1 ≤ k.val ∧ k.val ≤ 12 - G.toOrbitMatrix.xT k0) ↔
          (G.toOrbitMatrix.B k0 (π k) = 1 ∧ G.toOrbitMatrix.B (π k) (π k) = 2)
        rw [hnbr k, hdiag2 k]
        constructor
        · intro h
          exact ⟨Or.inl h, by omega⟩
        · rintro ⟨h | h, h6⟩
          · exact h
          · exact absurd h.1 (by omega)
      have hIs : sumFin (fun k : Fin 33 =>
          if 6 ≤ k.val ∧ k.val < 6 + G.toOrbitMatrix.xT k0 then imass G' k else 0) =
          sumFin (fun k => if G.toOrbitMatrix.B k0 k = 1 ∧ G.toOrbitMatrix.B k k = 0
            then G.toOrbitMatrix.xT k else 0) := by
        have hpt : ∀ k, (if 6 ≤ k.val ∧ k.val < 6 + G.toOrbitMatrix.xT k0
            then imass G' k else 0) =
            (if 6 ≤ k.val ∧ k.val < 6 + G.toOrbitMatrix.xT k0
              then G.toOrbitMatrix.xT (π k) else 0) := by
          intro k
          rw [himass k]
        rw [sumFin_congr hpt]
        apply sum_reindex_cond π πinj πsurj
        intro k
        show (6 ≤ k.val ∧ k.val < 6 + G.toOrbitMatrix.xT k0) ↔
          (G.toOrbitMatrix.B k0 (π k) = 1 ∧ G.toOrbitMatrix.B (π k) (π k) = 0)
        rw [hnbr k, hdiag0 k]
        constructor
        · intro h
          exact ⟨Or.inr h, h.1⟩
        · rintro ⟨h | h, h6⟩
          · exact absurd h6 (by omega)
          · exact h
      have hI4 : sumFin (fun k => if G.toOrbitMatrix.B k0 k = 1 ∧ G.toOrbitMatrix.B k k = 0
            then G.toOrbitMatrix.xT k else 0) =
          4 * sumFin (fun k => if G.toOrbitMatrix.B k k = 0 ∧ G.toOrbitMatrix.B k0 k = 1
            then (1 : Nat) else 0) +
          sumFin (fun k => if G.toOrbitMatrix.B k0 k = 1 ∧ G.toOrbitMatrix.B k k = 0
            then G.toOrbitMatrix.aI k else 0) := by
        rw [← sumFin_mul_left, ← sumFin_add]
        apply sumFin_congr
        intro k
        if h : G.toOrbitMatrix.B k0 k = 1 ∧ G.toOrbitMatrix.B k k = 0 then
          rewrite [if_pos h, if_pos ⟨h.2, h.1⟩, if_pos h,
            Z3FpfOrbitMatrix.xT_eq_of_I G.toOrbitMatrix k h.2]
          omega
        else
          rw [if_neg h, if_neg (fun c => h ⟨c.2, c.1⟩), if_neg h]
      have hcnt := nonNbr_count G k0 hk0
      rw [hT, hIs, hI4, hcnt]
      omega

/-- The t = 6 branch is excluded once the six systems `SysT6 n`, `n ≤ 5`,
    are empty.  Conditional on exactly those six statements. -/
theorem z3_fpf_t6_excluded
    (h : ∀ n : Nat, n ≤ 5 → ¬ ∃ G : Z3FpfGroupRing, SysT6 n G) :
    ¬ ∃ G : Z3FpfGroupRing, G.toOrbitMatrix.nI = 27 := by
  rintro ⟨G, hn⟩
  obtain ⟨k0, hk0, hmin⟩ := exists_min_tri G hn
  obtain ⟨G', hG'⟩ := normalize_t6 G hn k0 hk0 hmin
  have hge7 := Z3FpfOrbitMatrix.xT_ge_seven G.toOrbitMatrix hn k0 hk0
  exact h (12 - G.toOrbitMatrix.xT k0) (by omega) ⟨G', hG'⟩

/-- Graph-level t = 6 exclusion: a fixed-point-free order-3 automorphism with
    `18` automorphism edges is excluded once the systems `SysT6 n` are empty. -/
theorem conway_no_z3_fpf_t6
    (h : ∀ n : Nat, n ≤ 5 → ¬ ∃ G : Z3FpfGroupRing, SysT6 n G) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ g : Fin 99 → Fin 99,
      IsZ3FpfAutomorphism A g ∧
      sumFin (fun x : Fin 99 => if A x (g x) = 1 then (1 : Nat) else 0) = 18 := by
  rintro ⟨A, hA, g, hg, h18⟩
  have hcount := conway_z3_fpf_triangle_edge_count A hA g hg
  rw [h18] at hcount
  have hT : sumFin (fun k : Fin 33 =>
      if (fpfGroupRing A hA g hg).S k k 1 = true then (1 : Nat) else 0) = 6 := by
    omega
  have hnI : (fpfGroupRing A hA g hg).toOrbitMatrix.nI = 27 := by
    have hsplit : sumFin (fun k : Fin 33 =>
          if (fpfGroupRing A hA g hg).toOrbitMatrix.B k k = 2 then (1 : Nat) else 0) +
        sumFin (fun k : Fin 33 =>
          if (fpfGroupRing A hA g hg).toOrbitMatrix.B k k = 0 then (1 : Nat) else 0) = 33 := by
      have htot : sumFin (fun _ : Fin 33 => (1 : Nat)) = 33 := by decide
      have hs : sumFin (fun k : Fin 33 =>
            if (fpfGroupRing A hA g hg).toOrbitMatrix.B k k = 2 then (1 : Nat) else 0) +
          sumFin (fun k : Fin 33 =>
            if (fpfGroupRing A hA g hg).toOrbitMatrix.B k k = 0 then (1 : Nat) else 0) =
          sumFin (fun _ : Fin 33 => (1 : Nat)) := by
        rw [← sumFin_add]
        apply sumFin_congr
        intro k
        rcases (fpfGroupRing A hA g hg).toOrbitMatrix.diag_parity k with hd | hd
        · rw [if_neg (by omega : ¬ ((fpfGroupRing A hA g hg).toOrbitMatrix.B k k = 2)),
            if_pos hd]
        · rw [if_pos hd,
            if_neg (by omega : ¬ ((fpfGroupRing A hA g hg).toOrbitMatrix.B k k = 0))]
      omega
    have hB2 : sumFin (fun k : Fin 33 =>
        if (fpfGroupRing A hA g hg).toOrbitMatrix.B k k = 2 then (1 : Nat) else 0) =
        sumFin (fun k : Fin 33 =>
          if (fpfGroupRing A hA g hg).S k k 1 = true then (1 : Nat) else 0) := by
      apply sumFin_congr
      intro k
      exact if_congr_prop (B_diag2_iff _ k) _ _
    have hnI' : (fpfGroupRing A hA g hg).toOrbitMatrix.nI =
        sumFin (fun k : Fin 33 =>
          if (fpfGroupRing A hA g hg).toOrbitMatrix.B k k = 0 then (1 : Nat) else 0) := rfl
    omega
  exact z3_fpf_t6_excluded h ⟨fpfGroupRing A hA g hg, hnI⟩

#print axioms normalize_t6
#print axioms z3_fpf_t6_excluded
#print axioms conway_no_z3_fpf_t6

end T6
end Z3FpfGroupRing
end Matrix99
