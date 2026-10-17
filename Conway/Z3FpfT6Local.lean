/-
  Conway/Z3FpfT6Local.lean

  Local structure of a normalized t = 6 frame (`T6.SysT6 n G`) around the
  triangle orbit 0.  `P n` is the set of the 12 neighbour orbits of orbit 0
  (positions 1..n and 6..17-n); with the group-ring equation at row 0:

  * `lemA`: every j ∈ P has exactly one k ∈ P with `S k j 0` (the shift-0
    edges inside P form a perfect matching: the 6 triangles through (0,0));
  * `lemB1`, `lemB2`: every j ∈ P has exactly one k ∈ P with `S k j 1`, and
    exactly one with `S k j 2` (the shift-1 edges form a permutation);
  * `lemC`: every orbit j ∉ P, j ≠ 0, has, for each shift s, exactly two
    k ∈ P with `S k j s`.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.Z3FpfCNFT6

namespace Matrix99
open ConwayOrbit

namespace Z3FpfGroupRing
namespace T6L
open T6 Z3FpfOrbitMatrix

/-- The 12 neighbour positions of orbit 0 at level `n`. -/
def P (n : Nat) (j : Fin 33) : Prop :=
  (1 ≤ j.val ∧ j.val ≤ n) ∨ (6 ≤ j.val ∧ j.val < 6 + (12 - n))

instance (n : Nat) : DecidablePred (P n) := fun j => by unfold P; infer_instance

theorem fin3_sub0 : ∀ s : Fin 3, s - 0 = s := by decide

theorem iteAndF1 {a b : Bool} (ha : a = false) :
    (if a = true ∧ b = true then (1 : Nat) else 0) = 0 := by
  rw [if_neg (fun hc : a = true ∧ b = true => by rw [ha] at hc; exact Bool.false_ne_true hc.1)]

theorem iteAndF2 {a b : Bool} (hb : b = false) :
    (if a = true ∧ b = true then (1 : Nat) else 0) = 0 := by
  rw [if_neg (fun hc : a = true ∧ b = true => by rw [hb] at hc; exact Bool.false_ne_true hc.2)]

theorem iteAndT {a b : Bool} (ha : a = true) (hb : b = true) :
    (if a = true ∧ b = true then (1 : Nat) else 0) = 1 := by
  rw [if_pos ⟨ha, hb⟩]

theorem iteF {a : Bool} (ha : a = false) : (if a = true then (1 : Nat) else 0) = 0 := by
  rw [ha]; rfl

theorem iteT {a : Bool} (ha : a = true) : (if a = true then (1 : Nat) else 0) = 1 := by
  rw [ha]; rfl

theorem bfalse {a : Bool} {p : Prop} (h : a = true → p) (hp : ¬ p) : a = false := by
  cases e : a
  · rfl
  · exact absurd (h e) hp

theorem j_ne (j : Fin 33) (hj1 : 1 ≤ j.val) (s : Fin 3) : ¬ ((0 : Fin 33) = j ∧ s = 0) :=
  fun hc => by have := congrArg Fin.val hc.1; simp at this; omega

section localStruct
variable {n : Nat} {G : Z3FpfGroupRing} (h : SysT6 n G)
include h

theorem row0_true (j : Fin 33) (hj : 1 ≤ j.val) (s : Fin 3) :
    G.S 0 j s = true ↔ (s = 0 ∧ P n j) := h.2.2.1 j hj s

theorem S00 : G.S 0 0 0 = false ∧ G.S 0 0 1 = true ∧ G.S 0 0 2 = true := by
  refine ⟨G.loopless 0, (h.1 0).mpr (by decide), ?_⟩
  rw [← G.diag 0]
  exact (h.1 0).mpr (by decide)

theorem row0_off (j : Fin 33) (hj : 1 ≤ j.val) (t : Fin 3) (ht : t ≠ 0) : G.S 0 j t = false :=
  bfalse (fun e => ((row0_true h j hj t).mp e).1) ht

/-- For `k ≠ 0` the inner sum of the row-0 equation keeps only the shift 0. -/
theorem inner_k (j k : Fin 33) (hk : 1 ≤ k.val) (s : Fin 3) :
    sumFin (fun u : Fin 3 => if G.S 0 k u = true ∧ G.S k j (s - u) = true then 1 else 0) =
      (if P n k ∧ G.S k j s = true then 1 else 0) := by
  rw [Z3FpfGroupRing.sumFin_fin3, iteAndF1 (row0_off h k hk 1 (by decide)),
    iteAndF1 (row0_off h k hk 2 (by decide)), fin3_sub0]
  simp only [Nat.add_zero]
  if hp : P n k then
    have e0 : G.S 0 k 0 = true := (row0_true h k hk 0).mpr ⟨rfl, hp⟩
    if hs : G.S k j s = true then
      rw [iteAndT e0 hs, if_pos ⟨hp, hs⟩]
    else
      rw [if_neg (fun hc : G.S 0 k 0 = true ∧ G.S k j s = true => hs hc.2),
        if_neg (fun hc : P n k ∧ G.S k j s = true => hs hc.2)]
  else
    have e0 : G.S 0 k 0 = false := bfalse (fun e => ((row0_true h k hk 0).mp e).2) hp
    rw [iteAndF1 e0, if_neg (fun hc : P n k ∧ G.S k j s = true => hp hc.1)]

/-- The row-0 equation, split into the term `k = 0` and the sum over `P`. -/
theorem row0_split (j : Fin 33) (s : Fin 3) :
    sumFin (fun k => sumFin (fun u : Fin 3 =>
        if G.S 0 k u = true ∧ G.S k j (s - u) = true then 1 else 0)) =
      sumFin (fun u : Fin 3 => if G.S 0 0 u = true ∧ G.S 0 j (s - u) = true then 1 else 0) +
        sumFin (fun k => if P n k ∧ G.S k j s = true then 1 else 0) := by
  have hpt : ∀ k : Fin 33, sumFin (fun u : Fin 3 =>
      if G.S 0 k u = true ∧ G.S k j (s - u) = true then 1 else 0) =
      (if k = 0 then sumFin (fun u : Fin 3 =>
        if G.S 0 0 u = true ∧ G.S 0 j (s - u) = true then 1 else 0) else 0) +
      (if P n k ∧ G.S k j s = true then 1 else 0) := by
    intro k
    if hk : k = 0 then
      subst hk
      have hnp : ¬ P n 0 := fun hc => by unfold P at hc; simp at hc
      rw [if_pos rfl, if_neg (fun hc : P n 0 ∧ G.S 0 j s = true => hnp hc.1)]
      exact (Nat.add_zero _).symm
    else
      have hk1 : 1 ≤ k.val := by
        have : k.val ≠ 0 := fun e => hk (Fin.ext e)
        omega
      rw [if_neg hk, Nat.zero_add]
      exact inner_k h j k hk1 s
  rw [sumFin_congr hpt, sumFin_add, sumFin_eq_single 0]

theorem lemA (j : Fin 33) (hj : P n j) :
    sumFin (fun k => if P n k ∧ G.S k j 0 = true then 1 else 0) = 1 := by
  have hj1 : 1 ≤ j.val := by unfold P at hj; omega
  have he := G.eq 0 j 0
  rw [row0_split h j 0, Z3FpfGroupRing.sumFin_fin3] at he
  obtain ⟨z0, z1, z2⟩ := S00 h
  rw [iteAndF1 z0, iteAndF2 (row0_off h j hj1 (0 - 1) (by decide)),
    iteAndF2 (row0_off h j hj1 (0 - 2) (by decide)),
    iteT ((row0_true h j hj1 0).mpr ⟨rfl, hj⟩), if_neg (j_ne j hj1 0)] at he
  omega

theorem lemB1 (j : Fin 33) (hj : P n j) :
    sumFin (fun k => if P n k ∧ G.S k j 1 = true then 1 else 0) = 1 := by
  have hj1 : 1 ≤ j.val := by unfold P at hj; omega
  have he := G.eq 0 j 1
  rw [row0_split h j 1, Z3FpfGroupRing.sumFin_fin3] at he
  obtain ⟨z0, z1, z2⟩ := S00 h
  have b1 : G.S 0 j (1 - 1) = true := by
    rw [show (1 - 1 : Fin 3) = 0 by decide]
    exact (row0_true h j hj1 0).mpr ⟨rfl, hj⟩
  rw [iteAndF1 z0, iteAndT z1 b1, iteAndF2 (row0_off h j hj1 (1 - 2) (by decide)),
    iteF (row0_off h j hj1 1 (by decide)), if_neg (j_ne j hj1 1)] at he
  omega

theorem lemB2 (j : Fin 33) (hj : P n j) :
    sumFin (fun k => if P n k ∧ G.S k j 2 = true then 1 else 0) = 1 := by
  have hj1 : 1 ≤ j.val := by unfold P at hj; omega
  have he := G.eq 0 j 2
  rw [row0_split h j 2, Z3FpfGroupRing.sumFin_fin3] at he
  obtain ⟨z0, z1, z2⟩ := S00 h
  have b2 : G.S 0 j (2 - 2) = true := by
    rw [show (2 - 2 : Fin 3) = 0 by decide]
    exact (row0_true h j hj1 0).mpr ⟨rfl, hj⟩
  rw [iteAndF1 z0, iteAndF2 (row0_off h j hj1 (2 - 1) (by decide)), iteAndT z2 b2,
    iteF (row0_off h j hj1 2 (by decide)), if_neg (j_ne j hj1 2)] at he
  omega

theorem lemC (j : Fin 33) (hj0 : 1 ≤ j.val) (hj : ¬ P n j) (s : Fin 3) :
    sumFin (fun k => if P n k ∧ G.S k j s = true then 1 else 0) = 2 := by
  have he := G.eq 0 j s
  rw [row0_split h j s, Z3FpfGroupRing.sumFin_fin3] at he
  obtain ⟨z0, z1, z2⟩ := S00 h
  have off : ∀ t : Fin 3, G.S 0 j t = false :=
    fun t => bfalse (fun e => ((row0_true h j hj0 t).mp e).2) hj
  rw [iteAndF1 z0, iteAndF2 (off _), iteAndF2 (off _), iteF (off s), if_neg (j_ne j hj0 s)] at he
  omega

end localStruct

#print axioms lemA
#print axioms lemB1
#print axioms lemB2
#print axioms lemC

end T6L
end Z3FpfGroupRing
end Matrix99
