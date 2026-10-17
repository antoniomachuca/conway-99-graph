/-
  Conway/Z3FpfT6Sigma.lean

  Normal form for the matching σ (shift-0 edges inside the 12 neighbour
  orbits `P n` of orbit 0) of a normalized t = 6 frame.

  * Part A (`sysT6_perm`): relabelling the orbits by a permutation that maps
    each of the blocks {0}, [1, n], [n+1, 5], [6, 17-n], [18-n, 32] to itself
    preserves `SysT6 n` (including the counting normal form `CountT6`).
  * Part B (`partner`, `S0_iff`): σ is a fixed-point-free involution of `P n`.
  * Part C (`bp`): sorting one block of positions by a key.
  * Part D1-D3 (`rank_bp`, `pos_cross`, `pos_small`, `pos_large`): in a block
    sorted by `keyI`, the cross elements come first, then each small element
    at `p` with its partner at `p + h`.
  * Part D4 (`sigma_normal`): every `SysT6 n` frame can be relabelled, keeping
    `SysT6 n`, so that for i, j ∈ P: `S i j 0 ↔ i = cp n b j`, for some
    `b ≤ n` with `n - b` even (12 cases (n, b) for n ≤ 5).

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.Z3FpfT6Local
import Conway.Z3Fixed3Normal

namespace Matrix99
open ConwayOrbit

namespace Z3FpfGroupRing
namespace T6S
open T6 T6L Z3FpfOrbitMatrix

/-- Block of an orbit at level `n`. -/
def Blk (n : Nat) (i : Fin 33) : Nat :=
  if i.val = 0 then 0 else if i.val ≤ n then 1 else if i.val < 6 then 2
  else if i.val < 6 + (12 - n) then 3 else 4

section blk
variable {n : Nat}

theorem blk_zero (hn : n ≤ 5) (i : Fin 33) : Blk n i = 0 ↔ i.val = 0 := by
  unfold Blk
  if h0 : i.val = 0 then rw [if_pos h0]; exact ⟨fun _ => h0, fun _ => rfl⟩
  else
    rw [if_neg h0]
    if h1 : i.val ≤ n then rw [if_pos h1]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h0⟩
    else if h2 : i.val < 6 then
      rw [if_neg h1, if_pos h2]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h0⟩
    else if h3 : i.val < 6 + (12 - n) then
      rw [if_neg h1, if_neg h2, if_pos h3]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h0⟩
    else
      rw [if_neg h1, if_neg h2, if_neg h3]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h0⟩

theorem blk_lt6 (hn : n ≤ 5) (i : Fin 33) : Blk n i ≤ 2 ↔ i.val < 6 := by
  unfold Blk
  if h0 : i.val = 0 then rw [if_pos h0]; exact ⟨fun _ => by omega, fun _ => by decide⟩
  else
    rw [if_neg h0]
    if h1 : i.val ≤ n then rw [if_pos h1]; exact ⟨fun _ => by omega, fun _ => by decide⟩
    else if h2 : i.val < 6 then
      rw [if_neg h1, if_pos h2]; exact ⟨fun _ => h2, fun _ => by decide⟩
    else if h3 : i.val < 6 + (12 - n) then
      rw [if_neg h1, if_neg h2, if_pos h3]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h2⟩
    else
      rw [if_neg h1, if_neg h2, if_neg h3]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h2⟩

theorem blk_P (hn : n ≤ 5) (i : Fin 33) : (Blk n i = 1 ∨ Blk n i = 3) ↔ P n i := by
  unfold Blk P
  if h0 : i.val = 0 then
    rw [if_pos h0]
    exact ⟨fun e => by rcases e with e | e <;> exact absurd e (by decide), fun hp => by omega⟩
  else
    rw [if_neg h0]
    if h1 : i.val ≤ n then
      rw [if_pos h1]; exact ⟨fun _ => Or.inl ⟨by omega, h1⟩, fun _ => Or.inl rfl⟩
    else if h2 : i.val < 6 then
      rw [if_neg h1, if_pos h2]
      exact ⟨fun e => by rcases e with e | e <;> exact absurd e (by decide), fun hp => by omega⟩
    else if h3 : i.val < 6 + (12 - n) then
      rw [if_neg h1, if_neg h2, if_pos h3]
      exact ⟨fun _ => Or.inr ⟨by omega, h3⟩, fun _ => Or.inr rfl⟩
    else
      rw [if_neg h1, if_neg h2, if_neg h3]
      exact ⟨fun e => by rcases e with e | e <;> exact absurd e (by decide), fun hp => by omega⟩

theorem blk_T (hn : n ≤ 5) (i : Fin 33) : Blk n i = 1 ↔ (1 ≤ i.val ∧ i.val ≤ n) := by
  unfold Blk
  if h0 : i.val = 0 then rw [if_pos h0]; exact ⟨fun e => absurd e (by decide), fun hp => by omega⟩
  else
    rw [if_neg h0]
    if h1 : i.val ≤ n then rw [if_pos h1]; exact ⟨fun _ => ⟨by omega, h1⟩, fun _ => rfl⟩
    else if h2 : i.val < 6 then
      rw [if_neg h1, if_pos h2]; exact ⟨fun e => absurd e (by decide), fun hp => by omega⟩
    else if h3 : i.val < 6 + (12 - n) then
      rw [if_neg h1, if_neg h2, if_pos h3]; exact ⟨fun e => absurd e (by decide), fun hp => by omega⟩
    else
      rw [if_neg h1, if_neg h2, if_neg h3]; exact ⟨fun e => absurd e (by decide), fun hp => by omega⟩

theorem blk_N (hn : n ≤ 5) (i : Fin 33) : Blk n i = 3 ↔ (6 ≤ i.val ∧ i.val < 6 + (12 - n)) := by
  unfold Blk
  if h0 : i.val = 0 then rw [if_pos h0]; exact ⟨fun e => absurd e (by decide), fun hp => by omega⟩
  else
    rw [if_neg h0]
    if h1 : i.val ≤ n then rw [if_pos h1]; exact ⟨fun e => absurd e (by decide), fun hp => by omega⟩
    else if h2 : i.val < 6 then
      rw [if_neg h1, if_pos h2]; exact ⟨fun e => absurd e (by decide), fun hp => by omega⟩
    else if h3 : i.val < 6 + (12 - n) then
      rw [if_neg h1, if_neg h2, if_pos h3]; exact ⟨fun _ => ⟨by omega, h3⟩, fun _ => rfl⟩
    else
      rw [if_neg h1, if_neg h2, if_neg h3]; exact ⟨fun e => absurd e (by decide), fun hp => by omega⟩

end blk

/-! ## Part A: block-preserving relabellings keep `SysT6 n` -/

section partA
variable {n : Nat} {G : Z3FpfGroupRing}

theorem perm_S (π σ : Fin 33 → Fin 33) (h1 : ∀ i, σ (π i) = i) (h2 : ∀ i, π (σ i) = i)
    (i j : Fin 33) (s : Fin 3) : (G.perm π σ h1 h2).S i j s = G.S (π i) (π j) s := rfl

theorem pinj (π σ : Fin 33 → Fin 33) (h1 : ∀ i, σ (π i) = i) :
    ∀ a b : Fin 33, π a = π b → a = b := by
  intro a b h
  have h' := congrArg σ h
  rw [h1 a, h1 b] at h'
  exact h'

theorem psurj (π σ : Fin 33 → Fin 33) (h2 : ∀ i, π (σ i) = i) : ∀ y : Fin 33, ∃ x, π x = y :=
  fun y => ⟨σ y, h2 y⟩

theorem π0 (hn : n ≤ 5) (π : Fin 33 → Fin 33) (hb : ∀ i, Blk n (π i) = Blk n i) : π 0 = 0 := by
  apply Fin.ext
  exact (blk_zero hn (π 0)).mp ((hb 0).trans ((blk_zero hn 0).mpr rfl))

theorem lt6_iff (hn : n ≤ 5) (π : Fin 33 → Fin 33) (hb : ∀ i, Blk n (π i) = Blk n i)
    (j : Fin 33) : (π j).val < 6 ↔ j.val < 6 := by
  rw [← blk_lt6 hn (π j), hb j, blk_lt6 hn j]

/-- Mass of a row is carried along the relabelling. -/
theorem imass_perm (hn : n ≤ 5) (π σ : Fin 33 → Fin 33) (h1 : ∀ i, σ (π i) = i)
    (h2 : ∀ i, π (σ i) = i) (hb : ∀ i, Blk n (π i) = Blk n i) (k : Fin 33) :
    imass (G.perm π σ h1 h2) k = imass G (π k) := by
  unfold imass
  have hpt : ∀ j : Fin 33,
      (if 6 ≤ j.val ∧ j ≠ k then (G.perm π σ h1 h2).toOrbitMatrix.B k j else 0) =
      (fun j' : Fin 33 => if 6 ≤ j'.val ∧ j' ≠ π k then G.toOrbitMatrix.B (π k) j' else 0)
        (π j) := by
    intro j
    show _ = (if 6 ≤ (π j).val ∧ π j ≠ π k then G.toOrbitMatrix.B (π k) (π j) else 0)
    rw [perm_B]
    have e6 : 6 ≤ j.val ↔ 6 ≤ (π j).val := by
      have := lt6_iff hn π hb j
      exact ⟨fun h => by
        have : ¬ j.val < 6 := by omega
        have : ¬ (π j).val < 6 := fun h' => this ((lt6_iff hn π hb j).mp h')
        omega, fun h => by
        have : ¬ (π j).val < 6 := by omega
        have : ¬ j.val < 6 := fun h' => this ((lt6_iff hn π hb j).mpr h')
        omega⟩
    have ek : j ≠ k ↔ π j ≠ π k :=
      ⟨fun h e => h (pinj π σ h1 _ _ e), fun h e => h (congrArg π e)⟩
    if hc : 6 ≤ j.val ∧ j ≠ k then
      rw [if_pos hc, if_pos ⟨e6.mp hc.1, ek.mp hc.2⟩]
    else
      rw [if_neg hc, if_neg (fun h => hc ⟨e6.mpr h.1, ek.mpr h.2⟩)]
  rw [sumFin_congr hpt]
  exact sumFin_comp_eq π (pinj π σ h1) (psurj π σ h2)
    (fun j' : Fin 33 => if 6 ≤ j'.val ∧ j' ≠ π k then G.toOrbitMatrix.B (π k) j' else 0)

/-- Sums over a block-defined set of a function of the orbit index are invariant. -/
theorem sum_blk (π σ : Fin 33 → Fin 33) (h1 : ∀ i, σ (π i) = i) (h2 : ∀ i, π (σ i) = i)
    (hb : ∀ i, Blk n (π i) = Blk n i) (f : Fin 33 → Nat) (p : Nat → Prop) [DecidablePred p] :
    sumFin (fun k => if p (Blk n k) then f (π k) else 0) =
      sumFin (fun k => if p (Blk n k) then f k else 0) := by
  have hpt : ∀ k : Fin 33, (if p (Blk n k) then f (π k) else 0) =
      (fun k' : Fin 33 => if p (Blk n k') then f k' else 0) (π k) := by
    intro k
    show _ = (if p (Blk n (π k)) then f (π k) else 0)
    rw [hb k]
  rw [sumFin_congr hpt]
  exact sumFin_comp_eq π (pinj π σ h1) (psurj π σ h2)
    (fun k' : Fin 33 => if p (Blk n k') then f k' else 0)

theorem sysT6_perm (hn : n ≤ 5) (π σ : Fin 33 → Fin 33) (h1 : ∀ i, σ (π i) = i)
    (h2 : ∀ i, π (σ i) = i) (hb : ∀ i, Blk n (π i) = Blk n i) (h : SysT6 n G) :
    SysT6 n (G.perm π σ h1 h2) := by
  obtain ⟨htri, hg, hrow, hc⟩ := h
  have hP : ∀ j, P n (π j) ↔ P n j := by
    intro j; rw [← blk_P hn, ← blk_P hn, hb j]
  have h1' : ∀ j : Fin 33, 1 ≤ j.val → 1 ≤ (π j).val := by
    intro j hj
    have : (π j).val ≠ 0 := fun e => by
      have := (blk_zero hn (π j)).mpr e
      rw [hb j] at this
      have := (blk_zero hn j).mp this
      omega
    omega
  have p0 := π0 hn π hb
  have hS := perm_S (G := G) π σ h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [hS, htri (π i), lt6_iff hn π hb i]
  · intro j hj hs
    rw [hS, hS] at hs
    rw [hS, p0]
    rw [p0] at hs
    exact hg (π j) (h1' j hj) hs
  · intro j hj s
    rw [hS, p0, hrow (π j) (h1' j hj) s]
    have := hP j
    unfold P at this
    rw [this]
  · obtain ⟨c1, c2, c3, c4⟩ := hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [imass_perm hn π σ h1 h2 hb k]
      exact c1 (π k) ((lt6_iff hn π hb k).mpr hk)
    · intro j hj
      rw [imass_perm hn π σ h1 h2 hb j]
      apply c2
      have : ¬ (π j).val < 6 := fun h => by have := (lt6_iff hn π hb j).mp h; omega
      omega
    · show 54 ≤ sumFin (fun k : Fin 33 => if k.val < 6 then imass (G.perm π σ h1 h2) k else 0)
      have e : ∀ k : Fin 33, (if k.val < 6 then imass (G.perm π σ h1 h2) k else 0) =
          (if (fun b => b ≤ 2) (Blk n k) then imass G (π k) else 0) := by
        intro k
        rw [imass_perm hn π σ h1 h2 hb k]
        if hk : k.val < 6 then rw [if_pos hk, if_pos ((blk_lt6 hn k).mpr hk)]
        else rw [if_neg hk, if_neg (fun h => hk ((blk_lt6 hn k).mp h))]
      rw [sumFin_congr e, sum_blk π σ h1 h2 hb (imass G) (fun b => b ≤ 2)]
      have e2 : ∀ k : Fin 33, (if (fun b => b ≤ 2) (Blk n k) then imass G k else 0) =
          (if k.val < 6 then imass G k else 0) := by
        intro k
        if hk : k.val < 6 then rw [if_pos hk, if_pos ((blk_lt6 hn k).mpr hk)]
        else rw [if_neg hk, if_neg (fun h => hk ((blk_lt6 hn k).mp h))]
      rw [sumFin_congr e2]
      exact c3
    · have e1 : ∀ k : Fin 33, (if 1 ≤ k.val ∧ k.val ≤ n then imass (G.perm π σ h1 h2) k
          else 0) = (if (fun b => b = 1) (Blk n k) then imass G (π k) else 0) := by
        intro k
        rw [imass_perm hn π σ h1 h2 hb k]
        if hk : 1 ≤ k.val ∧ k.val ≤ n then rw [if_pos hk, if_pos ((blk_T hn k).mpr hk)]
        else rw [if_neg hk, if_neg (fun h => hk ((blk_T hn k).mp h))]
      have e3 : ∀ k : Fin 33, (if 6 ≤ k.val ∧ k.val < 6 + (12 - n) then
          imass (G.perm π σ h1 h2) k else 0) =
          (if (fun b => b = 3) (Blk n k) then imass G (π k) else 0) := by
        intro k
        rw [imass_perm hn π σ h1 h2 hb k]
        if hk : 6 ≤ k.val ∧ k.val < 6 + (12 - n) then
          rw [if_pos hk, if_pos ((blk_N hn k).mpr hk)]
        else rw [if_neg hk, if_neg (fun h => hk ((blk_N hn k).mp h))]
      rw [sumFin_congr e1, sumFin_congr e3, sum_blk π σ h1 h2 hb (imass G) (fun b => b = 1),
        sum_blk π σ h1 h2 hb (imass G) (fun b => b = 3)]
      have f1 : ∀ k : Fin 33, (if (fun b => b = 1) (Blk n k) then imass G k else 0) =
          (if 1 ≤ k.val ∧ k.val ≤ n then imass G k else 0) := by
        intro k
        if hk : 1 ≤ k.val ∧ k.val ≤ n then rw [if_pos hk, if_pos ((blk_T hn k).mpr hk)]
        else rw [if_neg hk, if_neg (fun h => hk ((blk_T hn k).mp h))]
      have f3 : ∀ k : Fin 33, (if (fun b => b = 3) (Blk n k) then imass G k else 0) =
          (if 6 ≤ k.val ∧ k.val < 6 + (12 - n) then imass G k else 0) := by
        intro k
        if hk : 6 ≤ k.val ∧ k.val < 6 + (12 - n) then
          rw [if_pos hk, if_pos ((blk_N hn k).mpr hk)]
        else rw [if_neg hk, if_neg (fun h => hk ((blk_N hn k).mp h))]
      rw [sumFin_congr f1, sumFin_congr f3]
      exact c4

end partA

/-! ## Part B: the partner of a neighbour orbit -/

theorem find_spec {p : Fin 33 → Bool} (h : ∃ k, p k = true) :
    p (((List.finRange 33).find? p).getD 0) = true := by
  cases e : (List.finRange 33).find? p with
  | none =>
    exfalso
    obtain ⟨k, hk⟩ := h
    exact (List.find?_eq_none.mp e k (List.mem_finRange k)) hk
  | some a => exact List.find?_some e

theorem exists_pos33 (f : Fin 33 → Nat) (h : 1 ≤ sumFin f) : ∃ k, 1 ≤ f k := by
  cases e : (List.finRange 33).find? (fun k => decide (1 ≤ f k)) with
  | none =>
    exfalso
    have hz : sumFin f = 0 := by
      apply zero_fun_sumFin
      intro k
      have := List.find?_eq_none.mp e k (List.mem_finRange k)
      have : ¬ 1 ≤ f k := fun hk => this (decide_eq_true hk)
      omega
    omega
  | some a =>
    have hp := List.find?_some (p := fun k => decide (1 ≤ f k)) e
    exact ⟨a, of_decide_eq_true hp⟩

/-- The unique neighbour orbit `k` with a shift-0 edge to `j`. -/
def partner (n : Nat) (G : Z3FpfGroupRing) (j : Fin 33) : Fin 33 :=
  ((List.finRange 33).find? (fun k => decide (P n k ∧ G.S k j 0 = true))).getD 0

theorem S0_symm (G : Z3FpfGroupRing) (j k : Fin 33) : G.S j k 0 = G.S k j 0 := by
  rw [G.sym k j 0, show (-0 : Fin 3) = 0 by decide]

section partB
variable {n : Nat} {G : Z3FpfGroupRing} (h : SysT6 n G)
include h

theorem partner_spec (j : Fin 33) (hj : P n j) :
    P n (partner n G j) ∧ G.S (partner n G j) j 0 = true := by
  have hs := lemA h j hj
  obtain ⟨k, hk⟩ := exists_pos33
    (fun k : Fin 33 => if P n k ∧ G.S k j 0 = true then 1 else 0) (by omega)
  have hk' : P n k ∧ G.S k j 0 = true := by
    if hc : P n k ∧ G.S k j 0 = true then exact hc
    else
      have : (if P n k ∧ G.S k j 0 = true then (1 : Nat) else 0) = 0 := if_neg hc
      omega
  exact of_decide_eq_true (find_spec (p := fun k => decide (P n k ∧ G.S k j 0 = true))
    ⟨k, decide_eq_true hk'⟩)

theorem partner_unique (j : Fin 33) (hj : P n j) (k : Fin 33) (hk : P n k)
    (hs : G.S k j 0 = true) : k = partner n G j := by
  if e : k = partner n G j then exact e
  else
    exfalso
    have hsum := lemA h j hj
    have sp := partner_spec h j hj
    have h2 := Z3Fixed3OrbitMatrix.sum_ge_two
      (fun k : Fin 33 => if P n k ∧ G.S k j 0 = true then 1 else 0) e
    rw [if_pos ⟨hk, hs⟩, if_pos sp] at h2
    omega

theorem partner_ne (j : Fin 33) (hj : P n j) : partner n G j ≠ j := by
  intro e
  have sp := (partner_spec h j hj).2
  rw [e, G.loopless j] at sp
  exact Bool.false_ne_true sp

theorem partner_invol (j : Fin 33) (hj : P n j) : partner n G (partner n G j) = j := by
  have sp := partner_spec h j hj
  exact (partner_unique h (partner n G j) sp.1 j hj (by rw [S0_symm]; exact sp.2)).symm

theorem S0_iff (i j : Fin 33) (hi : P n i) (hj : P n j) :
    G.S i j 0 = true ↔ i = partner n G j :=
  ⟨fun hs => partner_unique h j hj i hi hs, fun e => by rw [e]; exact (partner_spec h j hj).2⟩

end partB

/-! ## Part C: sorting one block of positions of a 33-orbit frame -/

def invOf (π : Fin 33 → Fin 33) (y : Fin 33) : Fin 33 :=
  ((List.finRange 33).find? (fun x => decide (π x = y))).getD 0

theorem invOf_right (π : Fin 33 → Fin 33) (hsurj : ∀ y, ∃ x, π x = y) (y : Fin 33) :
    π (invOf π y) = y :=
  of_decide_eq_true (find_spec (p := fun x => decide (π x = y))
    (let ⟨x, hx⟩ := hsurj y; ⟨x, decide_eq_true hx⟩))

theorem invOf_left (π : Fin 33 → Fin 33) (hinj : ∀ a b, π a = π b → a = b)
    (hsurj : ∀ y, ∃ x, π x = y) (x : Fin 33) : invOf π (π x) = x :=
  hinj _ _ (invOf_right π hsurj (π x))

open Z3Fixed3OrbitMatrix (sortAsc mem_sortAsc length_sortAsc nodup_sortAsc sorted_sortAsc
  sorted_le getElem_inj_of_nodup)

def rng33 (lo hi : Nat) : List (Fin 33) :=
  (List.finRange 33).filter (fun k => decide (lo ≤ k.val ∧ k.val < hi))

theorem mem_rng33 (lo hi : Nat) (k : Fin 33) : k ∈ rng33 lo hi ↔ lo ≤ k.val ∧ k.val < hi := by
  unfold rng33
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange k, h⟩⟩

def sb (lo hi : Nat) (key : Fin 33 → Nat) : List (Fin 33) := sortAsc key (rng33 lo hi)

theorem sb_len (lo hi : Nat) (key : Fin 33 → Nat) (hlen : (rng33 lo hi).length = hi - lo) :
    (sb lo hi key).length = hi - lo := by
  unfold sb; rw [length_sortAsc, hlen]

theorem mem_sb (lo hi : Nat) (key : Fin 33 → Nat) (k : Fin 33) :
    k ∈ sb lo hi key ↔ lo ≤ k.val ∧ k.val < hi := by
  unfold sb; rw [mem_sortAsc, mem_rng33]

theorem sb_nodup (lo hi : Nat) (key : Fin 33 → Nat) : (sb lo hi key).Nodup :=
  nodup_sortAsc key _ ((List.nodup_finRange 33).filter _)

/-- Sort positions `lo ≤ i < hi` by `key`, fixing all other positions. -/
def bp (lo hi : Nat) (key : Fin 33 → Nat) (hlen : (rng33 lo hi).length = hi - lo)
    (i : Fin 33) : Fin 33 :=
  if h : lo ≤ i.val ∧ i.val < hi then
    (sb lo hi key)[i.val - lo]'(by rw [sb_len lo hi key hlen]; omega) else i

section partC
variable (lo hi : Nat) (key : Fin 33 → Nat) (hlen : (rng33 lo hi).length = hi - lo)
  (hhi : hi ≤ 33)

theorem bp_get (i : Fin 33) (h : lo ≤ i.val ∧ i.val < hi) :
    bp lo hi key hlen i = (sb lo hi key)[i.val - lo]'(by rw [sb_len lo hi key hlen]; omega) :=
  dif_pos h

theorem bp_out (i : Fin 33) (h : ¬ (lo ≤ i.val ∧ i.val < hi)) : bp lo hi key hlen i = i :=
  dif_neg h

theorem bp_in (i : Fin 33) (h : lo ≤ i.val ∧ i.val < hi) :
    lo ≤ (bp lo hi key hlen i).val ∧ (bp lo hi key hlen i).val < hi := by
  rw [bp_get lo hi key hlen i h]
  exact (mem_sb lo hi key _).mp (List.getElem_mem _)

theorem bp_inj : ∀ a b, bp lo hi key hlen a = bp lo hi key hlen b → a = b := by
  intro a b hab
  if ha : lo ≤ a.val ∧ a.val < hi then
    if hb : lo ≤ b.val ∧ b.val < hi then
      rw [bp_get lo hi key hlen a ha, bp_get lo hi key hlen b hb] at hab
      have := getElem_inj_of_nodup _ (sb_nodup lo hi key) _ _ _ _ hab
      apply Fin.ext; omega
    else
      have := bp_in lo hi key hlen a ha
      rw [hab, bp_out lo hi key hlen b hb] at this
      exact absurd this hb
  else
    if hb : lo ≤ b.val ∧ b.val < hi then
      have := bp_in lo hi key hlen b hb
      rw [← hab, bp_out lo hi key hlen a ha] at this
      exact absurd this ha
    else
      rw [bp_out lo hi key hlen a ha, bp_out lo hi key hlen b hb] at hab; exact hab

include hhi in
theorem bp_surj : ∀ y, ∃ x, bp lo hi key hlen x = y := by
  intro y
  if hy : lo ≤ y.val ∧ y.val < hi then
    obtain ⟨m, hm, hget⟩ := List.getElem_of_mem ((mem_sb lo hi key y).mpr hy)
    have hm' : m < hi - lo := by rw [← sb_len lo hi key hlen]; exact hm
    refine ⟨⟨m + lo, by omega⟩, ?_⟩
    rw [bp_get lo hi key hlen _ ⟨by show lo ≤ m + lo; omega, by show m + lo < hi; omega⟩]
    simp only [Nat.add_sub_cancel]
    exact hget
  else
    exact ⟨y, bp_out lo hi key hlen y hy⟩

theorem bp_mono (i j : Fin 33) (hi1 : lo ≤ i.val) (hij : i.val ≤ j.val) (hj : j.val < hi) :
    key (bp lo hi key hlen i) ≤ key (bp lo hi key hlen j) := by
  rw [bp_get lo hi key hlen i ⟨hi1, by omega⟩, bp_get lo hi key hlen j ⟨by omega, hj⟩]
  have hs := sorted_le key (sb lo hi key) (sorted_sortAsc key _) (j.val - i.val) (i.val - lo)
    (by rw [sb_len lo hi key hlen]; omega)
  have e : i.val - lo + (j.val - i.val) = j.val - lo := by omega
  simp only [e] at hs
  exact hs

include hhi in
theorem bp_hit (y : Fin 33) (hy : lo ≤ y.val ∧ y.val < hi) :
    ∃ x : Fin 33, (lo ≤ x.val ∧ x.val < hi) ∧ bp lo hi key hlen x = y := by
  obtain ⟨x, hx⟩ := bp_surj lo hi key hlen hhi y
  refine ⟨x, ?_, hx⟩
  if h : lo ≤ x.val ∧ x.val < hi then exact h
  else
    rw [bp_out lo hi key hlen x h] at hx
    rw [← hx] at hy; exact absurd hy h

end partC

/-! ## Part D1: ranks in a sorted block -/

theorem sum_single33 (i : Fin 33) : sumFin (fun j : Fin 33 => if j = i then 1 else 0) = 1 :=
  sumFin_eq_single i (fun _ => 1)

/-- Number of `j : Fin 33` with `lo ≤ j < i`. -/
theorem count_range (lo i : Nat) (hi : i ≤ 33) (hl : lo ≤ i) :
    sumFin (fun j : Fin 33 => if lo ≤ j.val ∧ j.val < i then 1 else 0) = i - lo := by
  induction i with
  | zero =>
    have : lo = 0 := by omega
    subst this
    exact zero_fun_sumFin (fun j => if_neg (fun h => by have := h.2; omega))
  | succ i ih =>
    if hli : lo = i + 1 then
      subst hli
      rw [Nat.sub_self]
      exact zero_fun_sumFin (fun j => if_neg (fun h => by have := h.1; have := h.2; omega))
    else
      have ih' := ih (by omega) (by omega)
      have hpt : ∀ j : Fin 33, (if lo ≤ j.val ∧ j.val < i + 1 then (1 : Nat) else 0) =
          (if lo ≤ j.val ∧ j.val < i then 1 else 0) +
          (if j = (⟨i, by omega⟩ : Fin 33) then 1 else 0) := by
        intro j
        if h1 : lo ≤ j.val ∧ j.val < i then
          have hne : j ≠ (⟨i, by omega⟩ : Fin 33) := fun e => by
            have hv : j.val = i := congrArg Fin.val e
            have := h1.2; omega
          rw [if_pos ⟨h1.1, by have := h1.2; omega⟩, if_pos h1, if_neg hne]
        else if h2 : j = (⟨i, by omega⟩ : Fin 33) then
          have hv : j.val = i := congrArg Fin.val h2
          rw [if_pos ⟨by clear h1; omega, by clear h1; omega⟩, if_neg h1, if_pos h2]
        else
          have : ¬ j.val = i := fun e => h2 (Fin.ext e)
          rw [if_neg (fun h => by
            have := h.1; have := h.2
            exact h1 ⟨h.1, by omega⟩), if_neg h1, if_neg h2]
      rw [sumFin_congr hpt, sumFin_add, ih', sum_single33]
      omega

section rank
variable (lo hi : Nat) (key : Fin 33 → Nat) (hlen : (rng33 lo hi).length = hi - lo)
  (hhi : hi ≤ 33)

def inB (y : Fin 33) : Prop := lo ≤ y.val ∧ y.val < hi

instance : DecidablePred (inB lo hi) := fun y => by unfold inB; infer_instance

/-- Keys are strictly increasing along the block when they are injective on it. -/
theorem bp_strict (hk : ∀ a b, inB lo hi a → inB lo hi b → key a = key b → a = b)
    (i j : Fin 33) (hi1 : inB lo hi i) (hj : inB lo hi j) (hij : i.val < j.val) :
    key (bp lo hi key hlen i) < key (bp lo hi key hlen j) := by
  have hm := bp_mono lo hi key hlen i j hi1.1 (by omega) hj.2
  have hne : key (bp lo hi key hlen i) ≠ key (bp lo hi key hlen j) := by
    intro e
    have := hk _ _ (bp_in lo hi key hlen i hi1) (bp_in lo hi key hlen j hj) e
    have := bp_inj lo hi key hlen _ _ this
    rw [this] at hij; omega
  omega

include hhi in
/-- In a block sorted by an injective key, position `i` holds the element with exactly
    `i - lo` smaller keys in the block. -/
theorem rank_bp (hk : ∀ a b, inB lo hi a → inB lo hi b → key a = key b → a = b)
    (i : Fin 33) (hi1 : inB lo hi i) :
    sumFin (fun y => if inB lo hi y ∧ key y < key (bp lo hi key hlen i) then 1 else 0) =
      i.val - lo := by
  have hpt : ∀ j : Fin 33,
      (if inB lo hi (bp lo hi key hlen j) ∧ key (bp lo hi key hlen j) <
        key (bp lo hi key hlen i) then (1 : Nat) else 0) =
      (if lo ≤ j.val ∧ j.val < i.val then 1 else 0) := by
    intro j
    if hj : inB lo hi j then
      have hb := bp_in lo hi key hlen j hj
      if hji : j.val < i.val then
        rw [if_pos ⟨hb, bp_strict lo hi key hlen hk j i hj hi1 hji⟩, if_pos ⟨hj.1, hji⟩]
      else
        have nlt : ¬ key (bp lo hi key hlen j) < key (bp lo hi key hlen i) := by
          if e : j.val = i.val then
            rw [Fin.ext e]; exact Nat.lt_irrefl _
          else
            have := bp_strict lo hi key hlen hk i j hi1 hj (by omega)
            omega
        rw [if_neg (fun h => nlt h.2), if_neg (fun h => hji h.2)]
    else
      rw [bp_out lo hi key hlen j hj, if_neg (fun h => hj h.1),
        if_neg (fun h => hj ⟨h.1, by have := hi1.2; omega⟩)]
  have e := sumFin_comp_eq (bp lo hi key hlen) (bp_inj lo hi key hlen)
    (bp_surj lo hi key hlen hhi)
    (fun y => if inB lo hi y ∧ key y < key (bp lo hi key hlen i) then (1 : Nat) else 0)
  rw [← e, sumFin_congr hpt]
  exact count_range lo i.val (by omega) hi1.1

end rank

/-! ## Part D2: an involution on a block, its three classes and their ranks

`τ` is an involution of `Fin 33`.  An element `x` of the block `B = [lo, hi)` is
*cross* if `τ x ∉ B`, *small* if `τ x ∈ B` and `x < τ x`, *large* otherwise.
`keyI` sorts the cross elements first (by `c`, below 100), then the small ones by
index, then the large ones by the index of their partner. -/

section classes
variable (lo hi : Nat) (τ : Fin 33 → Fin 33) (c : Fin 33 → Nat)

def keyI (x : Fin 33) : Nat :=
  if inB lo hi (τ x) then (if x.val < (τ x).val then 100 + x.val else 200 + (τ x).val)
  else c x

def isC (x : Fin 33) : Prop := inB lo hi x ∧ ¬ inB lo hi (τ x)
def isS (x : Fin 33) : Prop := inB lo hi x ∧ inB lo hi (τ x) ∧ x.val < (τ x).val
def isL (x : Fin 33) : Prop := inB lo hi x ∧ inB lo hi (τ x) ∧ (τ x).val < x.val

instance : DecidablePred (isC lo hi τ) := fun x => by unfold isC; infer_instance
instance : DecidablePred (isS lo hi τ) := fun x => by unfold isS; infer_instance
instance : DecidablePred (isL lo hi τ) := fun x => by unfold isL; infer_instance

def cntC : Nat := sumFin (fun x => if isC lo hi τ x then 1 else 0)
def cntS : Nat := sumFin (fun x => if isS lo hi τ x then 1 else 0)
def cntL : Nat := sumFin (fun x => if isL lo hi τ x then 1 else 0)

/-- rank of `x` among the block under `keyI` -/
def rk (x : Fin 33) : Nat :=
  sumFin (fun y => if inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x then 1 else 0)

/-- number of small elements below `x` -/
def sS (x : Fin 33) : Nat := sumFin (fun w => if isS lo hi τ w ∧ w.val < x.val then 1 else 0)

/-- number of large elements whose partner lies below `τ z` -/
def sL (z : Fin 33) : Nat :=
  sumFin (fun u => if isL lo hi τ u ∧ (τ u).val < (τ z).val then 1 else 0)

/-- number of cross elements with smaller `c` -/
def rkC (x : Fin 33) : Nat := sumFin (fun y => if isC lo hi τ y ∧ c y < c x then 1 else 0)

theorem keyI_cross {x : Fin 33} (h : ¬ inB lo hi (τ x)) : keyI lo hi τ c x = c x := by
  unfold keyI; rw [if_neg h]

theorem keyI_small {x : Fin 33} (h : inB lo hi (τ x)) (hl : x.val < (τ x).val) :
    keyI lo hi τ c x = 100 + x.val := by
  unfold keyI; rw [if_pos h, if_pos hl]

theorem keyI_large {x : Fin 33} (h : inB lo hi (τ x)) (hl : ¬ x.val < (τ x).val) :
    keyI lo hi τ c x = 200 + (τ x).val := by
  unfold keyI; rw [if_pos h, if_neg hl]

theorem keyI_ge {x : Fin 33} (h : inB lo hi (τ x)) : 100 ≤ keyI lo hi τ c x := by
  if hl : x.val < (τ x).val then rw [keyI_small lo hi τ c h hl]; exact Nat.le_add_right _ _
  else rw [keyI_large lo hi τ c h hl]; omega

theorem tau_inj (hτ : ∀ x, τ (τ x) = x) : ∀ a b, τ a = τ b → a = b := fun a b e => by
  rw [← hτ a, ← hτ b, e]

theorem tau_surj (hτ : ∀ x, τ (τ x) = x) : ∀ y, ∃ x, τ x = y := fun y => ⟨τ y, hτ y⟩

theorem keyI_inj (hτ : ∀ x, τ (τ x) = x) (hc : ∀ x, c x < 100)
    (hcinj : ∀ x y, inB lo hi x → inB lo hi y → ¬ inB lo hi (τ x) → ¬ inB lo hi (τ y) →
      c x = c y → x = y)
    (x y : Fin 33) (hx : inB lo hi x) (hy : inB lo hi y)
    (e : keyI lo hi τ c x = keyI lo hi τ c y) : x = y := by
  if hxc : inB lo hi (τ x) then
    if hyc : inB lo hi (τ y) then
      if hxl : x.val < (τ x).val then
        rw [keyI_small lo hi τ c hxc hxl] at e
        if hyl : y.val < (τ y).val then
          rw [keyI_small lo hi τ c hyc hyl] at e
          exact Fin.ext (by omega)
        else
          rw [keyI_large lo hi τ c hyc hyl] at e
          have := x.isLt; omega
      else
        rw [keyI_large lo hi τ c hxc hxl] at e
        if hyl : y.val < (τ y).val then
          rw [keyI_small lo hi τ c hyc hyl] at e
          have := y.isLt; omega
        else
          rw [keyI_large lo hi τ c hyc hyl] at e
          have : τ x = τ y := Fin.ext (by omega)
          exact tau_inj τ hτ x y this
    else
      have k1 := keyI_ge lo hi τ c hxc
      rw [keyI_cross lo hi τ c hyc] at e
      have := hc y; omega
  else
    if hyc : inB lo hi (τ y) then
      have k1 := keyI_ge lo hi τ c hyc
      rw [keyI_cross lo hi τ c hxc] at e
      have := hc x; omega
    else
      rw [keyI_cross lo hi τ c hxc, keyI_cross lo hi τ c hyc] at e
      exact hcinj x y hx hy hxc hyc e

theorem isS_tau (hτ : ∀ x, τ (τ x) = x) (x : Fin 33) :
    isS lo hi τ (τ x) ↔ isL lo hi τ x := by
  unfold isS isL; rw [hτ x]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

theorem cntS_eq_cntL (hτ : ∀ x, τ (τ x) = x) : cntS lo hi τ = cntL lo hi τ := by
  have e := sumFin_comp_eq τ (tau_inj τ hτ) (tau_surj τ hτ)
    (fun x => if isS lo hi τ x then (1 : Nat) else 0)
  unfold cntS cntL
  rw [← e]
  apply sumFin_congr
  intro x
  show (if isS lo hi τ (τ x) then (1 : Nat) else 0) = (if isL lo hi τ x then 1 else 0)
  have h := isS_tau lo hi τ hτ x
  if hl : isL lo hi τ x then rw [if_pos (h.mpr hl), if_pos hl]
  else rw [if_neg (fun h' => hl (h.mp h')), if_neg hl]

theorem cnt_total (hfix : ∀ x, inB lo hi x → τ x ≠ x) (hlo : lo ≤ hi) (hhi : hi ≤ 33) :
    cntC lo hi τ + cntS lo hi τ + cntL lo hi τ = hi - lo := by
  have hpt : ∀ x : Fin 33, (if lo ≤ x.val ∧ x.val < hi then (1 : Nat) else 0) =
      ((if isC lo hi τ x then 1 else 0) + (if isS lo hi τ x then 1 else 0)) +
        (if isL lo hi τ x then 1 else 0) := by
    intro x
    if hx : inB lo hi x then
      rw [if_pos (show lo ≤ x.val ∧ x.val < hi from hx)]
      if hc : inB lo hi (τ x) then
        have hne : (τ x).val ≠ x.val := fun e => hfix x hx (Fin.ext e)
        rw [if_neg (fun h : isC lo hi τ x => h.2 hc)]
        if hl : x.val < (τ x).val then
          rw [if_pos (show isS lo hi τ x from ⟨hx, hc, hl⟩),
            if_neg (fun h : isL lo hi τ x => by have := h.2.2; omega)]
        else
          rw [if_neg (fun h : isS lo hi τ x => hl h.2.2),
            if_pos (show isL lo hi τ x from ⟨hx, hc, by omega⟩)]
      else
        rw [if_pos (show isC lo hi τ x from ⟨hx, hc⟩), if_neg (fun h : isS lo hi τ x => hc h.2.1),
          if_neg (fun h : isL lo hi τ x => hc h.2.1)]
    else
      rw [if_neg (show ¬ (lo ≤ x.val ∧ x.val < hi) from hx),
        if_neg (fun h : isC lo hi τ x => hx h.1), if_neg (fun h : isS lo hi τ x => hx h.1),
        if_neg (fun h : isL lo hi τ x => hx h.1)]
  have := count_range lo hi hhi hlo
  rw [sumFin_congr hpt, sumFin_add, sumFin_add] at this
  exact this

theorem rk_cross_lt (hc : ∀ x, c x < 100) (x : Fin 33) (hx : isC lo hi τ x) :
    rk lo hi τ c x + 1 ≤ cntC lo hi τ := by
  have kx := keyI_cross lo hi τ c hx.2
  have hpt : ∀ y : Fin 33,
      (if inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x then (1 : Nat) else 0) +
        (if y = x then 1 else 0) ≤ (if isC lo hi τ y then 1 else 0) := by
    intro y
    if hy : y = x then
      subst hy
      rw [if_neg (fun h : inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c y =>
        Nat.lt_irrefl _ h.2), if_pos rfl, if_pos hx]
      exact Nat.le_refl _
    else
      rw [if_neg hy, Nat.add_zero]
      if h : inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x then
        have h2 := h.2
        have hyc : ¬ inB lo hi (τ y) := fun hc' => by
          have := keyI_ge lo hi τ c hc'; have := hc x; omega
        rw [if_pos h, if_pos (show isC lo hi τ y from ⟨h.1, hyc⟩)]
        exact Nat.le_refl _
      else
        rw [if_neg h]; exact Nat.zero_le _
  have := sumFin_le hpt
  rw [sumFin_add, sum_single33] at this
  exact this

theorem rk_cross (hc : ∀ x, c x < 100) (x : Fin 33) (hx : ¬ inB lo hi (τ x)) :
    rk lo hi τ c x = rkC lo hi τ c x := by
  have kx := keyI_cross lo hi τ c hx
  apply sumFin_congr
  intro y
  if hyc : inB lo hi (τ y) then
    have k1 := keyI_ge lo hi τ c hyc
    have := hc x
    rw [if_neg (fun h : inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x => by
        have := h.2; omega),
      if_neg (fun h : isC lo hi τ y ∧ c y < c x => h.1.2 hyc)]
  else
    have ky := keyI_cross lo hi τ c hyc
    if hy : inB lo hi y then
      if hl : c y < c x then
        rw [if_pos (show inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x from ⟨hy, by omega⟩),
          if_pos (show isC lo hi τ y ∧ c y < c x from ⟨⟨hy, hyc⟩, hl⟩)]
      else
        rw [if_neg (fun h : inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x => by
            have := h.2; omega),
          if_neg (fun h : isC lo hi τ y ∧ c y < c x => hl h.2)]
    else
      rw [if_neg (fun h : inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x => hy h.1),
        if_neg (fun h : isC lo hi τ y ∧ c y < c x => hy h.1.1)]

theorem rk_small (hc : ∀ x, c x < 100) (x : Fin 33) (hxc : inB lo hi (τ x))
    (hxl : x.val < (τ x).val) : rk lo hi τ c x = cntC lo hi τ + sS lo hi τ x := by
  have kx := keyI_small lo hi τ c hxc hxl
  have hpt : ∀ y : Fin 33,
      (if inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x then (1 : Nat) else 0) =
        (if isC lo hi τ y then 1 else 0) +
          (if isS lo hi τ y ∧ y.val < x.val then 1 else 0) := by
    intro y
    if hy : inB lo hi y then
      if hyc : inB lo hi (τ y) then
        rw [if_neg (fun h : isC lo hi τ y => h.2 hyc), Nat.zero_add]
        if hyl : y.val < (τ y).val then
          have ky := keyI_small lo hi τ c hyc hyl
          if hlt : y.val < x.val then
            rw [if_pos (show inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x from ⟨hy, by omega⟩),
              if_pos (show isS lo hi τ y ∧ y.val < x.val from ⟨⟨hy, hyc, hyl⟩, hlt⟩)]
          else
            rw [if_neg (fun h : inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x => by
                have := h.2; omega),
              if_neg (fun h : isS lo hi τ y ∧ y.val < x.val => hlt h.2)]
        else
          have ky := keyI_large lo hi τ c hyc hyl
          rw [if_neg (fun h : inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x => by
              have := h.2; have := x.isLt; omega),
            if_neg (fun h : isS lo hi τ y ∧ y.val < x.val => hyl h.1.2.2)]
      else
        have ky := keyI_cross lo hi τ c hyc
        rw [if_pos (show inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x from ⟨hy, by have := hc y; omega⟩),
          if_pos (show isC lo hi τ y from ⟨hy, hyc⟩),
          if_neg (fun h : isS lo hi τ y ∧ y.val < x.val => hyc h.1.2.1)]
    else
      rw [if_neg (fun h : inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c x => hy h.1),
        if_neg (fun h : isC lo hi τ y => hy h.1),
        if_neg (fun h : isS lo hi τ y ∧ y.val < x.val => hy h.1.1)]
  unfold rk cntC sS
  rw [sumFin_congr hpt, sumFin_add]

theorem sS_lt (x : Fin 33) (hx : isS lo hi τ x) : sS lo hi τ x + 1 ≤ cntS lo hi τ := by
  have hpt : ∀ w : Fin 33, (if isS lo hi τ w ∧ w.val < x.val then (1 : Nat) else 0) +
      (if w = x then 1 else 0) ≤ (if isS lo hi τ w then 1 else 0) := by
    intro w
    if hw : w = x then
      subst hw
      rw [if_neg (fun h : isS lo hi τ w ∧ w.val < w.val => Nat.lt_irrefl _ h.2), if_pos rfl,
        if_pos hx]
      exact Nat.le_refl _
    else
      rw [if_neg hw, Nat.add_zero]
      if h : isS lo hi τ w ∧ w.val < x.val then rw [if_pos h, if_pos h.1]; exact Nat.le_refl _
      else rw [if_neg h]; exact Nat.zero_le _
  have := sumFin_le hpt
  rw [sumFin_add, sum_single33] at this
  exact this

theorem rk_large (hfix : ∀ x, inB lo hi x → τ x ≠ x) (hc : ∀ x, c x < 100) (z : Fin 33)
    (hzc : inB lo hi (τ z)) (hzl : ¬ z.val < (τ z).val) :
    rk lo hi τ c z = (cntC lo hi τ + cntS lo hi τ) + sL lo hi τ z := by
  have kz := keyI_large lo hi τ c hzc hzl
  have hpt : ∀ y : Fin 33,
      (if inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c z then (1 : Nat) else 0) =
        ((if isC lo hi τ y then 1 else 0) + (if isS lo hi τ y then 1 else 0)) +
          (if isL lo hi τ y ∧ (τ y).val < (τ z).val then 1 else 0) := by
    intro y
    if hy : inB lo hi y then
      if hyc : inB lo hi (τ y) then
        rw [if_neg (fun h : isC lo hi τ y => h.2 hyc), Nat.zero_add]
        if hyl : y.val < (τ y).val then
          have ky := keyI_small lo hi τ c hyc hyl
          rw [if_pos (show inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c z from ⟨hy, by have := y.isLt; omega⟩),
            if_pos (show isS lo hi τ y from ⟨hy, hyc, hyl⟩),
            if_neg (fun h : isL lo hi τ y ∧ (τ y).val < (τ z).val => by
              have := h.1.2.2; omega)]
        else
          have ky := keyI_large lo hi τ c hyc hyl
          have hne : (τ y).val ≠ y.val := fun e => hfix y hy (Fin.ext e)
          have hl : (τ y).val < y.val := by omega
          rw [if_neg (fun h : isS lo hi τ y => hyl h.2.2), Nat.zero_add]
          if hlt : (τ y).val < (τ z).val then
            rw [if_pos (show inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c z from ⟨hy, by omega⟩),
              if_pos (show isL lo hi τ y ∧ (τ y).val < (τ z).val from ⟨⟨hy, hyc, hl⟩, hlt⟩)]
          else
            rw [if_neg (fun h : inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c z => by
                have := h.2; omega),
              if_neg (fun h : isL lo hi τ y ∧ (τ y).val < (τ z).val => hlt h.2)]
      else
        have ky := keyI_cross lo hi τ c hyc
        rw [if_pos (show inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c z from ⟨hy, by have := hc y; omega⟩),
          if_pos (show isC lo hi τ y from ⟨hy, hyc⟩),
          if_neg (fun h : isS lo hi τ y => hyc h.2.1),
          if_neg (fun h : isL lo hi τ y ∧ (τ y).val < (τ z).val => hyc h.1.2.1)]
    else
      rw [if_neg (fun h : inB lo hi y ∧ keyI lo hi τ c y < keyI lo hi τ c z => hy h.1),
        if_neg (fun h : isC lo hi τ y => hy h.1), if_neg (fun h : isS lo hi τ y => hy h.1),
        if_neg (fun h : isL lo hi τ y ∧ (τ y).val < (τ z).val => hy h.1.1)]
  unfold rk cntC cntS sL
  rw [sumFin_congr hpt, sumFin_add, sumFin_add]

theorem sL_tau (hτ : ∀ x, τ (τ x) = x) (x : Fin 33) : sL lo hi τ (τ x) = sS lo hi τ x := by
  have e := sumFin_comp_eq τ (tau_inj τ hτ) (tau_surj τ hτ)
    (fun w => if isS lo hi τ w ∧ w.val < x.val then (1 : Nat) else 0)
  unfold sL sS
  rw [← e]
  apply sumFin_congr
  intro u
  show (if isL lo hi τ u ∧ (τ u).val < (τ (τ x)).val then (1 : Nat) else 0) =
    (if isS lo hi τ (τ u) ∧ (τ u).val < x.val then 1 else 0)
  rw [hτ x]
  have h := isS_tau lo hi τ hτ u
  if hl : isL lo hi τ u ∧ (τ u).val < x.val then
    rw [if_pos hl, if_pos (show isS lo hi τ (τ u) ∧ (τ u).val < x.val from ⟨h.mpr hl.1, hl.2⟩)]
  else
    rw [if_neg hl, if_neg (fun h' : isS lo hi τ (τ u) ∧ (τ u).val < x.val =>
      hl ⟨h.mp h'.1, h'.2⟩)]

/-- The partner of a small element sits exactly `cntS` ranks higher. -/
theorem rk_pair (hτ : ∀ x, τ (τ x) = x) (hfix : ∀ x, inB lo hi x → τ x ≠ x)
    (hc : ∀ x, c x < 100) (x : Fin 33) (hx : inB lo hi x) (hxc : inB lo hi (τ x))
    (hxl : x.val < (τ x).val) :
    rk lo hi τ c (τ x) = rk lo hi τ c x + cntS lo hi τ := by
  have h1 : inB lo hi (τ (τ x)) := by rw [hτ x]; exact hx
  have h2 : ¬ (τ x).val < (τ (τ x)).val := by rw [hτ x]; omega
  rw [rk_large lo hi τ c hfix hc (τ x) h1 h2, sL_tau lo hi τ hτ x,
    rk_small lo hi τ c hc x hxc hxl]
  omega

end classes

/-! ## Part D3: positions in a block sorted by `keyI` -/

/-- Hypotheses on the involution `τ` and the cross key `c` for the block `[lo, hi)`. -/
structure Hyp (lo hi : Nat) (τ : Fin 33 → Fin 33) (c : Fin 33 → Nat) : Prop where
  invol : ∀ x, τ (τ x) = x
  fix : ∀ x, inB lo hi x → τ x ≠ x
  cbd : ∀ x, c x < 100
  cinj : ∀ x y, inB lo hi x → inB lo hi y → ¬ inB lo hi (τ x) → ¬ inB lo hi (τ y) →
    c x = c y → x = y
  hhi : hi ≤ 33
  hlo : lo ≤ hi

section positions
variable (lo hi : Nat) (τ : Fin 33 → Fin 33) (c : Fin 33 → Nat)
  (hlen : (rng33 lo hi).length = hi - lo)

theorem rk_bp (H : Hyp lo hi τ c) (p : Fin 33) (hp : inB lo hi p) :
    rk lo hi τ c (bp lo hi (keyI lo hi τ c) hlen p) = p.val - lo :=
  rank_bp lo hi (keyI lo hi τ c) hlen H.hhi
    (fun a b ha hb e => keyI_inj lo hi τ c H.invol H.cbd H.cinj a b ha hb e) p hp

/-- The first `cntC` positions hold the cross elements. -/
theorem pos_cross (H : Hyp lo hi τ c) (p : Fin 33) (hp : inB lo hi p)
    (hpl : p.val - lo < cntC lo hi τ) :
    ¬ inB lo hi (τ (bp lo hi (keyI lo hi τ c) hlen p)) := by
  have hr := rk_bp lo hi τ c hlen H p hp
  generalize bp lo hi (keyI lo hi τ c) hlen p = x at hr ⊢
  intro hxc
  if hxl : x.val < (τ x).val then
    rw [rk_small lo hi τ c H.cbd x hxc hxl] at hr; omega
  else
    rw [rk_large lo hi τ c H.fix H.cbd x hxc hxl] at hr; omega

/-- The next `cntS` positions hold the small elements; the partner of the one at `p`
    sits at `p + cntS`. -/
theorem pos_small (H : Hyp lo hi τ c) (p : Fin 33) (hp : inB lo hi p)
    (h1 : cntC lo hi τ ≤ p.val - lo) (h2 : p.val - lo < cntC lo hi τ + cntS lo hi τ)
    (q : Fin 33) (hq : q.val = p.val + cntS lo hi τ) :
    τ (bp lo hi (keyI lo hi τ c) hlen p) = bp lo hi (keyI lo hi τ c) hlen q := by
  have hr := rk_bp lo hi τ c hlen H p hp
  have hxB := bp_in lo hi (keyI lo hi τ c) hlen p hp
  generalize bp lo hi (keyI lo hi τ c) hlen p = x at hr hxB ⊢
  have hxc : inB lo hi (τ x) := by
    if h : inB lo hi (τ x) then exact h
    else
      have := rk_cross_lt lo hi τ c H.cbd x ⟨hxB, h⟩
      omega
  have hxl : x.val < (τ x).val := by
    if h : x.val < (τ x).val then exact h
    else
      have := rk_large lo hi τ c H.fix H.cbd x hxc h
      omega
  have hr2 := rk_pair lo hi τ c H.invol H.fix H.cbd x hxB hxc hxl
  obtain ⟨q', hq'B, hq'⟩ := bp_hit lo hi (keyI lo hi τ c) hlen H.hhi (τ x) hxc
  have hr3 := rk_bp lo hi τ c hlen H q' hq'B
  rw [hq'] at hr3
  have hq1 : lo ≤ q'.val := hq'B.1
  have hp1 : lo ≤ p.val := hp.1
  have : q' = q := Fin.ext (by omega)
  rw [← hq', this]

/-- The last `cntS` positions hold the large elements. -/
theorem pos_large (H : Hyp lo hi τ c) (p : Fin 33) (hp : inB lo hi p)
    (h3 : cntC lo hi τ + cntS lo hi τ ≤ p.val - lo)
    (q : Fin 33) (hq : q.val + cntS lo hi τ = p.val) :
    τ (bp lo hi (keyI lo hi τ c) hlen p) = bp lo hi (keyI lo hi τ c) hlen q := by
  have ht := cnt_total lo hi τ H.fix H.hlo H.hhi
  have hSL := cntS_eq_cntL lo hi τ H.invol
  have hp1 : lo ≤ p.val := hp.1
  have hp2 : p.val < hi := hp.2
  have hqB : inB lo hi q := ⟨by omega, by omega⟩
  have e := pos_small lo hi τ c hlen H q hqB (by omega) (by omega) p (by omega)
  rw [← e, H.invol]

end positions

/-! ## Part D4: the matching σ in canonical form

`tauP` extends `partner` by the identity outside `P`.  The T-block `[1, n+1)` is sorted by
`keyI` with cross key `(tauP x).val` and the N-block `[6, 18-n)` by `keyI` with cross key
`x.val`.  After the relabelling, with `b` the number of T-N pairs and `n = b + 2h`,
`12 - n = b + 2h'`, the matching is `cp n b`:

* T position `j ≤ b` is paired with `j + 5`;
* T positions `b+1 … b+h` with `+h`, then `-h` up to `n`;
* N positions `6 … 5+b` with `j - 5`;
* N positions `6+b … 5+b+h'` with `+h'`, then `-h'` up to `17-n`. -/

def tauP (n : Nat) (G : Z3FpfGroupRing) (i : Fin 33) : Fin 33 :=
  if P n i then partner n G i else i

def cp (n b j : Nat) : Nat :=
  if j ≤ b then j + 5
  else if j ≤ b + (n - b) / 2 then j + (n - b) / 2
  else if j ≤ n then j - (n - b) / 2
  else if j < 6 + b then j - 5
  else if j < 6 + b + (12 - n - b) / 2 then j + (12 - n - b) / 2
  else j - (12 - n - b) / 2

theorem lenT : ∀ n, n ≤ 5 → (rng33 1 (n + 1)).length = n + 1 - 1 :=
  CnfT6.le5_cases _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lenN : ∀ n, n ≤ 5 → (rng33 6 (6 + (12 - n))).length = 6 + (12 - n) - 6 :=
  CnfT6.le5_cases _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def keyT (n : Nat) (G : Z3FpfGroupRing) : Fin 33 → Nat :=
  keyI 1 (n + 1) (tauP n G) (fun x => (tauP n G x).val)

def keyN (n : Nat) (G : Z3FpfGroupRing) : Fin 33 → Nat :=
  keyI 6 (6 + (12 - n)) (tauP n G) (fun x => x.val)

def bpT (n : Nat) (hn : n ≤ 5) (G : Z3FpfGroupRing) : Fin 33 → Fin 33 :=
  bp 1 (n + 1) (keyT n G) (lenT n hn)

def bpN (n : Nat) (hn : n ≤ 5) (G : Z3FpfGroupRing) : Fin 33 → Fin 33 :=
  bp 6 (6 + (12 - n)) (keyN n G) (lenN n hn)

def πs (n : Nat) (hn : n ≤ 5) (G : Z3FpfGroupRing) (i : Fin 33) : Fin 33 :=
  bpT n hn G (bpN n hn G i)

section sigma
variable {n : Nat} {G : Z3FpfGroupRing}

theorem tauP_P (i : Fin 33) (hi : P n i) : tauP n G i = partner n G i := if_pos hi

theorem tauP_out (i : Fin 33) (hi : ¬ P n i) : tauP n G i = i := if_neg hi

theorem tauP_mem (h : SysT6 n G) (i : Fin 33) (hi : P n i) : P n (tauP n G i) := by
  rw [tauP_P i hi]; exact (partner_spec h i hi).1

theorem tauP_invol (h : SysT6 n G) (i : Fin 33) : tauP n G (tauP n G i) = i := by
  if hi : P n i then
    rw [tauP_P i hi, tauP_P _ (partner_spec h i hi).1, partner_invol h i hi]
  else rw [tauP_out i hi, tauP_out i hi]

theorem tauP_ne (h : SysT6 n G) (i : Fin 33) (hi : P n i) : tauP n G i ≠ i := by
  rw [tauP_P i hi]; exact partner_ne h i hi

theorem P_iff (i : Fin 33) : P n i ↔ inB 1 (n + 1) i ∨ inB 6 (6 + (12 - n)) i := by
  unfold P inB
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl ⟨h.1, by have := h.2; omega⟩
    · exact Or.inr h
  · intro h
    rcases h with h | h
    · exact Or.inl ⟨h.1, by have := h.2; omega⟩
    · exact Or.inr h

theorem T_P (i : Fin 33) (hi : inB 1 (n + 1) i) : P n i := (P_iff i).mpr (Or.inl hi)
theorem N_P (i : Fin 33) (hi : inB 6 (6 + (12 - n)) i) : P n i := (P_iff i).mpr (Or.inr hi)

theorem T_not_N (hn : n ≤ 5) (i : Fin 33) (hi : inB 1 (n + 1) i) :
    ¬ inB 6 (6 + (12 - n)) i := fun h => by
  have := hi.2; have := h.1; omega

theorem N_not_T (hn : n ≤ 5) (i : Fin 33) (hi : inB 6 (6 + (12 - n)) i) :
    ¬ inB 1 (n + 1) i := fun h => T_not_N hn i h hi

theorem hypT (hn : n ≤ 5) (h : SysT6 n G) :
    Hyp 1 (n + 1) (tauP n G) (fun x => (tauP n G x).val) where
  invol := tauP_invol h
  fix := fun x hx => tauP_ne h x (T_P x hx)
  cbd := fun x => by have := (tauP n G x).isLt; omega
  cinj := fun x y _ _ _ _ e => tau_inj (tauP n G) (tauP_invol h) x y (Fin.ext e)
  hhi := by omega
  hlo := by omega

theorem hypN (hn : n ≤ 5) (h : SysT6 n G) :
    Hyp 6 (6 + (12 - n)) (tauP n G) (fun x => x.val) where
  invol := tauP_invol h
  fix := fun x hx => tauP_ne h x (N_P x hx)
  cbd := fun x => by have := x.isLt; omega
  cinj := fun x y _ _ _ _ e => Fin.ext e
  hhi := by omega
  hlo := by omega

/-- A T element is cross iff its partner is an N element that is cross. -/
theorem isC_swap (hn : n ≤ 5) (h : SysT6 n G) (t : Fin 33) :
    isC 6 (6 + (12 - n)) (tauP n G) (tauP n G t) ↔ isC 1 (n + 1) (tauP n G) t := by
  unfold isC
  rw [tauP_invol h t]
  constructor
  · intro hc
    have hP : P n t := by
      have := tauP_mem h _ (N_P _ hc.1)
      rw [tauP_invol h t] at this
      exact this
    have hT : inB 1 (n + 1) t := by
      rcases (P_iff t).mp hP with h1 | h1
      · exact h1
      · exact absurd h1 hc.2
    exact ⟨hT, N_not_T hn _ hc.1⟩
  · intro hc
    have hP := tauP_mem h t (T_P t hc.1)
    have hN : inB 6 (6 + (12 - n)) (tauP n G t) := by
      rcases (P_iff _).mp hP with h1 | h1
      · exact absurd h1 hc.2
      · exact h1
    exact ⟨hN, T_not_N hn t hc.1⟩

theorem cntC_NT (hn : n ≤ 5) (h : SysT6 n G) :
    cntC 6 (6 + (12 - n)) (tauP n G) = cntC 1 (n + 1) (tauP n G) := by
  have e := sumFin_comp_eq (tauP n G) (tau_inj _ (tauP_invol h)) (tau_surj _ (tauP_invol h))
    (fun z => if isC 6 (6 + (12 - n)) (tauP n G) z then (1 : Nat) else 0)
  unfold cntC
  rw [← e]
  apply sumFin_congr
  intro t
  show (if isC 6 (6 + (12 - n)) (tauP n G) (tauP n G t) then (1 : Nat) else 0) =
    (if isC 1 (n + 1) (tauP n G) t then 1 else 0)
  have hs := isC_swap hn h t
  if hc : isC 1 (n + 1) (tauP n G) t then rw [if_pos (hs.mpr hc), if_pos hc]
  else rw [if_neg (fun h' => hc (hs.mp h')), if_neg hc]

theorem rkC_NT (hn : n ≤ 5) (h : SysT6 n G) (x : Fin 33) :
    rkC 6 (6 + (12 - n)) (tauP n G) (fun x => x.val) (tauP n G x) =
      rkC 1 (n + 1) (tauP n G) (fun x => (tauP n G x).val) x := by
  have e := sumFin_comp_eq (tauP n G) (tau_inj _ (tauP_invol h)) (tau_surj _ (tauP_invol h))
    (fun z => if isC 6 (6 + (12 - n)) (tauP n G) z ∧ z.val < (tauP n G x).val then (1 : Nat)
      else 0)
  unfold rkC
  rw [← e]
  apply sumFin_congr
  intro t
  show (if isC 6 (6 + (12 - n)) (tauP n G) (tauP n G t) ∧ (tauP n G t).val < (tauP n G x).val
      then (1 : Nat) else 0) =
    (if isC 1 (n + 1) (tauP n G) t ∧ (tauP n G t).val < (tauP n G x).val then 1 else 0)
  have hs := isC_swap hn h t
  if hc : isC 1 (n + 1) (tauP n G) t ∧ (tauP n G t).val < (tauP n G x).val then
    rw [if_pos (show isC 6 (6 + (12 - n)) (tauP n G) (tauP n G t) ∧
      (tauP n G t).val < (tauP n G x).val from ⟨hs.mpr hc.1, hc.2⟩), if_pos hc]
  else
    rw [if_neg (fun h' : isC 6 (6 + (12 - n)) (tauP n G) (tauP n G t) ∧
      (tauP n G t).val < (tauP n G x).val => hc ⟨hs.mp h'.1, h'.2⟩), if_neg hc]

/-- Counts: `n = b + 2h` and `12 - n = b + 2h'`. -/
theorem countT (hn : n ≤ 5) (h : SysT6 n G) :
    cntC 1 (n + 1) (tauP n G) + 2 * cntS 1 (n + 1) (tauP n G) = n := by
  have H := hypT hn h
  have ht := cnt_total 1 (n + 1) (tauP n G) H.fix H.hlo H.hhi
  have hSL := cntS_eq_cntL 1 (n + 1) (tauP n G) H.invol
  omega

theorem countN (hn : n ≤ 5) (h : SysT6 n G) :
    cntC 1 (n + 1) (tauP n G) + 2 * cntS 6 (6 + (12 - n)) (tauP n G) = 12 - n := by
  have H := hypN hn h
  have ht := cnt_total 6 (6 + (12 - n)) (tauP n G) H.fix H.hlo H.hhi
  have hSL := cntS_eq_cntL 6 (6 + (12 - n)) (tauP n G) H.invol
  have hc := cntC_NT hn h
  omega

/-- The T-N pairs: T position `p ≤ b` is paired with N position `p + 5`. -/
theorem pair_TN (hn : n ≤ 5) (h : SysT6 n G) (p : Fin 33) (hp1 : 1 ≤ p.val)
    (hpb : p.val ≤ cntC 1 (n + 1) (tauP n G)) (q : Fin 33) (hq : q.val = p.val + 5) :
    tauP n G (bpT n hn G p) = bpN n hn G q := by
  have HT := hypT hn h
  have HN := hypN hn h
  have hcT := countT hn h
  have hpT : inB 1 (n + 1) p := ⟨hp1, by omega⟩
  unfold bpT bpN keyT keyN
  have hcross := pos_cross 1 (n + 1) (tauP n G) (fun x => (tauP n G x).val) (lenT n hn) HT p hpT
    (by omega)
  have hr := rk_bp 1 (n + 1) (tauP n G) (fun x => (tauP n G x).val) (lenT n hn) HT p hpT
  have hxB := bp_in 1 (n + 1) (keyI 1 (n + 1) (tauP n G) (fun x => (tauP n G x).val))
    (lenT n hn) p hpT
  generalize bp 1 (n + 1) (keyI 1 (n + 1) (tauP n G) (fun x => (tauP n G x).val)) (lenT n hn) p
    = x at hcross hr hxB ⊢
  rw [rk_cross 1 (n + 1) (tauP n G) _ HT.cbd x hcross, ← rkC_NT hn h x] at hr
  have hyN : inB 6 (6 + (12 - n)) (tauP n G x) := by
    rcases (P_iff _).mp (tauP_mem h x (T_P x hxB)) with h1 | h1
    · exact absurd h1 hcross
    · exact h1
  have hyc : ¬ inB 6 (6 + (12 - n)) (tauP n G (tauP n G x)) := by
    rw [tauP_invol h x]; exact T_not_N hn x hxB
  rw [← rk_cross 6 (6 + (12 - n)) (tauP n G) _ HN.cbd _ hyc] at hr
  obtain ⟨q', hq'B, hq'⟩ := bp_hit 6 (6 + (12 - n))
    (keyI 6 (6 + (12 - n)) (tauP n G) (fun x => x.val)) (lenN n hn) HN.hhi _ hyN
  have hr3 := rk_bp 6 (6 + (12 - n)) (tauP n G) (fun x => x.val) (lenN n hn) HN q' hq'B
  rw [hq'] at hr3
  have hq1 : 6 ≤ q'.val := hq'B.1
  have hr' : rk 6 (6 + (12 - n)) (tauP n G) (fun x => x.val) (tauP n G x) = p.val - 1 := hr
  have : q' = q := Fin.ext (by omega)
  rw [← hq', this]

theorem πs_T (hn : n ≤ 5) (i : Fin 33) (hi : inB 1 (n + 1) i) :
    πs n hn G i = bpT n hn G i := by
  unfold πs bpN
  rw [bp_out 6 (6 + (12 - n)) (keyN n G) (lenN n hn) i (T_not_N hn i hi)]

theorem πs_N (hn : n ≤ 5) (i : Fin 33) (hi : inB 6 (6 + (12 - n)) i) :
    πs n hn G i = bpN n hn G i := by
  unfold πs bpT
  have hb := bp_in 6 (6 + (12 - n)) (keyN n G) (lenN n hn) i hi
  exact bp_out 1 (n + 1) (keyT n G) (lenT n hn) _ (N_not_T hn _ hb)

theorem πs_O (hn : n ≤ 5) (i : Fin 33) (h1 : ¬ inB 1 (n + 1) i)
    (h2 : ¬ inB 6 (6 + (12 - n)) i) : πs n hn G i = i := by
  unfold πs bpT bpN
  rw [bp_out 6 (6 + (12 - n)) (keyN n G) (lenN n hn) i h2,
    bp_out 1 (n + 1) (keyT n G) (lenT n hn) i h1]

theorem πs_inj (hn : n ≤ 5) : ∀ a b, πs n hn G a = πs n hn G b → a = b := by
  intro a b e
  unfold πs at e
  exact bp_inj 6 (6 + (12 - n)) (keyN n G) (lenN n hn) _ _
    (bp_inj 1 (n + 1) (keyT n G) (lenT n hn) _ _ e)

theorem πs_surj (hn : n ≤ 5) : ∀ y, ∃ x, πs n hn G x = y := by
  intro y
  obtain ⟨x1, h1⟩ := bp_surj 1 (n + 1) (keyT n G) (lenT n hn) (by omega) y
  obtain ⟨x2, h2⟩ := bp_surj 6 (6 + (12 - n)) (keyN n G) (lenN n hn) (by omega) x1
  refine ⟨x2, ?_⟩
  unfold πs bpT bpN
  rw [h2, h1]

theorem πs_blk (hn : n ≤ 5) (i : Fin 33) : Blk n (πs n hn G i) = Blk n i := by
  if hT : inB 1 (n + 1) i then
    have hb : inB 1 (n + 1) (bpT n hn G i) := bp_in 1 (n + 1) (keyT n G) (lenT n hn) i hT
    rw [πs_T hn i hT]
    have e1 : Blk n (bpT n hn G i) = 1 :=
      (blk_T hn _).mpr ⟨hb.1, by have := hb.2; omega⟩
    have e2 : Blk n i = 1 := (blk_T hn _).mpr ⟨hT.1, by have := hT.2; omega⟩
    rw [e1, e2]
  else if hN : inB 6 (6 + (12 - n)) i then
    have hb : inB 6 (6 + (12 - n)) (bpN n hn G i) :=
      bp_in 6 (6 + (12 - n)) (keyN n G) (lenN n hn) i hN
    rw [πs_N hn i hN]
    have e1 : Blk n (bpN n hn G i) = 3 := (blk_N hn _).mpr hb
    have e2 : Blk n i = 3 := (blk_N hn _).mpr hN
    rw [e1, e2]
  else
    rw [πs_O hn i hT hN]

/-- After the relabelling `πs`, the partner of every `j ∈ P` sits at `cp n b j`. -/
theorem pair_canon (hn : n ≤ 5) (h : SysT6 n G) (j : Fin 33) (hj : P n j) :
    ∃ q : Fin 33, q.val = cp n (cntC 1 (n + 1) (tauP n G)) j.val ∧
      tauP n G (πs n hn G j) = πs n hn G q := by
  have HT := hypT hn h
  have HN := hypN hn h
  have hcT := countT hn h
  have hcN := countN hn h
  have hCN := cntC_NT hn h
  have eh : (n - cntC 1 (n + 1) (tauP n G)) / 2 = cntS 1 (n + 1) (tauP n G) := by omega
  have eh' : (12 - n - cntC 1 (n + 1) (tauP n G)) / 2 = cntS 6 (6 + (12 - n)) (tauP n G) := by
    omega
  generalize hb : cntC 1 (n + 1) (tauP n G) = b at hcT hcN hCN eh eh' ⊢
  generalize hh : cntS 1 (n + 1) (tauP n G) = hT at hcT eh
  generalize hh' : cntS 6 (6 + (12 - n)) (tauP n G) = hN at hcN eh'
  unfold cp
  rw [eh, eh']
  rcases (P_iff j).mp hj with hjT | hjN
  · have hj1 : 1 ≤ j.val := hjT.1
    have hj2 : j.val < n + 1 := hjT.2
    rw [πs_T hn j hjT]
    if c1 : j.val ≤ b then
      rw [if_pos c1]
      refine ⟨⟨j.val + 5, by omega⟩, rfl, ?_⟩
      have hqN : inB 6 (6 + (12 - n)) (⟨j.val + 5, by omega⟩ : Fin 33) :=
        ⟨by show 6 ≤ j.val + 5; omega, by show j.val + 5 < 6 + (12 - n); omega⟩
      rw [πs_N hn _ hqN]
      exact pair_TN hn h j hj1 (by omega) _ rfl
    else if c2 : j.val ≤ b + hT then
      rw [if_neg c1, if_pos c2]
      refine ⟨⟨j.val + hT, by omega⟩, rfl, ?_⟩
      have hqT : inB 1 (n + 1) (⟨j.val + hT, by omega⟩ : Fin 33) :=
        ⟨by show 1 ≤ j.val + hT; omega, by show j.val + hT < n + 1; omega⟩
      rw [πs_T hn _ hqT]
      exact pos_small 1 (n + 1) (tauP n G) _ (lenT n hn) HT j hjT (by omega) (by omega) _
        (by show j.val + hT = j.val + cntS 1 (n + 1) (tauP n G); omega)
    else
      have c3 : j.val ≤ n := by omega
      rw [if_neg c1, if_neg c2, if_pos c3]
      refine ⟨⟨j.val - hT, by omega⟩, rfl, ?_⟩
      have hqT : inB 1 (n + 1) (⟨j.val - hT, by omega⟩ : Fin 33) :=
        ⟨by show 1 ≤ j.val - hT; omega, by show j.val - hT < n + 1; omega⟩
      rw [πs_T hn _ hqT]
      exact pos_large 1 (n + 1) (tauP n G) _ (lenT n hn) HT j hjT (by omega) _
        (by show j.val - hT + cntS 1 (n + 1) (tauP n G) = j.val; omega)
  · have hj1 : 6 ≤ j.val := hjN.1
    have hj2 : j.val < 6 + (12 - n) := hjN.2
    rw [πs_N hn j hjN]
    have c1 : ¬ j.val ≤ b := by omega
    have c2 : ¬ j.val ≤ b + hT := by omega
    have c3 : ¬ j.val ≤ n := by omega
    rw [if_neg c1, if_neg c2, if_neg c3]
    if c4 : j.val < 6 + b then
      rw [if_pos c4]
      refine ⟨⟨j.val - 5, by omega⟩, rfl, ?_⟩
      have hqT : inB 1 (n + 1) (⟨j.val - 5, by omega⟩ : Fin 33) :=
        ⟨by show 1 ≤ j.val - 5; omega, by show j.val - 5 < n + 1; omega⟩
      rw [πs_T hn _ hqT]
      have e := pair_TN hn h ⟨j.val - 5, by omega⟩ (by show 1 ≤ j.val - 5; omega)
        (by show j.val - 5 ≤ cntC 1 (n + 1) (tauP n G); omega) j
        (by show j.val = j.val - 5 + 5; omega)
      rw [← e, tauP_invol h]
    else if c5 : j.val < 6 + b + hN then
      rw [if_neg c4, if_pos c5]
      refine ⟨⟨j.val + hN, by omega⟩, rfl, ?_⟩
      have hqN : inB 6 (6 + (12 - n)) (⟨j.val + hN, by omega⟩ : Fin 33) :=
        ⟨by show 6 ≤ j.val + hN; omega, by show j.val + hN < 6 + (12 - n); omega⟩
      rw [πs_N hn _ hqN]
      exact pos_small 6 (6 + (12 - n)) (tauP n G) _ (lenN n hn) HN j hjN
        (by show cntC 6 (6 + (12 - n)) (tauP n G) ≤ j.val - 6; omega)
        (by show j.val - 6 < cntC 6 (6 + (12 - n)) (tauP n G) +
          cntS 6 (6 + (12 - n)) (tauP n G); omega) _
        (by show j.val + hN = j.val + cntS 6 (6 + (12 - n)) (tauP n G); omega)
    else
      rw [if_neg c4, if_neg c5]
      refine ⟨⟨j.val - hN, by omega⟩, rfl, ?_⟩
      have hqN : inB 6 (6 + (12 - n)) (⟨j.val - hN, by omega⟩ : Fin 33) :=
        ⟨by show 6 ≤ j.val - hN; omega, by show j.val - hN < 6 + (12 - n); omega⟩
      rw [πs_N hn _ hqN]
      exact pos_large 6 (6 + (12 - n)) (tauP n G) _ (lenN n hn) HN j hjN
        (by show cntC 6 (6 + (12 - n)) (tauP n G) + cntS 6 (6 + (12 - n)) (tauP n G) ≤
          j.val - 6; omega) _
        (by show j.val - hN + cntS 6 (6 + (12 - n)) (tauP n G) = j.val; omega)

end sigma

/-- Normal form of the matching σ: every `SysT6 n` frame can be relabelled, keeping
    `SysT6 n`, so that the shift-0 edges inside `P` are exactly `i = cp n b j`, for some
    `b ≤ n` with `n - b` even. -/
theorem sigma_normal {n : Nat} {G : Z3FpfGroupRing} (hn : n ≤ 5) (h : SysT6 n G) :
    ∃ b, b ≤ n ∧ (n - b) % 2 = 0 ∧ ∃ G' : Z3FpfGroupRing, SysT6 n G' ∧
      ∀ i j : Fin 33, P n i → P n j → (G'.S i j 0 = true ↔ i.val = cp n b j.val) := by
  have hcT := countT hn h
  refine ⟨cntC 1 (n + 1) (tauP n G), by omega, by omega, ?_⟩
  have hinj := πs_inj (G := G) hn
  have hsurj := πs_surj (G := G) hn
  have h1 : ∀ i, invOf (πs n hn G) (πs n hn G i) = i := invOf_left _ hinj hsurj
  have h2 : ∀ i, πs n hn G (invOf (πs n hn G) i) = i := invOf_right _ hsurj
  refine ⟨G.perm (πs n hn G) (invOf (πs n hn G)) h1 h2,
    sysT6_perm hn _ _ h1 h2 (πs_blk hn) h, ?_⟩
  intro i j hi hj
  have hPπ : ∀ k, P n k → P n (πs n hn G k) := fun k hk => by
    rw [← blk_P hn, πs_blk hn k, blk_P hn]; exact hk
  rw [perm_S, S0_iff h _ _ (hPπ i hi) (hPπ j hj), ← tauP_P _ (hPπ j hj)]
  obtain ⟨q, hq, e⟩ := pair_canon hn h j hj
  rw [e]
  constructor
  · intro e2; rw [← hq, hinj _ _ e2]
  · intro e2
    have : i = q := Fin.ext (by rw [e2, hq])
    rw [this]

#print axioms sysT6_perm
#print axioms partner_invol
#print axioms bp_surj
#print axioms invOf_left
#print axioms rank_bp
#print axioms count_range
#print axioms bp_strict
#print axioms sum_single33
#print axioms keyI_inj
#print axioms cnt_total
#print axioms cntS_eq_cntL
#print axioms rk_cross_lt
#print axioms rk_cross
#print axioms sS_lt
#print axioms rk_pair
#print axioms pos_cross
#print axioms pos_small
#print axioms pos_large
#print axioms pair_TN
#print axioms pair_canon
#print axioms sigma_normal

end T6S
end Z3FpfGroupRing
end Matrix99
