/-
  Conway/Z3FpfT6NRow.lean

  Row of an N-orbit in `SysT6 n G`, n ≤ 5.

  Every orbit `k` of the N-block `[6, 18-n)` has shift-1 and shift-2 out-neighbours
  inside that block (`lemB1`, `lemB2`, and `off_shift` against the T-block). Its
  shift-0 partner lies in `P n`. The row sum 14 then leaves mass 10 on `Cov n`,
  the same mass `t_cov_mass` gives a T-orbit. Together with `lemC` (each orbit of
  `Cov n` meets `P n` in 6) this is the identity 12 * 10 = 20 * 6. It excludes
  no case of `casesT6S`.

  What it does force, and what `cnfT6L` does not unit-propagate, is the vanishing
  of every shift-1 and shift-2 edge between the T-block and the N-block, and
  between two distinct T-orbits. `CnfT6N.cnfT6N n b` adds those negative units
  to `cnfT6C n b`.

  Status: PROVED (choice-free) for every theorem below, per the `#print axioms`
  lines. The refutations of `cnfT6N n b` are NOT established here.
-/
import Conway.Z3FpfT6Links

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z3FpfGroupRing
namespace T6N
open T6 T6L T6S T6P T6C T6Links Z3FpfOrbitMatrix

/-- Triangle neighbours of orbit 0, positions `[1, n]`. -/
abbrev inT (n : Nat) (j : Fin 33) : Prop := 1 ≤ j.val ∧ j.val ≤ n

/-- Non-triangle neighbours of orbit 0, positions `[6, 18-n)`. -/
abbrev inN (n : Nat) (j : Fin 33) : Prop := 6 ≤ j.val ∧ j.val < 6 + (12 - n)

variable {n : Nat} {G : Z3FpfGroupRing}

theorem S0_partner (h : SysT6 n G) (k j : Fin 33) (hk : P n k) (hj : P n j) :
    G.S k j 0 = true ↔ j = partner n G k := by
  constructor
  · intro hs
    have hk' : k = partner n G j := (S0_iff h k j hk hj).mp hs
    have e := congrArg (partner n G) hk'
    rw [partner_invol h j hj] at e
    exact e.symm
  · intro e
    rw [e, S0_symm]
    exact (partner_spec h k hk).2

theorem S_TT (h : SysT6 n G) (hn : n ≤ 5) (t1 t2 : Fin 33) (h1 : inT n t1) (h2 : inT n t2)
    (hne : t1 ≠ t2) (s : Fin 3) (hs : s ≠ 0) : G.S t1 t2 s = false := by
  have hd : G.S t1 t1 1 = true := (h.1 t1).mpr (by
    have hv : t1.val < 6 := by
      have hle : t1.val ≤ n := h1.2
      omega
    exact hv)
  exact off_shift_symm h t1 (Or.inl h1) hd t2 (Or.inl h2) hne.symm s hs

theorem S_TN (h : SysT6 n G) (hn : n ≤ 5) (t k : Fin 33) (ht : inT n t) (hk : inN n k)
    (s : Fin 3) (hs : s ≠ 0) : G.S t k s = false := by
  have hd : G.S t t 1 = true := (h.1 t).mpr (by have := ht.2; omega)
  have hkt : k ≠ t := fun e => by
    have h6 := hk.1
    have ht2 := ht.2
    rw [e] at h6
    omega
  rw [show G.S t k s = G.S k t (-s) from G.sym k t s]
  exact off_shift h t (Or.inl ht) hd k (Or.inr hk) hkt (-s) (f3_neg_ne s hs)

/-- Out-degree 1 of the shift-1 relation on `P n`. -/
theorem out1 (h : SysT6 n G) (k : Fin 33) (hkP : P n k) :
    sumFin (fun j => if P n j ∧ G.S k j 1 = true then 1 else 0) = 1 := by
  refine Eq.trans (sumFin_congr ?_) (lemB2 h k hkP)
  intro j
  have es : G.S k j 1 = G.S j k 2 := by
    rw [G.sym j k 1]
    exact congrArg (G.S j k) (by decide : (-1 : Fin 3) = 2)
  rw [es]

/-- Out-degree 1 of the shift-2 relation on `P n`. -/
theorem out2 (h : SysT6 n G) (k : Fin 33) (hkP : P n k) :
    sumFin (fun j => if P n j ∧ G.S k j 2 = true then 1 else 0) = 1 := by
  refine Eq.trans (sumFin_congr ?_) (lemB1 h k hkP)
  intro j
  have es : G.S k j 2 = G.S j k 1 := by
    rw [G.sym j k 2]
    exact congrArg (G.S j k) (by decide : (-2 : Fin 3) = 1)
  rw [es]

theorem B_on_T (h : SysT6 n G) (hn : n ≤ 5) (k j : Fin 33) (hkN : inN n k) (hjT : inT n j) :
    G.toOrbitMatrix.B k j = if j = partner n G k then 1 else 0 := by
  have hkP : P n k := Or.inr hkN
  have hjP : P n j := Or.inl hjT
  have hd : G.S j j 1 = true := (h.1 j).mpr (by have := hjT.2; omega)
  have hne : k ≠ j := fun e => by
    have h6 := hkN.1
    have hj := hjT.2
    rw [e] at h6
    omega
  have z1 := off_shift h j hjP hd k hkP hne (1 : Fin 3) (by decide)
  have z2 := off_shift h j hjP hd k hkP hne (2 : Fin 3) (by decide)
  rw [toOrbitMatrix_B, sumFin_fin3]
  have z10 : (if G.S k j 1 = true then (1 : Nat) else 0) = 0 := by
    rw [z1]
    exact if_neg Bool.false_ne_true
  have z20 : (if G.S k j 2 = true then (1 : Nat) else 0) = 0 := by
    rw [z2]
    exact if_neg Bool.false_ne_true
  rw [z10, z20]
  if hs : G.S k j 0 = true then
    rw [if_pos hs, (S0_partner h k j hkP hjP).mp hs, if_pos rfl]
  else
    have ne : j ≠ partner n G k := fun e => hs ((S0_partner h k j hkP hjP).mpr e)
    rw [if_neg hs, if_neg ne]

/-- Mass of an N-orbit on the T-block: 1 if its partner is there, 0 otherwise. -/
theorem sum_T (h : SysT6 n G) (hn : n ≤ 5) (k : Fin 33) (hkN : inN n k) :
    sumFin (fun j => if inT n j then G.toOrbitMatrix.B k j else 0) =
      if inT n (partner n G k) then 1 else 0 := by
  have hpt : ∀ j, (if inT n j then G.toOrbitMatrix.B k j else 0) =
      (if j = partner n G k then if inT n (partner n G k) then 1 else 0 else 0) := by
    intro j
    if hjT : inT n j then
      rw [if_pos hjT, B_on_T h hn k j hkN hjT]
      if he : j = partner n G k then
        rw [if_pos he, if_pos he, if_pos (he ▸ hjT)]
      else
        rw [if_neg he, if_neg he]
    else
      rw [if_neg hjT]
      if he : j = partner n G k then
        rw [if_pos he, if_neg (he ▸ hjT)]
      else
        rw [if_neg he]
  rw [sumFin_congr hpt]
  exact sumFin_eq_single (partner n G k) (fun _ => if inT n (partner n G k) then 1 else 0)

theorem sum0_N (h : SysT6 n G) (k : Fin 33) (hkN : inN n k) :
    sumFin (fun j => if inN n j ∧ G.S k j 0 = true then 1 else 0) =
      if inN n (partner n G k) then 1 else 0 := by
  have hkP : P n k := Or.inr hkN
  have hpt : ∀ j, (if inN n j ∧ G.S k j 0 = true then 1 else 0) =
      (if j = partner n G k then if inN n (partner n G k) then 1 else 0 else 0) := by
    intro j
    if hj : inN n j then
      have hjP : P n j := Or.inr hj
      if hs : G.S k j 0 = true then
        have e : j = partner n G k := (S0_partner h k j hkP hjP).mp hs
        rw [if_pos ⟨hj, hs⟩, if_pos e, if_pos (e ▸ hj)]
      else
        have ne : j ≠ partner n G k := fun e => hs ((S0_partner h k j hkP hjP).mpr e)
        rw [if_neg (fun hc => hs hc.2), if_neg ne]
    else
      rw [if_neg (fun hc => hj hc.1)]
      if he : j = partner n G k then
        rw [if_pos he, if_neg (he ▸ hj)]
      else
        rw [if_neg he]
  rw [sumFin_congr hpt]
  exact sumFin_eq_single (partner n G k) (fun _ => if inN n (partner n G k) then 1 else 0)

theorem sum1_N (h : SysT6 n G) (hn : n ≤ 5) (k : Fin 33) (hkN : inN n k) :
    sumFin (fun j => if inN n j ∧ G.S k j 1 = true then 1 else 0) = 1 := by
  have hkP : P n k := Or.inr hkN
  refine Eq.trans (sumFin_congr ?_) (out1 h k hkP)
  intro j
  if hjN : inN n j then
    have hjP : P n j := Or.inr hjN
    if hs : G.S k j 1 = true then
      rw [if_pos ⟨hjN, hs⟩, if_pos ⟨hjP, hs⟩]
    else
      rw [if_neg (fun hc => hs hc.2), if_neg (fun hc => hs hc.2)]
  else if hjT : inT n j then
    have hjP : P n j := Or.inl hjT
    have hd : G.S j j 1 = true := (h.1 j).mpr (by have := hjT.2; omega)
    have hne : k ≠ j := fun e => by
      have h6 := hkN.1
      have hj := hjT.2
      rw [e] at h6
      omega
    have hf := off_shift h j hjP hd k hkP hne (1 : Fin 3) (by decide)
    rw [if_neg (fun hc => hjN hc.1), if_neg (fun hc => Bool.false_ne_true (hf.symm.trans hc.2))]
  else
    have hnp : ¬ P n j := fun hp => by
      rcases hp with h1 | h2
      · exact hjT h1
      · exact hjN h2
    rw [if_neg (fun hc => hjN hc.1), if_neg (fun hc => hnp hc.1)]

theorem sum2_N (h : SysT6 n G) (hn : n ≤ 5) (k : Fin 33) (hkN : inN n k) :
    sumFin (fun j => if inN n j ∧ G.S k j 2 = true then 1 else 0) = 1 := by
  have hkP : P n k := Or.inr hkN
  refine Eq.trans (sumFin_congr ?_) (out2 h k hkP)
  intro j
  if hjN : inN n j then
    have hjP : P n j := Or.inr hjN
    if hs : G.S k j 2 = true then
      rw [if_pos ⟨hjN, hs⟩, if_pos ⟨hjP, hs⟩]
    else
      rw [if_neg (fun hc => hs hc.2), if_neg (fun hc => hs hc.2)]
  else if hjT : inT n j then
    have hjP : P n j := Or.inl hjT
    have hd : G.S j j 1 = true := (h.1 j).mpr (by have := hjT.2; omega)
    have hne : k ≠ j := fun e => by
      have h6 := hkN.1
      have hj := hjT.2
      rw [e] at h6
      omega
    have hf := off_shift h j hjP hd k hkP hne (2 : Fin 3) (by decide)
    rw [if_neg (fun hc => hjN hc.1), if_neg (fun hc => Bool.false_ne_true (hf.symm.trans hc.2))]
  else
    have hnp : ¬ P n j := fun hp => by
      rcases hp with h1 | h2
      · exact hjT h1
      · exact hjN h2
    rw [if_neg (fun hc => hjN hc.1), if_neg (fun hc => hnp hc.1)]

theorem b_split_N (k j : Fin 33) :
    (if inN n j then G.toOrbitMatrix.B k j else 0) =
      (if inN n j ∧ G.S k j 0 = true then 1 else 0) +
      (if inN n j ∧ G.S k j 1 = true then 1 else 0) +
      (if inN n j ∧ G.S k j 2 = true then 1 else 0) := by
  if hj : inN n j then
    rw [if_pos hj, toOrbitMatrix_B, sumFin_fin3]
    have hop (s : Fin 3) :
        (if G.S k j s = true then 1 else 0) =
          (if inN n j ∧ G.S k j s = true then 1 else 0) := by
      if hs : G.S k j s = true then
        rw [if_pos hs, if_pos ⟨hj, hs⟩]
      else
        rw [if_neg hs, if_neg (fun hc => hs hc.2)]
    rw [hop 0, hop 1, hop 2]
  else
    rw [if_neg hj, if_neg (fun hc => hj hc.1), if_neg (fun hc => hj hc.1),
      if_neg (fun hc => hj hc.1)]

/-- Mass of an N-orbit on the N-block: 3 if its partner is there, 2 otherwise. -/
theorem sum_N (h : SysT6 n G) (hn : n ≤ 5) (k : Fin 33) (hkN : inN n k) :
    sumFin (fun j => if inN n j then G.toOrbitMatrix.B k j else 0) =
      (if inN n (partner n G k) then 1 else 0) + 2 := by
  have hs := sumFin_congr (b_split_N (G := G) (n := n) k)
  rw [sumFin_add, sumFin_add, sum0_N h k hkN, sum1_N h hn k hkN, sum2_N h hn k hkN] at hs
  rw [hs]

theorem row_parts (_h : SysT6 n G) (hn : n ≤ 5) (k : Fin 33) (hkN : inN n k) (j : Fin 33) :
    G.toOrbitMatrix.B k j =
      (if j = 0 then G.toOrbitMatrix.B k j else 0) +
      (if inT n j then G.toOrbitMatrix.B k j else 0) +
      (if inN n j then G.toOrbitMatrix.B k j else 0) +
      (if Cov n j then G.toOrbitMatrix.B k j else 0) := by
  if h0 : j.val = 0 then
    have hj : j = 0 := Fin.ext h0
    have nT : ¬ inT n j := fun ht => by
      obtain ⟨_, b⟩ := ht
      rw [hj] at b
      omega
    have nNj : ¬ inN n j := fun hc => by
      obtain ⟨a, _⟩ := hc
      rw [hj] at a
      omega
    have nC : ¬ Cov n j := by rw [hj]; exact not_cov_0 n
    rw [if_pos hj, if_neg nT, if_neg nNj, if_neg nC]
    simp only [Nat.add_zero]
  else if hT : j.val ≤ n then
    have hj1 : 1 ≤ j.val := by
      have hne0 : j.val ≠ 0 := h0
      omega
    have ht : inT n j := ⟨hj1, hT⟩
    have nNj : ¬ inN n j := fun hc => by
      obtain ⟨a, _⟩ := hc
      omega
    have nC : ¬ Cov n j := fun hc => by
      rcases hc with hW | hF
      · obtain ⟨a, _⟩ := hW
        omega
      · omega
    have n0 : j ≠ 0 := fun e => h0 (congrArg Fin.val e)
    rw [if_neg n0, if_pos ht, if_neg nNj, if_neg nC]
    rw [Nat.zero_add, Nat.add_zero]
  else if h6 : j.val < 6 then
    have hgt : n + 1 ≤ j.val := by omega
    have hc : Cov n j := Or.inl ⟨hgt, h6⟩
    have nT : ¬ inT n j := fun ht => by
      obtain ⟨_, b⟩ := ht
      omega
    have nNj : ¬ inN n j := fun hnN => by
      obtain ⟨a, _⟩ := hnN
      omega
    have n0 : j ≠ 0 := fun e => h0 (congrArg Fin.val e)
    rw [if_neg n0, if_neg nT, if_neg nNj, if_pos hc]
    rw [Nat.zero_add]
  else if hNb : j.val < 6 + (12 - n) then
    have h6le : 6 ≤ j.val := by omega
    have hnN : inN n j := ⟨h6le, hNb⟩
    have nT : ¬ inT n j := fun ht => by
      obtain ⟨_, b⟩ := ht
      omega
    have nC : ¬ Cov n j := fun hc => by
      rcases hc with hW | hF
      · obtain ⟨_, b⟩ := hW
        omega
      · omega
    have n0 : j ≠ 0 := fun e => h0 (congrArg Fin.val e)
    rw [if_neg n0, if_neg nT, if_pos hnN, if_neg nC]
    rw [Nat.zero_add, Nat.add_zero]
  else
    have hc : Cov n j := Or.inr (by omega : 6 + (12 - n) ≤ j.val)
    have nT : ¬ inT n j := fun ht => by
      obtain ⟨_, b⟩ := ht
      omega
    have nNj : ¬ inN n j := fun hnN => by
      obtain ⟨_, b⟩ := hnN
      omega
    have n0 : j ≠ 0 := fun e => h0 (congrArg Fin.val e)
    rw [if_neg n0, if_neg nT, if_neg nNj, if_pos hc]
    rw [Nat.zero_add]

/-- PROVED (choice-free). Every N-orbit has mass 10 on `Cov n`. -/
theorem n_cov_mass (h : SysT6 n G) (hn : n ≤ 5) (k : Fin 33) (hkN : inN n k) :
    sumFin (fun j => if Cov n j then G.toOrbitMatrix.B k j else 0) = 10 := by
  have hkP : P n k := Or.inr hkN
  have hs : sumFin (fun j =>
      (if j = 0 then G.toOrbitMatrix.B k j else 0) +
      (if inT n j then G.toOrbitMatrix.B k j else 0) +
      (if inN n j then G.toOrbitMatrix.B k j else 0) +
      (if Cov n j then G.toOrbitMatrix.B k j else 0)) = 14 :=
    (sumFin_congr (row_parts h hn k hkN)).symm.trans (row_sum_sf G.toOrbitMatrix k)
  rw [sumFin_add, sumFin_add, sumFin_add] at hs
  have e0 : sumFin (fun j : Fin 33 => if j = 0 then G.toOrbitMatrix.B k j else 0) =
      G.toOrbitMatrix.B k 0 := sumFin_eq_single 0 _
  rw [e0, B_0_P h k hkP, sum_T h hn k hkN, sum_N h hn k hkN] at hs
  rcases (partner_spec h k hkP).1 with hpT | hpN
  · have hTin : inT n (partner n G k) := hpT
    have hnot : ¬ inN n (partner n G k) := fun hc => by
      obtain ⟨_, b⟩ := hpT
      obtain ⟨c, _⟩ := hc
      omega
    rw [if_pos hTin, if_neg hnot] at hs
    omega
  · have hNin : inN n (partner n G k) := hpN
    have hnot : ¬ inT n (partner n G k) := fun hc => by
      obtain ⟨_, b⟩ := hpN
      obtain ⟨_, d⟩ := hc
      omega
    rw [if_neg hnot, if_pos hNin] at hs
    omega

/-- The shift-1 predecessor of an N-orbit lies in the N-block and is not itself. -/
theorem shift1_pred_N (h : SysT6 n G) (hn : n ≤ 5) (k m : Fin 33) (hkN : inN n k)
    (hmP : P n m) (hs : G.S m k 1 = true) : inN n m ∧ m ≠ k := by
  refine ⟨shift1_to_N_in_N h hn k hkN m hmP hs, ?_⟩
  intro e
  rw [e, shift1_N_not_self h hn k hkN] at hs
  exact Bool.false_ne_true hs

end T6N

namespace CnfT6N
open CnfT27 CnfT6 CnfT6L CnfT6S CnfT6C T6 T6L T6S T6N

def ntUnits (n : Nat) : CNF :=
  (List.finRange 33).flatMap fun t =>
    ((List.finRange 33).filter fun k => decide (inT n t ∧ inN n k)).flatMap fun k =>
      [[-litOf t k 1], [-litOf t k 2]]

def ttUnits (n : Nat) : CNF :=
  (List.finRange 33).flatMap fun t1 =>
    ((List.finRange 33).filter fun t2 =>
      decide (inT n t1 ∧ inT n t2 ∧ t1.val < t2.val)).flatMap fun t2 =>
      [[-litOf t1 t2 1], [-litOf t1 t2 2]]

def offUnits (n : Nat) : CNF := ntUnits n ++ ttUnits n

def cnfT6N (n b : Nat) : Nat × CNF := ((cnfT6C n b).1, (cnfT6C n b).2 ++ offUnits n)

/-- PROVED (choice-free). Axioms: [propext]. `cnfT6N` is `cnfT6C` plus `offUnits`,
    so a refutation of `cnfT6C` is a refutation of `cnfT6N`. -/
theorem unsat_of_cnfT6C (n b : Nat) (h : ¬ Satisfiable (cnfT6C n b).2) :
    ¬ Satisfiable (cnfT6N n b).2 := by
  unfold cnfT6N
  dsimp only
  exact unsat_append _ _ h

/-- PROVED (choice-free). Axioms: [propext]. A `cnfT6S` refutation lifts through
    `cnfT6C` to `cnfT6N`. -/
theorem unsat_of_cnfT6S (n b : Nat) (h : ¬ Satisfiable (cnfT6S n b).2) :
    ¬ Satisfiable (cnfT6N n b).2 :=
  unsat_of_cnfT6C n b (CnfT6C.unsat_of_cnfT6S n b h)

theorem negUnit_eval (G : Z3FpfGroupRing) (l : List (Nat × List Lit))
    (i j : Fin 33) (s : Fin 3) (hne : i ≠ j) (hf : G.S i j s = false) :
    evalClause (extAll (baseAssign G) (allocSpecs l baseVars)) [-litOf i j s] = true := by
  rw [evalClause, List.any_eq_true]
  refine ⟨-litOf i j s, List.mem_singleton_self _, ?_⟩
  rw [evalLit_neg _ _ (litOf_ne_zero hne), evalLit_litOf_ext G l i j s, hf]
  rfl

theorem ntUnits_true (G : Z3FpfGroupRing) (l : List (Nat × List Lit)) (n : Nat) (hn : n ≤ 5)
    (h : SysT6 n G) :
    evalCNF (extAll (baseAssign G) (allocSpecs l baseVars)) (ntUnits n) = true := by
  rw [evalCNF, List.all_eq_true]
  intro c hm
  unfold ntUnits at hm
  rcases List.mem_flatMap.mp hm with ⟨t, _, hm2⟩
  rcases List.mem_flatMap.mp hm2 with ⟨k, hk, hm3⟩
  have htk := of_decide_eq_true (List.mem_filter.mp hk).2
  obtain ⟨ht, hkN⟩ := htk
  have hne : t ≠ k := fun e => by
    have h6 := hkN.1
    have ht2 := ht.2
    rw [e] at ht2
    omega
  rcases List.mem_cons.mp hm3 with hc | hm4
  · subst hc
    exact negUnit_eval G l t k 1 hne (S_TN h hn t k ht hkN 1 (by decide))
  · rcases List.mem_cons.mp hm4 with hc | hm5
    · subst hc
      exact negUnit_eval G l t k 2 hne (S_TN h hn t k ht hkN 2 (by decide))
    · exact absurd hm5 List.not_mem_nil

theorem ttUnits_true (G : Z3FpfGroupRing) (l : List (Nat × List Lit)) (n : Nat) (hn : n ≤ 5)
    (h : SysT6 n G) :
    evalCNF (extAll (baseAssign G) (allocSpecs l baseVars)) (ttUnits n) = true := by
  rw [evalCNF, List.all_eq_true]
  intro c hm
  unfold ttUnits at hm
  rcases List.mem_flatMap.mp hm with ⟨t1, _, hm2⟩
  rcases List.mem_flatMap.mp hm2 with ⟨t2, ht2, hm3⟩
  have htt := of_decide_eq_true (List.mem_filter.mp ht2).2
  obtain ⟨h1, h2, hlt⟩ := htt
  have hne : t1 ≠ t2 := fun e => by
    rw [e] at hlt
    omega
  rcases List.mem_cons.mp hm3 with hc | hm4
  · subst hc
    exact negUnit_eval G l t1 t2 1 hne (S_TT h hn t1 t2 h1 h2 hne 1 (by decide))
  · rcases List.mem_cons.mp hm4 with hc | hm5
    · subst hc
      exact negUnit_eval G l t1 t2 2 hne (S_TT h hn t1 t2 h1 h2 hne 2 (by decide))
    · exact absurd hm5 List.not_mem_nil

theorem offUnits_true (G : Z3FpfGroupRing) (l : List (Nat × List Lit)) (n : Nat) (hn : n ≤ 5)
    (h : SysT6 n G) :
    evalCNF (extAll (baseAssign G) (allocSpecs l baseVars)) (offUnits n) = true := by
  rw [offUnits, evalCNF_append, ntUnits_true G l n hn h, ttUnits_true G l n hn h]
  rfl

/-- PROVED (choice-free) as an implication. -/
theorem cnfT6N_sound (n b : Nat) (hn : n ≤ 5) (G : Z3FpfGroupRing) (h : SysT6 n G)
    (hs : ∀ i j : Fin 33, P n i → P n j → (G.S i j 0 = true ↔ i.val = cp n b j.val)) :
    Satisfiable (cnfT6N n b).2 := by
  refine ⟨extAll (baseAssign G) (allocSpecs (eqSpecsL n ++ geSpecs6 n) baseVars), ?_⟩
  show evalCNF _ ((((cnfT6L n).2 ++ sigmaUnits n b) ++ coverClauses n b) ++ offUnits n) = true
  rw [evalCNF_append, evalCNF_append, evalCNF_append, cnfT6L_eval n G h,
    sigmaUnits_true G _ n b hs, coverClauses_true G _ n b hn h hs, offUnits_true G _ n hn h]
  rfl

/-- PROVED (choice-free) as an implication. -/
theorem no_sysT6_of_cnfN (n : Nat) (hn : n ≤ 5)
    (hu : ∀ b, b ≤ n → (n - b) % 2 = 0 → ¬ (n = 2 ∧ b = 0) →
      ¬ Satisfiable (cnfT6N n b).2) :
    ¬ ∃ G, SysT6 n G := by
  intro ⟨G, hG⟩
  obtain ⟨b, hb, hpar, G', hG', hs⟩ := sigma_normal hn hG
  if hc : n = 2 ∧ b = 0 then
    obtain ⟨rfl, rfl⟩ := hc
    have h12 : G'.S 1 2 0 = true := (hs 1 2 (by decide) (by decide)).mpr (by decide)
    exact T6P.no_case_2_0 hG' h12
  else
    exact hu b hb hpar hc (cnfT6N_sound n b hn G' hG' hs)

theorem off0 : (offUnits 0).length = 0 := by decide
theorem off1 : (offUnits 1).length = 22 := by decide
theorem off2 : (offUnits 2).length = 42 := by decide
theorem off3 : (offUnits 3).length = 60 := by decide
theorem off4 : (offUnits 4).length = 76 := by decide
theorem off5 : (offUnits 5).length = 90 := by decide

/-- Added units per case of `casesT6S`. `(0, 0)` gains none; `(2, 0)` is already excluded. -/
theorem offUnits_length :
    casesT6S.map (fun nb => (offUnits nb.1).length) =
      [0, 22, 42, 42, 60, 60, 76, 76, 76, 90, 90, 90] := by
  simp [casesT6S, List.map, off0, off1, off2, off3, off4, off5]

end CnfT6N
end Z3FpfGroupRing

/-- PROVED (choice-free) as an implication. The t = 6 branch is excluded once the
    10 CNFs `cnfT6N n b` with a nonempty `offUnits` block, together with the unchanged
    case `(0, 0)`, are refuted. `(2, 0)` is `T6P.no_case_2_0`. -/
theorem conway_no_z3_fpf_t6_of_cnfN
    (h : ∀ nb ∈ Z3FpfGroupRing.CnfT6S.casesT6S, nb ≠ (2, 0) →
      ¬ ConwayCNF.Satisfiable (Z3FpfGroupRing.CnfT6N.cnfT6N nb.1 nb.2).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ g : Fin 99 → Fin 99,
      IsZ3FpfAutomorphism A g ∧
      sumFin (fun x : Fin 99 => if A x (g x) = 1 then (1 : Nat) else 0) = 18 := by
  apply Z3FpfGroupRing.T6.conway_no_z3_fpf_t6
  intro n hn
  exact Z3FpfGroupRing.CnfT6N.no_sysT6_of_cnfN n hn fun b hb hpar hc =>
    h (n, b) (Z3FpfGroupRing.CnfT6S.mem_casesT6S n hn b hb hpar)
      (fun e => hc ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)

#print axioms Z3FpfGroupRing.T6N.S_TT
#print axioms Z3FpfGroupRing.T6N.S_TN
#print axioms Z3FpfGroupRing.T6N.n_cov_mass
#print axioms Z3FpfGroupRing.T6N.shift1_pred_N
#print axioms Z3FpfGroupRing.CnfT6N.unsat_of_cnfT6C
#print axioms Z3FpfGroupRing.CnfT6N.unsat_of_cnfT6S
#print axioms Z3FpfGroupRing.CnfT6N.cnfT6N_sound
#print axioms Z3FpfGroupRing.CnfT6N.no_sysT6_of_cnfN
#print axioms Z3FpfGroupRing.CnfT6N.offUnits_length
#print axioms conway_no_z3_fpf_t6_of_cnfN

end Matrix99
