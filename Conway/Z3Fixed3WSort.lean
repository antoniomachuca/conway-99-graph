/-
  Conway/Z3Fixed3WSort.lean

  hF3: breaking the symmetry of the 20 W orbits (15..34) inside each of the 24 cases.

  * `bn_of_table`: a matrix whose 15 x 15 block is a representative table `Tk r` is
    `BlockNormal` (the table fixes the neighbour blocks; `nbr_count` leaves no fixed
    neighbour among the W orbits).
  * `wkey`: the W row read as three block patterns (each block of 4 neighbour orbits
    carries total 2, `rowBlock`), compared lexicographically.
  * `exists_rep_sorted`: every trace-4 matrix relabels into a case representative whose
    W rows have nondecreasing `wkey` (sorting positions 15..34 with `blockPerm`; the table
    and the trace are unchanged).

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.Z3Fixed3CNFCases

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z3Fixed3OrbitMatrix
open Cases
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_elem_le)

/-! ## Block-normal form of a case representative -/

def bposN (k : Nat) : Nat := if k < 7 then 0 else if k < 11 then 1 else if k < 15 then 2 else 3

def tblockId (r k : Nat) : Nat :=
  if Tk r 0 k = 3 then 0 else if Tk r 1 k = 3 then 1 else if Tk r 2 k = 3 then 2 else 3

def nbrSum (r a : Nat) : Nat :=
  sumFin (fun k : Fin 35 => if k.val < 15 then (if k.val < 3 then 0 else
    (if Tk r a k.val = 3 then 1 else 0)) else 0)

def tabCheck (r : Nat) : Bool :=
  (List.range 15).all (fun k => decide (k < 3) || (tblockId r k == bposN k)) &&
  (List.range 3).all (fun a => nbrSum r a == 4)

theorem tab_check : reps.all tabCheck = true := by decide +kernel

theorem bn_of_table (M : Z3Fixed3OrbitMatrix) (r : Nat) (hr : r ∈ reps)
    (hT : ∀ i j : Fin 35, i.val < 15 → j.val < 15 → M.B i j = Tk r i.val j.val) :
    BlockNormal M := by
  have hc : tabCheck r = true := List.all_eq_true.mp tab_check r hr
  unfold tabCheck at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hc1, hc2⟩ := hc
  -- no fixed neighbour among the W orbits
  have hW : ∀ a : Fin 35, a.val < 3 → ∀ k : Fin 35, 15 ≤ k.val → M.B a k ≠ 3 := by
    intro a ha k hk e
    have hn := nbr_count M ha
    unfold tail at hn
    have hpt : ∀ q : Fin 35, (if q.val < 3 then 0 else adj3 M a q) =
        (if q.val < 15 then (if q.val < 3 then 0 else (if Tk r a.val q.val = 3 then 1 else 0))
          else 0) + (if q.val < 15 then 0 else adj3 M a q) := by
      intro q
      if hq : q.val < 15 then
        rw [if_pos hq, if_pos hq, Nat.add_zero]
        unfold adj3
        rw [hT a q (by omega) hq]
      else
        rw [if_neg hq, if_neg hq, if_neg (by omega), Nat.zero_add]
    rw [sumFin_congr hpt, sumFin_add] at hn
    have h4 : nbrSum r a.val = 4 := by
      have := List.all_eq_true.mp hc2 a.val (List.mem_range.mpr ha)
      exact beq_iff_eq.mp this
    unfold nbrSum at h4
    have hle := sumFin_elem_le (fun q : Fin 35 => if q.val < 15 then 0 else adj3 M a q) k
    have hk' : (if k.val < 15 then 0 else adj3 M a k) = 1 := by
      rw [if_neg (by omega)]; unfold adj3; rw [if_pos e]
    rw [hk'] at hle
    omega
  intro k hk
  if hk15 : k.val < 15 then
    have h1 := List.all_eq_true.mp hc1 k.val (List.mem_range.mpr hk15)
    rw [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · exact absurd (of_decide_eq_true h1) (by omega)
    · have e := beq_iff_eq.mp h1
      unfold blockId bpos
      rw [hT 0 k (by decide) hk15, hT 1 k (by decide) hk15, hT 2 k (by decide) hk15]
      exact e
  else
    unfold blockId bpos
    rw [if_neg (hW 0 (by decide) k (by omega)), if_neg (hW 1 (by decide) k (by omega)),
      if_neg (hW 2 (by decide) k (by omega)), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]

/-! ## The W key and the sorted representative -/

def colF (n : Nat) : Fin 35 := ⟨n % 35, Nat.mod_lt _ (by decide)⟩

/-- block pattern of row `k` on the neighbour block `b`, read as a base-4 number -/
def bkey (M : Z3Fixed3OrbitMatrix) (k : Fin 35) (b : Nat) : Nat :=
  64 * M.B k (colF (3 + 4 * b)) + 16 * M.B k (colF (4 + 4 * b)) +
    4 * M.B k (colF (5 + 4 * b)) + M.B k (colF (6 + 4 * b))

def wkey (M : Z3Fixed3OrbitMatrix) (k : Fin 35) : Nat :=
  65536 * bkey M k 0 + 256 * bkey M k 1 + bkey M k 2

theorem wlen : (rng 15 35).length = 35 - 15 := by decide

def wPerm (M : Z3Fixed3OrbitMatrix) : Perm35 :=
  blockPerm 15 35 (by decide) (by decide) wlen (wkey M)

theorem wPerm_fix (M : Z3Fixed3OrbitMatrix) (c : Fin 35) (hc : c.val < 15) :
    (wPerm M).π c = c :=
  blockPerm_out 15 35 (by decide) (by decide) wlen (wkey M) c (fun h => by omega)

theorem colF_val (n : Nat) (h : n < 35) : (colF n).val = n := by
  unfold colF; exact Nat.mod_eq_of_lt h

theorem wkey_relabel (M : Z3Fixed3OrbitMatrix) (w : Fin 35) :
    wkey (M.relabel (wPerm M)) w = wkey M ((wPerm M).π w) := by
  have hf : ∀ n : Nat, n < 15 → (wPerm M).π (colF n) = colF n := fun n hn =>
    wPerm_fix M _ (by unfold colF; show n % 35 < 15; omega)
  unfold wkey bkey
  simp only [relabel_B]
  rw [hf 3 (by decide), hf 4 (by decide), hf 5 (by decide), hf 6 (by decide),
    hf (3 + 4 * 1) (by decide), hf (4 + 4 * 1) (by decide), hf (5 + 4 * 1) (by decide),
    hf (6 + 4 * 1) (by decide), hf (3 + 4 * 2) (by decide), hf (4 + 4 * 2) (by decide),
    hf (5 + 4 * 2) (by decide), hf (6 + 4 * 2) (by decide)]

/-- Every trace-4 matrix relabels into a case representative with sorted W rows. -/
theorem exists_rep_sorted (M : Z3Fixed3OrbitMatrix) (htr : topologicalTrace35 M.B = 4) :
    ∃ M' : Z3Fixed3OrbitMatrix, topologicalTrace35 M'.B = 4 ∧ BlockNormal M' ∧
      (∀ w w' : Fin 35, 15 ≤ w.val → w.val ≤ w'.val → wkey M' w ≤ wkey M' w') ∧
      ∃ r, r ∈ reps ∧ ∀ i j : Fin 35, i.val < 15 → j.val < 15 → M'.B i j = Tk r i.val j.val := by
  obtain ⟨M1, htr1, r, hr, hT1⟩ := exists_rep_table M htr
  have hBN1 := bn_of_table M1 r hr hT1
  refine ⟨M1.relabel (wPerm M1), ?_, ?_, ?_, r, hr, ?_⟩
  · rw [trace_relabel, htr1]
  · exact blockNormal_blockPerm M1 hBN1 15 35 (by decide) (by decide) wlen (wkey M1) 3
      (fun q hq => by unfold bpos; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])
  · intro w w' hw hww'
    rw [wkey_relabel, wkey_relabel]
    exact blockPerm_mono 15 35 (by decide) (by decide) wlen (wkey M1) w w' hw hww' w'.isLt
  · intro i j hi hj
    rw [relabel_B, wPerm_fix M1 i hi, wPerm_fix M1 j hj]
    exact hT1 i j hi hj

/-! ## Pattern clauses between consecutive W rows -/

/-- the 10 possible block patterns of a W row (total 2 on the 4 orbits of a block) -/
def pats : List (List Nat) :=
  [[2, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1], [0, 2, 0, 0], [0, 1, 1, 0],
   [0, 1, 0, 1], [0, 0, 2, 0], [0, 0, 1, 1], [0, 0, 0, 2]]

def bkP (P : List Nat) : Nat := 64 * P.getD 0 0 + 16 * P.getD 1 0 + 4 * P.getD 2 0 + P.getD 3 0

def patOK (P : List Nat) : Bool :=
  (P.getD 0 0 + P.getD 1 0 + P.getD 2 0 + P.getD 3 0 == 2) &&
    (List.range 4).all (fun i => decide (P.getD i 0 ≤ 2))

theorem pats_ok : pats.all patOK = true := by decide

/-- negated thresholds of pattern `P` on block `b` of row `w`; all false iff row `w` has `P` -/
def patLits (w : Fin 35) (b : Nat) (P : List Nat) : List Lit :=
  ((List.range 4).filter fun i => decide (0 < P.getD i 0)).map fun i =>
    -(Cnf.tl w (colF (3 + 4 * b + i)) (P.getD i 0))

def lt2 (P : List Nat) : List (List Nat) := pats.filter fun Q => decide (bkP Q < bkP P)

def cl0 (w w' : Fin 35) : CNF :=
  pats.flatMap fun P => (lt2 P).map fun Q => patLits w 0 P ++ patLits w' 0 Q

def cl1 (w w' : Fin 35) : CNF :=
  pats.flatMap fun R => pats.flatMap fun P => (lt2 P).map fun Q =>
    patLits w 0 R ++ patLits w' 0 R ++ (patLits w 1 P ++ patLits w' 1 Q)

def cl2 (w w' : Fin 35) : CNF :=
  pats.flatMap fun R => pats.flatMap fun S => pats.flatMap fun P => (lt2 P).map fun Q =>
    patLits w 0 R ++ patLits w' 0 R ++ (patLits w 1 S ++ patLits w' 1 S) ++
      (patLits w 2 P ++ patLits w' 2 Q)

/-- lexicographic order of the block patterns of consecutive W rows 15..34 -/
def wClauses : CNF :=
  (List.range 19).flatMap fun d =>
    cl0 (colF (15 + d)) (colF (16 + d)) ++ cl1 (colF (15 + d)) (colF (16 + d)) ++
      cl2 (colF (15 + d)) (colF (16 + d))

theorem evalClause_of (τ : Nat → Bool) (c : Clause)
    (h : (∀ x ∈ c, evalLit τ x = false) → False) : evalClause τ c = true := by
  cases e : evalClause τ c with
  | true => rfl
  | false =>
    exfalso
    apply h
    intro x hx
    unfold evalClause at e
    have hn := List.any_eq_false.mp e x hx
    cases hv : evalLit τ x with
    | false => rfl
    | true => exact absurd hv hn

section sound
variable (M : Z3Fixed3OrbitMatrix) (l : List (Nat × List Lit))

theorem size_le3 (j : Fin 35) : z3Fixed3OrbitSizes j ≤ 3 := by
  unfold z3Fixed3OrbitSizes; split <;> omega

theorem bkey_le (w : Fin 35) (b : Nat) : bkey M w b ≤ 255 := by
  unfold bkey
  have e1 := Nat.le_trans (M.entry_bound w (colF (3 + 4 * b))) (size_le3 _)
  have e2 := Nat.le_trans (M.entry_bound w (colF (4 + 4 * b))) (size_le3 _)
  have e3 := Nat.le_trans (M.entry_bound w (colF (5 + 4 * b))) (size_le3 _)
  have e4 := Nat.le_trans (M.entry_bound w (colF (6 + 4 * b))) (size_le3 _)
  omega

theorem patLit_false (w : Fin 35) (hw : 15 ≤ w.val) (b : Nat) (hb : b < 3) (P : List Nat)
    (hP : patOK P = true) (h : ∀ x ∈ patLits w b P, evalLit (Cnf.fullAssign M l) x = false) :
    ∀ i, i < 4 → P.getD i 0 ≤ M.B w (colF (3 + 4 * b + i)) := by
  intro i hi
  if hpi : 0 < P.getD i 0 then
    have hm : -(Cnf.tl w (colF (3 + 4 * b + i)) (P.getD i 0)) ∈ patLits w b P :=
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true hpi⟩, rfl⟩
    have hx := h _ hm
    have hP2 : P.getD i 0 ≤ 2 := by
      unfold patOK at hP
      rw [Bool.and_eq_true] at hP
      exact of_decide_eq_true (List.all_eq_true.mp hP.2 i (List.mem_range.mpr hi))
    have hcv : (colF (3 + 4 * b + i)).val = 3 + 4 * b + i := colF_val _ (by omega)
    have hcap : P.getD i 0 ≤ Cnf.cap w (colF (3 + 4 * b + i)) := by
      unfold Cnf.cap
      have hne : ¬ w = colF (3 + 4 * b + i) := fun e => by
        have := congrArg Fin.val e; rw [hcv] at this; omega
      rw [if_neg hne, size_orbit (show ¬ (colF (3 + 4 * b + i)).val < 3 by rw [hcv]; omega)]
      omega
    rw [evalLit_neg _ _ (Cnf.tl_ne_zero hpi hcap), Cnf.eval_tl M l _ _ _ hpi] at hx
    cases hd : decide (P.getD i 0 ≤ M.B w (colF (3 + 4 * b + i))) with
    | false => rw [hd] at hx; exact absurd hx (by decide)
    | true => exact of_decide_eq_true hd
  else
    omega

theorem bkey_eq (hBN : BlockNormal M) (w : Fin 35) (hw : 15 ≤ w.val) (b : Nat) (hb : b < 3)
    (P : List Nat) (hP : patOK P = true)
    (hge : ∀ i, i < 4 → P.getD i 0 ≤ M.B w (colF (3 + 4 * b + i))) : bkey M w b = bkP P := by
  have hrow := rowBlock M hBN (j := w) (by omega) (b := ⟨b, by omega⟩) hb
    (colF (3 + 4 * b)) (colF (4 + 4 * b)) (colF (5 + 4 * b)) (colF (6 + 4 * b))
    (colF_val _ (by omega)) (colF_val _ (by omega)) (colF_val _ (by omega)) (colF_val _ (by omega))
  have hbp : bpos w = 3 := by
    unfold bpos; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [hbp, if_neg (by decide)] at hrow
  have g0 := hge 0 (by decide)
  have g1 := hge 1 (by decide)
  have g2 := hge 2 (by decide)
  have g3 := hge 3 (by decide)
  rw [show 3 + 4 * b + 0 = 3 + 4 * b by omega] at g0
  rw [show 3 + 4 * b + 1 = 4 + 4 * b by omega] at g1
  rw [show 3 + 4 * b + 2 = 5 + 4 * b by omega] at g2
  rw [show 3 + 4 * b + 3 = 6 + 4 * b by omega] at g3
  have hs : P.getD 0 0 + P.getD 1 0 + P.getD 2 0 + P.getD 3 0 = 2 := by
    unfold patOK at hP
    rw [Bool.and_eq_true] at hP
    exact beq_iff_eq.mp hP.1
  unfold bkey bkP
  omega

theorem pat_of_mem {P : List Nat} (h : P ∈ pats) : patOK P = true :=
  List.all_eq_true.mp pats_ok P h

theorem lt2_spec {P Q : List Nat} (h : Q ∈ lt2 P) : Q ∈ pats ∧ bkP Q < bkP P := by
  unfold lt2 at h
  have := List.mem_filter.mp h
  exact ⟨this.1, of_decide_eq_true this.2⟩

theorem wClauses_true (hBN : BlockNormal M)
    (hsort : ∀ w w' : Fin 35, 15 ≤ w.val → w.val ≤ w'.val → wkey M w ≤ wkey M w') :
    evalCNF (Cnf.fullAssign M l) wClauses = true := by
  unfold wClauses
  rw [evalCNF_flatMap, List.all_eq_true]
  intro d hd
  have hd19 : d < 19 := List.mem_range.mp hd
  have hw : (colF (15 + d)).val = 15 + d := colF_val _ (by omega)
  have hw' : (colF (16 + d)).val = 16 + d := colF_val _ (by omega)
  have hk := hsort (colF (15 + d)) (colF (16 + d)) (by omega) (by omega)
  unfold wkey at hk
  have hval : ∀ (w : Fin 35) (b : Nat) (P : List Nat), 15 ≤ w.val → b < 3 → P ∈ pats →
      (∀ x ∈ patLits w b P, evalLit (Cnf.fullAssign M l) x = false) → bkey M w b = bkP P :=
    fun w b P hw15 hb hP hf =>
      bkey_eq M hBN w hw15 b hb P (pat_of_mem hP) (patLit_false M l w hw15 b hb P (pat_of_mem hP) hf)
  have l00 := bkey_le M (colF (15 + d)) 0
  have l01 := bkey_le M (colF (15 + d)) 1
  have l02 := bkey_le M (colF (15 + d)) 2
  have l10 := bkey_le M (colF (16 + d)) 0
  have l11 := bkey_le M (colF (16 + d)) 1
  have l12 := bkey_le M (colF (16 + d)) 2
  rw [evalCNF_append, evalCNF_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold cl0
    rw [evalCNF_flatMap, List.all_eq_true]
    intro P hP
    rw [evalCNF_map, List.all_eq_true]
    intro Q hQ
    obtain ⟨hQp, hlt⟩ := lt2_spec hQ
    apply evalClause_of
    intro hf
    have e1 := hval _ 0 P (by omega) (by decide) hP
      (fun x hx => hf x (List.mem_append_left _ hx))
    have e2 := hval _ 0 Q (by omega) (by decide) hQp
      (fun x hx => hf x (List.mem_append_right _ hx))
    omega
  · unfold cl1
    rw [evalCNF_flatMap, List.all_eq_true]
    intro R hR
    rw [evalCNF_flatMap, List.all_eq_true]
    intro P hP
    rw [evalCNF_map, List.all_eq_true]
    intro Q hQ
    obtain ⟨hQp, hlt⟩ := lt2_spec hQ
    apply evalClause_of
    intro hf
    have f1 : ∀ x ∈ patLits (colF (15 + d)) 0 R ++ patLits (colF (16 + d)) 0 R,
        evalLit (Cnf.fullAssign M l) x = false := fun x hx => hf x (List.mem_append_left _ hx)
    have f2 : ∀ x ∈ patLits (colF (15 + d)) 1 P ++ patLits (colF (16 + d)) 1 Q,
        evalLit (Cnf.fullAssign M l) x = false := fun x hx => hf x (List.mem_append_right _ hx)
    have e0 := hval _ 0 R (by omega) (by decide) hR (fun x hx => f1 x (List.mem_append_left _ hx))
    have e0' := hval _ 0 R (by omega) (by decide) hR (fun x hx => f1 x (List.mem_append_right _ hx))
    have e1 := hval _ 1 P (by omega) (by decide) hP (fun x hx => f2 x (List.mem_append_left _ hx))
    have e2 := hval _ 1 Q (by omega) (by decide) hQp (fun x hx => f2 x (List.mem_append_right _ hx))
    omega
  · unfold cl2
    rw [evalCNF_flatMap, List.all_eq_true]
    intro R hR
    rw [evalCNF_flatMap, List.all_eq_true]
    intro S hS
    rw [evalCNF_flatMap, List.all_eq_true]
    intro P hP
    rw [evalCNF_map, List.all_eq_true]
    intro Q hQ
    obtain ⟨hQp, hlt⟩ := lt2_spec hQ
    apply evalClause_of
    intro hf
    have f12 : ∀ x ∈ patLits (colF (15 + d)) 0 R ++ patLits (colF (16 + d)) 0 R ++
        (patLits (colF (15 + d)) 1 S ++ patLits (colF (16 + d)) 1 S),
        evalLit (Cnf.fullAssign M l) x = false := fun x hx => hf x (List.mem_append_left _ hx)
    have f3 : ∀ x ∈ patLits (colF (15 + d)) 2 P ++ patLits (colF (16 + d)) 2 Q,
        evalLit (Cnf.fullAssign M l) x = false := fun x hx => hf x (List.mem_append_right _ hx)
    have f1 : ∀ x ∈ patLits (colF (15 + d)) 0 R ++ patLits (colF (16 + d)) 0 R,
        evalLit (Cnf.fullAssign M l) x = false := fun x hx => f12 x (List.mem_append_left _ hx)
    have f2 : ∀ x ∈ patLits (colF (15 + d)) 1 S ++ patLits (colF (16 + d)) 1 S,
        evalLit (Cnf.fullAssign M l) x = false := fun x hx => f12 x (List.mem_append_right _ hx)
    have e0 := hval _ 0 R (by omega) (by decide) hR (fun x hx => f1 x (List.mem_append_left _ hx))
    have e0' := hval _ 0 R (by omega) (by decide) hR (fun x hx => f1 x (List.mem_append_right _ hx))
    have e1 := hval _ 1 S (by omega) (by decide) hS (fun x hx => f2 x (List.mem_append_left _ hx))
    have e1' := hval _ 1 S (by omega) (by decide) hS (fun x hx => f2 x (List.mem_append_right _ hx))
    have e2 := hval _ 2 P (by omega) (by decide) hP (fun x hx => f3 x (List.mem_append_left _ hx))
    have e2' := hval _ 2 Q (by omega) (by decide) hQp (fun x hx => f3 x (List.mem_append_right _ hx))
    omega

end sound

/-! ## The strengthened case CNFs -/

def cnfCaseW (r : Nat) : Nat × CNF :=
  ((Cnf.cnfFixed3 4).1, (Cnf.cnfFixed3 4).2 ++ Cnf.caseUnits r ++ wClauses)

theorem cnfCaseW_sound (M : Z3Fixed3OrbitMatrix) (htr : topologicalTrace35 M.B = 4) (r : Nat)
    (hT : ∀ i j : Fin 35, i.val < 15 → j.val < 15 → M.B i j = Tk r i.val j.val)
    (hBN : BlockNormal M)
    (hsort : ∀ w w' : Fin 35, 15 ≤ w.val → w.val ≤ w'.val → wkey M w ≤ wkey M w') :
    Satisfiable (cnfCaseW r).2 := by
  refine ⟨Cnf.fullAssign M (Cnf.allSpecs 4), ?_⟩
  unfold cnfCaseW
  dsimp only
  rw [evalCNF_append, evalCNF_append, Cnf.cnfFixed3_eval M 4 htr, Cnf.caseUnits_true M _ r hT,
    wClauses_true M _ hBN hsort]
  rfl

theorem no_trace4_of_casesW (h : ∀ r, r ∈ reps → ¬ Satisfiable (cnfCaseW r).2)
    (M : Z3Fixed3OrbitMatrix) (htr : topologicalTrace35 M.B = 4) : False := by
  obtain ⟨M', htr', hBN, hsort, r, hr, hT⟩ := exists_rep_sorted M htr
  exact h r hr (cnfCaseW_sound M' htr' r hT hBN hsort)

end Z3Fixed3OrbitMatrix

/-- Graph level: refuting the 24 W-sorted case CNFs excludes every order-3 automorphism with
    three fixed points. -/
theorem conway_no_z3_fixed3_of_casesW
    (h : ∀ r, r ∈ Z3Fixed3OrbitMatrix.Cases.reps →
      ¬ ConwayCNF.Satisfiable (Z3Fixed3OrbitMatrix.cnfCaseW r).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧
      ∃ (g : Fin 99 → Fin 99),
        (Function.CBijective g) ∧
        (g^[3] = id) ∧
        (∃ (f1 f2 f3 : Fin 99), f1 ≠ f2 ∧ f2 ≠ f3 ∧ f1 ≠ f3 ∧
          g f1 = f1 ∧ g f2 = f2 ∧ g f3 = f3 ∧
          (∀ i, g i = i → i = f1 ∨ i = f2 ∨ i = f3)) ∧
        (∀ i j, A (g i) (g j) = A i j) := by
  rintro ⟨A, hA, g, _hb, h3, ⟨f1, f2, f3, h12, h23, h13, hf1, hf2, hf3, hfix⟩, hiso⟩
  exact Z3Fixed3OrbitMatrix.no_trace4_of_casesW h _
    (Z3Fixed3Mod3.induced_trace_four A hA g h3 hiso f1 f2 f3 h12 h23 h13 hf1 hf2 hf3 hfix)

namespace Z3Fixed3OrbitMatrix

#print axioms tab_check
#print axioms bn_of_table
#print axioms exists_rep_sorted
#print axioms wClauses_true
#print axioms cnfCaseW_sound
#print axioms no_trace4_of_casesW
#print axioms Matrix99.conway_no_z3_fixed3_of_casesW

end Z3Fixed3OrbitMatrix
end Matrix99
