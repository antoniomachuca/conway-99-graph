/-
  Conway/Z2CNF.lean

  CNF encodings of the three normalized hZ2 cases of `Conway/Z2Cases.lean`.

  `cnfZ2 n` (n ∈ {cn2, cn1, cn0}) has
  * primary variables x(y, z) for the unordered pair {y, z} of far vertices (the diagonal
    slot y = z is forced false), and AND variables a(i, k, j) ↔ x(i, k) ∧ x(k, j);
  * exact counts (sequential counters, `eqEncode`):
      Σ_k x(y, k) = 12 (degree),
      Σ_k a(i, k, j) + x(i, j) = K_val i j for orbit-representative pairs i < j (λ, μ),
      Σ_{k ∋ a} x(k, j) = 2 - B_val a j - Σ_c M_val a c · B_val c j (rows N × Δ);
  * clauses x(y, z) → x(flip84 y, flip84 z), units ¬x(y, y), ¬x(y, flip84 y), and the two
    partner units x(cy0, n), x(cy0, flip84 n).

  Only soundness is proved: `cnfZ2_sound` (a flip-invariant Conway residual in case n gives
  a satisfying assignment), hence `noInvolution_of_cnf`: if the three CNFs are
  unsatisfiable, no Conway matrix has an involution with exactly one fixed point.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound]; the
  unsatisfiability of the three CNFs is NOT established here.
-/
import Conway.Z2Cases
import Conway.Z3FpfCNFIneq

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block
namespace Cnf

/-! ## Variable layout -/

def xvar (y z : Fin 84) : Nat :=
  if y.val ≤ z.val then 1 + y.val * 84 + z.val else 1 + z.val * 84 + y.val

def xl (y z : Fin 84) : Lit := (xvar y z : Int)

def andvar (i k j : Fin 84) : Nat := 7057 + i.val * 7056 + j.val * 84 + k.val

def al (i k j : Fin 84) : Lit := (andvar i k j : Int)

def baseVars : Nat := 599761

def fin84 (n : Nat) : Fin 84 := ⟨n % 84, Nat.mod_lt _ (by decide)⟩

theorem fin84_eq (n : Nat) (a : Fin 84) (h : n % 84 = a.val) : fin84 n = a := Fin.ext h

def baseAssign (X : Matrix 84 84) (v : Nat) : Bool :=
  if v < 7057 then X (fin84 ((v - 1) / 84)) (fin84 (v - 1)) == 1
  else (X (fin84 ((v - 7057) / 7056)) (fin84 (v - 7057)) == 1 &&
        X (fin84 (v - 7057)) (fin84 ((v - 7057) / 84)) == 1)

theorem xvar_pos (y z : Fin 84) : 0 < xvar y z := by
  unfold xvar; split <;> omega

theorem xvar_lt (y z : Fin 84) : xvar y z < 7057 := by
  have := y.isLt; have := z.isLt
  unfold xvar; split <;> omega

theorem andvar_ge (i k j : Fin 84) : 7057 ≤ andvar i k j := by
  unfold andvar; omega

theorem andvar_lt (i k j : Fin 84) : andvar i k j < baseVars := by
  have := i.isLt; have := j.isLt; have := k.isLt
  unfold andvar baseVars; omega

section assign
variable {X : Matrix 84 84} (xs : ∀ u v : Fin 84, X u v = X v u)
  (xb : ∀ u v : Fin 84, X u v = 0 ∨ X u v = 1)

include xs in
theorem base_x (y z : Fin 84) : baseAssign X (xvar y z) = (X y z == 1) := by
  unfold baseAssign
  rw [if_pos (xvar_lt y z)]
  have hy := y.isLt
  have hz := z.isLt
  if h : y.val ≤ z.val then
    have hv : xvar y z = 1 + y.val * 84 + z.val := by unfold xvar; rw [if_pos h]
    rw [fin84_eq _ y (by rw [hv]; omega), fin84_eq _ z (by rw [hv]; omega)]
  else
    have hv : xvar y z = 1 + z.val * 84 + y.val := by unfold xvar; rw [if_neg h]
    rw [fin84_eq _ z (by rw [hv]; omega), fin84_eq _ y (by rw [hv]; omega), xs z y]

theorem base_and (i k j : Fin 84) :
    baseAssign X (andvar i k j) = (X i k == 1 && X k j == 1) := by
  unfold baseAssign
  rw [if_neg (Nat.not_lt.mpr (andvar_ge i k j))]
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have ht : andvar i k j - 7057 = i.val * 7056 + j.val * 84 + k.val := by unfold andvar; omega
  rw [fin84_eq _ i (by rw [ht]; omega), fin84_eq _ k (by rw [ht]; omega),
    fin84_eq _ j (by rw [ht]; omega)]

include xs in
theorem ev_x (y z : Fin 84) : evalLit (baseAssign X) (xl y z) = (X y z == 1) := by
  unfold xl; rw [evalLit_pos _ _ (xvar_pos y z), base_x xs]

include xs in
theorem ev_nx (y z : Fin 84) : evalLit (baseAssign X) (-xl y z) = !(X y z == 1) := by
  unfold xl; rw [evalLit_negv _ _ (xvar_pos y z), base_x xs]

theorem ev_a (i k j : Fin 84) :
    evalLit (baseAssign X) (al i k j) = (X i k == 1 && X k j == 1) := by
  unfold al
  rw [evalLit_pos _ _ (Nat.lt_of_lt_of_le (by decide) (andvar_ge i k j)), base_and]

theorem ev_na (i k j : Fin 84) :
    evalLit (baseAssign X) (-al i k j) = !(X i k == 1 && X k j == 1) := by
  unfold al
  rw [evalLit_negv _ _ (Nat.lt_of_lt_of_le (by decide) (andvar_ge i k j)), base_and]

include xs xb in
theorem lv_x (y z : Fin 84) : litVal (baseAssign X) (xl y z) = X y z := by
  unfold litVal
  rw [ev_x xs]
  rcases xb y z with h | h <;> rw [h] <;> rfl

include xb in
theorem lv_a (i k j : Fin 84) : litVal (baseAssign X) (al i k j) = X i k * X k j := by
  unfold litVal
  rw [ev_a]
  rcases xb i k with h | h <;> rcases xb k j with h' | h' <;> rw [h, h'] <;> rfl

end assign

/-! ## Counting helpers -/

theorem count_map {α : Type} (τ : Nat → Bool) (l : List α) (f : α → Lit) :
    countLits τ (l.map f) = l.foldl (fun acc x => acc + litVal τ (f x)) 0 := by
  unfold countLits; rw [List.foldl_map]

theorem count_single (τ : Nat → Bool) (x : Lit) : countLits τ [x] = litVal τ x := by
  rw [countLits_cons, countLits_nil, Nat.add_zero]

theorem count_filter_map {α : Type} (τ : Nat → Bool) (p : α → Bool) (f : α → Lit) :
    ∀ l : List α, countLits τ ((l.filter p).map f) =
      l.foldl (fun acc x => acc + (if p x = true then litVal τ (f x) else 0)) 0
  | [] => rfl
  | x :: xs => by
    have ih := count_filter_map τ p f xs
    rw [List.filter_cons, foldl_cons]
    cases hp : p x
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Nat.zero_add]
      exact ih
    · rw [if_pos rfl, if_pos rfl, List.map_cons, countLits_cons, ih]

/-! ## The formula -/

/-- (i, j) with i < j is kept when it is lexicographically below its flip84 image. -/
def repOK (i j : Fin 84) : Bool :=
  let a := (flip84 i).val
  let b := (flip84 j).val
  let lo := if a ≤ b then a else b
  let hi := if a ≤ b then b else a
  decide (i.val < lo ∨ (i.val = lo ∧ j.val ≤ hi))

def pairs : List (Fin 84 × Fin 84) :=
  (List.finRange 84).flatMap fun i =>
    ((List.finRange 84).filter fun j => decide (i.val < j.val) && repOK i j).map fun j => (i, j)

def mterm (a : Fin 14) (j : Fin 84) : Nat :=
  (List.finRange 14).foldl (fun acc c => acc + M_val a c * B_val c j) 0

def degSpec (y : Fin 84) : Nat × List Lit := (12, (List.finRange 84).map (xl y))

def kSpec (pr : Fin 84 × Fin 84) : Nat × List Lit :=
  (K_val pr.1 pr.2, (List.finRange 84).map (fun k => al pr.1 k pr.2) ++ [xl pr.1 pr.2])

def nfSpec (a : Fin 14) (j : Fin 84) : Nat × List Lit :=
  (2 - B_val a j - mterm a j,
   ((List.finRange 84).filter fun k => B_val a k == 1).map fun k => xl k j)

theorem degSpec_1 (y : Fin 84) : (degSpec y).1 = 12 := by unfold degSpec; dsimp only
theorem degSpec_2 (y : Fin 84) : (degSpec y).2 = (List.finRange 84).map (xl y) := by
  unfold degSpec; dsimp only
theorem kSpec_1 (pr : Fin 84 × Fin 84) : (kSpec pr).1 = K_val pr.1 pr.2 := by
  unfold kSpec; dsimp only
theorem kSpec_2 (pr : Fin 84 × Fin 84) :
    (kSpec pr).2 = (List.finRange 84).map (fun k => al pr.1 k pr.2) ++ [xl pr.1 pr.2] := by
  unfold kSpec; dsimp only
theorem nfSpec_1 (a : Fin 14) (j : Fin 84) : (nfSpec a j).1 = 2 - B_val a j - mterm a j := by
  unfold nfSpec; dsimp only
theorem nfSpec_2 (a : Fin 14) (j : Fin 84) :
    (nfSpec a j).2 = ((List.finRange 84).filter fun k => B_val a k == 1).map fun k => xl k j := by
  unfold nfSpec; dsimp only

def degSpecs : List (Nat × List Lit) := (List.finRange 84).map degSpec

def kSpecs : List (Nat × List Lit) := pairs.map kSpec

def nfSpecs : List (Nat × List Lit) :=
  (List.finRange 14).flatMap fun a => (List.finRange 84).map (nfSpec a)

def specs : List (Nat × List Lit) := degSpecs ++ kSpecs ++ nfSpecs

def andClauses : CNF :=
  pairs.flatMap fun pr => (List.finRange 84).flatMap fun k =>
    [[-al pr.1 k pr.2, xl pr.1 k], [-al pr.1 k pr.2, xl k pr.2],
     [al pr.1 k pr.2, -xl pr.1 k, -xl k pr.2]]

def flipClauses : CNF :=
  (List.finRange 84).flatMap fun y =>
    ((List.finRange 84).filter fun z => decide (y.val < z.val)).map fun z =>
      [-xl y z, xl (flip84 y) (flip84 z)]

def unitClauses (n : Fin 84) : CNF :=
  ((List.finRange 84).map fun y => [-xl y y]) ++
  ((List.finRange 84).map fun y => [-xl y (flip84 y)]) ++
  [[xl cy0 n], [xl cy0 (flip84 n)]]

def cnfZ2 (n : Fin 84) : Nat × CNF :=
  (baseVars - 1 + specAux specs,
   andClauses ++ flipClauses ++ unitClauses n ++
     (allocSpecs specs baseVars).flatMap fun sp => eqEncode sp.base sp.lits sp.b)

/-! ## Literal facts for the counter blocks -/

theorem xl_natAbs (y z : Fin 84) : (xl y z).natAbs < baseVars := by
  unfold xl; rw [Int.natAbs_natCast]
  exact Nat.lt_of_lt_of_le (xvar_lt y z) (by unfold baseVars; omega)

theorem al_natAbs (i k j : Fin 84) : (al i k j).natAbs < baseVars := by
  unfold al; rw [Int.natAbs_natCast]; exact andvar_lt i k j

theorem xl_ne (y z : Fin 84) : xl y z ≠ 0 := fun h => by
  have h' : Int.ofNat (xvar y z) = Int.ofNat 0 := h
  have := Int.ofNat.inj h'
  have := xvar_pos y z
  omega

theorem al_ne (i k j : Fin 84) : al i k j ≠ 0 := fun h => by
  have h' : Int.ofNat (andvar i k j) = Int.ofNat 0 := h
  have := Int.ofNat.inj h'
  have := andvar_ge i k j
  omega

theorem spec_lits (pr : Nat × List Lit) (hm : pr ∈ specs) (x : Lit) (hx : x ∈ pr.2) :
    x.natAbs < baseVars ∧ x ≠ 0 := by
  unfold specs at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · unfold degSpecs at hm
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hm
      rw [degSpec_2] at hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨xl_natAbs _ _, xl_ne _ _⟩
    · unfold kSpecs at hm
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
      rw [kSpec_2] at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
        exact ⟨al_natAbs _ _ _, al_ne _ _ _⟩
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨xl_natAbs _ _, xl_ne _ _⟩
  · unfold nfSpecs at hm
    obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    rw [nfSpec_2] at hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨xl_natAbs _ _, xl_ne _ _⟩

/-! ## Soundness -/

theorem B_bin (a : Fin 14) (k : Fin 84) : B_val a k = 0 ∨ B_val a k = 1 := by
  have := B_le_one a k
  if h : B_val a k = 0 then exact Or.inl h else exact Or.inr (by omega)

theorem spec_counts {X : Matrix 84 84} (hX : ConwayAdj (block_A X))
    (pr : Nat × List Lit) (hm : pr ∈ specs) : countLits (baseAssign X) pr.2 = pr.1 := by
  obtain ⟨_, xs, xb, hrow, hK, hNF⟩ := (second_subconstituent_reduction X).mp hX
  unfold specs at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · unfold degSpecs at hm
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hm
      rw [degSpec_1, degSpec_2, count_map,
        foldl_congr _ (fun w => X y w) _ (fun w _ => lv_x xs xb y w)]
      exact hrow y
    · unfold kSpecs at hm
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
      rw [kSpec_1, kSpec_2, countLits_append, count_map, count_single, lv_x xs xb,
        foldl_congr _ (fun k => X p.1 k * X k p.2) _ (fun k _ => lv_a xb p.1 k p.2)]
      exact hK p.1 p.2
  · unfold nfSpecs at hm
    obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    rw [nfSpec_1, nfSpec_2, count_filter_map]
    have hpt : ∀ k ∈ List.finRange 84,
        (if (B_val a k == 1) = true then litVal (baseAssign X) (xl k j) else 0) =
          B_val a k * X k j := by
      intro k _
      rw [lv_x xs xb]
      rcases B_bin a k with h | h
      · rw [h, if_neg (by decide), Nat.zero_mul]
      · rw [h, if_pos (by decide), Nat.one_mul]
    rw [foldl_congr _ (fun k => B_val a k * X k j) _ hpt]
    have e := hNF a j
    unfold mterm
    omega

/-- The primary literals keep their values under the counter extension. -/
theorem ext_x {X : Matrix 84 84} (hX : ConwayAdj (block_A X)) (y z : Fin 84) :
    evalLit (extAll (baseAssign X) (allocSpecs specs baseVars)) (xl y z) = (X y z == 1) := by
  obtain ⟨_, xs, _, _, _, _⟩ := (second_subconstituent_reduction X).mp hX
  rw [evalLit_agree _ _ _ (extAll_low _ specs baseVars _ (xl_natAbs y z)), ev_x xs]

theorem cnfZ2_eval (n : Fin 84) (X : Matrix 84 84) (hC : FlipConway X)
    (hP : PartnerAt X n) :
    evalCNF (extAll (baseAssign X) (allocSpecs specs baseVars)) (cnfZ2 n).2 = true := by
  obtain ⟨hX, hinv⟩ := hC
  obtain ⟨xd, xs, xb, _, _, _⟩ := (second_subconstituent_reduction X).mp hX
  have hsf := X_self_flip hX hinv
  let τ := extAll (baseAssign X) (allocSpecs specs baseVars)
  have hag : ∀ l : Lit, l.natAbs < baseVars → evalLit τ l = evalLit (baseAssign X) l :=
    fun l hl => evalLit_agree _ _ _ (extAll_low _ specs baseVars _ hl)
  have hx : ∀ y z, evalLit τ (xl y z) = (X y z == 1) := fun y z => by
    rw [hag _ (xl_natAbs y z), ev_x xs]
  have hnx : ∀ y z, evalLit τ (-xl y z) = !(X y z == 1) := fun y z => by
    rw [hag _ (by rw [Int.natAbs_neg]; exact xl_natAbs y z), ev_nx xs]
  have ha : ∀ i k j, evalLit τ (al i k j) = (X i k == 1 && X k j == 1) := fun i k j => by
    rw [hag _ (al_natAbs i k j), ev_a]
  have hna : ∀ i k j, evalLit τ (-al i k j) = !(X i k == 1 && X k j == 1) := fun i k j => by
    rw [hag _ (by rw [Int.natAbs_neg]; exact al_natAbs i k j), ev_na]
  unfold cnfZ2
  dsimp only
  rw [evalCNF_append, evalCNF_append, evalCNF_append]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · unfold andClauses
    rw [evalCNF_flatMap, List.all_eq_true]
    intro pr _
    rw [evalCNF_flatMap, List.all_eq_true]
    intro k _
    show evalCNF τ [[-al pr.1 k pr.2, xl pr.1 k], [-al pr.1 k pr.2, xl k pr.2],
      [al pr.1 k pr.2, -xl pr.1 k, -xl k pr.2]] = true
    unfold evalCNF
    rw [List.all_cons, List.all_cons, List.all_cons, List.all_nil, evalClause_pair,
      evalClause_pair, evalClause_triple, hna, ha, hx, hx, hnx, hnx]
    rcases xb pr.1 k with h | h <;> rcases xb k pr.2 with h' | h' <;> rw [h, h'] <;> rfl
  · unfold flipClauses
    rw [evalCNF_flatMap, List.all_eq_true]
    intro y _
    rw [evalCNF_map, List.all_eq_true]
    intro z _
    rw [evalClause_pair, hnx, hx, hinv]
    rcases xb y z with h | h <;> rw [h] <;> rfl
  · unfold unitClauses
    rw [evalCNF_append, evalCNF_append, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [evalCNF_map, List.all_eq_true]
      intro y _
      rw [evalClause_single, hnx, xd y]; rfl
    · rw [evalCNF_map, List.all_eq_true]
      intro y _
      rw [evalClause_single, hnx, hsf y]; rfl
    · unfold evalCNF
      rw [List.all_cons, List.all_cons, List.all_nil, evalClause_single, evalClause_single,
        hx, hx, hP.1, hP.2]; rfl
  · exact allocBlock_true (baseAssign X) specs baseVars
      (fun pr hm x hx => (spec_lits pr hm x hx).1) (by unfold baseVars; omega)
      (fun pr hm x hx => (spec_lits pr hm x hx).2) (fun pr hm => spec_counts hX pr hm)

theorem cnfZ2_sound (n : Fin 84) (X : Matrix 84 84) (hC : FlipConway X)
    (hP : PartnerAt X n) : Satisfiable (cnfZ2 n).2 :=
  ⟨_, cnfZ2_eval n X hC hP⟩

end Cnf

/-- hZ2 from the three CNF refutations. -/
theorem noInvolution_of_cnf
    (h2 : ¬ Satisfiable (Cnf.cnfZ2 cn2).2) (h1 : ¬ Satisfiable (Cnf.cnfZ2 cn1).2)
    (h0 : ¬ Satisfiable (Cnf.cnfZ2 cn0).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_iff_three_cases.mpr
    ⟨fun ⟨X, hC, hP⟩ => h2 (Cnf.cnfZ2_sound cn2 X hC hP),
     fun ⟨X, hC, hP⟩ => h1 (Cnf.cnfZ2_sound cn1 X hC hP),
     fun ⟨X, hC, hP⟩ => h0 (Cnf.cnfZ2_sound cn0 X hC hP)⟩

#print axioms Cnf.spec_counts
#print axioms Cnf.cnfZ2_sound
#print axioms noInvolution_of_cnf

end Z2Block
end Matrix99
