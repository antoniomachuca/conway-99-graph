/-
  ConwayLattice/FC99Bridge.lean

  Bridge between `Matrix99.ConwayAdj` (Conway/Matrix.lean) and the statement of Conway's
  99-graph problem in google-deepmind/formal-conjectures,
  FormalConjectures/Wikipedia/Conway99Graph.lean (commit
  d8d031d4998c78575159ccab9a7a9e95ce043883, 2026-11-19):

    theorem conway99Graph : ∃ G : SimpleGraph (Fin 99),
        G.LocallyLinear ∧ NonEdgesAreDiagonals G

  That repository is not a dependency; `NonEdgesAreDiagonals` is copied verbatim (with the
  section variables `[Fintype V] [DecidableEq V]` that its `variable` line puts in scope).

  `conwayAdj_iff_fc99 : (∃ A, ConwayAdj A) ↔ FC99Statement`.

  The formal-conjectures statement does not fix the degree.  With S = A², the hypotheses give
  S = 2J − A + diag(d − 2).  Since A·S = S·A is symmetric, 2 d_u + A_uv d_v = 2 d_v + A_uv d_u,
  so (2 − A_uv)(d_u − d_v) = 0 and the graph is regular (`degree_eq`).  Row sums of S·J then
  give d² = 196, so d = 14 (`degree_eq_14`).
-/
import Conway.Matrix
import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

namespace ConwayLattice.FC99

open SimpleGraph Finset

/-- Verbatim copy of `Conway99Graph.NonEdgesAreDiagonals` (formal-conjectures). -/
def NonEdgesAreDiagonals {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  Pairwise fun i j => ¬ G.Adj i j → (G.neighborSet i ∩ G.neighborSet j).ncard = 2

/-- The proposition of `Conway99Graph.conway99Graph` (formal-conjectures). -/
def FC99Statement : Prop :=
  ∃ G : SimpleGraph (Fin 99), G.LocallyLinear ∧ NonEdgesAreDiagonals G

section General

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of common neighbours of `i` and `j`. -/
abbrev cn (i j : V) : ℕ := (G.neighborFinset i ∩ G.neighborFinset j).card

lemma mem_common {i j z : V} :
    z ∈ G.neighborFinset i ∩ G.neighborFinset j ↔ G.Adj i z ∧ G.Adj j z := by
  simp [mem_neighborFinset]

lemma ncard_common (i j : V) : (G.neighborSet i ∩ G.neighborSet j).ncard = cn G i j := by
  have : G.neighborSet i ∩ G.neighborSet j = ↑(G.neighborFinset i ∩ G.neighborFinset j) := by
    ext z; simp
  rw [this, Set.ncard_coe_finset]

lemma nonEdges_iff :
    NonEdgesAreDiagonals G ↔ ∀ i j, i ≠ j → ¬ G.Adj i j → cn G i j = 2 := by
  constructor
  · intro h i j hij hn
    rw [← ncard_common]
    exact h hij hn
  · intro h i j hij hn
    rw [ncard_common]
    exact h i j hij hn

omit [Fintype V] in
lemma card_triple_le (a b c : V) : (insert a (insert b ({c} : Finset V))).card ≤ 3 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))

omit [Fintype V] in
lemma card_pair_le (a b : V) : (insert a (insert b (∅ : Finset V))).card ≤ 2 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))

/-- A triangle through the distinct vertices `a`, `b` lies in `{a, b} ∪ (N a ∩ N b)`. -/
lemma triple_sub {s : Finset V} (hs : G.IsNClique 3 s) {a b : V} (ha : a ∈ s) (hb : b ∈ s)
    (_hab : a ≠ b) : s ⊆ insert a (insert b (G.neighborFinset a ∩ G.neighborFinset b)) := by
  intro x hx
  by_cases hxa : x = a
  · simp [hxa]
  by_cases hxb : x = b
  · simp [hxb]
  have h1 : G.Adj a x := hs.isClique (mem_coe.2 ha) (mem_coe.2 hx) (Ne.symm hxa)
  have h2 : G.Adj b x := hs.isClique (mem_coe.2 hb) (mem_coe.2 hx) (Ne.symm hxb)
  simp [mem_neighborFinset, h1, h2]

/-- Locally linear (each edge in exactly one triangle) iff λ = 1. -/
lemma locallyLinear_iff : G.LocallyLinear ↔ ∀ i j, G.Adj i j → cn G i j = 1 := by
  unfold SimpleGraph.LocallyLinear SimpleGraph.EdgeDisjointTriangles
  constructor
  · rintro ⟨hE, hT⟩ i j hij
    obtain ⟨s, hs, his, hjs⟩ := hT hij
    apply le_antisymm
    · rw [card_le_one]
      intro z1 hz1 z2 hz2
      by_contra hne
      rw [mem_common] at hz1 hz2
      have c1 : G.IsNClique 3 {i, j, z1} := is3Clique_triple_iff.2 ⟨hij, hz1.1, hz1.2⟩
      have c2 : G.IsNClique 3 {i, j, z2} := is3Clique_triple_iff.2 ⟨hij, hz2.1, hz2.2⟩
      have hne' : ({i, j, z1} : Finset V) ≠ {i, j, z2} := by
        intro heq
        have hz : z1 ∈ ({i, j, z2} : Finset V) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with h | h | h
        · subst h; exact G.irrefl hz1.1
        · subst h; exact G.irrefl hz1.2
        · exact hne h
      have hsub := hE (mem_cliqueSet_iff.2 c1) (mem_cliqueSet_iff.2 c2) hne'
      exact G.ne_of_adj hij (hsub (by simp) (by simp))
    · rw [Nat.one_le_iff_ne_zero]
      intro h0
      have hsub := triple_sub G hs his hjs (G.ne_of_adj hij)
      rw [card_eq_zero.1 h0] at hsub
      have h3 := card_le_card hsub
      rw [hs.card_eq] at h3
      have h2 := card_pair_le i j
      omega
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs t ht hst a ha b hb
      rw [mem_cliqueSet_iff] at hs ht
      by_contra hab
      simp only [Set.mem_inter_iff, mem_coe] at ha hb
      have hadj : G.Adj a b := hs.isClique (mem_coe.2 ha.1) (mem_coe.2 hb.1) hab
      obtain ⟨c, hc⟩ := card_eq_one.1 (h a b hadj)
      have key : ∀ u : Finset V, G.IsNClique 3 u → a ∈ u → b ∈ u → u = {a, b, c} := by
        intro u hu hau hbu
        have hsub := triple_sub G hu hau hbu hab
        rw [hc] at hsub
        apply eq_of_subset_of_card_le hsub
        rw [hu.card_eq]
        exact card_triple_le a b c
      exact hst ((key s hs ha.1 hb.1).trans (key t ht ha.2 hb.2).symm)
    · intro x y hxy
      obtain ⟨c, hc⟩ := card_eq_one.1 (h x y hxy)
      have hcm : c ∈ G.neighborFinset x ∩ G.neighborFinset y := by rw [hc]; simp
      rw [mem_common] at hcm
      exact ⟨{x, y, c}, is3Clique_triple_iff.2 ⟨hxy, hcm.1, hcm.2⟩, by simp, by simp⟩

end General

/-! ### `Matrix99` arithmetic -/

lemma foldl_add (f : Fin 99 → ℕ) (l : List (Fin 99)) (a : ℕ) :
    l.foldl (fun acc k => acc + f k) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

lemma mul_apply_sum (A B : Matrix99 ℕ) (i j : Fin 99) :
    Matrix99.mul A B i j = ∑ k, A i k * B k j := by
  unfold Matrix99.mul
  rw [foldl_add, Fin.sum_univ_def]
  simp

lemma target_diag (i : Fin 99) : Matrix99.targetRHS i i = 14 := by
  simp [Matrix99.targetRHS, Matrix99.add, Matrix99.smul, Matrix99.eye, Matrix99.allOnes]

lemma target_off {i j : Fin 99} (h : i ≠ j) : Matrix99.targetRHS i j = 2 := by
  simp [Matrix99.targetRHS, Matrix99.add, Matrix99.smul, Matrix99.eye, Matrix99.allOnes,
    Fin.val_inj, h]

section Graph99

variable (G : SimpleGraph (Fin 99)) [DecidableRel G.Adj]

/-- The 0/1 adjacency matrix of `G` as a `Matrix99 ℕ`. -/
def adjM : Matrix99 ℕ := fun i j => if G.Adj i j then 1 else 0

lemma mul_adjM (i j : Fin 99) : Matrix99.mul (adjM G) (adjM G) i j = cn G i j := by
  rw [mul_apply_sum]
  have : G.neighborFinset i ∩ G.neighborFinset j =
      univ.filter (fun k => G.Adj i k ∧ G.Adj k j) := by
    ext k
    simp only [mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and]
    exact and_congr_right (fun _ => G.adj_comm j k)
  rw [cn, this, card_filter]
  refine sum_congr rfl (fun k _ => ?_)
  simp only [adjM]
  split_ifs <;> simp_all

lemma S_apply (i j : Fin 99) :
    (G.adjMatrix ℤ * G.adjMatrix ℤ) i j = (cn G i j : ℤ) := by
  rw [← mul_adjM, mul_apply_sum, Matrix.mul_apply]
  simp only [Nat.cast_sum, Nat.cast_mul]
  refine sum_congr rfl (fun k _ => ?_)
  simp only [adjMatrix_apply, adjM]
  split_ifs <;> simp

lemma mul_const (c : ℤ) (a b : Fin 99) :
    (G.adjMatrix ℤ * (Matrix.of (fun (_ _ : Fin 99) => c))) a b = G.degree a * c := by
  rw [adjMatrix_mul_apply]
  simp [sum_const, card_neighborFinset_eq_degree]

variable (hL : ∀ i j, G.Adj i j → cn G i j = 1)
  (hN : ∀ i j, i ≠ j → ¬ G.Adj i j → cn G i j = 2)
include hL hN

/-- A² = 2J − A + diag(d − 2). -/
lemma S_eq :
    G.adjMatrix ℤ * G.adjMatrix ℤ =
      Matrix.of (fun (_ _ : Fin 99) => (2 : ℤ)) - G.adjMatrix ℤ +
        Matrix.diagonal (fun i => (G.degree i : ℤ) - 2) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [S_apply]
    simp [cn, card_neighborFinset_eq_degree]
  · rw [S_apply]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.diagonal_apply_ne _ hij, adjMatrix_apply, add_zero]
    by_cases ha : G.Adj i j
    · simp [ha, hL i j ha]
    · simp [ha, hN i j hij ha]

lemma A_S_apply (a b : Fin 99) :
    (G.adjMatrix ℤ * (G.adjMatrix ℤ * G.adjMatrix ℤ)) a b =
      2 * (G.degree a : ℤ) - (G.adjMatrix ℤ * G.adjMatrix ℤ) a b +
        G.adjMatrix ℤ a b * ((G.degree b : ℤ) - 2) := by
  conv_lhs => rw [S_eq G hL hN]
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal,
    mul_const, mul_comm]

/-- λ = 1 and μ = 2 force regularity. -/
lemma degree_eq (u v : Fin 99) : G.degree u = G.degree v := by
  have hsymm : Matrix.transpose (G.adjMatrix ℤ * (G.adjMatrix ℤ * G.adjMatrix ℤ)) =
      G.adjMatrix ℤ * (G.adjMatrix ℤ * G.adjMatrix ℤ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_adjMatrix, Matrix.mul_assoc]
  have h1 := congrFun (congrFun hsymm v) u
  rw [Matrix.transpose_apply, A_S_apply G hL hN, A_S_apply G hL hN] at h1
  have hS : (G.adjMatrix ℤ * G.adjMatrix ℤ) u v = (G.adjMatrix ℤ * G.adjMatrix ℤ) v u := by
    rw [S_apply, S_apply, cn, cn, inter_comm]
  have hA : G.adjMatrix ℤ v u = G.adjMatrix ℤ u v := by
    by_cases h : G.Adj u v
    · simp [adjMatrix_apply, h, h.symm]
    · have h' : ¬ G.Adj v u := fun h' => h h'.symm
      simp [adjMatrix_apply, h, h']
  rw [hS, hA] at h1
  by_cases ha : G.Adj u v
  · simp only [adjMatrix_apply, ha, ↓reduceIte] at h1
    omega
  · simp only [adjMatrix_apply, ha, ↓reduceIte] at h1
    omega

/-- The common degree is 14. -/
lemma degree_eq_14 (u : Fin 99) : G.degree u = 14 := by
  have hrow : ∑ w, G.adjMatrix ℤ u w = G.degree u := by
    have := mul_const G 1 u 0
    rw [Matrix.mul_apply] at this
    simpa using this
  have e1 : (G.adjMatrix ℤ * G.adjMatrix ℤ * Matrix.of (fun (_ _ : Fin 99) => (1 : ℤ))) u 0 =
      (G.degree u : ℤ) * G.degree u := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have : ∀ w, G.adjMatrix ℤ u w * (G.adjMatrix ℤ * Matrix.of (fun (_ _ : Fin 99) => (1 : ℤ))) w 0 =
        G.adjMatrix ℤ u w * G.degree u := by
      intro w
      rw [mul_const, degree_eq G hL hN w u, mul_one]
    rw [sum_congr rfl (fun w _ => this w), ← sum_mul, hrow]
  have e2 : (G.adjMatrix ℤ * G.adjMatrix ℤ * Matrix.of (fun (_ _ : Fin 99) => (1 : ℤ))) u 0 = 196 := by
    rw [S_eq G hL hN, Matrix.add_mul, Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply,
      mul_const, Matrix.diagonal_mul]
    simp [Matrix.mul_apply, sum_const, card_univ, Fintype.card_fin]
  have h : (G.degree u : ℤ) * G.degree u = 196 := e1.symm.trans e2
  have h' : ((G.degree u : ℤ) - 14) * ((G.degree u : ℤ) + 14) = 0 := by
    calc ((G.degree u : ℤ) - 14) * ((G.degree u : ℤ) + 14)
        = (G.degree u : ℤ) * G.degree u - 196 := by ring
      _ = 0 := by rw [h]; ring
  rcases mul_eq_zero.1 h' with h0 | h0 <;> omega

end Graph99

/-- `ConwayAdj` and the formal-conjectures statement are equivalent. -/
theorem conwayAdj_iff_fc99 : (∃ A : Matrix99 ℕ, Matrix99.ConwayAdj A) ↔ FC99Statement := by
  constructor
  · rintro ⟨A, hdiag, hsym, hbin, hsrg⟩
    let G : SimpleGraph (Fin 99) :=
      { Adj := fun i j => A i j = 1
        symm := ⟨fun i j (h : A i j = 1) => (hsym j i).trans h⟩
        loopless := ⟨fun i (h : A i i = 1) => absurd ((hdiag i).symm.trans h) Nat.zero_ne_one⟩ }
    let _ : DecidableRel G.Adj := fun i j => instDecidableEqNat (A i j) 1
    have hA : adjM G = A := by
      funext i j
      simp only [adjM]
      split_ifs with hh
      · exact Eq.symm (hh : A i j = 1)
      · rcases hbin i j with h | h
        · exact h.symm
        · exact absurd h hh
    have e : ∀ i j, Matrix99.mul A A i j = cn G i j := by
      intro i j; rw [← hA]; exact mul_adjM G i j
    refine ⟨G, (locallyLinear_iff G).2 ?_, (nonEdges_iff G).2 ?_⟩
    · intro i j h
      have := hsrg i j
      rw [e, target_off (G.ne_of_adj h), (h : A i j = 1)] at this
      omega
    · intro i j hij h
      have h0 : A i j = 0 := by
        rcases hbin i j with h' | h'
        · exact h'
        · exact absurd h' h
      have := hsrg i j
      rw [e, target_off hij, h0] at this
      omega
  · rintro ⟨G, hLL, hND⟩
    classical
    have hL := (locallyLinear_iff G).1 hLL
    have hN := (nonEdges_iff G).1 hND
    refine ⟨adjM G, ?_, ?_, ?_, ?_⟩
    · intro i; simp [adjM]
    · intro i j
      by_cases h : G.Adj i j
      · simp [adjM, h, h.symm]
      · have h' : ¬ G.Adj j i := fun h' => h h'.symm
        simp [adjM, h, h']
    · intro i j; simp only [adjM]; split_ifs <;> simp
    · intro i j
      rw [mul_adjM]
      by_cases hij : i = j
      · subst hij
        rw [target_diag]
        simp only [adjM, G.loopless.irrefl, ↓reduceIte, add_zero, cn, inter_self,
          card_neighborFinset_eq_degree, degree_eq_14 G hL hN i]
      · rw [target_off hij]
        by_cases ha : G.Adj i j
        · simp [adjM, ha, hL i j ha]
        · simp [adjM, ha, hN i j hij ha]

/-- Nonexistence form: no Conway adjacency matrix iff the formal-conjectures statement fails. -/
theorem not_conwayAdj_iff_not_fc99 :
    (¬ ∃ A : Matrix99 ℕ, Matrix99.ConwayAdj A) ↔ ¬ FC99Statement :=
  not_congr conwayAdj_iff_fc99

#print axioms conwayAdj_iff_fc99
#print axioms not_conwayAdj_iff_not_fc99

end ConwayLattice.FC99
