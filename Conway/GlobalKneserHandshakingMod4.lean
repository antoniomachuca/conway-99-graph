namespace Conway99.GlobalHandshaking

def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0     => 0
  | m + 1 => sumRange m f + f m

def vertexDegree (n : Nat) (A : Nat → Nat → Nat) (i : Nat) : Nat :=
  sumRange n (A i)

def totalDegreeSum (n : Nat) (A : Nat → Nat → Nat) : Nat :=
  sumRange n (vertexDegree n A)

def upperTriangleSum (n : Nat) (A : Nat → Nat → Nat) : Nat :=
  match n with
  | 0     => 0
  | m + 1 => upperTriangleSum m A + sumRange m (fun i => A i m)

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    omega

theorem sumRange_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    have h_m := h m (by omega)
    have ih' := ih (fun i hi => h i (by omega))
    omega

theorem symm_graph_handshaking (n : Nat) (A : Nat → Nat → Nat)
    (h_symm : ∀ i j, A i j = A j i)
    (h_diag : ∀ i, A i i = 0) :
    totalDegreeSum n A = 2 * upperTriangleSum n A := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold totalDegreeSum at ih
    unfold totalDegreeSum upperTriangleSum
    simp only [sumRange]
    have h_deg_m : vertexDegree (m + 1) A m = sumRange m (A m) := by
      unfold vertexDegree
      simp only [sumRange]
      have := h_diag m
      omega
    have h_split : sumRange m (vertexDegree (m + 1) A) =
        sumRange m (vertexDegree m A) + sumRange m (fun i => A i m) := by
      have h_eq : ∀ i, i < m → vertexDegree (m + 1) A i = vertexDegree m A i + A i m := by
        intro i hi
        unfold vertexDegree
        simp only [sumRange]
      have h1 := sumRange_congr m (vertexDegree (m + 1) A) (fun i => vertexDegree m A i + A i m) h_eq
      have h2 := sumRange_add m (vertexDegree m A) (fun i => A i m)
      omega
    have h_symm_sum : sumRange m (A m) = sumRange m (fun i => A i m) := by
      apply sumRange_congr
      intro i hi
      exact h_symm m i
    omega

theorem sumRange_mixed_weight (n : Nat) (B U K : Nat → Nat)
    (h_decomp : ∀ i, B i = 2 * U i + K i) :
    sumRange n B = 2 * sumRange n U + sumRange n K := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    have hm := h_decomp m
    omega

theorem mixed_weight_odd_subgraph_parity_obstruction
    (B_odd : Nat → Nat)
    (h_odd_defect : (sumRange 21 B_odd) % 2 = 1) :
    ¬ ∃ (U_odd : Nat → Nat) (Q_odd : Nat → Nat → Nat),
        (∀ q p, Q_odd q p = Q_odd p q) ∧
        (∀ q, Q_odd q q = 0) ∧
        (∀ q, B_odd q = 2 * U_odd q + vertexDegree 21 Q_odd q) := by
  rintro ⟨U_odd, Q_odd, h_symm, h_diag, h_decomp⟩
  have h_sum := sumRange_mixed_weight 21 B_odd U_odd (vertexDegree 21 Q_odd) h_decomp
  have h_hand := symm_graph_handshaking 21 Q_odd h_symm h_diag
  unfold totalDegreeSum at h_hand
  omega

theorem sumRange_double_weight (n : Nat) (B deg : Nat → Nat)
    (h_double : ∀ i, B i = 2 * deg i) :
    sumRange n B = 2 * sumRange n deg := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    have hm := h_double m
    omega

theorem global_kneser_handshaking_mod4
    (B : Nat → Nat)
    (h_not_div4 : (sumRange 42 B) % 4 ≠ 0) :
    ¬ ∃ (S : Nat → Nat → Nat),
        (∀ i j, S i j = S j i) ∧
        (∀ i, S i i = 0) ∧
        (∀ i, B i = 2 * vertexDegree 42 S i) := by
  rintro ⟨S, h_symm, h_diag, h_double⟩
  have h_sum  := sumRange_double_weight 42 B (vertexDegree 42 S) h_double
  have h_hand := symm_graph_handshaking 42 S h_symm h_diag
  unfold totalDegreeSum at h_hand
  omega

theorem global_mixed_weight_identity
    (B uEvenSum oddKneserDeg : Nat → Nat)
    (h_decomp : ∀ i, B i = 2 * uEvenSum i + oddKneserDeg i) :
    sumRange 42 B = 2 * sumRange 42 uEvenSum + sumRange 42 oddKneserDeg :=
  sumRange_mixed_weight 42 B uEvenSum oddKneserDeg h_decomp

#print axioms symm_graph_handshaking
#print axioms mixed_weight_odd_subgraph_parity_obstruction
#print axioms global_kneser_handshaking_mod4
#print axioms global_mixed_weight_identity

end Conway99.GlobalHandshaking
