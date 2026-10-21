/-
  Conway/Z2Cases.lean

  hZ2 split into three cases.  W(B7) = matching-preserving permutations of the 14 points
  around the fixed vertex acts on `flip84`-invariant Conway residuals:

  * `relabel`: for π : Fin 14 → Fin 14 bijective with π (tw14 a) = tw14 (π a), the induced
    pair map `rhoP π` is a bijection of Fin 84 commuting with `flip84`, and
    X' y z = X (rhoP π y) (rhoP π z) is again a `flip84`-invariant residual with
    `ConwayAdj (block_A X')`.
  * `three_cases`: every `flip84`-invariant Conway residual relabels into one whose partner
    orbit of y0 = {0, 2} (`Z2Block.partner`) is the orbit of cn2 = {0, 3} (type 2),
    cn1 = {0, 4} (type 1) or cn0 = {4, 6} (type 0).  The 84 normalizing permutations are
    data (`normTab`), checked in the kernel by `z_check`.
  * `noInvolution_iff_three_cases`: hZ2 holds iff none of the three normalized cases admits a
    `flip84`-invariant Conway residual.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].  This is a case
  split, not a refutation of any case.
-/
import Conway.Z2Partner

namespace Matrix99
open ConwayOrbit

namespace Z2Block

/-! ## Sorted pairs of points and their indices -/

def sortP (u v : Nat) : Nat × Nat := if u < v then (u, v) else (v, u)

def pidx (pr : Nat × Nat) : Fin 84 := ⟨pairIndex pr % 84, Nat.mod_lt _ (by decide)⟩

def np1 (y : Fin 84) : Fin 14 := ⟨(nePair y).1 % 14, Nat.mod_lt _ (by decide)⟩
def np2 (y : Fin 84) : Fin 14 := ⟨(nePair y).2 % 14, Nat.mod_lt _ (by decide)⟩

def idxCheck (u v : Fin 14) : Bool :=
  (u.val / 2 == v.val / 2) || (nePair (pidx (sortP u.val v.val)) == sortP u.val v.val)

theorem idx_check :
    (List.finRange 14).all (fun u => (List.finRange 14).all (idxCheck u)) = true := by
  decide +kernel

theorem pidx_spec (u v : Fin 14) (h : u.val / 2 ≠ v.val / 2) :
    nePair (pidx (sortP u.val v.val)) = sortP u.val v.val := by
  have h1 : (List.finRange 14).all (idxCheck u) = true :=
    all_of_mem (p := fun u => (List.finRange 14).all (idxCheck u)) idx_check
      (List.mem_finRange u)
  have h2 : idxCheck u v = true := all_of_mem h1 (List.mem_finRange v)
  unfold idxCheck at h2
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · exact absurd (beq_iff_eq.mp h2) h
  · exact beq_iff_eq.mp h2

def npCheck (y : Fin 84) : Bool :=
  decide ((np1 y).val < (np2 y).val) && (((np1 y).val, (np2 y).val) == nePair y) &&
  ((np1 y).val / 2 != (np2 y).val / 2) && (pidx (nePair y) == y)

theorem np_check : (List.finRange 84).all npCheck = true := by decide +kernel

theorem np_facts (y : Fin 84) :
    (np1 y).val < (np2 y).val ∧ ((np1 y).val, (np2 y).val) = nePair y ∧
      (np1 y).val / 2 ≠ (np2 y).val / 2 ∧ pidx (nePair y) = y := by
  have h : npCheck y = true := all_of_mem np_check (List.mem_finRange y)
  unfold npCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨of_decide_eq_true h1, beq_iff_eq.mp h2, bne_iff_ne.mp h3, beq_iff_eq.mp h4⟩

theorem nePair_sortP (y : Fin 84) : sortP (np1 y).val (np2 y).val = nePair y := by
  obtain ⟨hlt, he, _, _⟩ := np_facts y
  unfold sortP; rw [if_pos hlt]; exact he

theorem half_iff : ∀ a b : Fin 14, a.val / 2 = b.val / 2 ↔ (b = a ∨ b = tw14 a) := by decide

theorem M_iff : ∀ a b : Fin 14, M_val a b = if b = tw14 a then 1 else 0 := by decide +kernel

theorem ind_sortP : ∀ a u v : Fin 14,
    ind a.val (sortP u.val v.val) = if a = u ∨ a = v then 1 else 0 := by decide +kernel

theorem sortP_comm (u v : Nat) : sortP u v = sortP v u ∨ u = v := by
  unfold sortP
  if h1 : u < v then
    have h2 : ¬ v < u := fun h => Nat.lt_asymm h1 h
    rw [if_pos h1, if_neg h2]; exact Or.inl rfl
  else if h2 : v < u then
    rw [if_neg h1, if_pos h2]; exact Or.inl rfl
  else
    exact Or.inr (Nat.le_antisymm (Nat.ge_of_not_lt h2) (Nat.ge_of_not_lt h1))

/-- The two members of a sorted pair, in some order. -/
theorem sortP_cases (u v : Nat) :
    (sortP u v).1 = u ∧ (sortP u v).2 = v ∨ (sortP u v).1 = v ∧ (sortP u v).2 = u := by
  unfold sortP
  if h : u < v then rw [if_pos h]; exact Or.inl ⟨rfl, rfl⟩
  else rw [if_neg h]; exact Or.inr ⟨rfl, rfl⟩

/-- The points of a pair index, given a sorted description. -/
theorem np_of_eq (y : Fin 84) (u v : Fin 14) (h : nePair y = sortP u.val v.val) :
    (np1 y = u ∧ np2 y = v) ∨ (np1 y = v ∧ np2 y = u) := by
  have he := (np_facts y).2.1
  rw [h] at he
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  simp only at e1 e2
  rcases sortP_cases u.val v.val with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · rw [c1] at e1; rw [c2] at e2
    exact Or.inl ⟨Fin.ext e1, Fin.ext e2⟩
  · rw [c1] at e1; rw [c2] at e2
    exact Or.inr ⟨Fin.ext e1, Fin.ext e2⟩

/-! ## The pair map of a matching-preserving permutation -/

def rhoP (π : Fin 14 → Fin 14) (y : Fin 84) : Fin 84 :=
  pidx (sortP (π (np1 y)).val (π (np2 y)).val)

theorem rhoP_def (π : Fin 14 → Fin 14) (w : Fin 84) :
    rhoP π w = pidx (sortP (π (np1 w)).val (π (np2 w)).val) := rfl

section relab
variable (π : Fin 14 → Fin 14) (hinj : ∀ a b, π a = π b → a = b)
  (hsurj : ∀ b, ∃ a, π a = b) (htw : ∀ a, π (tw14 a) = tw14 (π a))

include hinj htw in
theorem valid_pi (y : Fin 84) : (π (np1 y)).val / 2 ≠ (π (np2 y)).val / 2 := by
  intro h
  have hne := (np_facts y).2.2.1
  rcases (half_iff _ _).mp h with e | e
  · have := hinj _ _ e
    rw [this] at hne; exact hne rfl
  · rw [← htw] at e
    have := hinj _ _ e
    exact hne ((half_iff (np1 y) (np2 y)).mpr (Or.inr this))

include hinj htw in
theorem nePair_rho (y : Fin 84) :
    nePair (rhoP π y) = sortP (π (np1 y)).val (π (np2 y)).val :=
  pidx_spec _ _ (valid_pi π hinj htw y)

include hinj htw in
theorem B_rho (a : Fin 14) (y : Fin 84) : B_val (π a) (rhoP π y) = B_val a y := by
  rw [B_val_eq, B_val_eq, nePair_rho π hinj htw, ← nePair_sortP y, ind_sortP, ind_sortP]
  if h : a = np1 y ∨ a = np2 y then
    rw [if_pos h, if_pos (h.elim (fun e => Or.inl (congrArg π e)) (fun e => Or.inr (congrArg π e)))]
  else
    rw [if_neg h, if_neg (fun h' => h (h'.elim (fun e => Or.inl (hinj _ _ e))
      (fun e => Or.inr (hinj _ _ e))))]

include hinj htw in
theorem M_rho (a b : Fin 14) : M_val (π a) (π b) = M_val a b := by
  rw [M_iff, M_iff, ← htw]
  if h : b = tw14 a then
    rw [if_pos h, if_pos (congrArg π h)]
  else
    rw [if_neg h, if_neg (fun e => h (hinj _ _ e))]

include hinj htw in
theorem rho_inj (y z : Fin 84) (e : rhoP π y = rhoP π z) : y = z := by
  have he := congrArg nePair e
  rw [nePair_rho π hinj htw, nePair_rho π hinj htw] at he
  have ⟨ly, _, _, _⟩ := np_facts y
  have ⟨lz, _, _, _⟩ := np_facts z
  rcases np_of_eq (rhoP π z) (π (np1 y)) (π (np2 y)) (by rw [nePair_rho π hinj htw, he]) with
    ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases np_of_eq (rhoP π z) (π (np1 z)) (π (np2 z)) (nePair_rho π hinj htw z) with
    ⟨b1, b2⟩ | ⟨b1, b2⟩
  · have c1 := hinj _ _ (a1.symm.trans b1)
    have c2 := hinj _ _ (a2.symm.trans b2)
    apply nePair_inj
    rw [← nePair_sortP y, ← nePair_sortP z, c1, c2]
  · have c1 := hinj _ _ (a1.symm.trans b1)
    have c2 := hinj _ _ (a2.symm.trans b2)
    rw [c1] at ly; rw [c2] at ly
    exact absurd (Nat.lt_trans ly lz) (Nat.lt_irrefl _)
  · have c1 := hinj _ _ (a1.symm.trans b1)
    have c2 := hinj _ _ (a2.symm.trans b2)
    rw [← c1, ← c2] at lz
    exact absurd (Nat.lt_trans ly lz) (Nat.lt_irrefl _)
  · have c1 := hinj _ _ (a1.symm.trans b1)
    have c2 := hinj _ _ (a2.symm.trans b2)
    apply nePair_inj
    rw [← nePair_sortP y, ← nePair_sortP z, c1, c2]

theorem pidx_sortP_comm (u v : Nat) : pidx (sortP u v) = pidx (sortP v u) := by
  rcases sortP_comm u v with h | h
  · rw [h]
  · rw [h]

include hsurj htw in
theorem rho_surj (w : Fin 84) : ∃ y, rhoP π y = w := by
  obtain ⟨p, hp⟩ := hsurj (np1 w)
  obtain ⟨q, hq⟩ := hsurj (np2 w)
  have hw := (np_facts w).2.2.1
  have hpq : p.val / 2 ≠ q.val / 2 := by
    intro h
    rcases (half_iff p q).mp h with e | e
    · rw [e, hp] at hq; rw [← hq] at hw; exact hw rfl
    · rw [e, htw, hp] at hq
      exact hw ((half_iff (np1 w) (np2 w)).mpr (Or.inr hq.symm))
  refine ⟨pidx (sortP p.val q.val), ?_⟩
  have hs := pidx_spec p q hpq
  unfold rhoP
  rcases np_of_eq _ p q hs with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · rw [a1, a2, hp, hq, nePair_sortP w, (np_facts w).2.2.2]
  · rw [a1, a2, hp, hq, pidx_sortP_comm, nePair_sortP w, (np_facts w).2.2.2]

theorem tw14_inj : ∀ a b : Fin 14, tw14 a = tw14 b → a = b := by decide

theorem flip_eq_rho (y : Fin 84) : flip84 y = rhoP tw14 y := by
  have e1 : (nePair y).1 = (np1 y).val := by
    rw [← (np_facts y).2.1]
  have e2 : (nePair y).2 = (np2 y).val := by
    rw [← (np_facts y).2.1]
  unfold flip84 rhoP pidx sortP tw14
  simp only [e1, e2]

include hinj htw in
theorem rho_flip (y : Fin 84) : rhoP π (flip84 y) = flip84 (rhoP π y) := by
  rw [flip_eq_rho, flip_eq_rho]
  have hf := nePair_rho tw14 tw14_inj (fun _ => rfl) y
  have hr := nePair_rho π hinj htw y
  rw [rhoP_def π (rhoP tw14 y), rhoP_def tw14 (rhoP π y)]
  rcases np_of_eq (rhoP tw14 y) (tw14 (np1 y)) (tw14 (np2 y)) hf with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases np_of_eq (rhoP π y) (π (np1 y)) (π (np2 y)) hr with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  rw [a1, a2, b1, b2, htw, htw] <;> exact pidx_sortP_comm _ _

end relab

/-! ## Relabelling a residual -/

/-- The residual pulled back along a pair map. -/
def pullX (X : Matrix 84 84) (ρ : Fin 84 → Fin 84) : Matrix 84 84 := fun y z => X (ρ y) (ρ z)

def liftP (π : Fin 14 → Fin 14) (i : Fin 99) : Fin 99 :=
  if i.val = 0 then i
  else if h : i.val ≤ 14 then nbrV (π ⟨i.val - 1, by omega⟩)
  else farV (rhoP π ⟨i.val - 15, by have := i.isLt; omega⟩)

theorem liftP_root (π : Fin 14 → Fin 14) : liftP π rootV = rootV := by
  unfold liftP; rw [if_pos rootV_val]

theorem liftP_nbr (π : Fin 14 → Fin 14) (b : Fin 14) : liftP π (nbrV b) = nbrV (π b) := by
  unfold liftP
  rw [if_neg (nbrV_ne_zero_val b), dif_pos (nbrV_val_le b)]
  congr 2

theorem liftP_far (π : Fin 14 → Fin 14) (y : Fin 84) : liftP π (farV y) = farV (rhoP π y) := by
  unfold liftP
  rw [if_neg (farV_ne_zero_val y), dif_neg (farV_val_gt y)]
  congr 2

section relabel
variable (π : Fin 14 → Fin 14) (hinj : ∀ a b, π a = π b → a = b)
  (hsurj : ∀ b, ∃ a, π a = b) (htw : ∀ a, π (tw14 a) = tw14 (π a))

include hinj hsurj htw in
theorem liftP_bij : Function.CBijective (liftP π) := by
  constructor
  · intro i j e
    rcases fin99_cases i with hi | ⟨a, hi⟩ | ⟨y, hi⟩ <;>
      rcases fin99_cases j with hj | ⟨b, hj⟩ | ⟨z, hj⟩ <;> subst hi <;> subst hj <;>
      simp only [liftP_root, liftP_nbr, liftP_far] at e
    · rfl
    · exact absurd e (rootV_ne_nbrV _)
    · exact absurd e (rootV_ne_farV _)
    · exact absurd e.symm (rootV_ne_nbrV _)
    · rw [hinj _ _ (nbrV_inj e)]
    · exact absurd e (nbrV_ne_farV _ _)
    · exact absurd e.symm (rootV_ne_farV _)
    · exact absurd e.symm (nbrV_ne_farV _ _)
    · rw [rho_inj π hinj htw _ _ (farV_inj e)]
  · intro w
    rcases fin99_cases w with hw | ⟨b, hw⟩ | ⟨z, hw⟩ <;> subst hw
    · exact ⟨rootV, liftP_root π⟩
    · obtain ⟨a, ha⟩ := hsurj b
      exact ⟨nbrV a, by rw [liftP_nbr, ha]⟩
    · obtain ⟨y, hy⟩ := rho_surj π hsurj htw z
      exact ⟨farV y, by rw [liftP_far, hy]⟩

include hinj htw in
theorem block_relabel (X : Matrix 84 84) (i j : Fin 99) :
    block_A (pullX X (rhoP π)) i j = block_A X (liftP π i) (liftP π j) := by
  rcases fin99_cases i with hi | ⟨b, hi⟩ | ⟨y, hi⟩ <;>
    rcases fin99_cases j with hj | ⟨c, hj⟩ | ⟨z, hj⟩ <;> subst hi <;> subst hj
  · rw [liftP_root, eval_rr, eval_rr]
  · rw [liftP_root, liftP_nbr, eval_rn, eval_rn]
  · rw [liftP_root, liftP_far, eval_rf, eval_rf]
  · rw [liftP_root, liftP_nbr, eval_nr, eval_nr]
  · rw [liftP_nbr, liftP_nbr, eval_nn, eval_nn, M_rho π hinj htw]
  · rw [liftP_nbr, liftP_far, eval_nf, eval_nf, B_rho π hinj htw]
  · rw [liftP_root, liftP_far, eval_fr, eval_fr]
  · rw [liftP_nbr, liftP_far, eval_fn, eval_fn, B_rho π hinj htw]
  · rw [liftP_far, liftP_far, eval_ff, eval_ff]; rfl

include hinj hsurj htw in
/-- Relabelling by a matching-preserving permutation keeps a flip-invariant Conway residual. -/
theorem relabel (X : Matrix 84 84) (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) :
    ConwayAdj (block_A (pullX X (rhoP π))) ∧
      ∀ y z, pullX X (rhoP π) (flip84 y) (flip84 z) = pullX X (rhoP π) y z := by
  constructor
  · have hm : block_A (pullX X (rhoP π)) =
        fun i j => block_A X (liftP π i) (liftP π j) :=
      funext fun i => funext fun j => block_relabel π hinj htw X i j
    rw [hm]
    exact conwayAdj_relabel (block_A X) (liftP_bij π hinj hsurj htw) hX
  · intro y z
    show X (rhoP π (flip84 y)) (rhoP π (flip84 z)) = X (rhoP π y) (rhoP π z)
    rw [rho_flip π hinj htw, rho_flip π hinj htw, hinv]

end relabel

/-! ## The normalizing permutations (data) and their kernel check -/

def normTab : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11, 12, 13],
  [0, 1, 2, 3, 9, 8, 4, 5, 6, 7, 10, 11, 12, 13],
  [0, 1, 2, 3, 10, 11, 4, 5, 6, 7, 8, 9, 12, 13],
  [0, 1, 2, 3, 11, 10, 4, 5, 6, 7, 8, 9, 12, 13],
  [0, 1, 2, 3, 12, 13, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 13, 12, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 9, 8, 4, 5, 6, 7, 10, 11, 12, 13],
  [0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11, 12, 13],
  [0, 1, 2, 3, 11, 10, 4, 5, 6, 7, 8, 9, 12, 13],
  [0, 1, 2, 3, 10, 11, 4, 5, 6, 7, 8, 9, 12, 13],
  [0, 1, 2, 3, 13, 12, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 12, 13, 4, 5, 6, 7, 8, 9, 10, 11],
  [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 8, 9, 4, 5, 6, 7, 10, 11, 12, 13],
  [2, 3, 0, 1, 9, 8, 4, 5, 6, 7, 10, 11, 12, 13],
  [2, 3, 0, 1, 10, 11, 4, 5, 6, 7, 8, 9, 12, 13],
  [2, 3, 0, 1, 11, 10, 4, 5, 6, 7, 8, 9, 12, 13],
  [2, 3, 0, 1, 12, 13, 4, 5, 6, 7, 8, 9, 10, 11],
  [2, 3, 0, 1, 13, 12, 4, 5, 6, 7, 8, 9, 10, 11],
  [2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 9, 8, 4, 5, 6, 7, 10, 11, 12, 13],
  [2, 3, 0, 1, 8, 9, 4, 5, 6, 7, 10, 11, 12, 13],
  [2, 3, 0, 1, 11, 10, 4, 5, 6, 7, 8, 9, 12, 13],
  [2, 3, 0, 1, 10, 11, 4, 5, 6, 7, 8, 9, 12, 13],
  [2, 3, 0, 1, 13, 12, 4, 5, 6, 7, 8, 9, 10, 11],
  [2, 3, 0, 1, 12, 13, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 9, 8, 6, 7, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 10, 11, 6, 7, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 11, 10, 6, 7, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 12, 13, 6, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 13, 12, 6, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 9, 8, 6, 7, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 11, 10, 6, 7, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 10, 11, 6, 7, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 13, 12, 6, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 12, 13, 6, 7, 8, 9, 10, 11],
  [0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 9, 8, 4, 5, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 10, 11, 4, 5, 8, 9, 12, 13],
  [0, 1, 2, 3, 6, 7, 11, 10, 4, 5, 8, 9, 12, 13],
  [0, 1, 2, 3, 6, 7, 12, 13, 4, 5, 8, 9, 10, 11],
  [0, 1, 2, 3, 6, 7, 13, 12, 4, 5, 8, 9, 10, 11],
  [0, 1, 2, 3, 6, 7, 9, 8, 4, 5, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 11, 10, 4, 5, 8, 9, 12, 13],
  [0, 1, 2, 3, 6, 7, 10, 11, 4, 5, 8, 9, 12, 13],
  [0, 1, 2, 3, 6, 7, 13, 12, 4, 5, 8, 9, 10, 11],
  [0, 1, 2, 3, 6, 7, 12, 13, 4, 5, 8, 9, 10, 11],
  [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13],
  [0, 1, 2, 3, 8, 9, 11, 10, 4, 5, 6, 7, 12, 13],
  [0, 1, 2, 3, 8, 9, 12, 13, 4, 5, 6, 7, 10, 11],
  [0, 1, 2, 3, 8, 9, 13, 12, 4, 5, 6, 7, 10, 11],
  [0, 1, 2, 3, 8, 9, 11, 10, 4, 5, 6, 7, 12, 13],
  [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13],
  [0, 1, 2, 3, 8, 9, 13, 12, 4, 5, 6, 7, 10, 11],
  [0, 1, 2, 3, 8, 9, 12, 13, 4, 5, 6, 7, 10, 11],
  [0, 1, 2, 3, 10, 11, 12, 13, 4, 5, 6, 7, 8, 9],
  [0, 1, 2, 3, 10, 11, 13, 12, 4, 5, 6, 7, 8, 9],
  [0, 1, 2, 3, 10, 11, 13, 12, 4, 5, 6, 7, 8, 9],
  [0, 1, 2, 3, 10, 11, 12, 13, 4, 5, 6, 7, 8, 9]]

def permF (l : List Nat) (a : Fin 14) : Fin 14 := ⟨l.getD a.val 0 % 14, Nat.mod_lt _ (by decide)⟩

def normT (z : Fin 84) : Fin 14 → Fin 14 := permF (normTab.getD z.val (List.range 14))

def cy0 : Fin 84 := ⟨0, by decide⟩
def cn2 : Fin 84 := ⟨1, by decide⟩
def cn1 : Fin 84 := ⟨2, by decide⟩
def cn0 : Fin 84 := ⟨44, by decide⟩

theorem cases_pairs :
    nePair cy0 = (0, 2) ∧ nePair cn2 = (0, 3) ∧ nePair cn1 = (0, 4) ∧ nePair cn0 = (4, 6) := by
  decide +kernel

def permOK (π : Fin 14 → Fin 14) : Bool :=
  (List.finRange 14).all (fun a => π (tw14 a) == tw14 (π a)) &&
  (List.finRange 14).all (fun b => (List.finRange 14).any (fun a => π a == b)) &&
  (List.finRange 14).all (fun a => (List.finRange 14).all (fun b => !(π a == π b) || a == b))

def inOrb (w z : Fin 84) : Bool := w == z || w == flip84 z

def zCheck (z : Fin 84) : Bool :=
  inOrb z cy0 ||
  (permOK (normT z) && inOrb (rhoP (normT z) cy0) cy0 &&
    (inOrb (rhoP (normT z) cn2) z || inOrb (rhoP (normT z) cn1) z ||
      inOrb (rhoP (normT z) cn0) z))

theorem z_check : (List.finRange 84).all zCheck = true := by decide +kernel

theorem permOK_spec (π : Fin 14 → Fin 14) (h : permOK π = true) :
    (∀ a b, π a = π b → a = b) ∧ (∀ b, ∃ a, π a = b) ∧ (∀ a, π (tw14 a) = tw14 (π a)) := by
  unfold permOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun a b e => ?_, fun b => ?_, fun a => ?_⟩
  · have h3a : (List.finRange 14).all (fun b => !(π a == π b) || a == b) = true :=
      all_of_mem (p := fun a => (List.finRange 14).all (fun b => !(π a == π b) || a == b)) h3
        (List.mem_finRange a)
    have h3b : (!(π a == π b) || a == b) = true :=
      all_of_mem (p := fun b => !(π a == π b) || a == b) h3a (List.mem_finRange b)
    rw [beq_iff_eq.mpr e] at h3b
    exact beq_iff_eq.mp h3b
  · have h2b : (List.finRange 14).any (fun a => π a == b) = true :=
      all_of_mem (p := fun b => (List.finRange 14).any (fun a => π a == b)) h2
        (List.mem_finRange b)
    obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h2b
    exact ⟨a, beq_iff_eq.mp ha⟩
  · exact beq_iff_eq.mp (all_of_mem (p := fun a => π (tw14 a) == tw14 (π a)) h1
      (List.mem_finRange a))

theorem inOrb_spec {w z : Fin 84} (h : inOrb w z = true) : w = z ∨ w = flip84 z := by
  unfold inOrb at h
  rw [Bool.or_eq_true] at h
  exact h.elim (fun e => Or.inl (beq_iff_eq.mp e)) (fun e => Or.inr (beq_iff_eq.mp e))

/-! ## The three cases -/

/-- The partner orbit of y0 = {0, 2} is the orbit of n. -/
def PartnerAt (X : Matrix 84 84) (n : Fin 84) : Prop := X cy0 n = 1 ∧ X cy0 (flip84 n) = 1

def FlipConway (X : Matrix 84 84) : Prop :=
  ConwayAdj (block_A X) ∧ ∀ y z, X (flip84 y) (flip84 z) = X y z

theorem X_symm {X : Matrix 84 84} (hX : ConwayAdj (block_A X)) (a b : Fin 84) :
    X a b = X b a := by
  have h := hX.2.1 (farV a) (farV b)
  rw [eval_ff, eval_ff] at h
  exact h

/-- Every flip-invariant Conway residual relabels into one of three normalized cases. -/
theorem three_cases {X : Matrix 84 84} (hC : FlipConway X) :
    ∃ X' : Matrix 84 84, FlipConway X' ∧
      (PartnerAt X' cn2 ∨ PartnerAt X' cn1 ∨ PartnerAt X' cn0) := by
  obtain ⟨hX, hinv⟩ := hC
  obtain ⟨z, _, h1, h2, h3, h4, _⟩ := partner hX hinv cy0
  have hdiag : X cy0 cy0 = 0 := by
    have h := hX.1 (farV cy0)
    rw [eval_ff] at h
    exact h
  have hself := X_self_flip hX hinv cy0
  have hz0 : inOrb z cy0 = false := by
    cases e : inOrb z cy0 with
    | false => rfl
    | true =>
      exfalso
      rcases inOrb_spec e with e1 | e1
      · rw [e1, hdiag] at h1; exact absurd h1 (by decide)
      · rw [e1, hself] at h1; exact absurd h1 (by decide)
  have four : ∀ u v : Fin 84, (u = cy0 ∨ u = flip84 cy0) → (v = z ∨ v = flip84 z) →
      X u v = 1 := by
    intro u v hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
    · exact h1
    · exact h3
    · rw [X_symm hX]; exact h2
    · rw [X_symm hX]; exact h4
  have hzc : zCheck z = true := all_of_mem z_check (List.mem_finRange z)
  unfold zCheck at hzc
  rw [hz0, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at hzc
  obtain ⟨⟨hok, hy⟩, hn⟩ := hzc
  obtain ⟨hinj, hsurj, htw⟩ := permOK_spec _ hok
  let π := normT z
  obtain ⟨hC1, hC2⟩ := relabel π hinj hsurj htw X hX hinv
  refine ⟨pullX X (rhoP π), ⟨hC1, hC2⟩, ?_⟩
  have hy0 : rhoP π cy0 = cy0 ∨ rhoP π cy0 = flip84 cy0 := inOrb_spec hy
  have pa : ∀ n : Fin 84, inOrb (rhoP π n) z = true →
      PartnerAt (pullX X (rhoP π)) n := by
    intro n hn'
    have hv := inOrb_spec hn'
    refine ⟨four _ _ hy0 hv, four _ _ hy0 ?_⟩
    rw [rho_flip π hinj htw]
    rcases hv with e | e
    · rw [e]; exact Or.inr rfl
    · rw [e, flip84_invol]; exact Or.inl rfl
  rw [Bool.or_eq_true, Bool.or_eq_true] at hn
  rcases hn with (e | e) | e
  · exact Or.inl (pa cn2 e)
  · exact Or.inr (Or.inl (pa cn1 e))
  · exact Or.inr (Or.inr (pa cn0 e))

/-- hZ2 split into three cases: no involution with one fixed point iff none of the three
    normalized partner configurations admits a flip-invariant Conway residual. -/
theorem noInvolution_iff_three_cases :
    (¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)) ↔
    ((¬ ∃ X, FlipConway X ∧ PartnerAt X cn2) ∧ (¬ ∃ X, FlipConway X ∧ PartnerAt X cn1) ∧
      (¬ ∃ X, FlipConway X ∧ PartnerAt X cn0)) := by
  rw [noInvolution_iff_noFlipResidual]
  constructor
  · intro h
    exact ⟨fun ⟨X, hC, _⟩ => h ⟨X, hC⟩, fun ⟨X, hC, _⟩ => h ⟨X, hC⟩,
      fun ⟨X, hC, _⟩ => h ⟨X, hC⟩⟩
  · intro ⟨h2, h1, h0⟩ ⟨X, hC⟩
    obtain ⟨X', hC', hp⟩ := three_cases hC
    rcases hp with hp | hp | hp
    · exact h2 ⟨X', hC', hp⟩
    · exact h1 ⟨X', hC', hp⟩
    · exact h0 ⟨X', hC', hp⟩

#print axioms relabel
#print axioms three_cases
#print axioms noInvolution_iff_three_cases

end Z2Block
end Matrix99
