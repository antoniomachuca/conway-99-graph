/-
  Conway/Z2SymTree.lean

  Symmetry-folded cube trees for a fixed K-vector g.

  `SatG g F c`: some flip-invariant Conway residual X with K-vector g has `tau X` satisfying
  F and every literal of the cube c.  A `STree` is a decision tree whose leaves are either
  `drat` (the cube CNF `F ++ units (pre ++ path)` is refuted externally, a hypothesis) or
  `fold π t`: the relabelling by the matching-preserving permutation π (which fixes g) sends
  every residual satisfying the path cube to one satisfying the target cube t, which is
  refuted elsewhere (`fold_step`).  `check` verifies the folds and the split variables in
  the kernel; `kill` turns a passing check and the leaf refutations into `¬ SatG g F pre`.

  The literal map uses only the primary variables `Cnf.xvar y z` (y ≤ z), decoded from the
  DIMACS index; a target literal may land on the variable of either (ρ y, ρ z) or its flip
  image, since X is flip-invariant.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line is a
  subset of [propext, Quot.sound].  These are implications: no CNF is refuted here.
-/
import Conway.Z2KTypeNF

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block
namespace SymTree
open Z2Quotient KType KTypeV2 KTypeNF Cuts

/-! ## Residuals with a K-vector satisfying a cube -/

/-- F holds at `tau Y` for every flip-invariant Conway residual Y with K-vector g. -/
def Good (g : List Bool) (F : CNF) : Prop :=
  ∀ Y : Matrix 84 84, FlipConway Y → kvec Y = g → evalCNF (tau Y) F = true

def SatG (g : List Bool) (F : CNF) (c : List Lit) : Prop :=
  ∃ X : Matrix 84 84, FlipConway X ∧ kvec X = g ∧ evalCNF (tau X) F = true ∧
    c.all (evalLit (tau X)) = true

theorem satG_cnf {g : List Bool} {F : CNF} {c : List Lit} (h : SatG g F c) :
    Satisfiable (F ++ units c) := by
  obtain ⟨X, _, _, hF, hc⟩ := h
  refine ⟨tau X, ?_⟩
  rw [evalCNF_append, evalCNF_units, hF, hc]
  rfl

/-! ## Literal values -/

theorem val_xl {X : Matrix 84 84} (hC : FlipConway X) (y z : Fin 84) :
    evalLit (tau X) (Cnf.xl y z) = (X y z == 1) := by
  rcases X_bin hC y z with h | h
  · have hn := lit_neg0 hC y z h
    rw [evalLit_neg _ _ (Cnf.xl_ne y z)] at hn
    have hf : evalLit (tau X) (Cnf.xl y z) = false := by
      cases e : evalLit (tau X) (Cnf.xl y z) with
      | false => rfl
      | true => rw [e] at hn; exact absurd hn (by decide)
    rw [hf, h]
    rfl
  · rw [lit_pos hC y z h, h]
    rfl

theorem val_xl_flip {X : Matrix 84 84} (hC : FlipConway X) (y z : Fin 84) :
    evalLit (tau X) (Cnf.xl (flip84 y) (flip84 z)) = evalLit (tau X) (Cnf.xl y z) := by
  rw [val_xl hC, val_xl hC, hC.2]

/-! ## Decoding primary literals -/

def vY (v : Nat) : Fin 84 := Cnf.fin84 ((v - 1) / 84)
def vZ (v : Nat) : Fin 84 := Cnf.fin84 ((v - 1) % 84)

/-- v is the primary variable of (vY v, vZ v). -/
def okV (v : Nat) : Bool := Cnf.xvar (vY v) (vZ v) == v

/-- The variable of a literal. -/
def litV (l : Lit) : Nat := if 0 < l then l.toNat else (-l).toNat

def litOK (l : Lit) : Bool := (decide (l ≠ 0)) && okV (litV l)

/-- The literal with the sign of l on the variable of (y, z). -/
def withSign (l : Lit) (y z : Fin 84) : Lit :=
  if 0 < l then Cnf.xl y z else -Cnf.xl y z

/-- The image of a primary literal under the pair map of π. -/
def mapLit (π : Fin 14 → Fin 14) (l : Lit) : Lit :=
  withSign l (rhoP π (vY (litV l))) (rhoP π (vZ (litV l)))

/-- The same, read on the flip images. -/
def mapLitF (π : Fin 14 → Fin 14) (l : Lit) : Lit :=
  withSign l (flip84 (rhoP π (vY (litV l)))) (flip84 (rhoP π (vZ (litV l))))

theorem litOK_eq {l : Lit} (h : litOK l = true) : l = withSign l (vY (litV l)) (vZ (litV l)) := by
  unfold litOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, hv⟩ := h
  have hx : Cnf.xvar (vY (litV l)) (vZ (litV l)) = litV l := beq_iff_eq.mp hv
  unfold withSign Cnf.xl
  rw [hx]
  unfold litV
  rcases Int.lt_or_le 0 l with hp | hp
  · rw [if_pos hp, if_pos hp, Int.toNat_of_nonneg (Int.le_of_lt hp)]
  · rw [if_neg (Int.not_lt.mpr hp), if_neg (Int.not_lt.mpr hp),
      Int.toNat_of_nonneg (Int.neg_nonneg_of_nonpos hp), Int.neg_neg]

theorem eval_withSign (τ τ' : Nat → Bool) (l : Lit) (y z y' z' : Fin 84)
    (h : evalLit τ (Cnf.xl y z) = evalLit τ' (Cnf.xl y' z')) :
    evalLit τ (withSign l y z) = evalLit τ' (withSign l y' z') := by
  unfold withSign
  rcases Int.lt_or_le 0 l with hp | hp
  · rw [if_pos hp, if_pos hp]; exact h
  · rw [if_neg (Int.not_lt.mpr hp), if_neg (Int.not_lt.mpr hp), evalLit_neg _ _ (Cnf.xl_ne y z),
      evalLit_neg _ _ (Cnf.xl_ne y' z'), h]

/-! ## Pulling a residual back along a pair map -/

section pull
variable {X : Matrix 84 84} (hC : FlipConway X) (π : Fin 14 → Fin 14) (hok : permOK π = true)

include hC hok in
theorem pull_flipConway : FlipConway (pullX X (rhoP π)) := by
  obtain ⟨hinj, hsurj, htw⟩ := permOK_spec π hok
  exact relabel π hinj hsurj htw X hC.1 hC.2

include hC hok in
theorem pull_lit {l : Lit} (hl : litOK l = true) :
    evalLit (tau (pullX X (rhoP π))) l = evalLit (tau X) (mapLit π l) := by
  have hC' := pull_flipConway hC π hok
  conv => lhs; rw [litOK_eq hl]
  unfold mapLit
  apply eval_withSign
  rw [val_xl hC', val_xl hC]
  rfl

include hC hok in
theorem pull_litF {l : Lit} (hl : litOK l = true) :
    evalLit (tau (pullX X (rhoP π))) l = evalLit (tau X) (mapLitF π l) := by
  rw [pull_lit hC π hok hl]
  unfold mapLit mapLitF
  apply eval_withSign
  exact (val_xl_flip hC _ _).symm

end pull

/-! ## Fold check -/

/-- Literal equality as a Bool (explicit, no list `BEq`). -/
def litEq (a b : Lit) : Bool := a == b

def memL (c : List Lit) (l : Lit) : Bool := c.any (litEq l)

theorem memL_spec {c : List Lit} {l : Lit} (h : memL c l = true) : l ∈ c := by
  obtain ⟨m, hm, e⟩ := List.any_eq_true.mp h
  have : l = m := beq_iff_eq.mp e
  rw [this]; exact hm

def cubeEq : List Lit → List Lit → Bool
  | [], [] => true
  | a :: as, b :: bs => litEq a b && cubeEq as bs
  | _, _ => false

theorem cubeEq_spec : ∀ {a b : List Lit}, cubeEq a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    unfold cubeEq at h
    rw [Bool.and_eq_true] at h
    rw [beq_iff_eq.mp h.1, cubeEq_spec h.2]
  | [], _ :: _, h => by unfold cubeEq at h; exact absurd h (by decide)
  | _ :: _, [], h => by unfold cubeEq at h; exact absurd h (by decide)

/-- π (as a list) is matching preserving, fixes g, and every literal of t lands on a literal
    of src (directly or through the flip). -/
def foldOK (g : List Bool) (πl : List Nat) (src t : List Lit) : Bool :=
  permOK (permF πl) && fixG (permF πl) g &&
    t.all fun l => litOK l && (memL src (mapLit (permF πl) l) || memL src (mapLitF (permF πl) l))

theorem fold_step {g : List Bool} {F : CNF} (hG : Good g F) {πl : List Nat} {src t : List Lit}
    (h : foldOK g πl src t = true) (hs : SatG g F src) : SatG g F t := by
  unfold foldOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hok, hfix⟩, ht⟩ := h
  obtain ⟨X, hC, hk, _, hsrc⟩ := hs
  have hC' := pull_flipConway hC (permF πl) hok
  have hk' := ktype_pull hC (permF πl) hok hfix hk
  refine ⟨pullX X (rhoP (permF πl)), hC', hk', hG _ hC' hk', ?_⟩
  apply List.all_eq_true.mpr
  intro l hl
  have hlt := List.all_eq_true.mp ht l hl
  rw [Bool.and_eq_true, Bool.or_eq_true] at hlt
  obtain ⟨hlok, hm⟩ := hlt
  rcases hm with hm | hm
  · rw [pull_lit hC _ hok hlok]
    exact List.all_eq_true.mp hsrc _ (memL_spec hm)
  · rw [pull_litF hC _ hok hlok]
    exact List.all_eq_true.mp hsrc _ (memL_spec hm)

/-! ## Symmetry-folded trees -/

inductive STree where
  | drat : STree
  | fold : List Nat → List Lit → STree
  | node : Nat → STree → STree → STree

namespace STree

/-- The paths to `drat` leaves. -/
def dcubes : STree → List (List Lit)
  | drat => [[]]
  | fold _ _ => []
  | node v l r => (dcubes l).map (fun p => (v : Int) :: p) ++ (dcubes r).map (fun p => -(v : Int) :: p)

/-- Kernel check: positive split variables; every fold passes `foldOK` from its full path and
    targets one of the cubes in `tg`. -/
def check (g : List Bool) (tg : List (List Lit)) : List Lit → STree → Bool
  | _, drat => true
  | pre, fold πl t => tg.any (cubeEq t) && foldOK g πl pre t
  | pre, node v l r => decide (0 < v) && check g tg (pre ++ [(v : Int)]) l &&
      check g tg (pre ++ [-(v : Int)]) r

end STree

theorem satG_split {g : List Bool} {F : CNF} {pre : List Lit} (v : Nat) (hv : 0 < v)
    (h : SatG g F pre) : SatG g F (pre ++ [(v : Int)]) ∨ SatG g F (pre ++ [-(v : Int)]) := by
  obtain ⟨X, hC, hk, hF, hp⟩ := h
  cases e : tau X v with
  | true =>
    refine Or.inl ⟨X, hC, hk, hF, ?_⟩
    rw [List.all_append, hp, List.all_cons, List.all_nil, evalLit_pos _ v hv, e]
    rfl
  | false =>
    refine Or.inr ⟨X, hC, hk, hF, ?_⟩
    rw [List.all_append, hp, List.all_cons, List.all_nil, evalLit_negv _ v hv, e]
    rfl

/-- PROVED (choice-free) where the axiom line below says so. -/
theorem kill {g : List Bool} {F : CNF} (hG : Good g F) (tg : List (List Lit))
    (htg : ∀ t ∈ tg, ¬ SatG g F t) :
    ∀ (T : STree) (pre : List Lit), T.check g tg pre = true →
      (∀ p ∈ T.dcubes, ¬ Satisfiable (F ++ units (pre ++ p))) → ¬ SatG g F pre
  | .drat, pre, _, hD, hs => by
    have := hD [] (by unfold STree.dcubes; exact List.mem_singleton_self _)
    rw [List.append_nil] at this
    exact this (satG_cnf hs)
  | .fold πl t, pre, hc, _, hs => by
    unfold STree.check at hc
    rw [Bool.and_eq_true] at hc
    obtain ⟨t', ht', e⟩ := List.any_eq_true.mp hc.1
    rw [cubeEq_spec e] at hc
    exact htg t' ht' (fold_step hG hc.2 hs)
  | .node v l r, pre, hc, hD, hs => by
    unfold STree.check at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨hv, hl⟩, hr⟩ := hc
    have hv' : 0 < v := of_decide_eq_true hv
    rcases satG_split v hv' hs with h | h
    · refine kill hG tg htg l _ hl (fun p hp => ?_) h
      have := hD ((v : Int) :: p) (by
        unfold STree.dcubes
        exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      rw [List.append_assoc, List.singleton_append]
      exact this
    · refine kill hG tg htg r _ hr (fun p hp => ?_) h
      have := hD (-(v : Int) :: p) (by
        unfold STree.dcubes
        exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      rw [List.append_assoc, List.singleton_append]
      exact this

/-- No residual of K-vector g at all, from a refuted empty cube. -/
theorem none_of_kill {g : List Bool} {F : CNF} (hG : Good g F) (h : ¬ SatG g F []) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ kvec X = g :=
  fun ⟨X, hC, hk⟩ => h ⟨X, hC, hk, hG X hC hk, rfl⟩

/-- The v2 file of type r is good for its K-vector. -/
theorem good_cnfZ2K2 (r : Nat) : Good (KType.repTab.getD r []) (cnfZ2K2 r).2 := by
  intro Y hC e
  show evalCNF (tau Y) (baseNP ++ cutV2 ++ typeTail (KType.repTab.getD r [])) = true
  rw [evalCNF_append, evalCNF_append, baseNP_eval hC, cutV2_eval hC, ← e, typeTail_eval hC]
  rfl

/-! ## Tree builders -/

/-- Comb over vs: child i on `+vs[i]` after `-vs[0..i-1]`, `last` on all negative. -/
def comb : List Nat → (Nat → STree) → STree → STree
  | [], _, last => last
  | v :: vs, f, last => .node v (f 0) (comb vs (fun i => f (i + 1)) last)

/-- Full tree over vs; leaf chosen from the sign bits (true = positive), in path order. -/
def full : List Nat → (List Bool → STree) → STree
  | [], f => f []
  | v :: vs, f => .node v (full vs (fun b => f (true :: b))) (full vs (fun b => f (false :: b)))

end SymTree
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.SymTree.val_xl
#print axioms Matrix99.Z2Block.SymTree.litOK_eq
#print axioms Matrix99.Z2Block.SymTree.pull_lit
#print axioms Matrix99.Z2Block.SymTree.pull_litF
#print axioms Matrix99.Z2Block.SymTree.cubeEq_spec
#print axioms Matrix99.Z2Block.SymTree.fold_step
#print axioms Matrix99.Z2Block.SymTree.kill
#print axioms Matrix99.Z2Block.SymTree.none_of_kill
#print axioms Matrix99.Z2Block.SymTree.good_cnfZ2K2
