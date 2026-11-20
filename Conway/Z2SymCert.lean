/-
  Conway/Z2SymCert.lean

  Levelled certificates for symmetry-folded cube trees (2026-11-20).  Generalizes the per-stage
  bridge of Conway/Z2R07Sym.lean, whose membership proofs grow quadratically with the number of
  stages.

  A certificate is a list of levels.  A level is a list of entries (pre, tree):
  * tree = none: the cube `pre` is refuted externally (DRAT);
  * tree = some T: T splits on positive variables under `pre`, and every leaf `fold k i` maps
    its full path, by the relabelling `permF ps[k]` of a permutation table ps, onto entry i of
    the NEXT level (`litsOK`, target looked up by index, no cube comparison).  `permOK` and
    `fixG` are checked once per table entry (`permGood`), not once per fold.
  `chain_kill`: if every level passes its check against the next one and every DRAT cube is
  refuted, no entry of the first level is satisfiable together with a residual of K-vector g.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line is a
  subset of [propext, Quot.sound].
-/
import Conway.Z2SymTree

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block
namespace SymCert
open SymTree KType KTypeV2 KTypeNF

inductive ITree where
  | fold : Nat → Nat → ITree
  | node : Nat → ITree → ITree → ITree

def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => nth as n

theorem nth_mem {α : Type} : ∀ {L : List α} {i : Nat} {t : α}, nth L i = some t → t ∈ L
  | [], _, _, h => by unfold nth at h; cases h
  | a :: _, 0, t, h => by
    unfold nth at h
    rw [Option.some.inj h]
    exact List.mem_cons_self
  | _ :: as, n + 1, _, h => by
    unfold nth at h
    exact List.mem_cons_of_mem _ (nth_mem h)

/-- π is matching preserving and fixes g (checked once per permutation of the table). -/
def permGood (g : List Bool) (πl : List Nat) : Bool := permOK (permF πl) && fixG (permF πl) g

/-- Every literal of t lands on a literal of src under π (directly or through the flip). -/
def litsOK (πl : List Nat) (src t : List Lit) : Bool :=
  t.all fun l => litOK l && (memL src (mapLit (permF πl) l) || memL src (mapLitF (permF πl) l))

theorem fold_step2 {g : List Bool} {F : CNF} (hG : Good g F) {πl : List Nat} {src t : List Lit}
    (hp : permGood g πl = true) (h : litsOK πl src t = true) (hs : SatG g F src) : SatG g F t :=
  fold_step (πl := πl) (src := src) (t := t) hG
    (show (permGood g πl && litsOK πl src t) = true by rw [hp, h]; rfl) hs

/-- Leaf `fold k i`: permutation k of the table ps, target i of the next level. -/
def foldAt (ps : List (List Nat)) (tg : List (List Lit)) (k : Nat) (pre : List Lit) (i : Nat) :
    Bool :=
  match nth ps k, nth tg i with
  | some πl, some t => litsOK πl pre t
  | _, _ => false

namespace ITree

def check (ps : List (List Nat)) (tg : List (List Lit)) : List Lit → ITree → Bool
  | pre, fold k i => foldAt ps tg k pre i
  | pre, node v l r => decide (0 < v) && check ps tg (pre ++ [(v : Int)]) l &&
      check ps tg (pre ++ [-(v : Int)]) r

end ITree

theorem itree_kill {g : List Bool} {F : CNF} (hG : Good g F) {ps : List (List Nat)}
    (hps : ps.all (permGood g) = true) (tg : List (List Lit))
    (htg : ∀ t ∈ tg, ¬ SatG g F t) :
    ∀ (T : ITree) (pre : List Lit), T.check ps tg pre = true → ¬ SatG g F pre
  | .fold k i, pre, hc, hs => by
    unfold ITree.check foldAt at hc
    revert hc
    cases e1 : nth ps k with
    | none => intro hc; exact Bool.noConfusion hc
    | some πl =>
      cases e2 : nth tg i with
      | none => intro hc; exact Bool.noConfusion hc
      | some t =>
        intro hc
        exact htg t (nth_mem e2)
          (fold_step2 hG (List.all_eq_true.mp hps πl (nth_mem e1)) hc hs)
  | .node v l r, pre, hc, hs => by
    unfold ITree.check at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨hv, hl⟩, hr⟩ := hc
    rcases satG_split v (of_decide_eq_true hv) hs with h | h
    · exact itree_kill hG hps tg htg l _ hl h
    · exact itree_kill hG hps tg htg r _ hr h

abbrev Entry := List Lit × Option ITree

def entryOK (ps : List (List Nat)) (tg : List (List Lit)) : Entry → Bool
  | (_, none) => true
  | (pre, some T) => T.check ps tg pre

def pres (L : List Entry) : List (List Lit) := L.map Prod.fst

def dratOf : Entry → List (List Lit)
  | (pre, none) => [pre]
  | (_, some _) => []

def dratCubes (Ls : List (List Entry)) : List (List Lit) :=
  Ls.flatMap fun L => L.flatMap dratOf

def Chain (ps : List (List Nat)) : List (List Entry) → Prop
  | [] => True
  | [L] => L.all (entryOK ps []) = true
  | L :: M :: rest => L.all (entryOK ps (pres M)) = true ∧ Chain ps (M :: rest)

theorem all_app {α : Type} {p : α → Bool} {a b : List α} (ha : a.all p = true)
    (hb : b.all p = true) : (a ++ b).all p = true := by
  rw [List.all_append, ha, hb]
  rfl

theorem level_kill {g : List Bool} {F : CNF} (hG : Good g F) {ps : List (List Nat)}
    (hps : ps.all (permGood g) = true) (tg : List (List Lit))
    (htg : ∀ t ∈ tg, ¬ SatG g F t) (L : List Entry) (hL : L.all (entryOK ps tg) = true)
    (hD : ∀ e ∈ L, ∀ c ∈ dratOf e, ¬ Satisfiable (F ++ units c)) :
    ∀ e ∈ L, ¬ SatG g F e.1 := by
  intro e he hs
  have hc := List.all_eq_true.mp hL e he
  revert hc hs
  rcases e with ⟨pre, _ | T⟩
  · intro hs _
    exact hD _ he pre (List.mem_singleton_self _) (satG_cnf hs)
  · intro hs hc
    exact itree_kill hG hps tg htg T pre hc hs

theorem drat_mem {Ls : List (List Entry)} {L : List Entry} (hL : L ∈ Ls) {e : Entry}
    (he : e ∈ L) {c : List Lit} (hc : c ∈ dratOf e) : c ∈ dratCubes Ls :=
  List.mem_flatMap.mpr ⟨L, hL, List.mem_flatMap.mpr ⟨e, he, hc⟩⟩

/-- PROVED (choice-free) where the axiom line below says so. -/
theorem chain_kill {g : List Bool} {F : CNF} (hG : Good g F) {ps : List (List Nat)}
    (hps : ps.all (permGood g) = true) :
    ∀ (L : List Entry) (rest : List (List Entry)), Chain ps (L :: rest) →
      (∀ c ∈ dratCubes (L :: rest), ¬ Satisfiable (F ++ units c)) →
      ∀ e ∈ L, ¬ SatG g F e.1
  | L, [], hch, hD =>
    level_kill hG hps [] (fun _ h => absurd h List.not_mem_nil) L hch
      (fun e he c hc => hD c (drat_mem List.mem_cons_self he hc))
  | L, M :: rest, hch, hD => by
    have hM := chain_kill hG hps M rest hch.2
      (fun c hc => hD c (by
        unfold dratCubes at hc ⊢
        exact List.mem_flatMap.mpr (by
          obtain ⟨L', hL', h'⟩ := List.mem_flatMap.mp hc
          exact ⟨L', List.mem_cons_of_mem _ hL', h'⟩)))
    refine level_kill hG hps (pres M) (fun t ht => ?_) L hch.1
      (fun e he c hc => hD c (drat_mem List.mem_cons_self he hc))
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact hM e he

/-- No residual with K-vector g when the first level holds the empty cube. -/
theorem none_of_chain {g : List Bool} {F : CNF} (hG : Good g F) {ps : List (List Nat)}
    (hps : ps.all (permGood g) = true) (T : Option ITree)
    (L : List Entry) (rest : List (List Entry)) (h0 : ([], T) ∈ L) (hch : Chain ps (L :: rest))
    (hD : ∀ c ∈ dratCubes (L :: rest), ¬ Satisfiable (F ++ units c)) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ kvec X = g :=
  none_of_kill hG (chain_kill hG hps L rest hch hD _ h0)

end SymCert
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.SymCert.nth_mem
#print axioms Matrix99.Z2Block.SymCert.fold_step2
#print axioms Matrix99.Z2Block.SymCert.itree_kill
#print axioms Matrix99.Z2Block.SymCert.level_kill
#print axioms Matrix99.Z2Block.SymCert.chain_kill
#print axioms Matrix99.Z2Block.SymCert.none_of_chain
#print axioms Matrix99.Z2Block.SymCert.all_app
