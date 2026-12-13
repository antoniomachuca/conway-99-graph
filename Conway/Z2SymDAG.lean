/-
  Conway/Z2SymDAG.lean

  Chunked Array DAG symmetry certificates with Nat bit-packed cubes and certified blocking-clause
  support.  Generalizes Conway/Z2SymCert.lean:

  1. Chunked Array DAG (Fam. 187):
     Nodes are stored in `dag : Array (Array DAGNode)` with chunk size `dB > 0`; global index `id`
     maps to `(id / dB, id % dB)` (`chunkGet?`), reducing kernel lookup from O(N) to O(N/dB + dB).
     Permutations are likewise stored in `ps : Array (Array (List Nat))` with chunk size `pB > 0`.
     Acyclicity is enforced per fold edge by `tgt < myId` (reverse topological order: leaves have
     smaller IDs, root has the largest ID), removing rigid level-by-level `Chain` boilerplate and
     allowing arbitrary DAG sharing across levels.

  2. Bit-packed cubes in Nat (Fam. 189):
     Each literal `l` with `1 ≤ |l| < 2^20` (`litMaxVar = 1048576`, covering all 963,144 vars of
     `Z2K_base.cnf`) is packed into 21 bits: `code = |l| * 2 + (1 if l > 0 else 0) < 2^21`
     (`litBase = 2097152`).  A cube `[l_0, ..., l_{m-1}]` packs as a single `Nat`
     `code(l_0) + litBase * (code(l_1) + ...)`, with empty cube `0`.  Fold verification
     (`litsOKPacked`, `memPacked`) and split-tree extension (`pushPos`, `pushNeg`) operate directly
     on `Nat` without intermediate `List Lit` / `Int` allocations.

  3. Certified blocking-clause hook (for SAT+CAS):
     Each `.drat extraIds` leaf indexes into a `bank : Array Clause` of blocking clauses proved
     sound on flip-invariant Conway residuals (`SoundClause g cl`).  When `bank = #[]` and
     `extraIds = []`, the leaf obligation simplifies to the pure-DRAT condition
     `¬ Satisfiable (F ++ units c)` (`none_of_dag_pure`).

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line is a
  subset of [propext, Quot.sound].
-/
import Conway.Z2SymCert

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block
namespace SymDAG
open SymTree SymCert KType KTypeV2 KTypeNF Cuts

/-! ## Bit-packed literals and cubes in `Nat` (Fam. 189) -/

/-- Number of codes per literal slot: `2^21 = 2097152`. -/
def litBase : Nat := 2097152

/-- Strict upper bound on variable indices: `2^20 = 1048576`. -/
def litMaxVar : Nat := 1048576

def packPos (v : Nat) : Nat := v * 2 + 1
def packNeg (v : Nat) : Nat := v * 2

def packLit (l : Lit) : Nat :=
  if 0 < l then l.toNat * 2 + 1 else (-l).toNat * 2

def decodeLit (code : Nat) : Lit :=
  if code % 2 == 1 then ((code / 2 : Nat) : Int) else -((code / 2 : Nat) : Int)

def packCube : List Lit → Nat
  | [] => 0
  | l :: ls => packLit l + litBase * packCube ls

def unpackCube (n : Nat) : List Lit :=
  if n = 0 then []
  else decodeLit (n % litBase) :: unpackCube (n / litBase)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by decide)

def pushPos (v n : Nat) : Nat := packPos v + litBase * n
def pushNeg (v n : Nat) : Nat := packNeg v + litBase * n

theorem unpackCube_zero : unpackCube 0 = [] := by
  unfold unpackCube
  rfl

theorem unpackCube_push {code n : Nat} (hpos : 0 < code) (hlt : code < litBase) :
    unpackCube (code + litBase * n) = decodeLit code :: unpackCube n := by
  have hne : code + litBase * n ≠ 0 := by omega
  have hmod : (code + litBase * n) % litBase = code := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hdiv : (code + litBase * n) / litBase = n := by
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < litBase), Nat.div_eq_of_lt hlt, Nat.zero_add]
  conv => lhs; unfold unpackCube
  rw [if_neg hne, hmod, hdiv]

theorem decodeLit_packPos {v : Nat} : decodeLit (packPos v) = (v : Int) := by
  unfold decodeLit packPos
  have h1 : (v * 2 + 1) % 2 = 1 := by omega
  have h2 : (v * 2 + 1) / 2 = v := by omega
  rw [h1, h2]
  rfl

theorem decodeLit_packNeg {v : Nat} : decodeLit (packNeg v) = -(v : Int) := by
  unfold decodeLit packNeg
  have h1 : (v * 2) % 2 = 0 := by omega
  have h2 : (v * 2) / 2 = v := by omega
  rw [h1, h2]
  rfl

theorem unpackCube_pushPos {v n : Nat} (hv : 0 < v) (hvu : v < litMaxVar) :
    unpackCube (pushPos v n) = (v : Int) :: unpackCube n := by
  unfold pushPos
  have hpos : 0 < packPos v := by unfold packPos; omega
  have hlt : packPos v < litBase := by unfold packPos litBase litMaxVar at *; omega
  rw [unpackCube_push hpos hlt, decodeLit_packPos]

theorem unpackCube_pushNeg {v n : Nat} (hv : 0 < v) (hvu : v < litMaxVar) :
    unpackCube (pushNeg v n) = -(v : Int) :: unpackCube n := by
  unfold pushNeg
  have hpos : 0 < packNeg v := by unfold packNeg; omega
  have hlt : packNeg v < litBase := by unfold packNeg litBase litMaxVar at *; omega
  rw [unpackCube_push hpos hlt, decodeLit_packNeg]

/-! ## Packed membership and primary-literal relabelling directly in `Nat` -/

def memPacked (src code : Nat) : Bool :=
  if src = 0 then false
  else (src % litBase == code) || memPacked (src / litBase) code
termination_by src
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by decide)

theorem memPacked_spec : ∀ (src code : Nat), memPacked src code = true →
    decodeLit code ∈ unpackCube src := by
  intro src
  induction src using Nat.strongRecOn with
  | ind n ih =>
    intro code h
    unfold memPacked at h
    unfold unpackCube
    cases Decidable.em (n = 0) with
    | inl hz =>
      rw [if_pos hz] at h
      exact Bool.noConfusion h
    | inr hne =>
      rw [if_neg hne] at h ⊢
      cases heq : (n % litBase == code) with
      | true =>
        have hce : n % litBase = code := beq_iff_eq.mp heq
        rw [hce]
        exact List.mem_cons_self
      | false =>
        rw [heq] at h
        have hlt : n / litBase < n := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide)
        exact List.mem_cons_of_mem _ (ih (n / litBase) hlt code h)

/-- Code represents a valid primary variable `Cnf.xvar y z` (`1 ≤ v ≤ 7056`). -/
def codeOK (code : Nat) : Bool :=
  let v := code / 2
  decide (0 < v) && okV v

def mapCode (π : Fin 14 → Fin 14) (code : Nat) : Nat :=
  let v := code / 2
  Cnf.xvar (rhoP π (vY v)) (rhoP π (vZ v)) * 2 + code % 2

def mapCodeF (π : Fin 14 → Fin 14) (code : Nat) : Nat :=
  let v := code / 2
  Cnf.xvar (flip84 (rhoP π (vY v))) (flip84 (rhoP π (vZ v))) * 2 + code % 2

theorem decodeLit_odd {code : Nat} (h : (code % 2 == 1) = true) :
    decodeLit code = ((code / 2 : Nat) : Int) := by
  unfold decodeLit
  rw [h]
  rfl

theorem decodeLit_even {code : Nat} (h : (code % 2 == 1) = false) :
    decodeLit code = -((code / 2 : Nat) : Int) := by
  unfold decodeLit
  rw [h]
  rfl

theorem litV_decodeLit {code : Nat} (hv : 0 < code / 2) :
    litV (decodeLit code) = code / 2 := by
  unfold litV
  cases hm : (code % 2 == 1) with
  | true =>
    rw [decodeLit_odd hm]
    have hp : (0 : Int) < ((code / 2 : Nat) : Int) := by omega
    rw [if_pos hp]
    rfl
  | false =>
    rw [decodeLit_even hm]
    have hn : ¬ ((0 : Int) < -((code / 2 : Nat) : Int)) := by omega
    rw [if_neg hn, Int.neg_neg]
    rfl

theorem decodeLit_ne_zero {code : Nat} (hv : 0 < code / 2) : decodeLit code ≠ 0 := by
  cases hm : (code % 2 == 1) with
  | true =>
    rw [decodeLit_odd hm]
    intro h
    have : code / 2 = 0 := Int.ofNat.inj h
    omega
  | false =>
    rw [decodeLit_even hm]
    intro h
    have h2 : ((code / 2 : Nat) : Int) = 0 := by
      have := congrArg Neg.neg h
      rw [Int.neg_neg] at this
      exact this
    have : code / 2 = 0 := Int.ofNat.inj h2
    omega

theorem litOK_of_codeOK {code : Nat} (h : codeOK code = true) :
    litOK (decodeLit code) = true := by
  unfold codeOK at h
  rw [Bool.and_eq_true] at h
  have hv : 0 < code / 2 := of_decide_eq_true h.1
  unfold litOK
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true (decodeLit_ne_zero hv), by rw [litV_decodeLit hv]; exact h.2⟩

theorem decodeLit_mapCode {π : Fin 14 → Fin 14} {code : Nat} (hv : 0 < code / 2) :
    decodeLit (mapCode π code) = mapLit π (decodeLit code) := by
  unfold mapCode mapLit withSign Cnf.xl
  dsimp only
  rw [litV_decodeLit hv]
  have hmod : (Cnf.xvar (rhoP π (vY (code / 2))) (rhoP π (vZ (code / 2))) * 2 + code % 2) % 2 =
      code % 2 := by omega
  have hdiv : (Cnf.xvar (rhoP π (vY (code / 2))) (rhoP π (vZ (code / 2))) * 2 + code % 2) / 2 =
      Cnf.xvar (rhoP π (vY (code / 2))) (rhoP π (vZ (code / 2))) := by omega
  cases hm : (code % 2 == 1) with
  | true =>
    have hm' : ((Cnf.xvar (rhoP π (vY (code / 2))) (rhoP π (vZ (code / 2))) * 2 + code % 2) % 2 == 1) =
        true := by rw [hmod]; exact hm
    rw [decodeLit_odd hm', hdiv, decodeLit_odd hm]
    have hp : (0 : Int) < ((code / 2 : Nat) : Int) := by omega
    rw [if_pos hp]
  | false =>
    have hm' : ((Cnf.xvar (rhoP π (vY (code / 2))) (rhoP π (vZ (code / 2))) * 2 + code % 2) % 2 == 1) =
        false := by rw [hmod]; exact hm
    rw [decodeLit_even hm', hdiv, decodeLit_even hm]
    have hn : ¬ ((0 : Int) < -((code / 2 : Nat) : Int)) := by omega
    rw [if_neg hn]

theorem decodeLit_mapCodeF {π : Fin 14 → Fin 14} {code : Nat} (hv : 0 < code / 2) :
    decodeLit (mapCodeF π code) = mapLitF π (decodeLit code) := by
  unfold mapCodeF mapLitF withSign Cnf.xl
  dsimp only
  rw [litV_decodeLit hv]
  have hmod : (Cnf.xvar (flip84 (rhoP π (vY (code / 2)))) (flip84 (rhoP π (vZ (code / 2)))) * 2 +
      code % 2) % 2 = code % 2 := by omega
  have hdiv : (Cnf.xvar (flip84 (rhoP π (vY (code / 2)))) (flip84 (rhoP π (vZ (code / 2)))) * 2 +
      code % 2) / 2 =
      Cnf.xvar (flip84 (rhoP π (vY (code / 2)))) (flip84 (rhoP π (vZ (code / 2)))) := by omega
  cases hm : (code % 2 == 1) with
  | true =>
    have hm' : ((Cnf.xvar (flip84 (rhoP π (vY (code / 2)))) (flip84 (rhoP π (vZ (code / 2)))) * 2 +
        code % 2) % 2 == 1) = true := by rw [hmod]; exact hm
    rw [decodeLit_odd hm', hdiv, decodeLit_odd hm]
    have hp : (0 : Int) < ((code / 2 : Nat) : Int) := by omega
    rw [if_pos hp]
  | false =>
    have hm' : ((Cnf.xvar (flip84 (rhoP π (vY (code / 2)))) (flip84 (rhoP π (vZ (code / 2)))) * 2 +
        code % 2) % 2 == 1) = false := by rw [hmod]; exact hm
    rw [decodeLit_even hm', hdiv, decodeLit_even hm]
    have hn : ¬ ((0 : Int) < -((code / 2 : Nat) : Int)) := by omega
    rw [if_neg hn]

/-- Every literal of packed cube `t` maps under `π` (directly or through `flip84`) into `src`. -/
def litsOKPacked (π : Fin 14 → Fin 14) (src t : Nat) : Bool :=
  if t = 0 then true
  else
    let code := t % litBase
    codeOK code && (memPacked src (mapCode π code) || memPacked src (mapCodeF π code)) &&
      litsOKPacked π src (t / litBase)
termination_by t
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by decide)

theorem fold_step_packed {g : List Bool} {F : CNF} (hG : Good g F)
    {πl : List Nat} (hp : permGood g πl = true) {src t : Nat}
    (h : litsOKPacked (permF πl) src t = true)
    (hs : SatG g F (unpackCube src)) : SatG g F (unpackCube t) := by
  unfold permGood at hp
  rw [Bool.and_eq_true] at hp
  obtain ⟨hok, hfix⟩ := hp
  obtain ⟨X, hC, hk, _, hsrc⟩ := hs
  have hC' := pull_flipConway hC (permF πl) hok
  have hk' := ktype_pull hC (permF πl) hok hfix hk
  refine ⟨pullX X (rhoP (permF πl)), hC', hk', hG _ hC' hk', ?_⟩
  have hgoal : ∀ n : Nat, litsOKPacked (permF πl) src n = true →
      (unpackCube n).all (evalLit (tau (pullX X (rhoP (permF πl))))) = true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      unfold litsOKPacked at hm
      unfold unpackCube
      cases Decidable.em (m = 0) with
      | inl hz =>
        rw [if_pos hz]
        rfl
      | inr hne =>
        rw [if_neg hne] at hm ⊢
        rw [Bool.and_eq_true, Bool.and_eq_true] at hm
        obtain ⟨⟨hcok, hmem⟩, hrest⟩ := hm
        have hlt : m / litBase < m := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide)
        have htail := ih (m / litBase) hlt hrest
        rw [List.all_cons, htail, Bool.and_true]
        generalize hcode : m % litBase = code at hcok hmem ⊢
        have hlok : litOK (decodeLit code) = true := litOK_of_codeOK hcok
        have hv : 0 < code / 2 := by
          unfold codeOK at hcok
          rw [Bool.and_eq_true] at hcok
          exact of_decide_eq_true hcok.1
        rw [Bool.or_eq_true] at hmem
        rcases hmem with h1 | h2
        · rw [pull_lit hC _ hok hlok, ← decodeLit_mapCode hv]
          exact List.all_eq_true.mp hsrc _ (memPacked_spec src _ h1)
        · rw [pull_litF hC _ hok hlok, ← decodeLit_mapCodeF hv]
          exact List.all_eq_true.mp hsrc _ (memPacked_spec src _ h2)
  exact hgoal t h

/-! ## Certified blocking-clause hook (SAT+CAS) -/

/-- A single clause that holds on every flip-invariant Conway residual with K-vector `g`. -/
def SoundClause (g : List Bool) (cl : Clause) : Prop :=
  ∀ Y : Matrix 84 84, FlipConway Y → kvec Y = g → evalClause (tau Y) cl = true

theorem good_append {g : List Bool} {F B : CNF} (hF : Good g F) (hB : Good g B) :
    Good g (F ++ B) := by
  intro Y hC hk
  rw [evalCNF_append, hF Y hC hk, hB Y hC hk]
  rfl

theorem evalCNF_cons_eq (τ : Nat → Bool) (cl : Clause) (F : CNF) :
    evalCNF τ (cl :: F) = (evalClause τ cl && evalCNF τ F) := by
  unfold evalCNF
  exact List.all_cons

theorem good_cons {g : List Bool} {cl : Clause} {F : CNF} (hcl : SoundClause g cl) (hF : Good g F) :
    Good g (cl :: F) := by
  intro Y hC hk
  rw [evalCNF_cons_eq, hcl Y hC hk, hF Y hC hk]
  rfl

/-- Resolve clause IDs against a clause bank; out-of-range IDs are ignored. -/
def selectClauses (bank : Array Clause) : List Nat → CNF
  | [] => []
  | i :: is =>
      match bank[i]? with
      | some cl => cl :: selectClauses bank is
      | none => selectClauses bank is

theorem evalCNF_selectClauses {g : List Bool} {bank : Array Clause}
    (hB : ∀ (i : Nat) (cl : Clause), bank[i]? = some cl → SoundClause g cl)
    {Y : Matrix 84 84} (hC : FlipConway Y) (hk : kvec Y = g) :
    ∀ ids : List Nat, evalCNF (tau Y) (selectClauses bank ids) = true
  | [] => rfl
  | i :: is => by
    unfold selectClauses
    cases he : bank[i]? with
    | none => exact evalCNF_selectClauses hB hC hk is
    | some cl =>
      rw [evalCNF_cons_eq, hB i cl he Y hC hk, evalCNF_selectClauses hB hC hk is]
      rfl

/-! ## Chunked `Array` DAG (Fam. 187) -/

inductive DTree where
  | fold : Nat → Nat → DTree
  | node : Nat → DTree → DTree → DTree

inductive NodeBody where
  | drat : List Nat → NodeBody
  | split : DTree → NodeBody

structure DAGNode where
  cube : Nat
  body : NodeBody

instance : Inhabited DAGNode := ⟨⟨0, .drat []⟩⟩

abbrev DAGChunks := Array (Array DAGNode)
abbrev PermChunks := Array (Array (List Nat))

/-- Two-level chunked lookup: `O(cs.size + B)` in the kernel. -/
def chunkGet? {α : Type} (cs : Array (Array α)) (B idx : Nat) : Option α :=
  match cs[idx / B]? with
  | none => none
  | some ch => ch[idx % B]?

theorem array_getElem?_lt {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  cases Nat.lt_or_ge i a.size with
  | inl hlt => exact hlt
  | inr hge =>
    have hn : a[i]? = none := Array.getElem?_eq_none hge
    rw [hn] at h
    cases h

theorem array_getElem?_mem {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    x ∈ a.toList := by
  have h1 : a.toList[i]? = some x := by rw [Array.getElem?_toList]; exact h
  exact List.mem_of_getElem? h1

/-- Leaf `fold k tgt`: strict DAG order `tgt < myId`, perm `k`, target node `tgt`. -/
def foldAt (ps : PermChunks) (pB : Nat) (dag : DAGChunks) (dB : Nat)
    (myId k : Nat) (pre : Nat) (tgt : Nat) : Bool :=
  decide (tgt < myId) &&
  match chunkGet? ps pB k, chunkGet? dag dB tgt with
  | some πl, some nd => litsOKPacked (permF πl) pre nd.cube
  | _, _ => false

namespace DTree

def check (ps : PermChunks) (pB : Nat) (dag : DAGChunks) (dB : Nat) (myId : Nat) :
    Nat → DTree → Bool
  | pre, fold k tgt => foldAt ps pB dag dB myId k pre tgt
  | pre, node v l r =>
      decide (0 < v) && decide (v < litMaxVar) &&
        check ps pB dag dB myId (pushPos v pre) l &&
        check ps pB dag dB myId (pushNeg v pre) r

end DTree

def nodeOK (ps : PermChunks) (pB : Nat) (dag : DAGChunks) (dB : Nat)
    (myId : Nat) (nd : DAGNode) : Bool :=
  match nd.body with
  | .drat _ => true
  | .split T => T.check ps pB dag dB myId nd.cube

/-- Check all nodes in chunk `c` of `dag` (indices `c * dB + j`). -/
def chunkOK (ps : PermChunks) (pB : Nat) (dag : DAGChunks) (dB : Nat) (c : Nat) : Bool :=
  match dag[c]? with
  | none => false
  | some ch =>
      (List.range ch.size).all fun j =>
        match ch[j]? with
        | none => false
        | some nd => nodeOK ps pB dag dB (c * dB + j) nd

/-- Check all permutations in chunk `c` of `ps`. -/
def permChunkOK (g : List Bool) (ps : PermChunks) (c : Nat) : Bool :=
  match ps[c]? with
  | none => false
  | some ch =>
      (List.range ch.size).all fun j =>
        match ch[j]? with
        | none => false
        | some πl => permGood g πl

/-- Every DRAT leaf `(unpacked_cube, extraIds)` in the DAG. -/
def dratLeaves (dag : DAGChunks) : List (List Lit × List Nat) :=
  dag.toList.flatMap fun ch =>
    ch.toList.flatMap fun nd =>
      match nd.body with
      | .drat ids => [(unpackCube nd.cube, ids)]
      | .split _ => []

/-- Unpacked cubes of all DRAT leaves (for pure-DRAT certificates with `extraIds = []`). -/
def dratCubes (dag : DAGChunks) : List (List Lit) :=
  (dratLeaves dag).map Prod.fst

/-! ## Soundness proofs (PROVED, choice-free) -/

theorem satG_push_split {g : List Bool} {F : CNF} {pre : Nat} {v : Nat}
    (hv : 0 < v) (hvu : v < litMaxVar) (h : SatG g F (unpackCube pre)) :
    SatG g F (unpackCube (pushPos v pre)) ∨ SatG g F (unpackCube (pushNeg v pre)) := by
  obtain ⟨X, hC, hk, hF, hp⟩ := h
  cases e : tau X v with
  | true =>
    refine Or.inl ⟨X, hC, hk, hF, ?_⟩
    rw [unpackCube_pushPos hv hvu, List.all_cons, evalLit_pos _ v hv, e, hp]
    rfl
  | false =>
    refine Or.inr ⟨X, hC, hk, hF, ?_⟩
    rw [unpackCube_pushNeg hv hvu, List.all_cons, evalLit_negv _ v hv, e, hp]
    rfl

theorem permGood_of_chunks {g : List Bool} {ps : PermChunks} {pB : Nat}
    (hps : ∀ c, c < ps.size → permChunkOK g ps c = true)
    {k : Nat} {πl : List Nat} (hk : chunkGet? ps pB k = some πl) :
    permGood g πl = true := by
  unfold chunkGet? at hk
  cases hc : ps[k / pB]? with
  | none => rw [hc] at hk; dsimp only at hk; cases hk
  | some ch =>
    rw [hc] at hk
    dsimp only at hk
    have hclt : k / pB < ps.size := array_getElem?_lt hc
    have hok := hps (k / pB) hclt
    unfold permChunkOK at hok
    rw [hc] at hok
    dsimp only at hok
    have hjlt : k % pB < ch.size := array_getElem?_lt hk
    have hjmem : k % pB ∈ List.range ch.size := List.mem_range.mpr hjlt
    have h1 := List.all_eq_true.mp hok (k % pB) hjmem
    rw [hk] at h1
    exact h1

theorem nodeOK_of_chunks {ps : PermChunks} {pB : Nat} {dag : DAGChunks} {dB : Nat}
    (hdag : ∀ c, c < dag.size → chunkOK ps pB dag dB c = true)
    {id : Nat} {nd : DAGNode} (hnd : chunkGet? dag dB id = some nd) :
    nodeOK ps pB dag dB id nd = true := by
  unfold chunkGet? at hnd
  cases hc : dag[id / dB]? with
  | none => rw [hc] at hnd; dsimp only at hnd; cases hnd
  | some ch =>
    rw [hc] at hnd
    dsimp only at hnd
    have hclt : id / dB < dag.size := array_getElem?_lt hc
    have hok := hdag (id / dB) hclt
    unfold chunkOK at hok
    rw [hc] at hok
    dsimp only at hok
    have hjlt : id % dB < ch.size := array_getElem?_lt hnd
    have hjmem : id % dB ∈ List.range ch.size := List.mem_range.mpr hjlt
    have h1 := List.all_eq_true.mp hok (id % dB) hjmem
    rw [hnd] at h1
    dsimp only at h1
    have hid : (id / dB) * dB + id % dB = id := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod id dB
    rw [hid] at h1
    exact h1

theorem dratLeaves_mem {dag : DAGChunks} {dB id : Nat} {cube : Nat} {ids : List Nat}
    (hnd : chunkGet? dag dB id = some ⟨cube, .drat ids⟩) :
    (unpackCube cube, ids) ∈ dratLeaves dag := by
  unfold chunkGet? at hnd
  cases hc : dag[id / dB]? with
  | none => rw [hc] at hnd; dsimp only at hnd; cases hnd
  | some ch =>
    rw [hc] at hnd
    dsimp only at hnd
    have hch : ch ∈ dag.toList := array_getElem?_mem hc
    have hmem : (⟨cube, .drat ids⟩ : DAGNode) ∈ ch.toList := array_getElem?_mem hnd
    unfold dratLeaves
    exact List.mem_flatMap.mpr ⟨ch, hch, List.mem_flatMap.mpr ⟨⟨cube, .drat ids⟩, hmem,
      List.mem_singleton_self _⟩⟩

theorem dtree_kill {g : List Bool} {F : CNF} (hG : Good g F)
    {ps : PermChunks} {pB : Nat}
    (hps : ∀ c, c < ps.size → permChunkOK g ps c = true)
    {dag : DAGChunks} {dB : Nat} {myId : Nat}
    (hprev : ∀ j < myId, ∀ nd, chunkGet? dag dB j = some nd → ¬ SatG g F (unpackCube nd.cube)) :
    ∀ (T : DTree) (pre : Nat), T.check ps pB dag dB myId pre = true →
      ¬ SatG g F (unpackCube pre)
  | .fold k tgt, pre, hc, hs => by
    unfold DTree.check foldAt at hc
    rw [Bool.and_eq_true] at hc
    obtain ⟨hlt, hbody⟩ := hc
    have hlt' : tgt < myId := of_decide_eq_true hlt
    revert hbody
    cases e1 : chunkGet? ps pB k with
    | none => intro hb; exact Bool.noConfusion hb
    | some πl =>
      cases e2 : chunkGet? dag dB tgt with
      | none => intro hb; exact Bool.noConfusion hb
      | some nd =>
        intro hb
        have hpg := permGood_of_chunks hps e1
        exact hprev tgt hlt' nd e2 (fold_step_packed hG hpg hb hs)
  | .node v l r, pre, hc, hs => by
    unfold DTree.check at hc
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hv, hvu⟩, hl⟩, hr⟩ := hc
    rcases satG_push_split (of_decide_eq_true hv) (of_decide_eq_true hvu) hs with h | h
    · exact dtree_kill hG hps hprev l _ hl h
    · exact dtree_kill hG hps hprev r _ hr h

/-- Every node in a valid chunked DAG is unsatisfiable with any flip-invariant Conway residual of
    K-vector `g`.  PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem dag_kill {g : List Bool} {F : CNF} (hG : Good g F)
    {ps : PermChunks} {pB : Nat}
    (hps : ∀ c, c < ps.size → permChunkOK g ps c = true)
    {dag : DAGChunks} {dB : Nat}
    (hdag : ∀ c, c < dag.size → chunkOK ps pB dag dB c = true)
    {bank : Array Clause}
    (hBank : ∀ (i : Nat) (cl : Clause), bank[i]? = some cl → SoundClause g cl)
    (hD : ∀ leaf ∈ dratLeaves dag,
      ¬ Satisfiable (F ++ selectClauses bank leaf.2 ++ units leaf.1)) :
    ∀ (id : Nat) (nd : DAGNode), chunkGet? dag dB id = some nd →
      ¬ SatG g F (unpackCube nd.cube) := by
  intro id
  induction id using Nat.strongRecOn with
  | ind n ih =>
    intro nd hnd hs
    have hok := nodeOK_of_chunks hdag hnd
    rcases nd with ⟨cube, body⟩
    cases body with
    | drat ids =>
      obtain ⟨X, hC, hk, hF, hcube⟩ := hs
      have hsat : Satisfiable (F ++ selectClauses bank ids ++ units (unpackCube cube)) := by
        refine ⟨tau X, ?_⟩
        rw [evalCNF_append, evalCNF_append, hF,
          evalCNF_selectClauses hBank hC hk ids, evalCNF_units, hcube]
        rfl
      exact hD (unpackCube cube, ids) (dratLeaves_mem hnd) hsat
    | split T =>
      exact dtree_kill hG hps ih T cube hok hs

/-- No flip-invariant Conway residual with K-vector `g` when the DAG contains a root node with
    empty packed cube `0`.  PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem none_of_dag {g : List Bool} {F : CNF} (hG : Good g F)
    {ps : PermChunks} {pB : Nat}
    (hps : ∀ c, c < ps.size → permChunkOK g ps c = true)
    {dag : DAGChunks} {dB : Nat}
    (hdag : ∀ c, c < dag.size → chunkOK ps pB dag dB c = true)
    {bank : Array Clause}
    (hBank : ∀ (i : Nat) (cl : Clause), bank[i]? = some cl → SoundClause g cl)
    (hD : ∀ leaf ∈ dratLeaves dag,
      ¬ Satisfiable (F ++ selectClauses bank leaf.2 ++ units leaf.1))
    {rootId : Nat} {rootNd : DAGNode}
    (hroot : chunkGet? dag dB rootId = some rootNd)
    (hcube : rootNd.cube = 0) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ kvec X = g := by
  have h := dag_kill hG hps hdag hBank hD rootId rootNd hroot
  rw [hcube, unpackCube_zero] at h
  exact none_of_kill hG h

/-- Pure-DRAT specialisation (empty blocking-clause bank): leaf obligation is
    `∀ c ∈ dratCubes dag, ¬ Satisfiable (F ++ units c)`.
    PROVED (choice-free), axioms `[propext, Quot.sound]`. -/
theorem none_of_dag_pure {g : List Bool} {F : CNF} (hG : Good g F)
    {ps : PermChunks} {pB : Nat}
    (hps : ∀ c, c < ps.size → permChunkOK g ps c = true)
    {dag : DAGChunks} {dB : Nat}
    (hdag : ∀ c, c < dag.size → chunkOK ps pB dag dB c = true)
    (hD : ∀ c ∈ dratCubes dag, ¬ Satisfiable (F ++ units c))
    {rootId : Nat} {rootNd : DAGNode}
    (hroot : chunkGet? dag dB rootId = some rootNd)
    (hcube : rootNd.cube = 0) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ kvec X = g := by
  have hBank : ∀ (i : Nat) (cl : Clause), (#[] : Array Clause)[i]? = some cl → SoundClause g cl := by
    intro i cl hi
    have hlt := array_getElem?_lt hi
    exact absurd hlt (Nat.not_lt_zero i)
  have hD' : ∀ leaf ∈ dratLeaves dag,
      ¬ Satisfiable (F ++ selectClauses #[] leaf.2 ++ units leaf.1) := by
    intro leaf hleaf
    have hsel : selectClauses #[] leaf.2 = [] := by
      induction leaf.2 with
      | nil => rfl
      | cons i is ih =>
        unfold selectClauses
        have hn : (#[] : Array Clause)[i]? = none := Array.getElem?_eq_none (Nat.zero_le i)
        rw [hn]
        exact ih
    rw [hsel, List.append_nil]
    exact hD leaf.1 (List.mem_map.mpr ⟨leaf, hleaf, rfl⟩)
  exact none_of_dag hG hps hdag hBank hD' hroot hcube

/-! ## Balanced range combinators for assembling many chunk proofs without quadratic `rw` -/

def RangeOK (P : Nat → Prop) (lo hi : Nat) : Prop :=
  ∀ c, lo ≤ c → c < hi → P c

theorem range_empty {P : Nat → Prop} (lo : Nat) : RangeOK P lo lo := by
  intro c h1 h2
  exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl lo)

theorem range_single {P : Nat → Prop} {c : Nat} (h : P c) : RangeOK P c (c + 1) := by
  intro k h1 h2
  have heq : k = c := Nat.le_antisymm (Nat.le_of_lt_succ h2) h1
  rw [heq]
  exact h

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : RangeOK P lo mid) (h2 : RangeOK P mid hi) : RangeOK P lo hi := by
  intro c hlo hhi
  cases Nat.lt_or_ge c mid with
  | inl hlt => exact h1 c hlo hlt
  | inr hge => exact h2 c hge hhi

theorem all_of_range {P : Nat → Prop} {n : Nat} (h : RangeOK P 0 n) : ∀ c, c < n → P c :=
  fun c hc => h c (Nat.zero_le c) hc

end SymDAG
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.SymDAG.unpackCube_push
#print axioms Matrix99.Z2Block.SymDAG.unpackCube_pushPos
#print axioms Matrix99.Z2Block.SymDAG.unpackCube_pushNeg
#print axioms Matrix99.Z2Block.SymDAG.memPacked_spec
#print axioms Matrix99.Z2Block.SymDAG.fold_step_packed
#print axioms Matrix99.Z2Block.SymDAG.evalCNF_selectClauses
#print axioms Matrix99.Z2Block.SymDAG.dtree_kill
#print axioms Matrix99.Z2Block.SymDAG.dag_kill
#print axioms Matrix99.Z2Block.SymDAG.none_of_dag
#print axioms Matrix99.Z2Block.SymDAG.none_of_dag_pure
#print axioms Matrix99.Z2Block.SymDAG.range_split
