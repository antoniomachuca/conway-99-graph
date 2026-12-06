/-
  Conway/R00CVReduce.lean

  Wave 7, Track C (Criterion 3, item 9).  A Lean model of `reduce_by`
  (engine2_d1_v5b.cpp lines 2634-2662) and a proof that the model satisfies the hypothesis
  `hcov` of `Z2R00CombCuts.reduce_cover` / `d0_reduce` / `d1_reduce` / `d01_chain`.

  The model, line by line:
  * `codeKey σ I x q s` is the 84-entry key `k` of one group element `g = σ`: for each placed
    orbit `w` (I w = true) the code writes `k[g.o[w]] = q w` and
    `k[42 + g.o[w]] = eta[x] · eta[w] · s w`; other positions keep the value 0.  Since `g.o` is
    the bijection `σ.sig`, position `v` receives the value at `w = σ.sigInv v` when that orbit is
    placed, and 0 otherwise.
  * `bestOf lt key Ms` is the loop `for g in Mgrp: if (!have || k < best) best = k`; only the
    fact that the result is the key of some element of `Ms` is used, never minimality, so the
    lexicographic order `lt` is a parameter.
  * `dedupKeep best seen cs` is `if (seen.insert(best).second) out.push_back(ch)`.
  * `reduceBy` adds the early return `children.size() <= 1 || Mgrp.size() <= 1`.

  Results:
  * `dedupKeep_cover`: every child has a kept child with the same key.
  * `bestOf_mem`: on a nonempty list the best key is the key of a list element.
  * `reduceBy_cover`: for every child c there are g1, g2 ∈ Ms and a kept c' with
    key g1 c = key g2 c'.
  * `keyEq_of_codeKey`: equal code keys of σ1, σ2 that preserve I give `KeyEq`.
  * `hcov_of_reduceBy`: the `hcov` hypothesis, with Ch = "agrees on I with a child in the list"
    and Kept = "is a kept child", given that every element of the list `Ms` satisfies `M` and
    preserves I, and that `Ms` is nonempty.

  What is not modelled (written argument in PROOFS.md §9): that `placed[0..n)` is the set I,
  that the code's `Mgrp` lists exactly elements satisfying `hM`, that the identity is in `Mgrp`
  (so `Ms ≠ []`), that `make_group_elem` is `mkSym`, and `hch`.

  Status: each theorem is PROVED with the axiom set printed by the `#print axioms` lines at the
  end of the file (recorded in the Track C REPORT.md).
-/
import Conway.Z2R00CombCuts

namespace Matrix99
namespace R00CVReduce
open Z2R00CombCuts

/-! ## Generic model of the deduplication and of the best-key loop -/

section generic
variable {α κ β : Type} [DecidableEq κ]

/-- `if (seen.insert(best).second) out.push_back(ch)`, over the children in order. -/
def dedupKeep (best : α → κ) : List κ → List α → List α
  | _, [] => []
  | seen, c :: cs =>
      if best c ∈ seen then dedupKeep best seen cs
      else c :: dedupKeep best (best c :: seen) cs

theorem dedupKeep_sub (best : α → κ) :
    ∀ (seen : List κ) (cs : List α) (c : α), c ∈ dedupKeep best seen cs → c ∈ cs
  | _, [], c, h => by simp [dedupKeep] at h
  | seen, d :: cs, c, h => by
      unfold dedupKeep at h
      by_cases hd : best d ∈ seen
      · rw [if_pos hd] at h
        exact List.mem_cons_of_mem d (dedupKeep_sub best seen cs c h)
      · rw [if_neg hd] at h
        rcases List.mem_cons.mp h with e | h'
        · rw [e]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem d (dedupKeep_sub best _ cs c h')

/-- Invariant: every child either has its key in `seen` already, or a kept child with the
    same key. -/
theorem dedupKeep_cover_aux (best : α → κ) :
    ∀ (seen : List κ) (cs : List α) (c : α), c ∈ cs →
      best c ∈ seen ∨ ∃ c' ∈ dedupKeep best seen cs, best c' = best c
  | _, [], c, h => by simp at h
  | seen, d :: cs, c, h => by
      unfold dedupKeep
      by_cases hd : best d ∈ seen
      · rw [if_pos hd]
        rcases List.mem_cons.mp h with e | h'
        · left; rw [e]; exact hd
        · exact dedupKeep_cover_aux best seen cs c h'
      · rw [if_neg hd]
        rcases List.mem_cons.mp h with e | h'
        · right; exact ⟨d, List.mem_cons_self, by rw [e]⟩
        · rcases dedupKeep_cover_aux best (best d :: seen) cs c h' with hs | ⟨c', hc', he⟩
          · rcases List.mem_cons.mp hs with e | hs'
            · right; exact ⟨d, List.mem_cons_self, e.symm⟩
            · left; exact hs'
          · right; exact ⟨c', List.mem_cons_of_mem d hc', he⟩

theorem dedupKeep_cover (best : α → κ) (cs : List α) (c : α) (h : c ∈ cs) :
    ∃ c' ∈ dedupKeep best [] cs, best c' = best c := by
  rcases dedupKeep_cover_aux best [] cs c h with hs | hc
  · simp at hs
  · exact hc

/-- `for g in rest: if (k_g < best) best = k_g`. -/
def bestAux (lt : κ → κ → Bool) (key : β → κ) : κ → List β → κ
  | acc, [] => acc
  | acc, g :: gs => bestAux lt key (if lt (key g) acc then key g else acc) gs

/-- The first element sets `best` (`!have`), the rest go through `bestAux`. -/
def bestOf (lt : κ → κ → Bool) (key : β → κ) : List β → Option κ
  | [] => none
  | g :: gs => some (bestAux lt key (key g) gs)

omit [DecidableEq κ] in
theorem bestAux_mem (lt : κ → κ → Bool) (key : β → κ) :
    ∀ (acc : κ) (gs : List β), bestAux lt key acc gs = acc ∨
      ∃ g ∈ gs, bestAux lt key acc gs = key g
  | acc, [] => Or.inl rfl
  | acc, g :: gs => by
      unfold bestAux
      rcases bestAux_mem lt key (if lt (key g) acc then key g else acc) gs with e | ⟨g', hg', e⟩
      · by_cases hl : lt (key g) acc = true
        · rw [if_pos hl] at e ⊢
          right; exact ⟨g, List.mem_cons_self, e⟩
        · rw [if_neg hl] at e ⊢
          left; exact e
      · right; exact ⟨g', List.mem_cons_of_mem g hg', e⟩

omit [DecidableEq κ] in
theorem bestOf_mem (lt : κ → κ → Bool) (key : β → κ) (Ms : List β) (k : κ)
    (h : bestOf lt key Ms = some k) : ∃ g ∈ Ms, k = key g := by
  cases Ms with
  | nil => simp [bestOf] at h
  | cons g gs =>
      simp only [bestOf, Option.some.injEq] at h
      rcases bestAux_mem lt key (key g) gs with e | ⟨g', hg', e⟩
      · exact ⟨g, List.mem_cons_self, by rw [← h, e]⟩
      · exact ⟨g', List.mem_cons_of_mem g hg', by rw [← h, e]⟩

omit [DecidableEq κ] in
theorem bestOf_isSome (lt : κ → κ → Bool) (key : β → κ) (Ms : List β) (hM : Ms ≠ []) :
    ∃ k, bestOf lt key Ms = some k := by
  cases Ms with
  | nil => exact absurd rfl hM
  | cons g gs => exact ⟨_, rfl⟩

/-- The model of `reduce_by`: early return, otherwise dedup by the best key. -/
def reduceBy (lt : κ → κ → Bool) (key : β → α → κ) (Ms : List β) (cs : List α) : List α :=
  if cs.length ≤ 1 ∨ Ms.length ≤ 1 then cs
  else dedupKeep (fun c => bestOf lt (fun g => key g c) Ms) [] cs

theorem reduceBy_cover (lt : κ → κ → Bool) (key : β → α → κ) (Ms : List β) (hM : Ms ≠ [])
    (cs : List α) (c : α) (hc : c ∈ cs) :
    ∃ g1 ∈ Ms, ∃ g2 ∈ Ms, ∃ c' ∈ reduceBy lt key Ms cs, key g1 c = key g2 c' := by
  unfold reduceBy
  by_cases he : cs.length ≤ 1 ∨ Ms.length ≤ 1
  · rw [if_pos he]
    cases Ms with
    | nil => exact absurd rfl hM
    | cons g gs => exact ⟨g, List.mem_cons_self, g, List.mem_cons_self, c, hc, rfl⟩
  · rw [if_neg he]
    obtain ⟨c', hc', hb⟩ := dedupKeep_cover (fun c => bestOf lt (fun g => key g c) Ms) cs c hc
    obtain ⟨k, hk⟩ := bestOf_isSome lt (fun g => key g c) Ms hM
    have hk' : bestOf lt (fun g => key g c') Ms = some k := by rw [hb]; exact hk
    obtain ⟨g1, hg1, e1⟩ := bestOf_mem lt (fun g => key g c) Ms k hk
    obtain ⟨g2, hg2, e2⟩ := bestOf_mem lt (fun g => key g c') Ms k hk'
    exact ⟨g1, hg1, g2, hg2, c', hc', by rw [← e1, ← e2]⟩

end generic

/-! ## The code key and `KeyEq` -/

/-- `q`-half of the code key at position `v`. -/
def keyQv (σ : SignedSym) (I : Fin 42 → Bool) (q : Fin 42 → Nat) (v : Fin 42) : Int :=
  if I (σ.sigInv v) = true then (q (σ.sigInv v) : Int) else 0

/-- `s`-half of the code key at position `42 + v`. -/
def keySv (σ : SignedSym) (I : Fin 42 → Bool) (x : Fin 42) (s : Fin 42 → Int) (v : Fin 42) :
    Int :=
  if I (σ.sigInv v) = true then σ.eta x * σ.eta (σ.sigInv v) * s (σ.sigInv v) else 0

/-- The 84-entry key of `reduce_by` for one group element (positions 0..41, then 42..83). -/
def codeKey (σ : SignedSym) (I : Fin 42 → Bool) (x : Fin 42) (q : Fin 42 → Nat)
    (s : Fin 42 → Int) : List Int :=
  (List.finRange 42).map (keyQv σ I q) ++ (List.finRange 42).map (keySv σ I x s)

theorem codeKey_eq_pointwise {σ1 σ2 : SignedSym} {I : Fin 42 → Bool} {x : Fin 42}
    {q q' : Fin 42 → Nat} {s s' : Fin 42 → Int}
    (h : codeKey σ1 I x q s = codeKey σ2 I x q' s') (v : Fin 42) :
    keyQv σ1 I q v = keyQv σ2 I q' v ∧ keySv σ1 I x s v = keySv σ2 I x s' v := by
  unfold codeKey at h
  have hl : ((List.finRange 42).map (keyQv σ1 I q)).length =
      ((List.finRange 42).map (keyQv σ2 I q')).length := by simp
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  exact ⟨List.map_inj_left.mp h1 v (List.mem_finRange v),
    List.map_inj_left.mp h2 v (List.mem_finRange v)⟩

/-- σ maps `I` onto itself (the first conjunct of `InStab`). -/
def PresI (σ : SignedSym) (I : Fin 42 → Bool) : Prop := ∀ o, I (σ.sig o) = I o

theorem presI_inv {σ : SignedSym} {I : Fin 42 → Bool} (h : PresI σ I) (v : Fin 42) :
    I (σ.sigInv v) = I v := by
  have := h (σ.sigInv v)
  rw [σ.sig_r] at this
  exact this.symm

/-- Equal code keys of two elements preserving `I` give `KeyEq`. -/
theorem keyEq_of_codeKey {σ1 σ2 : SignedSym} {I : Fin 42 → Bool} {x : Fin 42}
    {q q' : Fin 42 → Nat} {s s' : Fin 42 → Int} (h1 : PresI σ1 I) (h2 : PresI σ2 I)
    (h : codeKey σ1 I x q s = codeKey σ2 I x q' s') : KeyEq σ1 σ2 I x q s q' s' := by
  intro w hw
  obtain ⟨hq, hs⟩ := codeKey_eq_pointwise h w
  have i1 : I (σ1.sigInv w) = true := by rw [presI_inv h1]; exact hw
  have i2 : I (σ2.sigInv w) = true := by rw [presI_inv h2]; exact hw
  unfold keyQv at hq
  unfold keySv at hs
  rw [if_pos i1, if_pos i2] at hq
  rw [if_pos i1, if_pos i2] at hs
  exact ⟨Int.ofNat.inj hq, hs⟩

/-- The code key depends only on the values on `I`. -/
theorem codeKey_congr (σ : SignedSym) {I : Fin 42 → Bool} (x : Fin 42)
    {q q' : Fin 42 → Nat} {s s' : Fin 42 → Int}
    (h : ∀ w, I w = true → q w = q' w ∧ s w = s' w) :
    codeKey σ I x q s = codeKey σ I x q' s' := by
  unfold codeKey
  have hq : (List.finRange 42).map (keyQv σ I q) = (List.finRange 42).map (keyQv σ I q') := by
    apply List.map_inj_left.mpr
    intro v _
    unfold keyQv
    by_cases hv : I (σ.sigInv v) = true
    · rw [if_pos hv, if_pos hv, (h _ hv).1]
    · rw [if_neg hv, if_neg hv]
  have hs : (List.finRange 42).map (keySv σ I x s) = (List.finRange 42).map (keySv σ I x s') := by
    apply List.map_inj_left.mpr
    intro v _
    unfold keySv
    by_cases hv : I (σ.sigInv v) = true
    · rw [if_pos hv, if_pos hv, (h _ hv).2]
    · rw [if_neg hv, if_neg hv]
  rw [hq, hs]

/-! ## `hcov` for the model -/

/-- A child row (values used on `I` only). -/
abbrev Row := (Fin 42 → Nat) × (Fin 42 → Int)

/-- The `reduce_by` model on child rows of `x` over the placed set `I`. -/
def reduceRows (lt : List Int → List Int → Bool) (I : Fin 42 → Bool) (x : Fin 42)
    (Ms : List SignedSym) (cs : List Row) : List Row :=
  reduceBy lt (fun σ (c : Row) => codeKey σ I x c.1 c.2) Ms cs

/-- **`hcov` for `reduce_by`.**  If every element of the list `Ms` satisfies `M` and maps `I`
    onto itself, and `Ms` is nonempty, then the hypothesis `hcov` of `reduce_cover` holds with
    `Ch q s` = "(q, s) agrees on I with a child in `cs`" and
    `Kept q' s'` = "(q', s') is a kept child". -/
theorem hcov_of_reduceBy (M : SignedSym → Prop) (lt : List Int → List Int → Bool)
    (I : Fin 42 → Bool) (x : Fin 42) (Ms : List SignedSym) (hne : Ms ≠ [])
    (hMs : ∀ σ ∈ Ms, M σ ∧ PresI σ I) (cs : List Row) :
    ∀ q s, (∃ c ∈ cs, ∀ w, I w = true → q w = c.1 w ∧ s w = c.2 w) →
      ∃ σ1 σ2 q' s', M σ1 ∧ M σ2 ∧ (q', s') ∈ reduceRows lt I x Ms cs ∧
        KeyEq σ1 σ2 I x q s q' s' := by
  intro q s ⟨c, hc, hag⟩
  obtain ⟨g1, hg1, g2, hg2, c', hc', hk⟩ :=
    reduceBy_cover lt (fun σ (c : Row) => codeKey σ I x c.1 c.2) Ms hne cs c hc
  have hk' : codeKey g1 I x q s = codeKey g2 I x c'.1 c'.2 := by
    rw [codeKey_congr g1 x hag]; exact hk
  exact ⟨g1, g2, c'.1, c'.2, (hMs g1 hg1).1, (hMs g2 hg2).1, hc',
    keyEq_of_codeKey (hMs g1 hg1).2 (hMs g2 hg2).2 hk'⟩

/-- Every kept child is a child (the code pushes `ch` itself). -/
theorem reduceRows_sub (lt : List Int → List Int → Bool) (I : Fin 42 → Bool) (x : Fin 42)
    (Ms : List SignedSym) (cs : List Row) (c : Row) (h : c ∈ reduceRows lt I x Ms cs) :
    c ∈ cs := by
  unfold reduceRows reduceBy at h
  by_cases he : cs.length ≤ 1 ∨ Ms.length ≤ 1
  · rw [if_pos he] at h; exact h
  · rw [if_neg he] at h; exact dedupKeep_sub _ [] cs c h

/-- `PresI` follows from the `hM` hypothesis of `reduce_cover` (first conjunct of `InStab`). -/
theorem presI_of_inStab {σ : SignedSym} {I : Fin 42 → Bool} {Qb : Fin 42 → Fin 42 → Nat}
    {Sb : Fin 42 → Fin 42 → Int} (h : InStab σ I Qb Sb) : PresI σ I := h.1

end R00CVReduce
end Matrix99

#print axioms Matrix99.R00CVReduce.dedupKeep_sub
#print axioms Matrix99.R00CVReduce.dedupKeep_cover_aux
#print axioms Matrix99.R00CVReduce.dedupKeep_cover
#print axioms Matrix99.R00CVReduce.bestAux_mem
#print axioms Matrix99.R00CVReduce.bestOf_mem
#print axioms Matrix99.R00CVReduce.bestOf_isSome
#print axioms Matrix99.R00CVReduce.reduceBy_cover
#print axioms Matrix99.R00CVReduce.codeKey_eq_pointwise
#print axioms Matrix99.R00CVReduce.presI_inv
#print axioms Matrix99.R00CVReduce.keyEq_of_codeKey
#print axioms Matrix99.R00CVReduce.codeKey_congr
#print axioms Matrix99.R00CVReduce.hcov_of_reduceBy
#print axioms Matrix99.R00CVReduce.reduceRows_sub
#print axioms Matrix99.R00CVReduce.presI_of_inStab
