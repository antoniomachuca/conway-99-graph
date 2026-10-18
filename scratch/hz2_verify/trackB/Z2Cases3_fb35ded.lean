/-
  Conway/Z2Cases3.lean

  Third-level split of the hZ2 subcases Z2_c2_s2, Z2_c2_s6 and Z2_c2_s45 of
  `Conway/Z2Cases2.lean` (the three that hit the 12 h CaDiCaL limit on omarchy, 2026-10-18).

  Audit of `level2`: it takes the single hypothesis `PairAt X cy0 cn` and its conclusion keeps
  only that pair.  Applied inside a second-level subcase it would lose the pair (y1, s), so it
  does not suffice for a third level.  `level3` below keeps a whole list `L` of partner pairs:
  the kernel check `pairOK` asks that the relabelling maps every pair of `L` onto a pair of `L`
  (as orbits, in either order; `pair_symm`), so the stabilizer may swap the two orbits of a
  pair and exchange two pairs.  For the three subcases, L = [(cy0, cn2), (y1c2, s)], i.e. the
  four distinguished orbits {0,2}, {0,3}, {4,6} and s.

  For each subcase a third far vertex y2 is chosen (`scripts/z2_cases3.py`: the largest
  stabilizer of the orbit of y2 inside the stabilizer of L, then the fewest classes) and its
  partner is normalized to a representative r (tables checked by `decide +kernel`):

  * s = 2  ({0,4}):  y2 = {0,5}  (index 3),  13 representatives;
  * s = 6  ({0,8}):  y2 = {0,9}  (index 7),  13 representatives;
  * s = 45 ({4,7}):  y2 = {8,10} (index 72),  6 representatives.

  Representatives on a distinguished orbit (s2: 0, 2, 44; s6: 0, 6, 44; s45: 0) are kept; the
  CNF refutes them by the λ/μ counts, as in the six trivial second-level subcases.

  `cnfZ2c n y1 s y2 r` is `cnfZ2b n y1 s` plus the two units x(y2, r), x(y2, flip84 r).
  `noInvolution_of_cnf3` derives hZ2 from the refutation of the 20 other second-level CNFs and
  the 32 third-level CNFs.

  Status: every theorem is PROVED (choice-free); the `#print axioms` output (2026-10-18) is a
  subset of [propext, Quot.sound] for each, recorded in its docstring.  The bridges are
  implications: the unsatisfiability of the 32 CNFs is PENDING and NOT established here.  The
  child CNFs refine graph configurations after normalization; refuting them does not show
  that the unnormalized parent CNF `cnfZ2b` is unsatisfiable, so `no_c2_s*_of_cnf3` conclude
  graph-level exclusions, not parent-CNF refutations.
-/
import Conway.Z2Cases2

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block

/-- Partner pairs are symmetric.  Status: PROVED (choice-free),
    axioms [propext, Quot.sound]. -/
theorem pair_symm {X : Matrix 84 84} (hC : FlipConway X) {u v : Fin 84} (h : PairAt X u v) :
    PairAt X v u := by
  obtain ⟨hX, hinv⟩ := hC
  refine ⟨by rw [X_symm hX]; exact h.1, ?_⟩
  have e := hinv v (flip84 u)
  rw [flip84_invol] at e
  rw [← e, X_symm hX]
  exact h.2

/-- Every listed pair is a partner pair of X. -/
def AllPairs (X : Matrix 84 84) (L : List (Fin 84 × Fin 84)) : Prop :=
  ∀ p ∈ L, PairAt X p.1 p.2

/-- The pair map ρ sends the pair p onto some pair of L, as orbits, in either order. -/
def pairOK (ρ : Fin 84 → Fin 84) (L : List (Fin 84 × Fin 84)) (p : Fin 84 × Fin 84) : Bool :=
  L.any fun q => (inOrb (ρ p.1) q.1 && inOrb (ρ p.2) q.2) ||
    (inOrb (ρ p.1) q.2 && inOrb (ρ p.2) q.1)

/-- Relabelling keeps a list of partner pairs that it permutes.  Status: PROVED
    (choice-free), axioms [propext, Quot.sound]. -/
theorem pairs_pull (π : Fin 14 → Fin 14) (hinj : ∀ a b, π a = π b → a = b)
    (htw : ∀ a, π (tw14 a) = tw14 (π a)) {X : Matrix 84 84} (hC : FlipConway X)
    {L : List (Fin 84 × Fin 84)} (hL : AllPairs X L) (hok : L.all (pairOK (rhoP π) L) = true) :
    AllPairs (pullX X (rhoP π)) L := by
  intro p hp
  have h : pairOK (rhoP π) L p = true := all_of_mem hok hp
  unfold pairOK at h
  obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp h
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hq'
  rcases hq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact pair_pull π hinj htw hC (hL q hq) h1 h2
  · exact pair_pull π hinj htw hC (pair_symm hC (hL q hq)) h1 h2

def l3Check (L : List (Fin 84 × Fin 84)) (y2 : Fin 84) (reps : List (Fin 84))
    (tab : List (List Nat)) (z : Fin 84) : Bool :=
  inOrb z y2 ||
  (permOK (tabPerm tab z) && L.all (pairOK (rhoP (tabPerm tab z)) L) &&
    inOrb (rhoP (tabPerm tab z) y2) y2 &&
    reps.any (fun r => inOrb (rhoP (tabPerm tab z) r) z))

/-- Generic third-level normalization from a kernel-checked table: keep every pair of L and
    normalize the partner orbit of y2 to a representative.  Status: PROVED (choice-free),
    axioms [propext, Quot.sound]. -/
theorem level3 (L : List (Fin 84 × Fin 84)) (y2 : Fin 84) (reps : List (Fin 84))
    (tab : List (List Nat)) (hchk : (List.finRange 84).all (l3Check L y2 reps tab) = true)
    {X : Matrix 84 84} (hC : FlipConway X) (hL : AllPairs X L) :
    ∃ X' : Matrix 84 84, FlipConway X' ∧ AllPairs X' L ∧ ∃ r ∈ reps, PairAt X' y2 r := by
  obtain ⟨hX, hinv⟩ := hC
  obtain ⟨z, _, h1, _, h3, _, _⟩ := partner hX hinv y2
  have hp2 : PairAt X y2 z := ⟨h1, h3⟩
  have hdiag : X y2 y2 = 0 := by
    have h := hX.1 (farV y2)
    rw [eval_ff] at h
    exact h
  have hself := X_self_flip hX hinv y2
  have hz2 : inOrb z y2 = false := by
    cases e : inOrb z y2 with
    | false => rfl
    | true =>
      exfalso
      rcases inOrb_spec e with e1 | e1
      · rw [e1, hdiag] at h1; exact absurd h1 (by decide)
      · rw [e1, hself] at h1; exact absurd h1 (by decide)
  have hc : l3Check L y2 reps tab z = true := all_of_mem hchk (List.mem_finRange z)
  unfold l3Check at hc
  rw [hz2, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hok, hpairs⟩, hy2⟩, hs⟩ := hc
  obtain ⟨hinj, hsurj, htw⟩ := permOK_spec _ hok
  obtain ⟨hC1, hC2⟩ := relabel (tabPerm tab z) hinj hsurj htw X hX hinv
  obtain ⟨r, hrm, hrz⟩ := List.any_eq_true.mp hs
  exact ⟨pullX X (rhoP (tabPerm tab z)), ⟨hC1, hC2⟩,
    pairs_pull _ hinj htw ⟨hX, hinv⟩ hL hpairs, r, hrm,
    pair_pull _ hinj htw ⟨hX, hinv⟩ hp2 hy2 hrz⟩

/-- Two partner pairs as an `AllPairs` list.  Status: PROVED (choice-free),
    axioms [propext]. -/
theorem allPairs_two {X : Matrix 84 84} {a b c d : Fin 84} (h1 : PairAt X a b)
    (h2 : PairAt X c d) : AllPairs X [(a, b), (c, d)] := by
  intro p hp
  rcases List.mem_cons.mp hp with e | hp
  · rw [e]; exact h1
  · rcases List.mem_cons.mp hp with e | hp
    · rw [e]; exact h2
    · cases hp

/-! ## Data: the three subcases, third distinguished vertex, representatives, tables -/

def sv2 : Fin 84 := ⟨2, by decide⟩
def sv6 : Fin 84 := ⟨6, by decide⟩
def sv45 : Fin 84 := ⟨45, by decide⟩

/-- The pairs of the three subcase partners and of y1c2.  Status: PROVED (choice-free),
    axioms [propext]. -/
theorem sv_pairs : nePair sv2 = (0, 4) ∧ nePair sv6 = (0, 8) ∧ nePair sv45 = (4, 7) ∧
    nePair y1c2 = (4, 6) := by
  decide +kernel

def y2s2 : Fin 84 := ⟨3, by decide⟩
def reps3s2 : List (Fin 84) := [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨44, by decide⟩, ⟨45, by decide⟩, ⟨46, by decide⟩, ⟨60, by decide⟩, ⟨72, by decide⟩]
def tab3s2 : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 8, 9, 10, 11],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 8, 9, 10, 11],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 13, 12, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 8, 9, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 12, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 12, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 8, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 12, 8, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 12, 8, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 8, 9]]

def y2s6 : Fin 84 := ⟨7, by decide⟩
def reps3s6 : List (Fin 84) := [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨24, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨44, by decide⟩, ⟨45, by decide⟩, ⟨46, by decide⟩, ⟨48, by decide⟩, ⟨72, by decide⟩, ⟨80, by decide⟩]
def tab3s6 : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 7, 6, 5, 4, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 12, 10, 11],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 7, 6, 5, 4, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 12, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 7, 6, 5, 4, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 12, 10, 11],
  [0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 7, 6, 5, 4, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 12, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 12, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 12, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 10, 11],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 7, 6, 5, 4, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 12, 13, 10, 11],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 13, 12, 10, 11],
  [0, 1, 2, 3, 7, 6, 5, 4, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 13, 12, 10, 11],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 12, 13, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 12, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 12, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 10, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]]

def y2s45 : Fin 84 := ⟨72, by decide⟩
def reps3s45 : List (Fin 84) := [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨10, by decide⟩, ⟨73, by decide⟩, ⟨74, by decide⟩]
def tab3s45 : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12],
  [2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12],
  [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [4, 5, 7, 6, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 9, 8, 11, 10, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 10, 11, 8, 9, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 11, 10, 9, 8, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 13, 12],
  [4, 5, 7, 6, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 9, 8, 11, 10, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 11, 10, 9, 8, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 10, 11, 8, 9, 12, 13],
  [4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 13, 12],
  [4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [6, 7, 4, 5, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [6, 7, 4, 5, 0, 1, 2, 3, 9, 8, 11, 10, 12, 13],
  [6, 7, 4, 5, 0, 1, 2, 3, 10, 11, 8, 9, 12, 13],
  [6, 7, 4, 5, 0, 1, 2, 3, 11, 10, 9, 8, 12, 13],
  [6, 7, 4, 5, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [6, 7, 4, 5, 0, 1, 2, 3, 8, 9, 10, 11, 13, 12],
  [6, 7, 4, 5, 0, 1, 2, 3, 9, 8, 11, 10, 12, 13],
  [6, 7, 4, 5, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [6, 7, 4, 5, 0, 1, 2, 3, 11, 10, 9, 8, 12, 13],
  [6, 7, 4, 5, 0, 1, 2, 3, 10, 11, 8, 9, 12, 13],
  [6, 7, 4, 5, 0, 1, 2, 3, 8, 9, 10, 11, 13, 12],
  [6, 7, 4, 5, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 13, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 13, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13]]

/-- The pairs of the three third distinguished vertices.  Status: PROVED (choice-free),
    axioms [propext]. -/
theorem y2_pairs : nePair y2s2 = (0, 5) ∧ nePair y2s6 = (0, 9) ∧ nePair y2s45 = (8, 10) := by
  decide +kernel

/-- The two partner pairs fixed by the second-level subcase s. -/
def pairs3 (s : Fin 84) : List (Fin 84 × Fin 84) := [(cy0, cn2), (y1c2, s)]

/-- Kernel check of the table for Z2_c2_s2.  Status: PROVED (choice-free), axioms
    [propext, Quot.sound]. -/
theorem l3_check_s2 :
    (List.finRange 84).all (l3Check (pairs3 sv2) y2s2 reps3s2 tab3s2) = true := by
  decide +kernel

/-- Kernel check of the table for Z2_c2_s6.  Status: PROVED (choice-free), axioms
    [propext, Quot.sound]. -/
theorem l3_check_s6 :
    (List.finRange 84).all (l3Check (pairs3 sv6) y2s6 reps3s6 tab3s6) = true := by
  decide +kernel

/-- Kernel check of the table for Z2_c2_s45.  Status: PROVED (choice-free), axioms
    [propext, Quot.sound]. -/
theorem l3_check_s45 :
    (List.finRange 84).all (l3Check (pairs3 sv45) y2s45 reps3s45 tab3s45) = true := by
  decide +kernel

/-! ## Third-level CNFs and the bridges -/

/-- `cnfZ2b n y1 s` plus the two units x(y2, r), x(y2, flip84 r). -/
def cnfZ2c (n y1 s y2 r : Fin 84) : Nat × CNF :=
  ((cnfZ2b n y1 s).1, (cnfZ2b n y1 s).2 ++ [[Cnf.xl y2 r], [Cnf.xl y2 (flip84 r)]])

/-- Two satisfied unit clauses.  Status: PROVED (choice-free), no axioms. -/
theorem eval_two_units (τ : Nat → Bool) (a b : Lit) (ha : evalLit τ a = true)
    (hb : evalLit τ b = true) : evalCNF τ [[a], [b]] = true := by
  unfold evalCNF
  rw [List.all_cons, List.all_cons, List.all_nil, evalClause_single, evalClause_single, ha, hb]
  rfl

/-- Soundness of the third-level CNF.  Status: PROVED (choice-free), axioms
    [propext, Quot.sound]. -/
theorem cnfZ2c_sound (n y1 s y2 r : Fin 84) (X : Matrix 84 84) (hC : FlipConway X)
    (hP : PartnerAt X n) (hq : PairAt X y1 s) (hr : PairAt X y2 r) :
    Satisfiable (cnfZ2c n y1 s y2 r).2 := by
  refine ⟨extAll (Cnf.baseAssign X) (allocSpecs Cnf.specs Cnf.baseVars), ?_⟩
  have hx : ∀ u v, X u v = 1 →
      evalLit (extAll (Cnf.baseAssign X) (allocSpecs Cnf.specs Cnf.baseVars)) (Cnf.xl u v) =
        true := fun u v h => by
    rw [Cnf.ext_x hC.1, h]; rfl
  unfold cnfZ2c cnfZ2b
  dsimp only
  rw [evalCNF_append, evalCNF_append, Cnf.cnfZ2_eval n X hC hP,
    eval_two_units _ _ _ (hx _ _ hq.1) (hx _ _ hq.2),
    eval_two_units _ _ _ (hx _ _ hr.1) (hx _ _ hr.2)]
  rfl

/-- Graph-level bridge for one second-level subcase: if every third-level CNF of the
    subcase (n, y1, s) is unsatisfiable, no flip-invariant Conway residual has partner
    orbit n at y0 and partner orbit s at y1.  Status: PROVED (choice-free), axioms
    [propext, Quot.sound]. -/
theorem no_sub_of_cnf3 (n y1 s y2 : Fin 84) (reps : List (Fin 84)) (tab : List (List Nat))
    (hchk : (List.finRange 84).all (l3Check [(cy0, n), (y1, s)] y2 reps tab) = true)
    (h : ∀ r ∈ reps, ¬ Satisfiable (cnfZ2c n y1 s y2 r).2) :
    ¬ ∃ X, FlipConway X ∧ PartnerAt X n ∧ PairAt X y1 s := by
  intro ⟨X, hC, hP, hq⟩
  obtain ⟨X', hC', hL, r, hr, hr'⟩ := level3 _ y2 reps tab hchk hC (allPairs_two hP hq)
  exact h r hr (cnfZ2c_sound n y1 s y2 r X' hC' (hL _ (List.Mem.head _))
    (hL _ (List.Mem.tail _ (List.Mem.head _))) hr')

/-- Z2_c2_s2 from its 13 third-level CNFs.  Status: PROVED (choice-free), axioms
    [propext, Quot.sound]; the CNFs are NOT refuted here. -/
theorem no_c2_s2_of_cnf3 (h : ∀ r ∈ reps3s2, ¬ Satisfiable (cnfZ2c cn2 y1c2 sv2 y2s2 r).2) :
    ¬ ∃ X, FlipConway X ∧ PartnerAt X cn2 ∧ PairAt X y1c2 sv2 :=
  no_sub_of_cnf3 cn2 y1c2 sv2 y2s2 reps3s2 tab3s2 l3_check_s2 h

/-- Z2_c2_s6 from its 13 third-level CNFs.  Status: PROVED (choice-free), axioms
    [propext, Quot.sound]; the CNFs are NOT refuted here. -/
theorem no_c2_s6_of_cnf3 (h : ∀ r ∈ reps3s6, ¬ Satisfiable (cnfZ2c cn2 y1c2 sv6 y2s6 r).2) :
    ¬ ∃ X, FlipConway X ∧ PartnerAt X cn2 ∧ PairAt X y1c2 sv6 :=
  no_sub_of_cnf3 cn2 y1c2 sv6 y2s6 reps3s6 tab3s6 l3_check_s6 h

/-- Z2_c2_s45 from its 6 third-level CNFs.  Status: PROVED (choice-free), axioms
    [propext, Quot.sound]; the CNFs are NOT refuted here. -/
theorem no_c2_s45_of_cnf3
    (h : ∀ r ∈ reps3s45, ¬ Satisfiable (cnfZ2c cn2 y1c2 sv45 y2s45 r).2) :
    ¬ ∃ X, FlipConway X ∧ PartnerAt X cn2 ∧ PairAt X y1c2 sv45 :=
  no_sub_of_cnf3 cn2 y1c2 sv45 y2s45 reps3s45 tab3s45 l3_check_s45 h

/-- The three second-level subcases split further here. -/
def hard3 : List (Fin 84 × Fin 84 × Fin 84) :=
  [(cn2, y1c2, sv2), (cn2, y1c2, sv6), (cn2, y1c2, sv45)]

/-- The three split subcases are second-level subcases.  Status: PROVED (choice-free),
    no axioms. -/
theorem hard3_sub : hard3.all (fun c => subcases.contains c) = true := by decide

/-- The 32 third-level subcases `(n, y1, s, y2, r)`. -/
def subcases3 : List (Fin 84 × Fin 84 × Fin 84 × Fin 84 × Fin 84) :=
  (reps3s2.map fun r => (cn2, y1c2, sv2, y2s2, r)) ++
    (reps3s6.map fun r => (cn2, y1c2, sv6, y2s6, r)) ++
    (reps3s45.map fun r => (cn2, y1c2, sv45, y2s45, r))

/-- Status: PROVED (choice-free), no axioms. -/
theorem subcases3_length : subcases3.length = 32 := by decide

/-- Membership in `hard3`.  Status: PROVED (choice-free),
    axioms [propext]. -/
theorem hard3_cases {n y s : Fin 84} (h : (n, y, s) ∈ hard3) :
    n = cn2 ∧ y = y1c2 ∧ (s = sv2 ∨ s = sv6 ∨ s = sv45) := by
  unfold hard3 at h
  rcases List.mem_cons.mp h with e | h
  · exact ⟨congrArg Prod.fst e, congrArg (fun c => c.2.1) e,
      Or.inl (congrArg (fun c => c.2.2) e)⟩
  · rcases List.mem_cons.mp h with e | h
    · exact ⟨congrArg Prod.fst e, congrArg (fun c => c.2.1) e,
        Or.inr (Or.inl (congrArg (fun c => c.2.2) e))⟩
    · rcases List.mem_cons.mp h with e | h
      · exact ⟨congrArg Prod.fst e, congrArg (fun c => c.2.1) e,
          Or.inr (Or.inr (congrArg (fun c => c.2.2) e))⟩
      · cases h

/-- hZ2 from the refutation of the 20 second-level subcase CNFs outside `hard3` and of the
    32 third-level CNFs.  Status: PROVED (choice-free) as an implication, axioms
    [propext, Quot.sound]; hZ2 remains PENDING. -/
theorem noInvolution_of_cnf3
    (h2 : ∀ c ∈ subcases, c ∉ hard3 → ¬ Satisfiable (cnfZ2b c.1 c.2.1 c.2.2).2)
    (h3 : ∀ d ∈ subcases3,
      ¬ Satisfiable (cnfZ2c d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.Bijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  have k2 := no_c2_s2_of_cnf3 fun r hr => h3 (cn2, y1c2, sv2, y2s2, r) (by
    unfold subcases3
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
  have k6 := no_c2_s6_of_cnf3 fun r hr => h3 (cn2, y1c2, sv6, y2s6, r) (by
    unfold subcases3
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
  have k45 := no_c2_s45_of_cnf3 fun r hr => h3 (cn2, y1c2, sv45, y2s45, r) (by
    unfold subcases3
    exact List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  apply noInvolution_iff_three_cases.mpr
  refine ⟨fun ⟨X, hC, hP⟩ => ?_, fun ⟨X, hC, hP⟩ => ?_, fun ⟨X, hC, hP⟩ => ?_⟩
  · obtain ⟨X', hC', hP', s, hs, hq⟩ := level2 cn2 y1c2 reps2 tab2 l2_check2 hC hP
    have hm : (cn2, y1c2, s) ∈ subcases := by
      unfold subcases
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
    if hh : (cn2, y1c2, s) ∈ hard3 then
      rcases (hard3_cases hh).2.2 with e | e | e <;> rw [e] at hq
      · exact k2 ⟨X', hC', hP', hq⟩
      · exact k6 ⟨X', hC', hP', hq⟩
      · exact k45 ⟨X', hC', hP', hq⟩
    else
      exact h2 _ hm hh (cnfZ2b_sound _ _ _ X' hC' hP' hq)
  · obtain ⟨X', hC', hP', s, hs, hq⟩ := level2 cn1 y1c1 reps1 tab1 l2_check1 hC hP
    have hm : (cn1, y1c1, s) ∈ subcases := by
      unfold subcases
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
    exact h2 _ hm (fun hh => absurd (hard3_cases hh).1 (by decide))
      (cnfZ2b_sound _ _ _ X' hC' hP' hq)
  · obtain ⟨X', hC', hP', s, hs, hq⟩ := level2 cn0 y1c0 reps0 tab0 l2_check0 hC hP
    have hm : (cn0, y1c0, s) ∈ subcases := by
      unfold subcases
      exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
    exact h2 _ hm (fun hh => absurd (hard3_cases hh).1 (by decide))
      (cnfZ2b_sound _ _ _ X' hC' hP' hq)

#print axioms pair_symm
#print axioms allPairs_two
#print axioms sv_pairs
#print axioms y2_pairs
#print axioms eval_two_units
#print axioms hard3_sub
#print axioms subcases3_length
#print axioms hard3_cases
#print axioms pairs_pull
#print axioms level3
#print axioms l3_check_s2
#print axioms l3_check_s6
#print axioms l3_check_s45
#print axioms cnfZ2c_sound
#print axioms no_sub_of_cnf3
#print axioms no_c2_s2_of_cnf3
#print axioms no_c2_s6_of_cnf3
#print axioms no_c2_s45_of_cnf3
#print axioms noInvolution_of_cnf3

end Z2Block
end Matrix99

/-! ## Track F audit appendix (not part of the commit) -/
namespace Matrix99.Z2Block
#check @level3
#check @pairs_pull
#check @cnfZ2c_sound
#check @no_sub_of_cnf3
#check @no_c2_s2_of_cnf3
#check @no_c2_s6_of_cnf3
#check @no_c2_s45_of_cnf3
#check @noInvolution_of_cnf3
#print pairOK
#print l3Check
#print cnfZ2c
#eval (cn2.val, y1c2.val, sv2.val, sv6.val, sv45.val, y2s2.val, y2s6.val, y2s45.val)
#eval hard3.map fun c => (c.1.val, c.2.1.val, c.2.2.val)
#eval subcases3.map fun d => (d.2.2.1.val, d.2.2.2.1.val, d.2.2.2.2.val, (flip84 d.2.2.2.2).val)
-- y2 outside the four distinguished orbits of its subcase
#eval [(sv2, y2s2), (sv6, y2s6), (sv45, y2s45)].map fun (s, y2) =>
  [cy0, cn2, y1c2, s].map fun u => inOrb y2 u
-- which representatives lie on a distinguished orbit
#eval ([(sv2, reps3s2), (sv6, reps3s6), (sv45, reps3s45)] : List (Fin 84 × List (Fin 84))).map
  fun p => p.2.map fun r => (r.val, [cy0, cn2, y1c2, p.1].any fun u => inOrb r u)
-- the two unit clauses of each child
#eval subcases3.map fun d =>
  (cnfZ2c d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2).2.drop
    (cnfZ2b d.1 d.2.1 d.2.2.1).2.length
#eval subcases3.map fun d =>
  ((cnfZ2c d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2).1, (cnfZ2c d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2).2.length)
end Matrix99.Z2Block
