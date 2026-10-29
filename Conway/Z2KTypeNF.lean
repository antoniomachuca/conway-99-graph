/-
  Conway/Z2KTypeNF.lean

  K-stabilizer normal form for a fixed K-type (docs/hz2_paths/35_ktype_normal_form.md).

  A relabelling by a matching-preserving π keeps the K-vector g when `fixG π g`: the bit of g
  at c equals the bit at the edge-pair that π sends c to (`ktype_pull`, from `K2_pull_iff`).
  With g fixed, the partner orbit of a far vertex y is normalized by a kernel-checked table,
  as in `Z2Cases2.level2` and `KEmpty.level2_KE`.  For each partner z of y, `lkCheck` says:

  * z is in the orbit of y (impossible, `pairAt_not_self`); or
  * z is the mate orbit of y and the edge-pair of y is not in K (that would make it kind 2,
    `K2_of_mate`); or
  * z lies on a known pair {u, v} (a K pair lo c - hi c, or a pair fixed at an earlier level)
    and y is not in the orbit of the other end (`pairAt_unique`); or
  * the table gives a matching-preserving π that fixes g, keeps every known fixed pair (as a
    set), fixes the orbit of y and sends a representative s into the orbit of z.

  `levelK` turns a passing check into a relabelled residual with the same K-vector, the same
  fixed pairs and the partner of y among the representatives.  `cnfZ2KN r ss` is the v2 file
  of type r plus two partner units per fixed pair; `noType_of_nf` derives "no residual of
  type r" from refutations of the normal-form cases (each level-1 case, or all its level-2
  children).

  Status: PROVED (choice-free) where the `#print axioms` line at the end is a subset of
  [propext, Quot.sound].  These are reductions; no CNF is refuted here and hZ2 stays PENDING.
-/
import Conway.Z2KTypeV2

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block
namespace KTypeNF
open Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge KType KEmpty KTypeV2 Cuts

variable {X : Matrix 84 84}

/-! ## Relabellings that fix a K-vector -/

/-- π fixes the K-vector g: every edge-pair has the bit of its image. -/
def fixG (π : Fin 14 → Fin 14) (g : List Bool) : Bool :=
  (List.finRange 21).all fun c => nth g c.val == nth g (bs (orb (rhoP π (rep (lo c))))).val

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem ktype_pull (hC : FlipConway X) (π : Fin 14 → Fin 14) (hok : permOK π = true)
    {g : List Bool} (hfix : fixG π g = true) (e : kvec X = g) :
    kvec (pullX X (rhoP π)) = g := by
  obtain ⟨hinj, _, htw⟩ := permOK_spec π hok
  have hf : kvecF (pullX X (rhoP π)) = kvecF X := by
    funext n
    have hc : (nth g (f21 n).val == nth g (bs (orb (rhoP π (rep (lo (f21 n)))))).val) = true :=
      all_of_mem (p := fun c : Fin 21 =>
        nth g c.val == nth g (bs (orb (rhoP π (rep (lo c))))).val) hfix (List.mem_finRange _)
    have h1 := nth_kvec (X := X) (bs (orb (rhoP π (rep (lo (f21 n))))))
    have h2 := nth_kvec (X := X) (f21 n)
    rw [e] at h1 h2
    show decide (K2 (pullX X (rhoP π)) (f21 n)) = decide (K2 X (f21 n))
    rw [decide_eq_decide.mpr (K2_pull_iff hC π hinj htw (f21 n)), ← h1, ← h2]
    exact (beq_iff_eq.mp hc).symm
  rw [← e]
  show tabB (kvecF (pullX X (rhoP π))) 0 21 = tabB (kvecF X) 0 21
  rw [hf]

/-! ## Known pairs -/

/-- The K pairs of g: the two orbits over each kind-2 edge-pair are each other's partners. -/
def kPairs (g : List Bool) : List (Fin 84 × Fin 84) :=
  ((List.finRange 21).filter fun c => nth g c.val).map fun c => (rep (lo c), rep (hi c))

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pair_of_two (hC : FlipConway X) {u w : Fin 84} (h : X u w + X u (flip84 w) = 2) :
    PairAt X u w := by
  rcases X_bin hC u w with h1 | h1 <;> rcases X_bin hC u (flip84 w) with h2 | h2 <;>
    rw [h1, h2] at h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨h1, h2⟩

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kPairs_pair (hC : FlipConway X) {g : List Bool} (e : kvec X = g) :
    ∀ p ∈ kPairs g, PairAt X p.1 p.2 := by
  intro p hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  have hn : nth g c.val = true := (List.mem_filter.mp hc).2
  have hk : decide (K2 X c) = true := by rw [← nth_kvec, e]; exact hn
  exact pair_of_two hC (of_decide_eq_true hk)

/-- PROVED (choice-free), axioms [propext]. -/
theorem inOrb_of{a b : Fin 84} (h : a = b ∨ a = flip84 b) : inOrb a b = true := by
  unfold inOrb
  rw [Bool.or_eq_true]
  exact h.elim (fun e => Or.inl (beq_iff_eq.mpr e)) (fun e => Or.inr (beq_iff_eq.mpr e))

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem inOrb_symm {a b : Fin 84} (h : inOrb a b = true) : inOrb b a = true := by
  apply inOrb_of
  rcases inOrb_spec h with e | e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, flip84_invol])

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pairAt_left (hC : FlipConway X) {u v u' : Fin 84} (h : PairAt X u v)
    (hu : inOrb u' u = true) : PairAt X u' v :=
  ⟨pair_four hC h _ _ (inOrb_spec hu) (Or.inl rfl),
    pair_four hC h _ _ (inOrb_spec hu) (Or.inr rfl)⟩

/-- If z lies in the orbit of u and {u, v} is a pair, a far vertex y with partner z is in the
    orbit of v.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem excl_known (hC : FlipConway X) {u v y z : Fin 84} (hp : PairAt X u v)
    (hyz : PairAt X y z) (hz : inOrb z u = true) : inOrb y v = true :=
  inOrb_of (pairAt_unique hC hp (pairAt_left hC (pairAt_symm hC hyz) (inOrb_symm hz)))

/-- A far vertex whose partner is its mate orbit lies over a kind-2 edge-pair.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem excl_mate (hC : FlipConway X) {g : List Bool} (e : kvec X = g) {y z : Fin 84}
    (hyz : PairAt X y z) (hm : orb z = mt (orb y)) : nth g (bs (orb y)).val = true := by
  have hq := Q_pair hC y z
  rw [hyz.1, hyz.2, hm] at hq
  have hk : K2 X (bs (orb y)) := K2_of_mate hC hq.symm
  rw [← e, nth_kvec]
  exact decide_eq_true hk

/-! ## One level of the normal form -/

/-- π keeps the pair p as a set of orbits. -/
def pairFix (π : Fin 14 → Fin 14) (p : Fin 84 × Fin 84) : Bool :=
  (inOrb (rhoP π p.1) p.1 && inOrb (rhoP π p.2) p.2) ||
    (inOrb (rhoP π p.1) p.2 && inOrb (rhoP π p.2) p.1)

/-- z is excluded as partner of y by one of the known pairs. -/
def knownExcl (kn : List (Fin 84 × Fin 84)) (y z : Fin 84) : Bool :=
  kn.any fun p => (inOrb z p.1 && !inOrb y p.2) || (inOrb z p.2 && !inOrb y p.1)

/-- The check for a partner z of y, with K-vector g and fixed pairs kn. -/
def lkCheck (g : List Bool) (kn : List (Fin 84 × Fin 84)) (y : Fin 84) (reps : List (Fin 84))
    (tab : List (List Nat)) (z : Fin 84) : Bool :=
  inOrb z y ||
  (orb z == mt (orb y) && !nth g (bs (orb y)).val) ||
  knownExcl (kPairs g ++ kn) y z ||
  (permOK (tabPerm tab z) && fixG (tabPerm tab z) g && kn.all (pairFix (tabPerm tab z)) &&
    inOrb (rhoP (tabPerm tab z) y) y && reps.any fun s => inOrb (rhoP (tabPerm tab z) s) z)

/-- Generic normalization step with a fixed K-vector and fixed pairs carried along.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem levelK (g : List Bool) (kn : List (Fin 84 × Fin 84)) (y : Fin 84)
    (reps : List (Fin 84)) (tab : List (List Nat))
    (hchk : (List.finRange 84).all (lkCheck g kn y reps tab) = true)
    (hC : FlipConway X) (e : kvec X = g) (hkn : ∀ p ∈ kn, PairAt X p.1 p.2) :
    ∃ X' : Matrix 84 84, FlipConway X' ∧ kvec X' = g ∧ (∀ p ∈ kn, PairAt X' p.1 p.2) ∧
      ∃ s ∈ reps, PairAt X' y s := by
  obtain ⟨z, _, h1, _, h3, _, _⟩ := partner hC.1 hC.2 y
  have hyz : PairAt X y z := ⟨h1, h3⟩
  have hc : lkCheck g kn y reps tab z = true := all_of_mem hchk (List.mem_finRange z)
  unfold lkCheck at hc
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hc
  rcases hc with ((ha | hb) | hk) | hd
  · rw [pairAt_not_self hC hyz] at ha
    exact absurd ha (by decide)
  · rw [Bool.and_eq_true] at hb
    have hm := excl_mate hC e hyz (beq_iff_eq.mp hb.1)
    rw [hm] at hb
    exact absurd hb.2 (by decide)
  · obtain ⟨p, hp, hx⟩ := List.any_eq_true.mp hk
    have hpp : PairAt X p.1 p.2 :=
      (List.mem_append.mp hp).elim (kPairs_pair hC e p) (hkn p)
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hx
    rcases hx with ⟨hz, hy⟩ | ⟨hz, hy⟩
    · rw [excl_known hC hpp hyz hz] at hy
      exact absurd hy (by decide)
    · rw [excl_known hC (pairAt_symm hC hpp) hyz hz] at hy
      exact absurd hy (by decide)
  · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hd
    obtain ⟨⟨⟨⟨hok, hfix⟩, hkf⟩, hy⟩, hs⟩ := hd
    obtain ⟨hinj, hsurj, htw⟩ := permOK_spec _ hok
    have hC' : FlipConway (pullX X (rhoP (tabPerm tab z))) :=
      relabel _ hinj hsurj htw X hC.1 hC.2
    obtain ⟨s, hsm, hsz⟩ := List.any_eq_true.mp hs
    refine ⟨_, hC', ktype_pull hC _ hok hfix e, fun p hp => ?_, s, hsm,
      pair_pull _ hinj htw hC hyz hy hsz⟩
    have hf : pairFix (tabPerm tab z) p = true := all_of_mem hkf hp
    unfold pairFix at hf
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hf
    rcases hf with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact pair_pull _ hinj htw hC (hkn p hp) f1 f2
    · exact pair_pull _ hinj htw hC (pairAt_symm hC (hkn p hp)) f1 f2

/-! ## The case CNFs -/

/-- Two partner units per fixed pair (u, v): x(u, v) and x(u, flip84 v). -/
def pairUnits : List (Fin 84 × Fin 84) → CNF
  | [] => []
  | p :: ss => [Cnf.xl p.1 p.2] :: [Cnf.xl p.1 (flip84 p.2)] :: pairUnits ss

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem pairUnits_eval (hC : FlipConway X) : ∀ ss : List (Fin 84 × Fin 84),
    (∀ p ∈ ss, PairAt X p.1 p.2) → evalCNF (tau X) (pairUnits ss) = true
  | [], _ => rfl
  | p :: ss, h => by
    have hp := h p (List.Mem.head _)
    have ih := pairUnits_eval hC ss (fun q hq => h q (List.Mem.tail _ hq))
    unfold pairUnits evalCNF
    rw [List.all_cons, List.all_cons, evalClause_single, evalClause_single,
      lit_pos hC _ _ hp.1, lit_pos hC _ _ hp.2]
    exact ih

/-- The normal-form case CNF of type r with fixed pairs ss: the v2 file of type r with the
    partner units appended to its type tail. -/
def cnfZ2KN (r : Nat) (ss : List (Fin 84 × Fin 84)) : Nat × CNF :=
  (nvarsK, baseNP ++ cutV2 ++ (typeTail (KType.repTab.getD r []) ++ pairUnits ss))

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cnfZ2KN_sound {Y : Matrix 84 84} (hC : FlipConway Y) {r : Nat}
    (e : kvec Y = KType.repTab.getD r []) {ss : List (Fin 84 × Fin 84)}
    (h : ∀ p ∈ ss, PairAt Y p.1 p.2) : Satisfiable (cnfZ2KN r ss).2 := by
  refine ⟨tau Y, ?_⟩
  show evalCNF (tau Y) (baseNP ++ cutV2 ++ (typeTail (KType.repTab.getD r []) ++ pairUnits ss))
    = true
  rw [evalCNF_append, evalCNF_append, evalCNF_append, baseNP_eval hC, cutV2_eval hC, ← e,
    typeTail_eval hC, pairUnits_eval hC ss h]
  rfl

/-! ## Two-level normal form of one type -/

/-- A level-1 case: the partner representative s1 of y1, the level-2 split vertex y2, the
    partner representatives of y2 and their normalizing table. -/
structure Case1 where
  s1 : Fin 84
  y2 : Fin 84
  reps2 : List (Fin 84)
  tab2 : List (List Nat)

/-- The normal-form data of one type: the level-1 split vertex, its table, the level-1 cases. -/
structure TypeNF where
  y1 : Fin 84
  tab1 : List (List Nat)
  cases : List Case1

def check1 (r : Nat) (T : TypeNF) : Bool :=
  (List.finRange 84).all (lkCheck (KType.repTab.getD r []) [] T.y1 (T.cases.map Case1.s1) T.tab1)

def check2 (r : Nat) (y1 : Fin 84) (c : Case1) : Bool :=
  (List.finRange 84).all (lkCheck (KType.repTab.getD r []) [(y1, c.s1)] c.y2 c.reps2 c.tab2)

/-- Each level-1 case of T is refuted, or all of its level-2 children are. -/
def NFRefuted (r : Nat) (T : TypeNF) : Prop :=
  ∀ c ∈ T.cases, ¬ Satisfiable (cnfZ2KN r [(T.y1, c.s1)]).2 ∨
    ∀ s ∈ c.reps2, ¬ Satisfiable (cnfZ2KN r [(T.y1, c.s1), (c.y2, s)]).2

/-- No residual has K-type r, given the kernel checks of T and the refutations of its cases.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noType_of_nf (r : Nat) (T : TypeNF) (h1 : check1 r T = true)
    (h2 : T.cases.all (check2 r T.y1) = true) (hR : NFRefuted r T) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ kvec X = KType.repTab.getD r [] := by
  rintro ⟨X, hC, e⟩
  obtain ⟨X1, hC1, e1, _, s1, hs1, hp1⟩ :=
    levelK _ [] T.y1 _ T.tab1 h1 hC e (fun _ hp => nomatch hp)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs1
  have hk1 : ∀ p ∈ [(T.y1, c.s1)], PairAt X1 p.1 p.2 := by
    intro p hp
    cases hp with
    | head => exact hp1
    | tail _ h => exact nomatch h
  rcases hR c hc with hu | hu
  · exact hu (cnfZ2KN_sound hC1 e1 hk1)
  · have hc2 : check2 r T.y1 c = true := all_of_mem h2 hc
    obtain ⟨X2, hC2, e2, hk2, s2, hs2, hp2⟩ :=
      levelK _ _ c.y2 c.reps2 c.tab2 hc2 hC1 e1 hk1
    refine hu s2 hs2 (cnfZ2KN_sound hC2 e2 ?_)
    intro p hp
    cases hp with
    | head => exact hk2 _ (List.Mem.head _)
    | tail _ h =>
      cases h with
      | head => exact hp2
      | tail _ h' => exact nomatch h'

end KTypeNF
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.KTypeNF.ktype_pull
#print axioms Matrix99.Z2Block.KTypeNF.pair_of_two
#print axioms Matrix99.Z2Block.KTypeNF.kPairs_pair
#print axioms Matrix99.Z2Block.KTypeNF.inOrb_of
#print axioms Matrix99.Z2Block.KTypeNF.inOrb_symm
#print axioms Matrix99.Z2Block.KTypeNF.pairAt_left
#print axioms Matrix99.Z2Block.KTypeNF.excl_known
#print axioms Matrix99.Z2Block.KTypeNF.excl_mate
#print axioms Matrix99.Z2Block.KTypeNF.levelK
#print axioms Matrix99.Z2Block.KTypeNF.pairUnits_eval
#print axioms Matrix99.Z2Block.KTypeNF.cnfZ2KN_sound
#print axioms Matrix99.Z2Block.KTypeNF.noType_of_nf
