/-
# K-type canonical form: definitions and the generic checker

Track B, stage 1 (docs/hz2_paths/30_ktype_cnf.md).  The kind-2 graph K of a flip84-invariant
Conway residual X is the set of edge-pairs c : Fin 21 with `K2 X c`; `kvec X` is its 21-bit
vector.  By Theorem P′ (`Z2Q0Deg3.noKDeg3`) K has maximum degree ≤ 2.  Relabelling X by the
matching-edge transposition t = (e1 t, e2 t) acts on bit vectors by `applyT t`
(`kvec_pull`).

The walk `walkG` runs over the 21-bit tree on reversed (cons) prefixes, pruned by the degree
triples `tmaxR` (the 140 triples of three edge-pairs through one edge, listed under their largest
edge-pair, as offsets into the reversed prefix).  It threads no state.  A chunk check
`allW (walkG List.reverse 10 rp) tab` zips the leaves below the reversed 11-bit prefix rp with
the witness entries `r :: ts` of tab: the transpositions ts carry the leaf to `repTab[r]`
(`leafOk`, `allW_sound`).  `kvec_mem` puts the K-vector of every residual below one of the 292
prefixes `prefixesR` (`top_ok`).  The witness tables live in Conway/Z2KTypeChunks/, one file per
6-bit prefix and one declaration per 11-bit prefix (kernel caches are per declaration).

Every theorem below: PROVED (choice-free); the axiom sets are recorded next to each statement
and the `#print axioms` lines are at the end of the file.
-/
import Conway.Z2Q0Deg3

namespace Matrix99
open ConwayOrbit

namespace Z2Block
namespace KType
open Z2Quotient Z2NoTwin Z2TwoTwin Z2Q0Deg3

variable {X : Matrix 84 84}

/-! ## Bit lists -/

def f21 (n : Nat) : Fin 21 := ⟨n % 21, Nat.mod_lt _ (by decide)⟩

def f7 (n : Nat) : Fin 7 := ⟨n % 7, Nat.mod_lt _ (by decide)⟩

/-- PROVED (choice-free), axioms [propext]. -/
theorem f21_val (c : Fin 21) : f21 c.val = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)

/-- PROVED (choice-free), axioms [propext]. -/
theorem f21_val_of_lt {n : Nat} (h : n < 21) : (f21 n).val = n := Nat.mod_eq_of_lt h

/-- Total lookup with default `false`. -/
def nth : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, n + 1 => nth l n

/-- `tabB f i n = [f i, …, f (i + n - 1)]`. -/
def tabB (f : Nat → Bool) : Nat → Nat → List Bool
  | _, 0 => []
  | i, n + 1 => f i :: tabB f (i + 1) n

def tabN (f : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, n + 1 => f i :: tabN f (i + 1) n

/-- PROVED (choice-free), no axioms. -/
theorem nth_tabB (f : Nat → Bool) : ∀ (n i k : Nat), k < n → nth (tabB f i n) k = f (i + k)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, i, k + 1, h => by
    show nth (tabB f (i + 1) n) k = f (i + (k + 1))
    rw [nth_tabB f n (i + 1) k (Nat.lt_of_succ_lt_succ h), Nat.add_assoc, Nat.add_comm 1 k]

/-- PROVED (choice-free), no axioms. -/
theorem length_tabB (f : Nat → Bool) : ∀ (n i : Nat), (tabB f i n).length = n
  | 0, _ => rfl
  | n + 1, i => congrArg Nat.succ (length_tabB f n (i + 1))

/-- PROVED (choice-free), no axioms. -/
theorem tabB_snoc (f : Nat → Bool) : ∀ (n i : Nat), tabB f i n ++ [f (i + n)] = tabB f i (n + 1)
  | 0, _ => rfl
  | n + 1, i => by
    show f i :: (tabB f (i + 1) n ++ [f (i + (n + 1))]) = f i :: tabB f (i + 1) (n + 1)
    rw [← tabB_snoc f n (i + 1), Nat.add_assoc, Nat.add_comm 1 n]

/-- PROVED (choice-free), no axioms. -/
theorem tabB_add (f : Nat → Bool) : ∀ (m n i : Nat),
    tabB f i (m + n) = tabB f i m ++ tabB f (i + m) n
  | 0, n, i => by rw [Nat.zero_add]; rfl
  | m + 1, n, i => by
    rw [Nat.add_right_comm]
    show f i :: tabB f (i + 1) (m + n) = f i :: (tabB f (i + 1) m ++ tabB f (i + (m + 1)) n)
    rw [tabB_add f m n (i + 1), Nat.add_assoc, Nat.add_comm 1 m]

/-- PROVED (choice-free), no axioms. -/
theorem map_tabN (g : Nat → Bool) (f : Nat → Nat) : ∀ (n i : Nat),
    (tabN f i n).map g = tabB (fun m => g (f m)) i n
  | 0, _ => rfl
  | n + 1, i => congrArg (List.cons (g (f i))) (map_tabN g f n (i + 1))

/-- Bool-list equality by an explicit comparator. -/
def beqL : List Bool → List Bool → Bool
  | [], [] => true
  | true :: l, true :: m => beqL l m
  | false :: l, false :: m => beqL l m
  | _, _ => false

/-- PROVED (choice-free), axioms [propext]. -/
theorem beqL_sound : ∀ (l m : List Bool), beqL l m = true → l = m
  | [], [], _ => rfl
  | true :: l, true :: m, h => congrArg (List.cons true) (beqL_sound l m h)
  | false :: l, false :: m, h => congrArg (List.cons false) (beqL_sound l m h)
  | [], _ :: _, h => Bool.noConfusion h
  | true :: _, [], h => Bool.noConfusion h
  | false :: _, [], h => Bool.noConfusion h
  | true :: _, false :: _, h => Bool.noConfusion h
  | false :: _, true :: _, h => Bool.noConfusion h

/-! ## Transpositions of matching edges -/

/-- Row t: the edge-pair index of {τ (e1 c), τ (e2 c)}, τ the transposition (e1 t, e2 t). -/
def tcTab : List (List Nat) :=
  [[0, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
   [6, 1, 11, 12, 13, 14, 0, 7, 8, 9, 10, 2, 3, 4, 5, 15, 16, 17, 18, 19, 20],
   [7, 11, 2, 15, 16, 17, 6, 0, 8, 9, 10, 1, 12, 13, 14, 3, 4, 5, 18, 19, 20],
   [8, 12, 15, 3, 18, 19, 6, 7, 0, 9, 10, 11, 1, 13, 14, 2, 16, 17, 4, 5, 20],
   [9, 13, 16, 18, 4, 20, 6, 7, 8, 0, 10, 11, 12, 1, 14, 15, 2, 17, 3, 19, 5],
   [10, 14, 17, 19, 20, 5, 6, 7, 8, 9, 0, 11, 12, 13, 1, 15, 16, 2, 18, 3, 4],
   [1, 0, 2, 3, 4, 5, 6, 11, 12, 13, 14, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20],
   [2, 1, 0, 3, 4, 5, 11, 7, 15, 16, 17, 6, 12, 13, 14, 8, 9, 10, 18, 19, 20],
   [3, 1, 2, 0, 4, 5, 12, 15, 8, 18, 19, 11, 6, 13, 14, 7, 16, 17, 9, 10, 20],
   [4, 1, 2, 3, 0, 5, 13, 16, 18, 9, 20, 11, 12, 6, 14, 15, 7, 17, 8, 19, 10],
   [5, 1, 2, 3, 4, 0, 14, 17, 19, 20, 10, 11, 12, 13, 6, 15, 16, 7, 18, 8, 9],
   [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11, 15, 16, 17, 12, 13, 14, 18, 19, 20],
   [0, 3, 2, 1, 4, 5, 8, 7, 6, 9, 10, 15, 12, 18, 19, 11, 16, 17, 13, 14, 20],
   [0, 4, 2, 3, 1, 5, 9, 7, 8, 6, 10, 16, 18, 13, 20, 15, 11, 17, 12, 19, 14],
   [0, 5, 2, 3, 4, 1, 10, 7, 8, 9, 6, 17, 19, 20, 14, 15, 16, 11, 18, 12, 13],
   [0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 12, 11, 13, 14, 15, 18, 19, 16, 17, 20],
   [0, 1, 4, 3, 2, 5, 6, 9, 8, 7, 10, 13, 12, 11, 14, 18, 16, 20, 15, 19, 17],
   [0, 1, 5, 3, 4, 2, 6, 10, 8, 9, 7, 14, 12, 13, 11, 19, 20, 17, 18, 15, 16],
   [0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11, 13, 12, 14, 16, 15, 17, 18, 20, 19],
   [0, 1, 2, 5, 4, 3, 6, 7, 10, 9, 8, 11, 14, 13, 12, 17, 16, 15, 20, 19, 18],
   [0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11, 12, 14, 13, 15, 17, 16, 19, 18, 20]]

def tcF (t c : Fin 21) : Fin 21 := f21 ((tcTab.getD t.val []).getD c.val 0)

def piT (t : Fin 21) : Fin 14 → Fin 14 := pperm (etr (e1 t) (e2 t))

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem piT_inj (t : Fin 21) : ∀ a b, piT t a = piT t b → a = b := by
  intro a b h
  have h' : pperm (etr (e1 t) (e2 t)) a = pperm (etr (e1 t) (e2 t)) b := h
  rw [← pperm_left _ _ (etr_invol (e1 t) (e2 t)) a, h',
    pperm_left _ _ (etr_invol (e1 t) (e2 t)) b]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem piT_surj (t : Fin 21) : ∀ b, ∃ a, piT t a = b :=
  fun b => ⟨piT t b, pperm_left _ _ (etr_invol (e1 t) (e2 t)) b⟩

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem piT_tw (t : Fin 21) : ∀ a, piT t (tw14 a) = tw14 (piT t a) :=
  pperm_tw (etr (e1 t) (e2 t))

/-- Part 0 of `tc_data` (t.val in [0, 7)).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tc_data0 : ∀ t : Fin 21, t.val < 7 → ∀ c : Fin 21,
    bs (orb (rhoP (piT t) (rep (lo c)))) = tcF t c ∧
      orb (rhoP (piT t) (rep (hi c))) = mt (orb (rhoP (piT t) (rep (lo c)))) ∧
      tcF t (tcF t c) = c := by
  decide +kernel

/-- Part 0 of `rho_invol`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem rho_invol0 : ∀ t : Fin 21, t.val < 7 → ∀ y : Fin 84,
    rhoP (piT t) (rhoP (piT t) y) = y := by
  decide +kernel

/-- Part 1 of `tc_data` (t.val in [7, 14)).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tc_data1 : ∀ t : Fin 21, 7 ≤ t.val → t.val < 14 → ∀ c : Fin 21,
    bs (orb (rhoP (piT t) (rep (lo c)))) = tcF t c ∧
      orb (rhoP (piT t) (rep (hi c))) = mt (orb (rhoP (piT t) (rep (lo c)))) ∧
      tcF t (tcF t c) = c := by
  decide +kernel

/-- Part 1 of `rho_invol`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem rho_invol1 : ∀ t : Fin 21, 7 ≤ t.val → t.val < 14 → ∀ y : Fin 84,
    rhoP (piT t) (rhoP (piT t) y) = y := by
  decide +kernel

/-- Part 2 of `tc_data` (t.val in [14, 21)).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tc_data2 : ∀ t : Fin 21, 14 ≤ t.val → t.val < 21 → ∀ c : Fin 21,
    bs (orb (rhoP (piT t) (rep (lo c)))) = tcF t c ∧
      orb (rhoP (piT t) (rep (hi c))) = mt (orb (rhoP (piT t) (rep (lo c)))) ∧
      tcF t (tcF t c) = c := by
  decide +kernel

/-- Part 2 of `rho_invol`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem rho_invol2 : ∀ t : Fin 21, 14 ≤ t.val → t.val < 21 → ∀ y : Fin 84,
    rhoP (piT t) (rhoP (piT t) y) = y := by
  decide +kernel

/-- The relabelling by t sends the two orbits over c to mates over `tcF t c`, and `tcF t` is
    an involution.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tc_data (t c : Fin 21) :
    bs (orb (rhoP (piT t) (rep (lo c)))) = tcF t c ∧
      orb (rhoP (piT t) (rep (hi c))) = mt (orb (rhoP (piT t) (rep (lo c)))) ∧
      tcF t (tcF t c) = c :=
  if h1 : t.val < 7 then tc_data0 t h1 c
  else if h2 : t.val < 14 then tc_data1 t (Nat.le_of_not_lt h1) h2 c
  else tc_data2 t (Nat.le_of_not_lt h2) t.isLt c

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem rho_invol (t : Fin 21) (y : Fin 84) : rhoP (piT t) (rhoP (piT t) y) = y :=
  if h1 : t.val < 7 then rho_invol0 t h1 y
  else if h2 : t.val < 14 then rho_invol1 t (Nat.le_of_not_lt h1) h2 y
  else rho_invol2 t (Nat.le_of_not_lt h2) t.isLt y

/-- PROVED (choice-free), axioms [propext]. -/
theorem tcTab_rows : ∀ t : Fin 21,
    tcTab.getD t.val [] = tabN (fun m => (tcF t (f21 m)).val) 0 21 := by
  decide +kernel

/-- Kind 2 under the transposition t.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem K2_tr (hC : FlipConway X) (t c : Fin 21) :
    K2 (pullX X (rhoP (piT t))) c ↔ K2 X (tcF t c) := by
  constructor
  · intro hk
    have hY : FlipConway (pullX X (rhoP (piT t))) :=
      relabel (piT t) (piT_inj t) (piT_surj t) (piT_tw t) X hC.1 hC.2
    have d := tc_data t (tcF t c)
    have h2 := K2_pull hY (piT t) (piT_inj t) (piT_tw t) (d.1.trans (tc_data t c).2.2) d.2.1 hk
    have hXX : pullX (pullX X (rhoP (piT t))) (rhoP (piT t)) = X :=
      funext fun y => funext fun z => by
        show X (rhoP (piT t) (rhoP (piT t) y)) (rhoP (piT t) (rhoP (piT t) z)) = X y z
        rw [rho_invol, rho_invol]
    rw [hXX] at h2
    exact h2
  · intro hk
    have d := tc_data t c
    exact K2_pull hC (piT t) (piT_inj t) (piT_tw t) d.1 d.2.1 hk

/-! ## The K-vector -/

instance K2dec (X : Matrix 84 84) (c : Fin 21) : Decidable (K2 X c) :=
  inferInstanceAs (Decidable (Q X (lo c) (hi c) = 2))

def kvecF (X : Matrix 84 84) (n : Nat) : Bool := decide (K2 X (f21 n))

/-- The 21 kind-2 bits of X. -/
def kvec (X : Matrix 84 84) : List Bool := tabB (kvecF X) 0 21

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem nth_kvec (c : Fin 21) : nth (kvec X) c.val = decide (K2 X c) := by
  unfold kvec
  rw [nth_tabB _ 21 0 c.val c.isLt, Nat.zero_add]
  unfold kvecF
  rw [f21_val]

def applyT (t : Nat) (g : List Bool) : List Bool := (tcTab.getD t []).map (nth g)

def applyTs (ts : List Nat) (g : List Bool) : List Bool := ts.foldl (fun h t => applyT t h) g

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kvec_pull (hC : FlipConway X) (t : Fin 21) :
    kvec (pullX X (rhoP (piT t))) = applyT t.val (kvec X) := by
  unfold applyT
  rw [tcTab_rows t, map_tabN]
  show tabB (kvecF (pullX X (rhoP (piT t)))) 0 21 = _
  apply congrArg (fun f => tabB f 0 21)
  funext m
  rw [nth_kvec (tcF t (f21 m))]
  exact decide_eq_decide.mpr (K2_tr hC t (f21 m))

/-- A sequence of transpositions is realized by a relabelled residual.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem relabel_seq : ∀ (ts : List Nat) (X : Matrix 84 84), FlipConway X →
    (∀ t ∈ ts, t < 21) → ∃ Y : Matrix 84 84, FlipConway Y ∧ kvec Y = applyTs ts (kvec X)
  | [], X, hC, _ => ⟨X, hC, rfl⟩
  | t :: ts, X, hC, hb => by
    have ht : t < 21 := hb t (List.Mem.head _)
    have hY : FlipConway (pullX X (rhoP (piT ⟨t, ht⟩))) :=
      relabel (piT ⟨t, ht⟩) (piT_inj _) (piT_surj _) (piT_tw _) X hC.1 hC.2
    obtain ⟨Z, hZ, e⟩ := relabel_seq ts _ hY (fun u hu => hb u (List.Mem.tail _ hu))
    refine ⟨Z, hZ, ?_⟩
    rw [e, kvec_pull hC ⟨t, ht⟩]
    rfl

/-! ## Degree pruning on reversed prefixes

The walk builds the bit vector back to front: `rp = [g (k-1), …, g 0]` after k steps.  Entry
(i, o1, o2) of row c of `tmaxR` stands for the edge-pairs a = c-1-o1 and b = c-1-o2, which
together with c pass through edge i; the bits of a and b are `nth rp o1` and `nth rp o2`. -/

def tmaxR : List (List (Nat × Nat × Nat)) :=
  [[],
   [],
   [(0, 1, 0)],
   [(0, 2, 1), (0, 2, 0), (0, 1, 0)],
   [(0, 3, 2), (0, 3, 1), (0, 3, 0), (0, 2, 1), (0, 2, 0), (0, 1, 0)],
   [(0, 4, 3), (0, 4, 2), (0, 4, 1), (0, 4, 0), (0, 3, 2), (0, 3, 1), (0, 3, 0), (0, 2, 1), (0, 2, 0), (0, 1, 0)],
   [],
   [(1, 6, 0)],
   [(1, 7, 1), (1, 7, 0), (1, 1, 0)],
   [(1, 8, 2), (1, 8, 1), (1, 8, 0), (1, 2, 1), (1, 2, 0), (1, 1, 0)],
   [(1, 9, 3), (1, 9, 2), (1, 9, 1), (1, 9, 0), (1, 3, 2), (1, 3, 1), (1, 3, 0), (1, 2, 1), (1, 2, 0), (1, 1, 0)],
   [(2, 9, 4), (3, 8, 3)],
   [(2, 10, 5), (2, 10, 0), (4, 8, 3), (2, 5, 0)],
   [(2, 11, 6), (2, 11, 1), (2, 11, 0), (5, 8, 3), (2, 6, 1), (2, 6, 0), (2, 1, 0)],
   [(2, 12, 7), (2, 12, 2), (2, 12, 1), (2, 12, 0), (6, 8, 3), (2, 7, 2), (2, 7, 1), (2, 7, 0), (2, 2, 1), (2, 2, 0), (2, 1, 0)],
   [(3, 12, 7), (3, 12, 3), (4, 11, 6), (4, 11, 2), (3, 7, 3), (4, 6, 2)],
   [(3, 13, 8), (3, 13, 4), (3, 13, 0), (5, 11, 6), (5, 11, 2), (3, 8, 4), (3, 8, 0), (5, 6, 2), (3, 4, 0)],
   [(3, 14, 9), (3, 14, 5), (3, 14, 1), (3, 14, 0), (6, 11, 6), (6, 11, 2), (3, 9, 5), (3, 9, 1), (3, 9, 0), (6, 6, 2), (3, 5, 1), (3, 5, 0), (3, 1, 0)],
   [(4, 14, 9), (4, 14, 5), (4, 14, 2), (5, 13, 8), (5, 13, 4), (5, 13, 1), (4, 9, 5), (4, 9, 2), (5, 8, 4), (5, 8, 1), (4, 5, 2), (5, 4, 1)],
   [(4, 15, 10), (4, 15, 6), (4, 15, 3), (4, 15, 0), (6, 13, 8), (6, 13, 4), (6, 13, 1), (4, 10, 6), (4, 10, 3), (4, 10, 0), (6, 8, 4), (6, 8, 1), (4, 6, 3), (4, 6, 0), (6, 4, 1), (4, 3, 0)],
   [(5, 15, 10), (5, 15, 6), (5, 15, 3), (5, 15, 1), (6, 14, 9), (6, 14, 5), (6, 14, 2), (6, 14, 0), (5, 10, 6), (5, 10, 3), (5, 10, 1), (6, 9, 5), (6, 9, 2), (6, 9, 0), (5, 6, 3), (5, 6, 1), (6, 5, 2), (6, 5, 0), (5, 3, 1), (6, 2, 0)]]

/-- PROVED (choice-free), axioms [propext]. -/
theorem tmax_data : ∀ c : Fin 21, ∀ e ∈ tmaxR.getD c.val [],
    e.2.1 < c.val ∧ e.2.2 < c.val ∧ e.2.1 ≠ e.2.2 ∧
      inB (f7 e.1) (f21 (c.val - 1 - e.2.1)) = true ∧
      inB (f7 e.1) (f21 (c.val - 1 - e.2.2)) = true ∧ inB (f7 e.1) c = true := by
  decide +kernel

/-- Adding bit `b` in front of the reversed prefix `rp` creates no edge of K-degree 3. -/
def stepR (rp : List Bool) : Bool → Bool
  | false => true
  | true => (tmaxR.getD rp.length []).all fun e => !(nth rp e.2.1 && nth rp e.2.2)

/-- `rtab f k = [f (k-1), …, f 0]`. -/
def rtab (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => f k :: rtab f k

/-- PROVED (choice-free), no axioms. -/
theorem length_rtab (f : Nat → Bool) : ∀ k : Nat, (rtab f k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (length_rtab f k)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem nth_rtab (f : Nat → Bool) : ∀ (k j : Nat), j < k → nth (rtab f k) j = f (k - 1 - j)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, 0, _ => by
    show f k = f (k + 1 - 1 - 0)
    exact congrArg f (by omega)
  | k + 1, j + 1, h => by
    show nth (rtab f k) j = f (k + 1 - 1 - (j + 1))
    rw [nth_rtab f k j (Nat.lt_of_succ_lt_succ h)]
    exact congrArg f (by omega)

/-- PROVED (choice-free), axioms [propext]. -/
theorem reverse_rtab (f : Nat → Bool) : ∀ k : Nat, (rtab f k).reverse = tabB f 0 k
  | 0 => rfl
  | k + 1 => by
    show (f k :: rtab f k).reverse = tabB f 0 (k + 1)
    rw [List.reverse_cons, reverse_rtab f k]
    have e := tabB_snoc f k 0
    rw [Nat.zero_add] at e
    exact e

/-- The K-vector passes every pruning step.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kvec_step (hC : FlipConway X) (k : Nat) (hk : k < 21) :
    stepR (rtab (kvecF X) k) (kvecF X k) = true := by
  cases hb : kvecF X k with
  | false => rfl
  | true =>
    show (tmaxR.getD (rtab (kvecF X) k).length []).all _ = true
    rw [length_rtab, List.all_eq_true]
    intro e he
    have hd := tmax_data (f21 k) e (by rw [f21_val_of_lt hk]; exact he)
    rw [f21_val_of_lt hk] at hd
    obtain ⟨h1k, h2k, h12, ha, hb', hc⟩ := hd
    rw [nth_rtab _ k _ h1k, nth_rtab _ k _ h2k]
    cases h1 : kvecF X (k - 1 - e.2.1) with
    | false => rfl
    | true =>
      cases h2 : kvecF X (k - 1 - e.2.2) with
      | false => rfl
      | true =>
        exfalso
        have v1 := f21_val_of_lt (show k - 1 - e.2.1 < 21 by omega)
        have v2 := f21_val_of_lt (show k - 1 - e.2.2 < 21 by omega)
        have v3 := f21_val_of_lt hk
        apply noKDeg3
        refine ⟨X, f7 e.1, f21 (k - 1 - e.2.1), f21 (k - 1 - e.2.2), f21 k, hC, ha, hb', hc,
          ?_, ?_, ?_, of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true hb⟩
        · intro h; have := congrArg Fin.val h; omega
        · intro h; have := congrArg Fin.val h; omega
        · intro h; have := congrArg Fin.val h; omega


/-! ## Representatives and witnesses -/

/-- The 29 K-types (graphs of maximum degree ≤ 2 on 7 vertices up to isomorphism), as 21-bit
    vectors, sorted by edge count and then by edge list. -/
def repTab : List (List Bool) :=
  [[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   [true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
   [true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   [true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
   [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
   [true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false],
   [true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
   [true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
   [true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false],
   [true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false],
   [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, false],
   [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true],
   [true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, false],
   [true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true],
   [true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false],
   [true, false, false, true, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false],
   [true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, true, false, false],
   [true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true],
   [true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, true],
   [true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, true, false, false],
   [true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, true, false, true],
   [true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, true],
   [true, false, false, true, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true],
   [true, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, true, false, false],
   [true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, true, false, true],
   [true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, true, true],
   [true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, true, false, false, true, false, true]]

/-- A witness entry `r :: ts`: the transpositions ts carry g to `repTab[r]`. -/
def leafOk (g : List Bool) : List Nat → Bool
  | [] => false
  | r :: ts => decide (r < 29) && ts.all (fun t => decide (t < 21)) &&
      beqL (applyTs ts g) (repTab.getD r [])

def LeafGood (g : List Bool) : Prop :=
  ∃ r, r < 29 ∧ ∃ ts : List Nat, (∀ t ∈ ts, t < 21) ∧ applyTs ts g = repTab.getD r []

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem leafOk_sound (g : List Bool) : ∀ w : List Nat, leafOk g w = true → LeafGood g
  | [], h => Bool.noConfusion h
  | r :: ts, h => by
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    exact ⟨r, of_decide_eq_true h1, ts,
      fun t ht => of_decide_eq_true (List.all_eq_true.mp h2 t ht), beqL_sound _ _ h3⟩

/-! ## The walk

`walkG leaf n rp` lists `leaf` of every admissible extension of the reversed prefix `rp` by n
bits, bit false before bit true at each step.  No state is threaded through the walk; the chunk
check `allW` zips its leaves with the witness entries. -/

def walkG (leaf : List Bool → List Bool) : Nat → List Bool → List (List Bool)
  | 0, rp => [leaf rp]
  | n + 1, rp =>
    walkG leaf n (false :: rp) ++ (bif stepR rp true then walkG leaf n (true :: rp) else [])

/-- PROVED (choice-free), axioms [propext]. -/
theorem walkG_succ (leaf : List Bool → List Bool) (n : Nat) (rp : List Bool) :
    walkG leaf (n + 1) rp =
      walkG leaf n (false :: rp) ++ (bif stepR rp true then walkG leaf n (true :: rp) else []) :=
  rfl

/-- Every admissible bit function is reached by the walk.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem walkG_mem (leaf : List Bool → List Bool) (f : Nat → Bool)
    (hf : ∀ j, j < 21 → stepR (rtab f j) (f j) = true) :
    ∀ (n k : Nat), k + n ≤ 21 → leaf (rtab f (k + n)) ∈ walkG leaf n (rtab f k)
  | 0, _, _ => List.Mem.head _
  | n + 1, k, h => by
    have e : k + (n + 1) = k + 1 + n := by omega
    rw [e, walkG_succ]
    have ih := walkG_mem leaf f hf n (k + 1) (by omega)
    cases hk : f k with
    | false =>
      have hr : rtab f (k + 1) = false :: rtab f k := by
        show f k :: rtab f k = false :: rtab f k
        rw [hk]
      rw [hr] at ih
      exact List.mem_append_left _ ih
    | true =>
      have hr : rtab f (k + 1) = true :: rtab f k := by
        show f k :: rtab f k = true :: rtab f k
        rw [hk]
      rw [hr] at ih
      have hs : stepR (rtab f k) true = true := by
        have := hf k (by omega)
        rw [hk] at this
        exact this
      rw [hs]
      exact List.mem_append_right _ ih

/-- Leaves zipped with witness entries, every pair passing `leafOk`. -/
def allW : List (List Bool) → List (List Nat) → Bool
  | [], [] => true
  | g :: gs, w :: ws => leafOk g w && allW gs ws
  | _, _ => false

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem allW_sound : ∀ (gs : List (List Bool)) (ws : List (List Nat)), allW gs ws = true →
    ∀ g ∈ gs, LeafGood g
  | [], _, _, _, hg => nomatch hg
  | g :: gs, w :: ws, h, x, hx => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    cases hx with
    | head => exact leafOk_sound g w h1
    | tail _ hx => exact allW_sound gs ws h2 x hx
  | _ :: _, [], h, _, _ => Bool.noConfusion h

/-! ## The 292 chunk prefixes -/

/-- Comparator for lists of bit lists. -/
def beqLL : List (List Bool) → List (List Bool) → Bool
  | [], [] => true
  | a :: l, b :: m => beqL a b && beqLL l m
  | _, _ => false

/-- PROVED (choice-free), axioms [propext]. -/
theorem beqLL_sound : ∀ (l m : List (List Bool)), beqLL l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [beqL_sound a b h1, beqLL_sound l m h2]
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

/-- The reversed 11-bit prefixes that pass the pruning, in walk order (292 of them; at most 253
    leaves below each). -/
def prefixesR : List (List Bool) :=
  [[false, false, false, false, false, false, false, false, false, false, false],
   [true, false, false, false, false, false, false, false, false, false, false],
   [false, true, false, false, false, false, false, false, false, false, false],
   [true, true, false, false, false, false, false, false, false, false, false],
   [false, false, true, false, false, false, false, false, false, false, false],
   [true, false, true, false, false, false, false, false, false, false, false],
   [false, true, true, false, false, false, false, false, false, false, false],
   [false, false, false, true, false, false, false, false, false, false, false],
   [true, false, false, true, false, false, false, false, false, false, false],
   [false, true, false, true, false, false, false, false, false, false, false],
   [false, false, true, true, false, false, false, false, false, false, false],
   [false, false, false, false, true, false, false, false, false, false, false],
   [true, false, false, false, true, false, false, false, false, false, false],
   [false, true, false, false, true, false, false, false, false, false, false],
   [false, false, true, false, true, false, false, false, false, false, false],
   [false, false, false, true, true, false, false, false, false, false, false],
   [false, false, false, false, false, true, false, false, false, false, false],
   [true, false, false, false, false, true, false, false, false, false, false],
   [false, true, false, false, false, true, false, false, false, false, false],
   [true, true, false, false, false, true, false, false, false, false, false],
   [false, false, true, false, false, true, false, false, false, false, false],
   [true, false, true, false, false, true, false, false, false, false, false],
   [false, true, true, false, false, true, false, false, false, false, false],
   [false, false, false, true, false, true, false, false, false, false, false],
   [true, false, false, true, false, true, false, false, false, false, false],
   [false, true, false, true, false, true, false, false, false, false, false],
   [false, false, true, true, false, true, false, false, false, false, false],
   [false, false, false, false, true, true, false, false, false, false, false],
   [true, false, false, false, true, true, false, false, false, false, false],
   [false, true, false, false, true, true, false, false, false, false, false],
   [false, false, true, false, true, true, false, false, false, false, false],
   [false, false, false, true, true, true, false, false, false, false, false],
   [false, false, false, false, false, false, true, false, false, false, false],
   [true, false, false, false, false, false, true, false, false, false, false],
   [false, true, false, false, false, false, true, false, false, false, false],
   [true, true, false, false, false, false, true, false, false, false, false],
   [false, false, true, false, false, false, true, false, false, false, false],
   [true, false, true, false, false, false, true, false, false, false, false],
   [false, true, true, false, false, false, true, false, false, false, false],
   [false, false, false, true, false, false, true, false, false, false, false],
   [true, false, false, true, false, false, true, false, false, false, false],
   [false, true, false, true, false, false, true, false, false, false, false],
   [false, false, true, true, false, false, true, false, false, false, false],
   [false, false, false, false, true, false, true, false, false, false, false],
   [true, false, false, false, true, false, true, false, false, false, false],
   [false, true, false, false, true, false, true, false, false, false, false],
   [false, false, true, false, true, false, true, false, false, false, false],
   [false, false, false, true, true, false, true, false, false, false, false],
   [false, false, false, false, false, true, true, false, false, false, false],
   [true, false, false, false, false, true, true, false, false, false, false],
   [false, true, false, false, false, true, true, false, false, false, false],
   [true, true, false, false, false, true, true, false, false, false, false],
   [false, false, true, false, false, true, true, false, false, false, false],
   [true, false, true, false, false, true, true, false, false, false, false],
   [false, true, true, false, false, true, true, false, false, false, false],
   [false, false, false, true, false, true, true, false, false, false, false],
   [true, false, false, true, false, true, true, false, false, false, false],
   [false, true, false, true, false, true, true, false, false, false, false],
   [false, false, true, true, false, true, true, false, false, false, false],
   [false, false, false, false, true, true, true, false, false, false, false],
   [true, false, false, false, true, true, true, false, false, false, false],
   [false, true, false, false, true, true, true, false, false, false, false],
   [false, false, true, false, true, true, true, false, false, false, false],
   [false, false, false, true, true, true, true, false, false, false, false],
   [false, false, false, false, false, false, false, true, false, false, false],
   [true, false, false, false, false, false, false, true, false, false, false],
   [false, true, false, false, false, false, false, true, false, false, false],
   [true, true, false, false, false, false, false, true, false, false, false],
   [false, false, true, false, false, false, false, true, false, false, false],
   [true, false, true, false, false, false, false, true, false, false, false],
   [false, true, true, false, false, false, false, true, false, false, false],
   [false, false, false, true, false, false, false, true, false, false, false],
   [true, false, false, true, false, false, false, true, false, false, false],
   [false, true, false, true, false, false, false, true, false, false, false],
   [false, false, true, true, false, false, false, true, false, false, false],
   [false, false, false, false, true, false, false, true, false, false, false],
   [true, false, false, false, true, false, false, true, false, false, false],
   [false, true, false, false, true, false, false, true, false, false, false],
   [false, false, true, false, true, false, false, true, false, false, false],
   [false, false, false, true, true, false, false, true, false, false, false],
   [false, false, false, false, false, true, false, true, false, false, false],
   [true, false, false, false, false, true, false, true, false, false, false],
   [false, true, false, false, false, true, false, true, false, false, false],
   [true, true, false, false, false, true, false, true, false, false, false],
   [false, false, true, false, false, true, false, true, false, false, false],
   [true, false, true, false, false, true, false, true, false, false, false],
   [false, true, true, false, false, true, false, true, false, false, false],
   [false, false, false, true, false, true, false, true, false, false, false],
   [true, false, false, true, false, true, false, true, false, false, false],
   [false, true, false, true, false, true, false, true, false, false, false],
   [false, false, true, true, false, true, false, true, false, false, false],
   [false, false, false, false, true, true, false, true, false, false, false],
   [true, false, false, false, true, true, false, true, false, false, false],
   [false, true, false, false, true, true, false, true, false, false, false],
   [false, false, true, false, true, true, false, true, false, false, false],
   [false, false, false, true, true, true, false, true, false, false, false],
   [false, false, false, false, false, false, true, true, false, false, false],
   [true, false, false, false, false, false, true, true, false, false, false],
   [false, true, false, false, false, false, true, true, false, false, false],
   [true, true, false, false, false, false, true, true, false, false, false],
   [false, false, true, false, false, false, true, true, false, false, false],
   [true, false, true, false, false, false, true, true, false, false, false],
   [false, true, true, false, false, false, true, true, false, false, false],
   [false, false, false, true, false, false, true, true, false, false, false],
   [true, false, false, true, false, false, true, true, false, false, false],
   [false, true, false, true, false, false, true, true, false, false, false],
   [false, false, true, true, false, false, true, true, false, false, false],
   [false, false, false, false, true, false, true, true, false, false, false],
   [true, false, false, false, true, false, true, true, false, false, false],
   [false, true, false, false, true, false, true, true, false, false, false],
   [false, false, true, false, true, false, true, true, false, false, false],
   [false, false, false, true, true, false, true, true, false, false, false],
   [false, false, false, false, false, false, false, false, true, false, false],
   [true, false, false, false, false, false, false, false, true, false, false],
   [false, true, false, false, false, false, false, false, true, false, false],
   [true, true, false, false, false, false, false, false, true, false, false],
   [false, false, true, false, false, false, false, false, true, false, false],
   [true, false, true, false, false, false, false, false, true, false, false],
   [false, true, true, false, false, false, false, false, true, false, false],
   [false, false, false, true, false, false, false, false, true, false, false],
   [true, false, false, true, false, false, false, false, true, false, false],
   [false, true, false, true, false, false, false, false, true, false, false],
   [false, false, true, true, false, false, false, false, true, false, false],
   [false, false, false, false, true, false, false, false, true, false, false],
   [true, false, false, false, true, false, false, false, true, false, false],
   [false, true, false, false, true, false, false, false, true, false, false],
   [false, false, true, false, true, false, false, false, true, false, false],
   [false, false, false, true, true, false, false, false, true, false, false],
   [false, false, false, false, false, true, false, false, true, false, false],
   [true, false, false, false, false, true, false, false, true, false, false],
   [false, true, false, false, false, true, false, false, true, false, false],
   [true, true, false, false, false, true, false, false, true, false, false],
   [false, false, true, false, false, true, false, false, true, false, false],
   [true, false, true, false, false, true, false, false, true, false, false],
   [false, true, true, false, false, true, false, false, true, false, false],
   [false, false, false, true, false, true, false, false, true, false, false],
   [true, false, false, true, false, true, false, false, true, false, false],
   [false, true, false, true, false, true, false, false, true, false, false],
   [false, false, true, true, false, true, false, false, true, false, false],
   [false, false, false, false, true, true, false, false, true, false, false],
   [true, false, false, false, true, true, false, false, true, false, false],
   [false, true, false, false, true, true, false, false, true, false, false],
   [false, false, true, false, true, true, false, false, true, false, false],
   [false, false, false, true, true, true, false, false, true, false, false],
   [false, false, false, false, false, false, true, false, true, false, false],
   [true, false, false, false, false, false, true, false, true, false, false],
   [false, true, false, false, false, false, true, false, true, false, false],
   [true, true, false, false, false, false, true, false, true, false, false],
   [false, false, true, false, false, false, true, false, true, false, false],
   [true, false, true, false, false, false, true, false, true, false, false],
   [false, true, true, false, false, false, true, false, true, false, false],
   [false, false, false, true, false, false, true, false, true, false, false],
   [true, false, false, true, false, false, true, false, true, false, false],
   [false, true, false, true, false, false, true, false, true, false, false],
   [false, false, true, true, false, false, true, false, true, false, false],
   [false, false, false, false, true, false, true, false, true, false, false],
   [true, false, false, false, true, false, true, false, true, false, false],
   [false, true, false, false, true, false, true, false, true, false, false],
   [false, false, true, false, true, false, true, false, true, false, false],
   [false, false, false, true, true, false, true, false, true, false, false],
   [false, false, false, false, false, false, false, true, true, false, false],
   [true, false, false, false, false, false, false, true, true, false, false],
   [false, true, false, false, false, false, false, true, true, false, false],
   [true, true, false, false, false, false, false, true, true, false, false],
   [false, false, true, false, false, false, false, true, true, false, false],
   [true, false, true, false, false, false, false, true, true, false, false],
   [false, true, true, false, false, false, false, true, true, false, false],
   [false, false, false, true, false, false, false, true, true, false, false],
   [true, false, false, true, false, false, false, true, true, false, false],
   [false, true, false, true, false, false, false, true, true, false, false],
   [false, false, true, true, false, false, false, true, true, false, false],
   [false, false, false, false, true, false, false, true, true, false, false],
   [true, false, false, false, true, false, false, true, true, false, false],
   [false, true, false, false, true, false, false, true, true, false, false],
   [false, false, true, false, true, false, false, true, true, false, false],
   [false, false, false, true, true, false, false, true, true, false, false],
   [false, false, false, false, false, false, false, false, false, true, false],
   [true, false, false, false, false, false, false, false, false, true, false],
   [false, true, false, false, false, false, false, false, false, true, false],
   [true, true, false, false, false, false, false, false, false, true, false],
   [false, false, true, false, false, false, false, false, false, true, false],
   [true, false, true, false, false, false, false, false, false, true, false],
   [false, true, true, false, false, false, false, false, false, true, false],
   [false, false, false, true, false, false, false, false, false, true, false],
   [true, false, false, true, false, false, false, false, false, true, false],
   [false, true, false, true, false, false, false, false, false, true, false],
   [false, false, true, true, false, false, false, false, false, true, false],
   [false, false, false, false, true, false, false, false, false, true, false],
   [true, false, false, false, true, false, false, false, false, true, false],
   [false, true, false, false, true, false, false, false, false, true, false],
   [false, false, true, false, true, false, false, false, false, true, false],
   [false, false, false, true, true, false, false, false, false, true, false],
   [false, false, false, false, false, true, false, false, false, true, false],
   [true, false, false, false, false, true, false, false, false, true, false],
   [false, true, false, false, false, true, false, false, false, true, false],
   [true, true, false, false, false, true, false, false, false, true, false],
   [false, false, true, false, false, true, false, false, false, true, false],
   [true, false, true, false, false, true, false, false, false, true, false],
   [false, true, true, false, false, true, false, false, false, true, false],
   [false, false, false, true, false, true, false, false, false, true, false],
   [true, false, false, true, false, true, false, false, false, true, false],
   [false, true, false, true, false, true, false, false, false, true, false],
   [false, false, true, true, false, true, false, false, false, true, false],
   [false, false, false, false, true, true, false, false, false, true, false],
   [true, false, false, false, true, true, false, false, false, true, false],
   [false, true, false, false, true, true, false, false, false, true, false],
   [false, false, true, false, true, true, false, false, false, true, false],
   [false, false, false, true, true, true, false, false, false, true, false],
   [false, false, false, false, false, false, true, false, false, true, false],
   [true, false, false, false, false, false, true, false, false, true, false],
   [false, true, false, false, false, false, true, false, false, true, false],
   [true, true, false, false, false, false, true, false, false, true, false],
   [false, false, true, false, false, false, true, false, false, true, false],
   [true, false, true, false, false, false, true, false, false, true, false],
   [false, true, true, false, false, false, true, false, false, true, false],
   [false, false, false, true, false, false, true, false, false, true, false],
   [true, false, false, true, false, false, true, false, false, true, false],
   [false, true, false, true, false, false, true, false, false, true, false],
   [false, false, true, true, false, false, true, false, false, true, false],
   [false, false, false, false, true, false, true, false, false, true, false],
   [true, false, false, false, true, false, true, false, false, true, false],
   [false, true, false, false, true, false, true, false, false, true, false],
   [false, false, true, false, true, false, true, false, false, true, false],
   [false, false, false, true, true, false, true, false, false, true, false],
   [false, false, false, false, false, false, false, true, false, true, false],
   [true, false, false, false, false, false, false, true, false, true, false],
   [false, true, false, false, false, false, false, true, false, true, false],
   [true, true, false, false, false, false, false, true, false, true, false],
   [false, false, true, false, false, false, false, true, false, true, false],
   [true, false, true, false, false, false, false, true, false, true, false],
   [false, true, true, false, false, false, false, true, false, true, false],
   [false, false, false, true, false, false, false, true, false, true, false],
   [true, false, false, true, false, false, false, true, false, true, false],
   [false, true, false, true, false, false, false, true, false, true, false],
   [false, false, true, true, false, false, false, true, false, true, false],
   [false, false, false, false, true, false, false, true, false, true, false],
   [true, false, false, false, true, false, false, true, false, true, false],
   [false, true, false, false, true, false, false, true, false, true, false],
   [false, false, true, false, true, false, false, true, false, true, false],
   [false, false, false, true, true, false, false, true, false, true, false],
   [false, false, false, false, false, false, false, false, true, true, false],
   [true, false, false, false, false, false, false, false, true, true, false],
   [false, true, false, false, false, false, false, false, true, true, false],
   [true, true, false, false, false, false, false, false, true, true, false],
   [false, false, true, false, false, false, false, false, true, true, false],
   [true, false, true, false, false, false, false, false, true, true, false],
   [false, true, true, false, false, false, false, false, true, true, false],
   [false, false, false, true, false, false, false, false, true, true, false],
   [true, false, false, true, false, false, false, false, true, true, false],
   [false, true, false, true, false, false, false, false, true, true, false],
   [false, false, true, true, false, false, false, false, true, true, false],
   [false, false, false, false, true, false, false, false, true, true, false],
   [true, false, false, false, true, false, false, false, true, true, false],
   [false, true, false, false, true, false, false, false, true, true, false],
   [false, false, true, false, true, false, false, false, true, true, false],
   [false, false, false, true, true, false, false, false, true, true, false],
   [false, false, false, false, false, false, false, false, false, false, true],
   [true, false, false, false, false, false, false, false, false, false, true],
   [false, true, false, false, false, false, false, false, false, false, true],
   [false, false, true, false, false, false, false, false, false, false, true],
   [false, false, false, true, false, false, false, false, false, false, true],
   [false, false, false, false, true, false, false, false, false, false, true],
   [false, false, false, false, false, true, false, false, false, false, true],
   [true, false, false, false, false, true, false, false, false, false, true],
   [false, true, false, false, false, true, false, false, false, false, true],
   [false, false, true, false, false, true, false, false, false, false, true],
   [false, false, false, true, false, true, false, false, false, false, true],
   [false, false, false, false, true, true, false, false, false, false, true],
   [false, false, false, false, false, false, true, false, false, false, true],
   [true, false, false, false, false, false, true, false, false, false, true],
   [false, true, false, false, false, false, true, false, false, false, true],
   [false, false, true, false, false, false, true, false, false, false, true],
   [false, false, false, true, false, false, true, false, false, false, true],
   [false, false, false, false, true, false, true, false, false, false, true],
   [false, false, false, false, false, false, false, true, false, false, true],
   [true, false, false, false, false, false, false, true, false, false, true],
   [false, true, false, false, false, false, false, true, false, false, true],
   [false, false, true, false, false, false, false, true, false, false, true],
   [false, false, false, true, false, false, false, true, false, false, true],
   [false, false, false, false, true, false, false, true, false, false, true],
   [false, false, false, false, false, false, false, false, true, false, true],
   [true, false, false, false, false, false, false, false, true, false, true],
   [false, true, false, false, false, false, false, false, true, false, true],
   [false, false, true, false, false, false, false, false, true, false, true],
   [false, false, false, true, false, false, false, false, true, false, true],
   [false, false, false, false, true, false, false, false, true, false, true],
   [false, false, false, false, false, false, false, false, false, true, true],
   [true, false, false, false, false, false, false, false, false, true, true],
   [false, true, false, false, false, false, false, false, false, true, true],
   [false, false, true, false, false, false, false, false, false, true, true],
   [false, false, false, true, false, false, false, false, false, true, true],
   [false, false, false, false, true, false, false, false, false, true, true]]

/-- PROVED (choice-free), axioms [propext]. -/
theorem top_ok : beqLL (walkG id 11 []) prefixesR = true := by
  decide +kernel

/-- The K-vector of a residual lies below one of the 292 prefixes.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kvec_mem (hC : FlipConway X) :
    kvec X ∈ walkG List.reverse 10 (rtab (kvecF X) 11) ∧ rtab (kvecF X) 11 ∈ prefixesR := by
  have hf : ∀ j, j < 21 → stepR (rtab (kvecF X) j) (kvecF X j) = true := kvec_step hC
  refine ⟨?_, ?_⟩
  · have h := walkG_mem List.reverse (kvecF X) hf 10 11 (by decide)
    rw [reverse_rtab] at h
    exact h
  · have h := walkG_mem id (kvecF X) hf 11 0 (by decide)
    rw [← beqLL_sound _ _ top_ok]
    exact h

end KType
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.KType.f21_val
#print axioms Matrix99.Z2Block.KType.f21_val_of_lt
#print axioms Matrix99.Z2Block.KType.nth_tabB
#print axioms Matrix99.Z2Block.KType.length_tabB
#print axioms Matrix99.Z2Block.KType.tabB_snoc
#print axioms Matrix99.Z2Block.KType.tabB_add
#print axioms Matrix99.Z2Block.KType.map_tabN
#print axioms Matrix99.Z2Block.KType.beqL_sound
#print axioms Matrix99.Z2Block.KType.piT_inj
#print axioms Matrix99.Z2Block.KType.piT_surj
#print axioms Matrix99.Z2Block.KType.piT_tw
#print axioms Matrix99.Z2Block.KType.tc_data0
#print axioms Matrix99.Z2Block.KType.rho_invol0
#print axioms Matrix99.Z2Block.KType.tc_data1
#print axioms Matrix99.Z2Block.KType.rho_invol1
#print axioms Matrix99.Z2Block.KType.tc_data2
#print axioms Matrix99.Z2Block.KType.rho_invol2
#print axioms Matrix99.Z2Block.KType.tc_data
#print axioms Matrix99.Z2Block.KType.rho_invol
#print axioms Matrix99.Z2Block.KType.tcTab_rows
#print axioms Matrix99.Z2Block.KType.K2_tr
#print axioms Matrix99.Z2Block.KType.nth_kvec
#print axioms Matrix99.Z2Block.KType.kvec_pull
#print axioms Matrix99.Z2Block.KType.relabel_seq
#print axioms Matrix99.Z2Block.KType.tmax_data
#print axioms Matrix99.Z2Block.KType.length_rtab
#print axioms Matrix99.Z2Block.KType.nth_rtab
#print axioms Matrix99.Z2Block.KType.reverse_rtab
#print axioms Matrix99.Z2Block.KType.kvec_step
#print axioms Matrix99.Z2Block.KType.leafOk_sound
#print axioms Matrix99.Z2Block.KType.walkG_succ
#print axioms Matrix99.Z2Block.KType.walkG_mem
#print axioms Matrix99.Z2Block.KType.allW_sound
#print axioms Matrix99.Z2Block.KType.beqLL_sound
#print axioms Matrix99.Z2Block.KType.top_ok
#print axioms Matrix99.Z2Block.KType.kvec_mem
