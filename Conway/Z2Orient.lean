/-
  Conway/Z2Orient.lean

  Orientation of the bases with Q(lo c, hi c) ≥ 1 (docs/hz2_paths/28_twoblock_orient.md).

  For edges e ≠ s, p ∈ E_e, x ∈ E_s, the base {e, s} carries two possible "twin" X-edges between
  its two orbits: {p, x} ~ {p, x'} (`tA X e s`: μ_p is the twin map on E_s) and {p, x} ~ {p', x}
  (`tA X s e`: ν̃_p is the twin map on E_s, equivalently μ_x is the twin map on E_e).
  Q(lo c, hi c) = [tA X e s] + [tA X s e] (`Q_bidx`); kind 2 is both (`K2_tA`).

  * `orient_closed` (k-general, λ = 1 and μ = 2 only): if every base at e has Q ≥ 1, the set
    O_e = {s : tA X e s} is a union of blocks at e.  μ_p, μ_{p'} keep each E_s with s ∈ O_e,
    ν̃_p keeps each E_t with t ∉ O_e, and a link between the two sides would give two vertices
    too many common neighbours.
  * `orient_even` (k = 14 through `Z2BlockUnion.noBlockUnion3`, and `Z2BlockLaw.bl2`): if, in
    addition, no base at e is kind 2, then |O_e| is even.
  * `noFullL`: no flip84-invariant Conway residual has Q(lo c, hi c) = 1 on all 21 bases.
    Each base is then oriented one way, every out-degree |O_e| is even, and the out-degrees add
    up to 21.

  Status: every theorem below is PROVED (choice-free) only where its `#print axioms` line at
  the end of the file is a subset of [propext, Quot.sound]; the docstrings record the printed
  sets.  `noFullL` excludes one of the 1,044 L-graphs at K = ∅ (L = K₇).  It does not exclude a
  block pattern at a single anchor, and it does not prove hZ2.
-/
import Conway.Z2TwoBlock
import Conway.Z2BlockUnion

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_eq_single sumFin_add sumFin_split sumFin_le
  sumFin_eq_zero_of sumFin_elem_le)

namespace Z2Orient
open Z2Block Z2Quotient Z2NoTwin Z2TwoTwin Z2NoTwinEdge Z2Q0Deg3 Z2BlockLaw Z2BlockUnion
  Z2TwoBlock

/-! ## Definitions -/

/-- {2e, 2s} ~ {2e, 2s+1}: μ_{2e} is the twin map on E_s. -/
abbrev tA (X : Matrix 84 84) (e s : Fin 7) : Prop := X (fv (p0 e) (p0 s)) (fv (p0 e) (p1 s)) = 1

/-- The out-set O_e = {s ≠ e : tA X e s}. -/
def oT (X : Matrix 84 84) (e : Fin 7) (s : Fin 7) : Bool := decide (s ≠ e) && decide (tA X e s)

/-- The complement of T in the six edges other than e. -/
def compl (e : Fin 7) (T : Fin 7 → Bool) (t : Fin 7) : Bool := decide (t ≠ e) && !T t

/-- The point of y on edge i, and the other point. -/
def ptI (i : Fin 7) (y : Fin 84) : Fin 14 := if half (np1 y) = i then np1 y else np2 y
def ptO (i : Fin 7) (y : Fin 84) : Fin 14 := if half (np1 y) = i then np2 y else np1 y

/-- A function Fin 7 → Bool from its seven values. -/
def mk7 (b0 b1 b2 b3 b4 b5 b6 : Bool) (t : Fin 7) : Bool :=
  [b0, b1, b2, b3, b4, b5, b6].getD t.val false

/-- The k-th edge of T. -/
def nthT (T : Fin 7 → Bool) (k : Nat) : Fin 7 := ((List.finRange 7).filter T).getD k 0

/-- The orbit representatives over the base {i, s}, read as points. -/
def repA (i s : Fin 7) : Fin 14 := ptI i (rep (lo (bidx i s)))
def repB (i s : Fin 7) : Fin 14 := ptO i (rep (lo (bidx i s)))

/-! ## Kernel checks -/

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem half_eq : ∀ a b : Fin 14, half a = half b → b = a ∨ b = tw14 a := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem half_p0 : ∀ e : Fin 7, half (p0 e) = e := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem fv_pin0 : ∀ u v w : Fin 14, half u ≠ half v → half w ≠ half u → half w ≠ half v →
    pin w.val (fv u v) = 0 := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem decomp : ∀ (i : Fin 7) (y : Fin 84), onI i y = 1 →
    y = fv (ptI i y) (ptO i y) ∧ half (ptI i y) = i ∧ half (ptO i y) = ot i y := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem rep_data : ∀ i s : Fin 7, i ≠ s →
    rep (lo (bidx i s)) = fv (repA i s) (repB i s) ∧ half (repA i s) = i ∧
      half (repB i s) = s ∧
      (rep (hi (bidx i s)) = fv (repA i s) (tw14 (repB i s)) ∨
        rep (hi (bidx i s)) = fv (tw14 (repA i s)) (repB i s)) := by decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem shape1 : ∀ (e : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : Bool),
    mk7 b0 b1 b2 b3 b4 b5 b6 e = false → cardT (mk7 b0 b1 b2 b3 b4 b5 b6) = 1 →
      nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 0 ≠ e ∧
      ∀ t, mk7 b0 b1 b2 b3 b4 b5 b6 t = single (nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 0) t := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem shape3 : ∀ (e : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : Bool),
    mk7 b0 b1 b2 b3 b4 b5 b6 e = false → cardT (mk7 b0 b1 b2 b3 b4 b5 b6) = 3 →
      nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 0 ≠ e ∧ nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 1 ≠ e ∧
      nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 2 ≠ e ∧
      nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 0 ≠ nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 1 ∧
      nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 0 ≠ nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 2 ∧
      nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 1 ≠ nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 2 ∧
      ∀ t, mk7 b0 b1 b2 b3 b4 b5 b6 t = Tset (nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 0)
        (nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 1) (nthT (mk7 b0 b1 b2 b3 b4 b5 b6) 2) t := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem shape5 : ∀ (e : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : Bool),
    mk7 b0 b1 b2 b3 b4 b5 b6 e = false → cardT (mk7 b0 b1 b2 b3 b4 b5 b6) = 5 →
      nthT (compl e (mk7 b0 b1 b2 b3 b4 b5 b6)) 0 ≠ e ∧
      ∀ t, compl e (mk7 b0 b1 b2 b3 b4 b5 b6) t =
        single (nthT (compl e (mk7 b0 b1 b2 b3 b4 b5 b6)) 0) t := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem shape_le : ∀ (e : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : Bool),
    mk7 b0 b1 b2 b3 b4 b5 b6 e = false → cardT (mk7 b0 b1 b2 b3 b4 b5 b6) ≤ 6 := by
  decide +kernel

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem off_diag : sumFin (fun e : Fin 7 => sumFin (fun s : Fin 7 =>
    if s = e then 0 else 1)) = 42 := by decide +kernel

/-! ## Elementary facts -/

/-- PROVED (choice-free), no axioms. -/
theorem fin7_ext (T : Fin 7 → Bool) :
    T = mk7 (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6) :=
  funext fun t => match t with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
    | ⟨6, _⟩ => rfl
    | ⟨n + 7, h⟩ => absurd h (by omega)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem blockClosed_compl {X : Matrix 84 84} {e : Fin 7} {T : Fin 7 → Bool}
    (hB : BlockClosed X e T) : BlockClosed X e (compl e T) := by
  intro y z hy hz hyz
  unfold compl
  rw [decide_eq_true (ot_data e y hy).1, decide_eq_true (ot_data e z hz).1, hB y z hy hz hyz]

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem compl_true {e t : Fin 7} {T : Fin 7 → Bool} (h : compl e T t = true) : T t = false := by
  unfold compl at h
  cases hT : T t
  · rfl
  · rw [hT, Bool.not_true, Bool.and_false] at h
    exact absurd h (by decide)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem oT_false {X : Matrix 84 84} {e s : Fin 7} (h : oT X e s = false) (hs : s ≠ e) :
    ¬ tA X e s := fun hA => by
  unfold oT at h
  rw [decide_eq_true hs, decide_eq_true hA] at h
  exact absurd h (by decide)

/-- Two adjacent vertices have at most one common neighbour (k-general).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem adj2 {A : Matrix99 Nat} (hA : ConwayAdj A) {x y u v : Fin 99} (hxy : A x y = 1)
    (huv : u ≠ v) (hu1 : A x u = 1) (hu2 : A u y = 1) (hv1 : A x v = 1) (hv2 : A v y = 1) :
    False := by
  have hs := LineLaw.sq hA x y
  rw [LineLaw.ind_ne (fun e => LineLaw.ne_of_adj hA hxy e.symm), hxy] at hs
  have hle := LineLaw.pair_le (fun k => A x k * A k y) u v huv
  rw [hu1, hu2, hv1, hv2] at hle
  omega

section orient
variable {X : Matrix 84 84}

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem X_zo (hC : FlipConway X) (a b : Fin 84) : X a b = 0 ∨ X a b = 1 := by
  have h := LineLaw.zo hC.1 (farV a) (farV b)
  rw [eval_ff] at h
  exact h

/-- From one twin edge {a, b} ~ {a, b'} over the base {i, s}, all four.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem twinAll (hC : FlipConway X) {i s : Fin 7} {a b : Fin 14} (ha : half a = i)
    (hb : half b = s) (his : i ≠ s) (h : X (fv a b) (fv a (tw14 b)) = 1) {q u : Fin 14}
    (hq : half q = i) (hu : half u = s) : X (fv q u) (fv q (tw14 u)) = 1 := by
  have hab : half a ≠ half b := by rw [ha, hb]; exact his
  have hab' : half a ≠ half (tw14 b) := by rw [half_tw]; exact hab
  have f1 : flip84 (fv a b) = fv (tw14 a) (tw14 b) := fv_flip a b hab
  have f2 : flip84 (fv a (tw14 b)) = fv (tw14 a) b := by rw [fv_flip a (tw14 b) hab', tw_tw]
  have hsym : X (fv a (tw14 b)) (fv a b) = 1 := by rw [X_symm hC.1]; exact h
  rcases half_eq a q (by rw [ha, hq]) with eq | eq <;>
    rcases half_eq b u (by rw [hb, hu]) with eu | eu <;> rw [eq, eu]
  · exact h
  · rw [tw_tw]; exact hsym
  · rw [← f1, ← f2, hC.2]; exact hsym
  · rw [tw_tw, ← f1, ← f2, hC.2]; exact h

/-- `tA X i s` read at any points a ∈ E_i, b ∈ E_s.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tA_iff (hC : FlipConway X) {i s : Fin 7} (his : i ≠ s) {a b : Fin 14}
    (ha : half a = i) (hb : half b = s) :
    tA X i s ↔ X (fv a b) (fv a (tw14 b)) = 1 := by
  constructor
  · intro h
    have h' : X (fv (p0 i) (p0 s)) (fv (p0 i) (tw14 (p0 s))) = 1 := by rw [tw_p0]; exact h
    exact twinAll hC (half_p0 i) (half_p0 s) his h' ha hb
  · intro h
    have := twinAll hC ha hb his h (q := p0 i) (u := p0 s) (half_p0 i) (half_p0 s)
    rw [tw_p0] at this
    exact this

/-- `tA X s i` read at a ∈ E_i, b ∈ E_s: {a, b} ~ {a', b}.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem tA_iff' (hC : FlipConway X) {i s : Fin 7} (his : i ≠ s) {a b : Fin 14}
    (ha : half a = i) (hb : half b = s) :
    tA X s i ↔ X (fv a b) (fv (tw14 a) b) = 1 := by
  rw [tA_iff hC (fun e => his e.symm) hb ha, fv_symm b a, fv_symm b (tw14 a)]

/-- Q(lo c, hi c) at c = {i, s} as the two twin edges.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Q_bidx {i s : Fin 7} (his : i ≠ s) :
    Q X (lo (bidx i s)) (hi (bidx i s)) =
      X (fv (repA i s) (repB i s)) (fv (repA i s) (tw14 (repB i s))) +
        X (fv (repA i s) (repB i s)) (fv (tw14 (repA i s)) (repB i s)) := by
  obtain ⟨hr, ha, hb, hh⟩ := rep_data i s his
  have hab : half (repA i s) ≠ half (repB i s) := by rw [ha, hb]; exact his
  unfold Q
  rw [hr]
  rcases hh with hh | hh
  · rw [hh, fv_flip _ _ (by rw [half_tw]; exact hab), tw_tw]
  · rw [hh, fv_flip _ _ (by rw [half_tw]; exact hab), tw_tw, Nat.add_comm]

/-- Kind 2 gives both twin edges.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem K2_tA (hC : FlipConway X) {i s : Fin 7} (his : i ≠ s) (hk : K2 X (bidx i s)) :
    tA X i s ∧ tA X s i := by
  obtain ⟨_, ha, hb, _⟩ := rep_data i s his
  have hq := Q_bidx (X := X) his
  unfold K2 at hk
  rw [hk] at hq
  have z1 := X_zo hC (fv (repA i s) (repB i s)) (fv (repA i s) (tw14 (repB i s)))
  have z2 := X_zo hC (fv (repA i s) (repB i s)) (fv (tw14 (repA i s)) (repB i s))
  refine ⟨(tA_iff hC his ha hb).mpr ?_, (tA_iff' hC his ha hb).mpr ?_⟩ <;> omega

/-- Q = 1 gives exactly one twin edge.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem Q1_tA (hC : FlipConway X) {i s : Fin 7} (his : i ≠ s)
    (h1 : Q X (lo (bidx i s)) (hi (bidx i s)) = 1) :
    (tA X i s ∨ tA X s i) ∧ ¬ (tA X i s ∧ tA X s i) := by
  obtain ⟨_, ha, hb, _⟩ := rep_data i s his
  have hq := Q_bidx (X := X) his
  rw [h1] at hq
  rw [tA_iff hC his ha hb, tA_iff' hC his ha hb]
  have z1 := X_zo hC (fv (repA i s) (repB i s)) (fv (repA i s) (tw14 (repB i s)))
  have z2 := X_zo hC (fv (repA i s) (repB i s)) (fv (tw14 (repA i s)) (repB i s))
  constructor
  · rcases z1 with z1 | z1
    · exact Or.inr (by omega)
    · exact Or.inl z1
  · intro ⟨u, v⟩
    omega

/-- No X-edge at anchor e joins a far vertex over an out-edge to one over an in-edge.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem no_cross (hC : FlipConway X) {e : Fin 7} (hcov : ∀ s, s ≠ e → tA X e s ∨ tA X s e)
    {y z : Fin 84} (hy : onI e y = 1) (hz : onI e z = 1) (hyz : X y z = 1)
    (h1 : oT X e (ot e y) = true) (h2 : oT X e (ot e z) = false) : False := by
  have hse := (ot_data e y hy).1
  have hte := (ot_data e z hz).1
  have hAs : tA X e (ot e y) := by
    unfold oT at h1
    exact of_decide_eq_true (Bool.and_eq_true _ _ ▸ h1).2
  have hnt : ¬ tA X e (ot e z) := fun h => by
    unfold oT at h2
    rw [decide_eq_true hte, decide_eq_true h] at h2
    exact absurd h2 (by decide)
  have hBt : tA X (ot e z) e := (hcov (ot e z) hte).resolve_left hnt
  have hst : ot e y ≠ ot e z := fun h => by rw [h, h2] at h1; exact absurd h1 (by decide)
  obtain ⟨ey, hq, hu⟩ := decomp e y hy
  obtain ⟨ez, hq2, hw⟩ := decomp e z hz
  generalize ptI e y = q at ey hq
  generalize ptO e y = u at ey hu
  generalize ptI e z = q2 at ez hq2
  generalize ptO e z = w at ez hw
  subst ey ez
  have hqu : half q ≠ half u := by rw [hq, hu]; exact fun h => hse h.symm
  have hqw : half q ≠ half w := by rw [hq, hw]; exact fun h => hte h.symm
  have huw : half u ≠ half w := by rw [hu, hw]; exact hst
  have hqu' : half q ≠ half (tw14 u) := by rw [half_tw]; exact hqu
  -- μ_q is the twin map on E_u, ν̃ is the twin map on E_w.
  have hAu : X (fv q u) (fv q (tw14 u)) = 1 :=
    (tA_iff hC (fun h => hse h.symm) hq hu).mp hAs
  have hBw : X (fv q w) (fv (tw14 q) w) = 1 :=
    (tA_iff' hC (fun h => hte h.symm) hq hw).mp hBt
  rcases half_eq q q2 (by rw [hq, hq2]) with e2 | e2 <;> rw [e2] at hyz
  · -- q2 = q: the adjacent pair q, {q, u} has common neighbours {q, w} and {q, u'}.
    refine adj2 hC.1 (x := nbrV q) (y := farV (fv q u)) (u := farV (fv q w))
      (v := farV (fv q (tw14 u))) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [eval_nf, B_val_eq]; exact (fv_pts q u hqu).1
    · intro h
      have e1 := (fv_pts q w hqw).2
      rw [farV_inj h, fv_pin0 q (tw14 u) w hqu' (fun h => hqw h.symm)
        (by rw [half_tw]; exact fun h => huw h.symm)] at e1
      exact absurd e1 (by decide)
    · rw [eval_nf, B_val_eq]; exact (fv_pts q w hqw).1
    · rw [eval_ff, X_symm hC.1]; exact hyz
    · rw [eval_nf, B_val_eq]; exact (fv_pts q (tw14 u) hqu').1
    · rw [eval_ff, X_symm hC.1]; exact hAu
  · -- q2 = q': q and {q', w} have common neighbours q', {q, u}, {q, w}.
    have hq'w : half (tw14 q) ≠ half w := by rw [half_tw]; exact hqw
    refine common3 hC.1 (x := nbrV q) (y := farV (fv (tw14 q) w)) (u := nbrV (tw14 q))
      (v := farV (fv q u)) (w := farV (fv q w)) (nbrV_ne_farV _ _) (nbrV_ne_farV _ _)
      (nbrV_ne_farV _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h
      have e1 := (fv_pts q u hqu).2
      rw [farV_inj h, fv_pin0 q w u hqw (fun h => hqu h.symm) huw] at e1
      exact absurd e1 (by decide)
    · rw [eval_nn, M_eq_twin, if_pos rfl]
    · rw [eval_nf, B_val_eq]; exact (fv_pts (tw14 q) w hq'w).1
    · rw [eval_nf, B_val_eq]; exact (fv_pts q u hqu).1
    · rw [eval_ff]; exact hyz
    · rw [eval_nf, B_val_eq]; exact (fv_pts q w hqw).1
    · rw [eval_ff]; exact hBw

/-- If every base at e has Q ≥ 1, the out-set O_e is a union of blocks at e (k-general).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem orient_closed (hC : FlipConway X) {e : Fin 7}
    (hcov : ∀ s, s ≠ e → tA X e s ∨ tA X s e) : BlockClosed X e (oT X e) := by
  intro y z hy hz hyz
  cases h1 : oT X e (ot e y) <;> cases h2 : oT X e (ot e z)
  · rfl
  · exact absurd (no_cross hC hcov hz hy (by rw [X_symm hC.1]; exact hyz) h2 h1) id
  · exact absurd (no_cross hC hcov hy hz hyz h1 h2) id
  · rfl

/-- If every base at e has Q = 1 (no Q = 0, no kind 2), |O_e| is even.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem orient_even (hC : FlipConway X) {e : Fin 7}
    (hcov : ∀ s, s ≠ e → tA X e s ∨ tA X s e)
    (hk : ∀ s, s ≠ e → ¬ (tA X e s ∧ tA X s e)) : cardT (oT X e) % 2 = 0 := by
  have hB := orient_closed hC hcov
  have hTe : oT X e e = false := by unfold oT; rw [decide_eq_false (fun h => h rfl)]; rfl
  have hT := fin7_ext (oT X e)
  have s1 := shape1 e (oT X e 0) (oT X e 1) (oT X e 2) (oT X e 3) (oT X e 4) (oT X e 5)
    (oT X e 6)
  have s3 := shape3 e (oT X e 0) (oT X e 1) (oT X e 2) (oT X e 3) (oT X e 4) (oT X e 5)
    (oT X e 6)
  have s5 := shape5 e (oT X e 0) (oT X e 1) (oT X e 2) (oT X e 3) (oT X e 4) (oT X e 5)
    (oT X e 6)
  have sl := shape_le e (oT X e 0) (oT X e 1) (oT X e 2) (oT X e 3) (oT X e 4) (oT X e 5)
    (oT X e 6)
  rw [← hT] at s1 s3 s5 sl
  have n1 : cardT (oT X e) ≠ 1 := fun hc => by
    obtain ⟨hs, hS⟩ := s1 hTe hc
    have hk2 := (bl2 hC hs).mp (blockClosed_congr hS hB)
    exact hk _ hs (K2_tA hC (fun h => hs h.symm) hk2)
  have n3 : cardT (oT X e) ≠ 3 := fun hc => by
    obtain ⟨a1, a2, a3, a12, a13, a23, hS⟩ := s3 hTe hc
    exact noBlockUnion3 ⟨X, e, _, _, _, hC, a1, a2, a3, a12, a13, a23,
      blockClosed_congr hS hB⟩
  have n5 : cardT (oT X e) ≠ 5 := fun hc => by
    obtain ⟨hs, hS⟩ := s5 hTe hc
    have hk2 := (bl2 hC hs).mp (blockClosed_congr hS (blockClosed_compl hB))
    generalize nthT (compl e (oT X e)) 0 = s at hs hS hk2
    have hin := hS s
    have hsing : single s s = true := decide_eq_true rfl
    rw [hsing] at hin
    exact oT_false (compl_true hin) hs (K2_tA hC (fun h => hs h.symm) hk2).1
  have hl := sl hTe
  omega

end orient

/-- No flip84-invariant Conway residual has Q(lo c, hi c) = 1 on all 21 bases (L = K₇).
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noFullL : ¬ ∃ X : Matrix 84 84, FlipConway X ∧
    ∀ c : Fin 21, Q X (lo c) (hi c) = 1 := by
  rintro ⟨X, hC, hQ⟩
  have hx : ∀ e s : Fin 7, s ≠ e → (tA X e s ∨ tA X s e) ∧ ¬ (tA X e s ∧ tA X s e) :=
    fun e s hse => Q1_tA hC (fun h => hse h.symm) (hQ _)
  have hev : ∀ e, cardT (oT X e) % 2 = 0 := fun e =>
    orient_even hC (fun s hs => (hx e s hs).1) (fun s hs => (hx e s hs).2)
  have hpair : ∀ e s : Fin 7, tb (oT X e) s + tb (oT X s) e = if s = e then 0 else 1 := by
    intro e s
    if hse : s = e then
      subst hse
      have h0 : oT X s s = false := by
        unfold oT; rw [decide_eq_false (fun h => h rfl)]; rfl
      rw [if_pos rfl, tb_false h0]
    else
      rw [if_neg hse]
      have hes : e ≠ s := fun h => hse h.symm
      rcases (hx e s hse).1 with h | h
      · have ho1 : oT X e s = true := by
          unfold oT; rw [decide_eq_true hse, decide_eq_true h]; rfl
        have ho2 : oT X s e = false := by
          unfold oT; rw [decide_eq_true hes, decide_eq_false (fun h' => (hx e s hse).2 ⟨h, h'⟩)]
          rfl
        unfold tb; rw [ho1, ho2]; rfl
      · have ho1 : oT X e s = false := by
          unfold oT; rw [decide_eq_true hse, decide_eq_false (fun h' => (hx e s hse).2 ⟨h', h⟩)]
          rfl
        have ho2 : oT X s e = true := by
          unfold oT; rw [decide_eq_true hes, decide_eq_true h]; rfl
        unfold tb; rw [ho1, ho2]; rfl
  have hsum : sumFin (fun e : Fin 7 => sumFin (fun s : Fin 7 =>
      tb (oT X e) s + tb (oT X s) e)) = 42 := by
    rw [sumFin_congr (fun e => sumFin_congr (fun s => hpair e s))]
    exact off_diag
  have hsplit : sumFin (fun e : Fin 7 => sumFin (fun s : Fin 7 =>
      tb (oT X e) s + tb (oT X s) e)) =
      sumFin (fun e : Fin 7 => cardT (oT X e)) +
        sumFin (fun e : Fin 7 => sumFin (fun s : Fin 7 => tb (oT X s) e)) := by
    rw [← sumFin_add]
    exact sumFin_congr (fun e => sumFin_add _ _)
  have hswap : sumFin (fun e : Fin 7 => sumFin (fun s : Fin 7 => tb (oT X s) e)) =
      sumFin (fun e : Fin 7 => cardT (oT X e)) :=
    sumFin_swap (fun e s => tb (oT X s) e)
  have hhalf : sumFin (fun e : Fin 7 => cardT (oT X e)) =
      2 * sumFin (fun e : Fin 7 => cardT (oT X e) / 2) := by
    rw [← sumFin_mul_left]
    exact sumFin_congr (fun e => by have := hev e; omega)
  omega

/-! ## Axiom audit -/

#print axioms half_eq
#print axioms half_p0
#print axioms fv_pin0
#print axioms decomp
#print axioms rep_data
#print axioms shape1
#print axioms shape3
#print axioms shape5
#print axioms shape_le
#print axioms off_diag
#print axioms fin7_ext
#print axioms blockClosed_compl
#print axioms adj2
#print axioms X_zo
#print axioms compl_true
#print axioms oT_false
#print axioms twinAll
#print axioms tA_iff
#print axioms tA_iff'
#print axioms Q_bidx
#print axioms K2_tA
#print axioms Q1_tA
#print axioms no_cross
#print axioms orient_closed
#print axioms orient_even
#print axioms noFullL

end Z2Orient
end Matrix99
