/-
  Conway/Z2SingleArc.lean

  The single-arc configuration of a `QuotientSystem` (2026-11-25, colleague round 3).
  If the twin entry is 1, `Q o (mate o) = 1`, then:

  * there is a unique common quotient neighbour `w0`, with
    `Q o w0 = Q (mate o) w0 = 1` and `S o w0 * S w0 (mate o) = - S o (mate o)`;
  * the base of `w0` is disjoint from the base of `o` (`Mq o w0 = 0`);
  * the partner of each of the two rows (the entry 2) is off that base;
  * on each line of the base, the remaining entry 1 of the two rows sits on two
    different orbits.

  This does not exclude the configuration.  hZ2 stays PENDING.

  Status: PROVED (choice-free) when every `#print axioms` line below is a subset of
  [propext, Quot.sound].
-/
import Conway.Z2PointFactor
import Conway.Z2QuotientMate

namespace Matrix99
namespace Z2SingleArc
open ConwayOrbit
open Z2Quotient Z2TwinQuotient Z2QuotientMate HZ2PointFactor
open Z2QuotientSpectrum
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_eq_single sumFin_elem_le)

variable {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}

theorem sumFin_split_bool {n : Nat} (f : Fin n → Nat) (p : Fin n → Bool) :
    sumFin f =
      sumFin (fun j => if p j then f j else 0) +
      sumFin (fun j => if p j then 0 else f j) := by
  rw [← sumFin_add]
  refine sumFin_congr ?_
  intro j
  cases h : p j <;> simp [h]

theorem list_spike {α : Type} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (a : α) (c : Int) :
    (l.map (fun x => if x = a then c else 0)).sum = if a ∈ l then c else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hcons := List.nodup_cons.mp hnd
    have ih' := ih hcons.2
    if hxa : x = a then
      subst hxa
      rw [List.map_cons, List.sum_cons, ih', if_neg hcons.1, Int.add_zero]
      simp [List.mem_cons]
    else
      rw [List.map_cons, List.sum_cons, if_neg hxa, Int.zero_add, ih']
      simp [Ne.symm hxa, List.mem_cons]

theorem sumI_spike {n : Nat} (a : Fin n) (c : Int) :
    sumI (fun j => if j = a then c else 0) = c := by
  unfold sumI
  have hs := list_spike (List.nodup_finRange n) a c
  simpa [List.mem_finRange] using hs

theorem pm_sq (ε : Int) (h : ε = 1 ∨ ε = -1) : ε * ε = 1 := by
  rcases h with rfl | rfl <;> decide

theorem s_pm (h : QuotientSystem Q S) (o w : Fin 42) (hq : Q o w = 1) :
    S o w = 1 ∨ S o w = -1 := by
  rcases qs_cases h o w with ⟨hq0, _⟩ | ⟨_, hs | hs⟩ | ⟨hq2, _⟩
  · rw [hq] at hq0; exact absurd hq0 (by decide)
  · exact Or.inl hs
  · exact Or.inr hs
  · rw [hq] at hq2; exact absurd hq2 (by decide)

theorem prod_one (q r : Nat) (hq : q ≤ 2) (_hr : r ≤ 2) (hp : q * r = 1) :
    q = 1 ∧ r = 1 := by
  cases q with
  | zero =>
    rw [Nat.zero_mul] at hp
    exact absurd hp (by decide : (0 : Nat) ≠ 1)
  | succ q =>
    cases q with
    | zero =>
      rw [Nat.succ_mul, Nat.zero_mul, Nat.zero_add] at hp
      exact ⟨rfl, hp⟩
    | succ q =>
      have hq0 : q = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hq))
      subst hq0
      cases r with
      | zero =>
        rw [Nat.mul_zero] at hp
        exact absurd hp (by decide : (0 : Nat) ≠ 1)
      | succ r =>
        cases r with
        | zero =>
          rw [Nat.mul_succ, Nat.mul_zero, Nat.zero_add] at hp
          exact absurd hp (by decide : (2 : Nat) ≠ 1)
        | succ r =>
          exfalso
          have hge : 2 ≤ Nat.succ (Nat.succ 0) * Nat.succ (Nat.succ r) := by
            rw [Nat.mul_succ]
            exact Nat.le_add_left 2 _
          rw [hp] at hge
          exact Nat.not_succ_le_self 1 hge

/-! ## The unique common neighbour -/

theorem arc_dot (h : QuotientSystem Q S) (o : Fin 42) (hq : Q o (mate o) = 1) :
    sumFin (fun w => Q o w * Q w (mate o)) = 1 := by
  have hU := U_at h o (mate o)
  rw [if_neg (fun e => mate_ne o e.symm), hq, Mq_self_mate o] at hU
  omega

theorem arc_sdot (h : QuotientSystem Q S) (o : Fin 42) :
    sumI (fun w => S o w * S w (mate o)) = - S o (mate o) := by
  have hS := S_at h o (mate o)
  rw [if_neg (fun e => mate_ne o e.symm), G_mate o, Int.sub_zero] at hS
  rw [← Int.add_zero (sumI (fun w => S o w * S w (mate o))),
    ← Int.add_right_neg (S o (mate o)), ← Int.add_assoc, hS, Int.zero_add]

theorem nat_le_one (n : Nat) (h : n ≤ 1) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ k =>
    exact Or.inr (by rw [Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h)])

theorem arc_w0 (h : QuotientSystem Q S) (o : Fin 42) (hq : Q o (mate o) = 1) :
    ∃ w0, Q o w0 = 1 ∧ Q (mate o) w0 = 1 ∧
      ∀ w, Q o w * Q w (mate o) ≠ 0 → w = w0 := by
  have hdot := arc_dot h o hq
  let f := fun w => Q o w * Q w (mate o)
  cases e : (List.finRange 42).find? (fun w => decide (f w = 1)) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.mp e
    have hz : sumFin f = 0 := by
      have h0 : sumFin f = sumFin (fun _ : Fin 42 => 0) := by
        refine sumFin_congr ?_
        intro w
        have hle : f w ≤ 1 := by
          have hle' := sumFin_elem_le f w
          rwa [hdot] at hle'
        have hn1 : ¬ f w = 1 := fun h1 =>
          hall w (List.mem_finRange w) (decide_eq_true h1)
        rcases nat_le_one (f w) hle with hz | hone
        · rw [hz]
        · exact absurd hone hn1
      rw [h0]
      decide
    rw [hz] at hdot
    exact absurd hdot (by decide : (0 : Nat) ≠ 1)
  | some w0 =>
    have hf : f w0 = 1 :=
      of_decide_eq_true (List.find?_some (p := fun w => decide (f w = 1)) e)
    have ⟨hq1, hm1⟩ := prod_one _ _ (Q_le h o w0) (Q_le h w0 (mate o)) hf
    have hm0 : Q (mate o) w0 = 1 := by rw [← Q_symm h w0 (mate o)]; exact hm1
    refine ⟨w0, hq1, hm0, ?_⟩
    intro w hnz
    if heq : w = w0 then
      exact heq
    else
      exfalso
      have hle : f w ≤ 1 := by rw [← hdot]; exact sumFin_elem_le f w
      have hfw : f w = 1 := by
        rcases nat_le_one (f w) hle with hz | hone
        · exact absurd hz hnz
        · exact hone
      have htwo := two_le_sum f w w0 heq
      rw [hfw, hf, hdot] at htwo
      exact absurd htwo (by decide : ¬ (1 + 1 ≤ 1))

/-- The signed identity at the unique common neighbour.
    The product sum is the single term at `w0`. -/
theorem arc_s_at (h : QuotientSystem Q S) (o w0 : Fin 42)
    (hq : Q o (mate o) = 1) (ho : Q o w0 = 1) (hm : Q (mate o) w0 = 1) :
    S o w0 * S w0 (mate o) = - S o (mate o) := by
  have hdot := arc_sdot h o
  have hfun : ∀ w, S o w * S w (mate o) =
      if w = w0 then S o w0 * S w0 (mate o) else 0 := by
    intro w
    if hw : w = w0 then
      rw [hw, if_pos rfl]
    else
      rw [if_neg hw]
      if hz : S o w * S w (mate o) = 0 then
        exact hz
      else
        exfalso
        have hnz : S o w * S w (mate o) ≠ 0 := hz
        have ⟨hqw, hqw'⟩ := S_prod_support h o w (mate o) hnz
        have hf : Q o w * Q w (mate o) = 1 := by rw [hqw, hqw']
        have hdotq := arc_dot h o hq
        have htwo := two_le_sum (fun z => Q o z * Q z (mate o)) w w0 hw
        have hw0p : Q o w0 * Q w0 (mate o) = 1 := by
          rw [ho, Q_symm h w0 (mate o), hm]
        rw [hf, hw0p, hdotq] at htwo
        exact absurd htwo (by decide : ¬ (1 + 1 ≤ 1))
  rw [sumI_congr hfun, sumI_spike] at hdot
  exact hdot

/-! ## The common neighbour is off the base -/

theorem g_zero (v : Fin 7) (w : Fin 42) (hw : E v w = 0) : g v w = 0 := by
  rcases eg_cases v w with ⟨_, hz⟩ | ⟨he, _⟩
  · exact hz
  · exact absurd he (by rw [hw]; decide)

theorem line_mass (h : QuotientSystem Q S) (o : Fin 42) (v : Fin 7) (hv : E v o = 1) :
    sumFin (fun w => E v w * Q o w) = 2 := by
  have hU := Ue_at h o v
  rw [hv] at hU
  omega

theorem off_line (h : QuotientSystem Q S) (o : Fin 42) (v : Fin 7) (hv : E v o = 1)
    (a b : Fin 42) (hab : a ≠ b) (ha : E v a * Q o a = 1) (hb : E v b * Q o b = 1)
    (w : Fin 42) (hwa : w ≠ a) (hwb : w ≠ b) : E v w * Q o w = 0 := by
  let f := fun z => E v z * Q o z
  have hsum := line_mass h o v hv
  have hin : sumFin (fun j => if (j == a) || (j == b) then f j else 0) = f a + f b := by
    have he : ∀ j, (if (j == a) || (j == b) then f j else 0) =
        (if j == a then f j else 0) + (if j == b then f j else 0) := by
      intro j
      cases hja : j == a <;> cases hjb : j == b
      · simp [hja, hjb]
      · simp [hja, hjb]
      · simp [hja, hjb]
      · exact absurd (Eq.trans (beq_iff_eq.mp hja).symm (beq_iff_eq.mp hjb)) hab
    rw [sumFin_congr he, sumFin_add]
    have ea : sumFin (fun j => if j == a then f j else 0) = f a := by
      refine Eq.trans (sumFin_congr ?_) (sumFin_eq_single a f)
      intro j
      cases hja : j == a
      · have hne : j ≠ a := fun eq => Bool.false_ne_true (by rw [← hja, beq_iff_eq.mpr eq])
        simp [hja, hne]
      · simp [hja, beq_iff_eq.mp hja]
    have eb : sumFin (fun j => if j == b then f j else 0) = f b := by
      refine Eq.trans (sumFin_congr ?_) (sumFin_eq_single b f)
      intro j
      cases hjb : j == b
      · have hne : j ≠ b := fun eq => Bool.false_ne_true (by rw [← hjb, beq_iff_eq.mpr eq])
        simp [hjb, hne]
      · simp [hjb, beq_iff_eq.mp hjb]
    rw [ea, eb]
  have hout : sumFin (fun j => if (j == a) || (j == b) then 0 else f j) = 0 := by
    have hs := sumFin_split_bool f (fun j => (j == a) || (j == b))
    have hfa : f a = 1 := ha
    have hfb : f b = 1 := hb
    rw [hsum, hin, hfa, hfb] at hs
    exact Nat.add_left_cancel hs.symm
  have hle := sumFin_elem_le (fun j => if (j == a) || (j == b) then 0 else f j) w
  rw [hout] at hle
  have hbit : ((w == a) || (w == b)) = false := by
    rw [beq_eq_false_iff_ne.mpr hwa, beq_eq_false_iff_ne.mpr hwb]
    rfl
  rw [hbit, if_neg (by decide)] at hle
  exact Nat.le_zero.mp hle

theorem so_pair (h : QuotientSystem Q S) (o : Fin 42) (v : Fin 7)
    (a b : Fin 42) (hab : a ≠ b)
    (honly : ∀ w, w ≠ a → w ≠ b → g v w * S o w = 0) :
    g v a * S o a + g v b * S o b = 0 := by
  have hSo := sys_So h o v
  have he : ∀ w, g v w * S o w =
      (if w = a then g v a * S o a else 0) + (if w = b then g v b * S o b else 0) := by
    intro w
    if ha : w = a then
      rw [ha, if_pos rfl, if_neg hab, Int.add_zero]
    else if hb : w = b then
      rw [if_neg ha, hb, if_pos rfl, Int.zero_add]
    else
      rw [if_neg ha, if_neg hb, Int.zero_add, honly w ha hb]
  rw [sumI_congr he, sumI_add, sumI_spike, sumI_spike] at hSo
  exact hSo

theorem so_clash (go gm gw s swo smw : Int)
    (hgo : go = 1 ∨ go = -1) (hgm : gm = 1 ∨ gm = -1)
    (hgw : gw = 1 ∨ gw = -1) (hs : s = 1 ∨ s = -1)
    (h1 : gm * s + gw * swo = 0) (h2 : go * s + gw * smw = 0)
    (h3 : go * swo + gm * smw = 0) : False := by
  rcases hgo with rfl | rfl <;> rcases hgm with rfl | rfl <;>
    rcases hgw with rfl | rfl <;> rcases hs with rfl | rfl <;> omega

theorem arc_disjoint (h : QuotientSystem Q S) (o w0 : Fin 42)
    (hq : Q o (mate o) = 1) (ho : Q o w0 = 1) (hm : Q (mate o) w0 = 1) :
    Mq o w0 = 0 := by
  rcases mg_cases o w0 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
  · exact h0
  · exfalso
    obtain ⟨v, hv, hv0⟩ := exists_common_edge h1
    have hvM : E v (mate o) = 1 := by rw [E_mate, hv]
    have hQm : Q (mate o) o = 1 := by rw [Q_symm h (mate o) o, hq]
    have hne_m : w0 ≠ mate o := fun e => by
      rw [e, Q_diag h (mate o)] at hm
      exact absurd hm (by decide)
    have hne_o : w0 ≠ o := fun e => by
      rw [e, Q_diag h o] at ho
      exact absurd ho (by decide)
    have hne_om : o ≠ mate o := (mate_ne o).symm
    have ha : E v (mate o) * Q o (mate o) = 1 := by rw [hvM, hq]
    have hb : E v w0 * Q o w0 = 1 := by rw [hv0, ho]
    have hrest_o : ∀ w, w ≠ mate o → w ≠ w0 → E v w * Q o w = 0 :=
      fun w h1 h2 => off_line h o v hv (mate o) w0 (Ne.symm hne_m) ha hb w h1 h2
    have ha2 : E v o * Q (mate o) o = 1 := by rw [hv, hQm]
    have hb2 : E v w0 * Q (mate o) w0 = 1 := by rw [hv0, hm]
    have hrest_m : ∀ w, w ≠ o → w ≠ w0 → E v w * Q (mate o) w = 0 :=
      fun w h1 h2 => off_line h (mate o) v hvM o w0 hne_o.symm ha2 hb2 w h1 h2
    have ha3 : E v o * Q w0 o = 1 := by rw [hv, Q_symm h w0 o, ho]
    have hb3 : E v (mate o) * Q w0 (mate o) = 1 := by rw [hvM, Q_symm h w0 (mate o), hm]
    have hrest_w : ∀ w, w ≠ o → w ≠ mate o → E v w * Q w0 w = 0 :=
      fun w h1 h2 => off_line h w0 v hv0 o (mate o) hne_om ha3 hb3 w h1 h2
    have only (row : Fin 42) (a b : Fin 42) (hab : a ≠ b)
        (hzero : ∀ w, w ≠ a → w ≠ b → E v w * Q row w = 0) :
        ∀ w, w ≠ a → w ≠ b → g v w * S row w = 0 := by
      intro w hwa hwb
      rcases eg_cases v w with ⟨he0, hg0⟩ | ⟨he1, _⟩
      · rw [hg0, Int.zero_mul]
      · have hq0 : Q row w = 0 := by
          have hz := hzero w hwa hwb
          rw [he1, Nat.one_mul] at hz
          exact hz
        rcases qs_cases h row w with ⟨_, hs⟩ | ⟨hq1, _⟩ | ⟨hq2, _⟩
        · rw [hs, Int.mul_zero]
        · rw [hq0] at hq1; exact absurd hq1 (by decide : (0 : Nat) ≠ 1)
        · rw [hq0] at hq2; exact absurd hq2 (by decide : (0 : Nat) ≠ 2)
    have hSo_o := so_pair h o v (mate o) w0 (Ne.symm hne_m)
      (only o (mate o) w0 (Ne.symm hne_m) hrest_o)
    have hSo_m := so_pair h (mate o) v o w0 hne_o.symm
      (only (mate o) o w0 hne_o.symm hrest_m)
    have hSo_w := so_pair h w0 v o (mate o) hne_om
      (only w0 o (mate o) hne_om hrest_w)
    have hgo := g_of_line v o hv
    have hgm := g_of_line v (mate o) hvM
    have hgw := g_of_line v w0 hv0
    have hs := s_pm h o (mate o) hq
    rw [S_symm h (mate o) o] at hSo_m
    rw [S_symm h w0 o, S_symm h w0 (mate o)] at hSo_w
    exact so_clash (g v o) (g v (mate o)) (g v w0) (S o (mate o))
      (S o w0) (S (mate o) w0) hgo hgm hgw hs hSo_o hSo_m hSo_w
  · exfalso
    have hpo : w0 ≠ o := fun e => by
      rw [e, Q_diag h o] at ho
      exact absurd ho (by decide)
    have e : w0 = mate o := Mq_two_mate o w0 h2 hpo
    rw [e, Q_diag h (mate o)] at hm
    exact absurd hm (by decide)

/-! ## Partners off the base, and the two line entries -/

theorem arc_partner (h : QuotientSystem Q S) (o p : Fin 42)
    (hq : Q o (mate o) = 1) (hp : Q o p = 2) : Mq o p = 0 := by
  rcases mg_cases o p with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
  · exact h0
  · exfalso
    obtain ⟨v, hv, hvP⟩ := exists_common_edge h1
    have hne : p ≠ mate o := fun e => by
      rw [e, Mq_self_mate o] at h1
      exact absurd h1 (by decide)
    have hle := two_le_sum (fun w => E v w * Q o w) p (mate o) hne
    have fp : E v p * Q o p = 2 := by rw [hvP, hp]
    have fm : E v (mate o) * Q o (mate o) = 1 := by rw [E_mate, hv, hq]
    rw [fp, fm, line_mass h o v hv] at hle
    exact absurd hle (Nat.not_succ_le_self 2)
  · exfalso
    have hpo : p ≠ o := fun e => by
      rw [e, Q_diag h o] at hp
      exact absurd hp (by decide)
    have e : p = mate o := Mq_two_mate o p h2 hpo
    rw [e, hq] at hp
    exact absurd hp (by decide)

theorem arc_line (h : QuotientSystem Q S) (o : Fin 42) (hq : Q o (mate o) = 1)
    (v : Fin 7) (hv : E v o = 1) :
    ∃ a, E v a = 1 ∧ Q o a = 1 ∧ a ≠ mate o ∧ Q (mate o) a = 0 ∧
      ∀ a', E v a' = 1 → Q o a' = 1 → a' = mate o ∨ a' = a := by
  have hmass := edge_defect h o v hv
  rw [hq] at hmass
  let f := fun w => if ¬ w = o ∧ ¬ w = mate o ∧ E v w = 1 then Q o w else 0
  have hsum : sumFin f = 1 := Nat.add_left_cancel hmass
  cases e : (List.finRange 42).find? (fun w => decide (f w = 1)) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.mp e
    have hz : sumFin f = 0 := by
      have h0 : sumFin f = sumFin (fun _ : Fin 42 => 0) := by
        refine sumFin_congr ?_
        intro w
        have hle : f w ≤ 1 := by
          have := sumFin_elem_le f w
          rw [hsum] at this
          exact this
        have hn1 : ¬ f w = 1 := fun h1 =>
          hall w (List.mem_finRange w) (decide_eq_true h1)
        if h0 : f w = 0 then rw [h0] else
          have : f w = 1 := by omega
          exact absurd this hn1
      rw [h0]; decide
    rw [hz] at hsum
    exact absurd hsum (by decide)
  | some a =>
    have hf : f a = 1 :=
      of_decide_eq_true (List.find?_some (p := fun w => decide (f w = 1)) e)
    have hpack : ¬ a = o ∧ ¬ a = mate o ∧ E v a = 1 ∧ Q o a = 1 := by
      unfold f at hf
      split at hf
      · rename_i h
        exact ⟨h.1, h.2.1, h.2.2, hf⟩
      · omega
    obtain ⟨hao, ham, haE, haQ⟩ := hpack
    have huniq : ∀ a', E v a' = 1 → Q o a' = 1 → a' = mate o ∨ a' = a := by
      intro a' hE' hQ'
      if hm : a' = mate o then
        exact Or.inl hm
      else if ha : a' = a then
        exact Or.inr ha
      else if ho : a' = o then
        rw [ho, Q_diag h o] at hQ'
        exact absurd hQ' (by decide)
      else
        exfalso
        have hf' : f a' = 1 := by
          unfold f
          rw [if_pos ⟨ho, hm, hE'⟩, hQ']
        have htwo := two_le_sum f a' a ha
        rw [hf', hf, hsum] at htwo
        exact absurd htwo (by decide : ¬ (1 + 1 ≤ 1))
    have hQm : Q (mate o) a = 0 := by
      rcases qs_cases h (mate o) a with ⟨hq0, _⟩ | ⟨hq1, _⟩ | ⟨hq2, _⟩
      · exact hq0
      · exfalso
        have hprod : Q o a * Q a (mate o) = 1 := by
          rw [haQ, Q_symm h a (mate o), hq1]
        obtain ⟨w0, _, _, honly⟩ := arc_w0 h o hq
        have ha0 : a = w0 := honly a (by rw [hprod]; decide)
        have hdis := arc_disjoint h o a hq haQ hq1
        have hterm : E v o * E v a = 1 := by rw [hv, haE]
        have hle := sumFin_elem_le (fun z : Fin 7 => E z o * E z a) v
        rw [hterm, ← show Mq o a = sumFin (fun z : Fin 7 => E z o * E z a) from rfl, hdis] at hle
        exact absurd hle (by decide : ¬ (1 ≤ 0))
      · exfalso
        have hkn := arc_partner h (mate o) a
          (by rw [mate_mate, Q_symm h (mate o) o]; exact hq) hq2
        have hterm : E v (mate o) * E v a = 1 := by rw [E_mate, hv, haE]
        have hle := sumFin_elem_le (fun z : Fin 7 => E z (mate o) * E z a) v
        rw [hterm, ← show Mq (mate o) a = sumFin (fun z : Fin 7 => E z (mate o) * E z a) from rfl,
          hkn] at hle
        exact absurd hle (by decide : ¬ (1 ≤ 0))
    exact ⟨a, haE, haQ, ham, hQm, huniq⟩

/-- The single-arc configuration.  It is not a contradiction. -/
theorem single_arc (h : QuotientSystem Q S) (o : Fin 42) (hq : Q o (mate o) = 1) :
    ∃ w0, Q o w0 = 1 ∧ Q (mate o) w0 = 1 ∧ Mq o w0 = 0 ∧
      S o w0 * S w0 (mate o) = - S o (mate o) ∧
      (∀ w, Q o w * Q w (mate o) ≠ 0 → w = w0) ∧
      (∀ p, Q o p = 2 → Mq o p = 0) ∧
      (∀ p, Q (mate o) p = 2 → Mq (mate o) p = 0) := by
  obtain ⟨w0, ho, hm, huniq⟩ := arc_w0 h o hq
  exact ⟨w0, ho, hm, arc_disjoint h o w0 hq ho hm, arc_s_at h o w0 hq ho hm, huniq,
    fun p hp => arc_partner h o p hq hp,
    fun p hp => arc_partner h (mate o) p (by rw [mate_mate, Q_symm h (mate o) o]; exact hq) hp⟩

end Z2SingleArc
end Matrix99

#print axioms Matrix99.Z2SingleArc.arc_w0
#print axioms Matrix99.Z2SingleArc.arc_disjoint
#print axioms Matrix99.Z2SingleArc.arc_partner
#print axioms Matrix99.Z2SingleArc.arc_line
#print axioms Matrix99.Z2SingleArc.single_arc
