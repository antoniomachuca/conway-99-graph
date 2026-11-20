/-
  Conway/Z2SignedSpectrum.lean

  The certified spectral content of the signed 42-vertex quotient, beyond
  Conway/Z2QuotientSpectrum.lean.  Source: the external consultant's "Theorem 1:
  Exact Spectral Resolution of the Antisymmetric Quotient" (consultant note dated
  2026-11-06, hand-checked by the coordinator; this file is the Lean verification of
  the part identifiable in the kernel).

  ## Identification with the kernel (GATE, checked before writing this file)

  * The consultant's S is the signed quotient matrix `Matrix99.Z2Quotient.Sg`
    (42x42): `Sg X o o' = (X (rep o) (rep o') - X (rep o) (flip84 (rep o')) : Int)`;
    entries in {-1, 0, 1} (`Sg_range`), zero diagonal (`Sg_diag`), symmetric
    (`Sg_symm`), equation (S) `S^2 + S = 12 I - G` (`quotient_S`), equation (So)
    `sumI (fun w => g i w * Sg X o w) = 0` (`quotient_So`).  NB: docs/hZ2_block_analysis.md
    denotes this matrix by Sigma and uses S for the 14x14 design matrix on N(a);
    that other S object never appears in this file.
  * The consultant's B (the signed incidence of the 7 lines of a - the seven twin
    pairs {2i, 2i+1} of N(a) - on the 42 flip84-orbits) is the 7x42 matrix with
    entries B(i, o) = `Matrix99.Z2Quotient.g i o`: g i o = +1 or -1 according to
    which end of the twin pair i lies in rep o, and 0 if i is not met by rep o.
    `g_row_count`: each row carries exactly twelve entries +-1; `g_col_count`:
    each column exactly two.  Certified from the kernel-checked `gram`/`G_diag`.
  * The consultant's G = B^T B is `Matrix99.Z2Quotient.G` (42x42): G o o' =
    sumI (fun i => g i o * g i o'), diagonal 2 (`G_diag`), trace 84 (`trace_G`).
    The 7x7 matrix of the coordinator's murmur - B B^T with diagonal 12 - is the
    Gram identity `Z2QuotientSpectrum.gram` (sumI (fun o => g i o * g j o) =
    12 delta_ij).  These are different matrices; both statements are in the kernel.
  * `S_on_g` below: the repo's (So) orientation `g_i^T S = 0` is `S g_i = 0`
    entrywise; `span_in_kernel` (cited) is the operator form.  The consultant's
    identity `S^2 + S = 12 (I_42 - P_W)` with P_W = B^T B / 12 is `system_S`
    (= `quotient_S`), cited, not restated.

  ## Reused, PROVED (choice-free), cited, not re-proved

  All in Conway/Z2Quotient.lean / Conway/Z2QuotientSpectrum.lean; axiom sets verified
  by the fresh runs scratch/p56_lean/gate2_spectrum_axioms.log and
  scratch/p56_lean/gate3_quotient_axioms.log (2026-11-06, rc 0, every printed line a
  subset of [propext, Quot.sound]): `gram`, `G_diag`, `trace_G`, `G_on_g`,
  `g_independent`, `system_S`, `sys_So`, `sys_Ssym`, `trace_S`, `shift_expand`,
  `S_factor`, `SG_zero`, `S_cubic`, `row_square`, `trace_S_sq`, `ker_twelve`,
  `span_in_kernel`, `eigen_kerG`, `eigen_on_span`, `count_b`, `count_c`,
  `quotient_forward`.

  ## New in this file

  * `g_row_count`, `g_col_count`: the consultant's B shape (7x42, twelve +-1 per
    row, two +-1 per column).
  * `G_symm`, `G_sq`: G^2 = 12 G, i.e. the 12-normalized consultant's P_W = B^T B/12
    is idempotent.  `gMul_image`: im(G) is inside the integer span W of the `g_i`;
    `gMul_span`: G = 12 . id on W; `kerG_iff`: ker(G) is exactly the perp of W.
    Together with `g_independent` and `trace_G` (84 = 12 * 7) these certify P_W as a
    projector of rank 7 (the rank phrasing is arithmetic here; dimension theory is
    not used).
  * `ker_eq_twelve_span`: ker(S) = W exactly, stated fraction-free: v is a kernel
    vector iff 12 v is an integer combination of the `g_i` (forward `ker_twelve`,
    backward `span_in_kernel` plus torsion-freeness of Int).  `ker_perp_zero`: the
    coordinator's hand argument - a kernel vector perpendicular to all `g_i` is 0.
    With `g_independent` this is the entire "eigenvalue 0 with multiplicity exactly
    7" content of the consultant's Theorem 1 within the kernel's reach.
  * `diag_S_cubic`, `trace_S_cubic`: tr(S^3) = -420, from `S_cubic`,
    `shift_expand`, `sys_Ssym`, `row_square`, `trace_S` (no new kernel tables).
    The certified trace list of the claimed spectrum {0^7, 3^20, (-4)^15} is then
    tr S = 0 (`trace_S`), tr(S^2) = 420 (`trace_S_sq`, 20*9 + 15*16), tr(S^3) =
    -420 (20*27 + 15*(-64)), plus the annihilator S (S - 3I) (S + 4I) = 0
    (`S_cubic`) and the eigenvector dichotomy of `eigen_kerG` (3 or -4 on ker G).
    The multiplicities (20, 15) stay conditional: `count_b`/`count_c` yield them only
    after a direct-sum rank split 7 + b + c, which is neither proved here nor
    anywhere in the repo (see docs/hZ2_quotient.md).  No `QuotientSystem` is
    refuted by this file; hZ2 stays PENDING.
  * `trace_S_cubic_of_residual`, `ker_eq_twelve_span_of_residual`: the X-level
    statements via `quotient_forward`.

  Status: every theorem below is PROVED (choice-free); the axiom set of each is the
  `#print axioms` line at the end of the file.

  External source: consultant note 2026-11-06, "Theorem 1: Exact Spectral Resolution
  of the Antisymmetric Quotient" (B B^T = 12 I_7; P_W = (1/12) B^T B projector of
  rank 7; the seven line images lie in ker S; S^2 + S = 12 (I_42 - P_W);
  Spec(S) = {0^7, 3^20, (-4)^15}).  Hand-checked by the coordinator.  Verified here:
  coordinator hand-check + Lean.
-/
import Conway.Z2QuotientSpectrum

namespace Matrix99
namespace Z2SignedSpectrum

open Z2Quotient (sumI sumI_congr g G Sg rep pt0 pt1 g_B quotient_forward
  QuotientSystem)
open Z2QuotientSpectrum (sMul gMul gram G_diag trace_G G_on_g g_independent
  system_S sys_So sys_Ssym trace_S shift_expand S_cubic row_square trace_S_sq
  ker_twelve span_in_kernel count_b count_c
  sumI_add sumI_sub sumI_mul_left sumI_mul_right sumI_swap sumI_zero sumI_single
  sumI_const)
open Z2Block (flip84)

/-! ## The consultant's B, certified shape -/

/-- `g i o` is in {-1, 0, 1}: B entries, by `g_B` and the design bound `B_le_one`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem g_mem (i : Fin 7) (o : Fin 42) : g i o = -1 ∨ g i o = 0 ∨ g i o = 1 := by
  have h0 := B_le_one (pt0 i) (rep o)
  have h1 := B_le_one (pt1 i) (rep o)
  rw [g_B]
  omega

/-- Row i of the consultant's B carries exactly twelve entries +-1: the twelve
    orbits met by line i.  Certified by the diagonal of `gram`.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem g_row_count (i : Fin 7) :
    sumI (fun o : Fin 42 => if g i o = 0 then (0 : Int) else 1) = 12 := by
  have hper : ∀ o : Fin 42, (if g i o = 0 then (0 : Int) else 1) = g i o * g i o := by
    intro o
    rcases g_mem i o with h | h | h
    · rw [h, if_neg (by decide : ¬((-1 : Int) = 0))]
      decide
    · rw [h, if_pos rfl]
      rfl
    · rw [h, if_neg (by decide : ¬((1 : Int) = 0))]
      rfl
  rw [sumI_congr hper, gram i i, if_pos rfl]

/-- Each column of the consultant's B carries exactly two entries +-1: the two
    points met by rep o lie in two distinct twin pairs.  Certified by the diagonal
    entry of `G`.  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem g_col_count (o : Fin 42) :
    sumI (fun i : Fin 7 => if g i o = 0 then (0 : Int) else 1) = 2 := by
  have hper : ∀ i : Fin 7, (if g i o = 0 then (0 : Int) else 1) = g i o * g i o := by
    intro i
    rcases g_mem i o with h | h | h
    · rw [h, if_neg (by decide : ¬((-1 : Int) = 0))]
      decide
    · rw [h, if_pos rfl]
      rfl
    · rw [h, if_neg (by decide : ¬((1 : Int) = 0))]
      rfl
  rw [sumI_congr hper]
  exact G_diag o

/-! ## P_W = B^T B / 12: idempotence, image, kernel, rank -/

/-- G is symmetric.  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem G_symm (o o' : Fin 42) : G o o' = G o' o := by
  unfold G
  exact sumI_congr (fun i => Int.mul_comm (g i o) (g i o'))

/-- G^2 = 12 G: the 12-normalized form of the consultant's P_W = B^T B / 12 is
    idempotent (P_W^2 = P_W).  Via `gram`; with G_on_g: G g_i = 12 g_i.
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem G_sq (o o' : Fin 42) : sumI (fun w : Fin 42 => G o w * G w o') = 12 * G o o' := by
  have h1 : sumI (fun w : Fin 42 => G o w * G w o') =
      sumI (fun w : Fin 42 => G o w * G o' w) := by
    apply sumI_congr
    intro w
    rw [G_symm w o']
  have h2 : sumI (fun w : Fin 42 => G o w * G o' w) =
      sumI (fun w : Fin 42 => sumI (fun i : Fin 7 => (g i o * g i w) * G o' w)) := by
    apply sumI_congr
    intro w
    rw [show G o w = sumI (fun i : Fin 7 => g i o * g i w) from rfl,
      (sumI_mul_right (fun i : Fin 7 => g i o * g i w) (G o' w)).symm]
  have h3 : ∀ i : Fin 7, sumI (fun w : Fin 42 => (g i o * g i w) * G o' w) =
      g i o * (12 * g i o') := by
    intro i
    rw [sumI_congr (fun w => Int.mul_assoc (g i o) (g i w) (G o' w)),
      sumI_mul_left (g i o) (fun w : Fin 42 => g i w * G o' w)]
    have hin : sumI (fun w : Fin 42 => g i w * G o' w) = 12 * g i o' := by
      rw [sumI_congr (fun w => Int.mul_comm (g i w) (G o' w))]
      exact G_on_g i o'
    rw [hin]
  rw [h1, h2, sumI_swap, sumI_congr h3,
    sumI_congr (fun i => Int.mul_left_comm (g i o) 12 (g i o')),
    sumI_mul_left 12 (fun i : Fin 7 => g i o * g i o')]
  rfl

/-- The image of G lies in the integer span W of the `g_i`:
    (G v) o = sum_i (g_i . v) * g_i o.  PROVED (choice-free):
    axioms [propext, Quot.sound]. -/
theorem gMul_image (v : Fin 42 → Int) (o : Fin 42) :
    gMul v o = sumI (fun i : Fin 7 => sumI (fun w : Fin 42 => g i w * v w) * g i o) := by
  have h1 : sumI (fun w : Fin 42 => G o w * v w) =
      sumI (fun w : Fin 42 => sumI (fun i : Fin 7 => (g i o * g i w) * v w)) := by
    apply sumI_congr
    intro w
    rw [show G o w = sumI (fun i : Fin 7 => g i o * g i w) from rfl,
      (sumI_mul_right (fun i : Fin 7 => g i o * g i w) (v w)).symm]
  have h2 : sumI (fun i : Fin 7 => sumI (fun w : Fin 42 => (g i o * g i w) * v w)) =
      sumI (fun i : Fin 7 => g i o * sumI (fun w : Fin 42 => g i w * v w)) := by
    apply sumI_congr
    intro i
    rw [sumI_congr (fun w => Int.mul_assoc (g i o) (g i w) (v w)),
      sumI_mul_left (g i o) (fun w : Fin 42 => g i w * v w)]
  rw [show gMul v o = sumI (fun w : Fin 42 => G o w * v w) from rfl, h1, sumI_swap, h2]
  exact sumI_congr (fun i => Int.mul_comm (g i o) (sumI (fun w : Fin 42 => g i w * v w)))

/-- G acts as 12 times the identity on the integer span W of the `g_i`
    (with `gMul_image`: P_W is the identity on W).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem gMul_span (c : Fin 7 → Int) (o : Fin 42) :
    gMul (fun w : Fin 42 => sumI (fun i : Fin 7 => c i * g i w)) o =
      12 * sumI (fun i : Fin 7 => c i * g i o) := by
  have h1 : sumI (fun w : Fin 42 => G o w * sumI (fun i : Fin 7 => c i * g i w)) =
      sumI (fun w : Fin 42 => sumI (fun i : Fin 7 => G o w * (c i * g i w))) :=
    sumI_congr (fun w =>
      (sumI_mul_left (G o w) (fun i : Fin 7 => c i * g i w)).symm)
  have h2 : ∀ i : Fin 7, sumI (fun w : Fin 42 => G o w * (c i * g i w)) =
      c i * (12 * g i o) := by
    intro i
    rw [sumI_congr (fun w => Int.mul_left_comm (G o w) (c i) (g i w)),
      sumI_mul_left (c i) (fun w : Fin 42 => G o w * g i w), G_on_g i o]
  rw [show gMul (fun w : Fin 42 => sumI (fun i : Fin 7 => c i * g i w)) o =
      sumI (fun w : Fin 42 => G o w * sumI (fun i : Fin 7 => c i * g i w)) from rfl,
    h1, sumI_swap, sumI_congr h2,
    sumI_congr (fun i => Int.mul_left_comm (c i) 12 (g i o)),
    sumI_mul_left 12 (fun i : Fin 7 => c i * g i o)]

/-- ker G is exactly the perp of W (integer vectors): G v = 0 iff every dot
    product `g_i . v` vanishes.  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem kerG_iff (v : Fin 42 → Int) :
    (∀ o : Fin 42, gMul v o = 0) ↔
      (∀ i : Fin 7, sumI (fun w : Fin 42 => g i w * v w) = 0) := by
  constructor
  · intro h
    intro j
    have hz0 : sumI (fun o : Fin 42 => g j o * gMul v o) =
        sumI (fun _ : Fin 42 => (0 : Int)) := by
      apply sumI_congr
      intro o
      rw [h o, Int.mul_zero]
    have hz : sumI (fun o : Fin 42 => g j o * gMul v o) = 0 := by
      rw [hz0, sumI_zero]
    have hexp : sumI (fun o : Fin 42 => g j o * gMul v o) =
        sumI (fun o : Fin 42 => g j o *
          sumI (fun i : Fin 7 => sumI (fun w : Fin 42 => g i w * v w) * g i o)) := by
      apply sumI_congr
      intro o
      rw [gMul_image]
    have hper2 : ∀ i : Fin 7,
        sumI (fun o : Fin 42 => g j o *
            (sumI (fun w : Fin 42 => g i w * v w) * g i o)) =
          sumI (fun w : Fin 42 => g i w * v w) * (if j = i then (12 : Int) else 0) := by
      intro i
      rw [sumI_congr (fun o => Int.mul_left_comm (g j o)
          (sumI (fun w : Fin 42 => g i w * v w)) (g i o)),
        sumI_mul_left (sumI (fun w : Fin 42 => g i w * v w))
          (fun o : Fin 42 => g j o * g i o),
        gram j i]
    have h5 : sumI (fun i : Fin 7 =>
          sumI (fun w : Fin 42 => g i w * v w) * (if j = i then (12 : Int) else 0)) =
        sumI (fun i : Fin 7 =>
          if i = j then 12 * sumI (fun w : Fin 42 => g j w * v w) else 0) := by
      apply sumI_congr
      intro i
      if hij : i = j then
        rw [if_pos hij.symm, if_pos hij, hij,
          Int.mul_comm (sumI (fun w : Fin 42 => g j w * v w)) 12]
      else
        rw [if_neg (fun e => hij e.symm), if_neg hij, Int.mul_zero]
    have hdist : sumI (fun o : Fin 42 => g j o * sumI (fun i : Fin 7 =>
          sumI (fun w : Fin 42 => g i w * v w) * g i o)) =
        sumI (fun o : Fin 42 => sumI (fun i : Fin 7 =>
          g j o * (sumI (fun w : Fin 42 => g i w * v w) * g i o))) := by
      apply sumI_congr
      intro o
      rw [(sumI_mul_left (g j o) (fun i : Fin 7 =>
        sumI (fun w : Fin 42 => g i w * v w) * g i o)).symm]
    have hx : sumI (fun o : Fin 42 => g j o * gMul v o) =
        12 * sumI (fun w : Fin 42 => g j w * v w) := by
      rw [hexp, hdist, sumI_swap, sumI_congr hper2, h5,
        sumI_single j (12 * sumI (fun w : Fin 42 => g j w * v w))]
    have hz' : 12 * sumI (fun w : Fin 42 => g j w * v w) = 0 := by
      rw [← hx]
      exact hz
    rcases Int.mul_eq_zero.mp hz' with h12 | h0
    · exact absurd h12 (by decide)
    · exact h0
  · intro h
    intro o
    rw [gMul_image v o]
    have hz0 : sumI (fun i : Fin 7 => sumI (fun w : Fin 42 => g i w * v w) * g i o) =
        sumI (fun _ : Fin 7 => (0 : Int)) := by
      apply sumI_congr
      intro i
      rw [h i, Int.zero_mul]
    rw [hz0, sumI_zero]

/-! ## ker S = W, exactly -/

/-- `S g_i = 0`: the identification of the consultant's item 2 with the repo's
    equation (So) (which is the transposed orientation g_i^T S = 0; a product of
    Integers does not care).  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem S_on_g {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (i : Fin 7) (o : Fin 42) :
    sMul S (g i) o = 0 := by
  rw [show sMul S (g i) o = sumI (fun w : Fin 42 => S o w * g i w) from rfl,
    sumI_congr (fun w => Int.mul_comm (S o w) (g i w))]
  exact sys_So h o i

/-- The kernel of S is exactly W, in fraction-free form: v is a kernel vector iff
    12 v is an integer combination of the seven `g_i`.  Forward is `ker_twelve`
    (the identity (S) applied to v), backward is `span_in_kernel` plus
    torsion-freeness of Int.  With `g_independent` (the `g_i` are seven
    independent vectors) this is the exact content of the consultant's
    "eigenvalue 0 with multiplicity exactly 7".
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem ker_eq_twelve_span {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (v : Fin 42 → Int) :
    (∀ o : Fin 42, sMul S v o = 0) ↔
      ∃ c : Fin 7 → Int, ∀ o : Fin 42, 12 * v o = sumI (fun i : Fin 7 => c i * g i o) := by
  constructor
  · intro hv
    refine ⟨fun i => sumI (fun w : Fin 42 => g i w * v w), fun o => ?_⟩
    exact ker_twelve h v hv o
  · rintro ⟨c, hco⟩
    intro o
    have e1 : sumI (fun w : Fin 42 => S o w * (12 * v w)) = 0 := by
      rw [show sumI (fun w : Fin 42 => S o w * (12 * v w)) =
          sMul S (fun w : Fin 42 => 12 * v w) o from rfl]
      rw [funext (fun w => hco w)]
      exact span_in_kernel h c o
    have e2 : sumI (fun w : Fin 42 => S o w * (12 * v w)) = 12 * sMul S v o := by
      rw [sumI_congr (fun w => Int.mul_left_comm (S o w) 12 (v w)),
        sumI_mul_left 12 (fun w : Fin 42 => S o w * v w)]
      rfl
    have hz : 12 * sMul S v o = 0 := by rw [← e2]; exact e1
    rcases Int.mul_eq_zero.mp hz with h12 | h0
    · exact absurd h12 (by decide)
    · exact h0

/-- The coordinator's hand argument: if v is a kernel vector and v is
    perpendicular to all `g_i`, then v = 0 termwise (the identity (S) applied to
    v gives 12 v = 0 termwise).  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem ker_perp_zero {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (v : Fin 42 → Int)
    (hv : ∀ o : Fin 42, sMul S v o = 0)
    (hd : ∀ i : Fin 7, sumI (fun w : Fin 42 => g i w * v w) = 0) :
    ∀ o : Fin 42, v o = 0 := by
  intro o
  have hz0 : sumI (fun i : Fin 7 => sumI (fun w : Fin 42 => g i w * v w) * g i o) =
      sumI (fun _ : Fin 7 => (0 : Int)) := by
    apply sumI_congr
    intro i
    rw [hd i, Int.zero_mul]
  have hx2 : 12 * v o = 0 := by
    rw [ker_twelve h v hv o, hz0, sumI_zero]
  rcases Int.mul_eq_zero.mp hx2 with h12 | h0
  · exact absurd h12 (by decide)
  · exact h0

/-! ## The third trace certificate: tr(S^3) = -420 -/

/-- Per-orbit diagonal identity `(S^3)_{oo} = 12 S_{oo} - (S^2)_{oo}` with
    `(S^2)_{oo} = 10` (`row_square`).  PROVED (choice-free):
    axioms [propext, Quot.sound]. -/
theorem diag_S_cubic {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (o : Fin 42) :
    sumI (fun u : Fin 42 => S o u * sumI (fun w : Fin 42 => S u w * S w o)) =
      S o o * 12 - 10 := by
  have hc := S_cubic h o o
  have hper : ∀ u : Fin 42,
      S o u * sumI (fun w : Fin 42 => (S u w - (if u = w then (3 : Int) else 0)) *
          (S w o + (if w = o then (4 : Int) else 0))) =
        (S o u * sumI (fun w : Fin 42 => S u w * S w o) + S o u * S u o) -
          S o u * (if u = o then (12 : Int) else 0) := by
    intro u
    rw [shift_expand S u o, Int.mul_sub, Int.mul_add]
  rw [sumI_congr hper, sumI_sub, sumI_add] at hc
  have hB : sumI (fun u : Fin 42 => S o u * S u o) = 10 := by
    have hs : sumI (fun u : Fin 42 => S o u * S u o) =
        sumI (fun u : Fin 42 => S o u * S o u) := by
      apply sumI_congr
      intro u
      rw [sys_Ssym h u o]
    rw [hs]
    exact row_square h o
  have hC : sumI (fun u : Fin 42 => S o u * (if u = o then (12 : Int) else 0)) =
      S o o * 12 := by
    have hfold : sumI (fun u : Fin 42 => S o u * (if u = o then (12 : Int) else 0)) =
        sumI (fun u : Fin 42 => if u = o then S o o * 12 else 0) := by
      apply sumI_congr
      intro u
      if hu : u = o then
        rw [if_pos hu, if_pos hu, hu]
      else
        rw [if_neg hu, if_neg hu, Int.mul_zero]
    rw [hfold]
    exact sumI_single o (S o o * 12)
  omega

/-- The new certified trace: tr(S^3) = -420 = 20 * 27 + 15 * (-64), the trace of
    the claimed spectrum {0^7, 3^20, (-4)^15}.  With the cited tr S = 0, tr(S^2) =
    420 and the annihilator `S_cubic` this completes the kernel-side certificate
    list of the consultant's Theorem 1.  The multiplicities 20 and 15 remain
    conditional on the rank split (`count_b`, `count_c`).
    PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem trace_S_cubic {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) :
    sumI (fun o : Fin 42 => sumI (fun u : Fin 42 => S o u *
        sumI (fun w : Fin 42 => S u w * S w o))) = -420 := by
  rw [sumI_congr (diag_S_cubic h), sumI_sub,
    sumI_mul_right (fun o : Fin 42 => S o o) (12 : Int), sumI_const (10 : Int),
    trace_S h]
  decide

/-! ## The residual level, via `quotient_forward` -/

/-- Theorem 1's third trace certificate for the signed quotient of an actual
    flip84-invariant Conway residual X (Sg X).  PROVED (choice-free):
    axioms [propext, Quot.sound]. -/
theorem trace_S_cubic_of_residual {X : Matrix 84 84} (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z : Fin 84, X (flip84 y) (flip84 z) = X y z) :
    sumI (fun o : Fin 42 => sumI (fun u : Fin 42 => Sg X o u *
        sumI (fun w : Fin 42 => Sg X u w * Sg X w o))) = -420 :=
  trace_S_cubic (quotient_forward hX hinv)

/-- The kernel description for the signed quotient of an actual flip84-invariant
    Conway residual X.  PROVED (choice-free): axioms [propext, Quot.sound]. -/
theorem ker_eq_twelve_span_of_residual {X : Matrix 84 84} (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z : Fin 84, X (flip84 y) (flip84 z) = X y z) (v : Fin 42 → Int) :
    (∀ o : Fin 42, sMul (Sg X) v o = 0) ↔
      ∃ c : Fin 7 → Int, ∀ o : Fin 42, 12 * v o = sumI (fun i : Fin 7 => c i * g i o) :=
  ker_eq_twelve_span (quotient_forward hX hinv) v

#print axioms g_mem
#print axioms g_row_count
#print axioms g_col_count
#print axioms G_symm
#print axioms G_sq
#print axioms gMul_image
#print axioms gMul_span
#print axioms kerG_iff
#print axioms S_on_g
#print axioms ker_eq_twelve_span
#print axioms ker_perp_zero
#print axioms diag_S_cubic
#print axioms trace_S_cubic
#print axioms trace_S_cubic_of_residual
#print axioms ker_eq_twelve_span_of_residual

end Z2SignedSpectrum
end Matrix99
