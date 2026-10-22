# hZ2: the 42-orbit quotient in Lean (Track D)

File: `Conway/Z2Quotient.lean`, namespace `Matrix99.Z2Quotient`.  No Mathlib.
Imports: `Conway.Z2Partner`, `Conway.OrbitReindex`, `Conway.Z3FpfCounting`.

Scope: **forward direction only**.  From a residual `X : Matrix 84 84` with
`ConwayAdj (block_A X)` (and `flip84`-invariance `∀ y z, X (flip84 y) (flip84 z) = X y z`
where stated) the file derives the quotient equations of docs/hZ2_block_analysis.md §§3–4.
It does not prove that quotient data rebuild a residual, it does not prove the forced
spectra of §4, and it does not refute any quotient system.  hZ2 stays PENDING.

## Orbit tables

`rep : Fin 42 → Fin 84` and `orb : Fin 84 → Fin 42` are literal tables (`repTab`, `orbTab`).
The representative of an orbit is its pair whose smaller point is even.  Two kernel checks
(`decide +kernel`) cover the tables:

- `rep_check`: `orb (rep o) = o` and the smaller point of `rep o` is even, for all 42 o;
- `orb_check`: `rep (orb y) ∈ {y, flip84 y}` and `orb (flip84 y) = orb y`, for all 84 y.

From them: `orb_rep`, `rep_even`, `orb_flip`, `rep_orb`, `rep_inj`, and the reindexing
identity `sum84_orbits : Σ_u f u = Σ_o (f (rep o) + f (flip84 (rep o)))`.  The map is not an
assumed abstraction; it is data checked against `flip84` in the kernel.

## Definitions

- `Q X o o' = X (rep o) (rep o') + X (rep o) (flip84 (rep o'))` (Nat).
- `E v o` = 1 iff the matching edge v (points 2v, 2v+1) is one of the two edges met by
  `rep o`; `Mq o o' = Σ_v E v o * E v o'` = |e(o) ∩ e(o')| (so `Mq o o = 2`).
- `Sg X o o' = X (rep o) (rep o') - X (rep o) (flip84 (rep o'))` (Int).
- `g i o` = +1 / −1 if `rep o` contains point 2i / 2i+1, else 0; `G o o' = Σ_i g i o * g i o'`.
- `QuotientSystem Q S`: conjunction of the eleven properties listed in `quotient_forward`.

## Results

All axiom sets below are the `#print axioms` output of run
`scratch/hz2_team_audit/feat-hz2-quotient_1792319568214870000` (original workspace;
`lake env lean -M2048 -j1 Conway/Z2Quotient.lean`, rc 0, 10 s, peak RSS 1.08 GB, no
warnings).  All are PROVED (choice-free).

| theorem | statement | axioms |
|---|---|---|
| `incidence` (fact 3.2) | Σ_z B b z · X y z + [b ∈ y] + [b′ ∈ y] = 2 | propext, Quot.sound |
| `quotient_U` | Σ_w Q o w · Q w o' + Q o o' + Mq o o' = 12 δ + 4 | propext, Quot.sound |
| `quotient_Ue` | Σ_w E v w · Q o w + 2 E v o = 4 | propext, Quot.sound |
| `Q_le_two`, `Q_diag`, `Q_symm` | entries ≤ 2, zero diagonal, symmetric | propext, Quot.sound |
| `Q_row`, `Q_sq_row` | Σ_w Q o w = 12, Σ_w Q o w² = 14 | propext, Quot.sound |
| `Q_two_unique` | exactly one w with Q o w = 2 | propext, Quot.sound |
| `quotient_S` | Σ_w Sg o w · Sg w o' + Sg o o' = 12 δ − G o o' (Int) | propext, Quot.sound |
| `quotient_So` | Σ_w g i w · Sg o w = 0 | propext, Quot.sound |
| `Sg_diag`, `Sg_symm`, `Sg_range` | 0 diagonal, symmetric, entries in {−1,0,1}, 0 where Q = 2 | propext, Quot.sound |
| `Q_one_iff` | Q o o' = 1 ↔ Sg o o' ≠ 0 | propext, Quot.sound |
| `quotient_forward` | residual → `QuotientSystem (Q X) (Sg X)` | propext, Quot.sound |
| `noInvolution_of_noQuotient` | (¬∃ Q S, QuotientSystem Q S) → body of `NoInvolutionOneFixed` | propext, Quot.sound |

`incidence`, `quotient_Ue`, `quotient_So`, `Q_le_two`, `Q_row`, `Sg_range` and `Q_one_iff` need only
`ConwayAdj (block_A X)`; the others also use `flip84`-invariance.  The graph facts come from
`second_subconstituent_reduction` (its K-equation for X² + X, and its hNF equation for the
N–Δ rows, used by `incidence`).

Helpers (all PROVED, choice-free): `rep_check`, `orb_check`, `e_check`, `kq_check`,
`kg_check`, `Mq_diag` [propext]; `bool_or_true` [no axioms]; `sumI_congr` [Quot.sound];
every other helper [propext, Quot.sound].  The finite identities `kq` (K(y,z) + K(y, flip z)
+ Mq = 12δ + 4) and `kg` (K(y,z) − K(y, flip z) = 12δ − G) on representatives are checked by
`decide +kernel` over the 42 × 42 orbit pairs.

## What is not established

- **Converse (PENDING).**  docs/hZ2_block_analysis.md §4 states that any (P, Q₁, signs)
  satisfying (U), (Ue), (S), (So) rebuilds a residual.  That reconstruction is not proved in
  Lean.  `noInvolution_of_noQuotient` is one-directional: refuting `QuotientSystem` would
  imply hZ2, but a satisfiable `QuotientSystem` would not by itself give a residual.
- **Spectra (partially in Lean, multiplicities PENDING).**  `Conway/Z2QuotientSpectrum.lean`
  proves, for an arbitrary `QuotientSystem`, `(S-3I)(S+4I)=-G` (`S_factor`), `S g_i = 0` on the
  integer span (`span_in_kernel`), the Gram identity `Σ_o g i o · g j o = 12 δ_ij` (`gram`),
  `G g_j = 12 g_j` (`G_on_g`), integer independence of the `g_i` (`g_independent`), `tr S = 0`,
  `tr G = 84`, `tr(S²) = 420`, eigenvalue `0` on that span (`eigen_on_span`) and eigenvalue
  `3` or `-4` on an eigenvector in `ker G` (`eigen_kerG`).  `count_b` and `count_c` are the
  unique natural numbers `b = 20`, `c = 15` solving `7+b+c = 42` and `3b = 4c`.  They are not
  geometric multiplicities: the direct-sum decomposition is not proved.  For `Q`, the all-ones
  vector is a `12`-eigenvector (`q_on_ones`) and the six vectors `e_i - e_6` are independent
  `-2`-eigenvectors (`q_on_diff`, `diff_independent`).  That these six exhaust the `-2`-space,
  and the multiplicities `20` and `15` of eigenvalues `3` and `-4` for both `S` and `Q`, are
  not proved.  The hand spectra of §4 stay short of a theorem.  Axiom lines from the worker
  compile `lake env lean -M2048 -j1 Conway/Z2QuotientSpectrum.lean` (reported exit 0,
  `/tmp/hz2_spectrum_axioms.txt`): every printed line is a subset of `[propext, Quot.sound]`.
  `system_S` is `[propext]`; `S_factor`, `gram`, `count_b` and `q_on_diff` are
  `[propext, Quot.sound]`.  Re-checked 2026-10-23: `lake build Conway.Z2QuotientSpectrum` exits 0,
  no `sorry`, and every printed axiom line is inside `[propext, Quot.sound]`.
- **Even matrix `Mq` (eigenvectors checked, multiplicities PENDING).**
  `Conway/Z2QuotientEven.lean` checks explicit eigenvectors: the all-ones vector has eigenvalue
  `24` (`eigen_ones`), each `h i` has eigenvalue `10` (`eigen_h`), fourteen symmetric vectors
  and twenty-one alternating mate vectors have eigenvalue `0` (`eigen_ker`, `eigen_alt`).
  `trace_split_unique` is the unique in-range solution `a = 0`, `b = 20` of `3a + 7b = 140`.
  `hand_split_not_proved` records that this arithmetic is not the hand spectrum: the mod-11
  inverse of the 21 symmetric columns is not upgraded to an eigenbasis, and the trace identity
  that would feed `trace_split_unique` is not proved.  The counts `24¹`, `10⁶`, `0³⁵` for `Mq`
  and `12¹`, `(-2)⁶`, `3²⁰`, `(-4)¹⁵` for `Q` stay missing.  No equation in the file is a
  contradiction.  The worker compile reported exit 0 and axiom lines inside
  `[propext, Quot.sound]`.  Re-checked 2026-10-23: `lake build Conway.Z2QuotientEven` exits 0,
  no `sorry`, and every printed axiom line is inside `[propext, Quot.sound]`.
- **Mod-7 rank (does not refute `QuotientSystem`).**  `Conway/Z2QuotientMod7.lean` proves
  `(S-3I)(S+4I) = -G` over `Int` (`prod_eq_negG`) and `(S-3I)² ≡ -G` (mod 7)
  (`square_cong_negG`).  `sevenInImage_Sm` puts seven independent rows of `G` in the image of
  `S-3I`.  `subcase10_not_refuted` says the same bound holds for every residual in
  `remainingSubcases10` (the twelve subcases `Z2_c1_s{3,4,24,25,26,44,60}` and
  `Z2_c0_s{2,6,45,46,72}`).  The bound does not exclude those subcases and does not exclude a
  quotient system.  The auditor's recompile of the quiet file reported exit 0 and axiom lines
  inside `[propext, Quot.sound]`, with no `sorryAx` and no `Classical.choice`.
- **Mate not forced.**  `Conway/Z2QuotientMate.lean`, `partner_kind`: each row is type 1
  (partner shares one edge and `Q o (mate o) = 0`, `type1_mate_zero`), type 0 (disjoint
  partner, mate entry in `{0,1}`, `type0_mate`), or the mate.  The first two disjuncts are
  not refuted.  The parity in `Z2NoTwin.G_pair` still uses the twin hypothesis.  The worker
  compile reported exit 0 and axiom lines inside `[propext, Quot.sound]`.
- **Nonexistence of a quotient system (PENDING).**  Nothing in this file refutes it.  The
  positive controls of §5 (Paley(9), BvLS(243)) satisfy the analogous equations with k in
  place of 14, so a refutation must use k = 14 arithmetic or a finite search.
- No CNF is proposed from this quotient here.

## Separate result: no all-twin quotient (Conway/Z2TwinQuotient.lean)

This formalizes the lead's candidate argument (feat-hz2-reductions
scratch/twin_obstruction_candidate.md, steps 1–4).  It is kept apart from the quotient
deliverable above and imports only `Conway.Z2Quotient`.

Data.  `mate o` (orbits 2c ↔ 2c+1), `base o = o / 2` (index of the edge-pair in the
literal list `basePairs`), `lift c = 2c`; all arithmetic on `Fin`.  Kernel checks:
`E_base` (orbit o lies over edge-pair `base o`, all 7 × 42 entries) and `mate_twin`
(rep (mate o) = {p, twin q} when rep o = {p, q}, so `mate` is the twin orbit).

Hypothesis.  `TwinQ X` := `ConwayAdj (block_A X)` ∧ `flip84`-invariance ∧
`∀ o, Q X o (mate o) = 2` (every partner orbit is the mate).

Results (all PROVED (choice-free); axiom sets from run
`scratch/hz2_team_audit/feat-hz2-quotient_1792320290595569000`, rc 0; no warnings in this
file; `lake build Conway.Z2TwinQuotient` run `..._1792320296741729000` succeeded):

| theorem | line | statement | axioms |
|---|---|---|---|
| `zero_meet` | 254 | w ≠ mate o, e(w) ∩ e(o) ≠ ∅ → Q o w = 0 (from (Ue)) | propext, Quot.sound |
| `no_both` | 279 | Q x z · Q x (mate z) = 0 (from (U) at (z, mate z)) | propext, Quot.sound |
| `sat` | 289 | e(x) ∩ e(z) = ∅ → Q x z + Q x (mate z) = 1 (row sum 12 = 2 + C(5,2)) | propext, Quot.sound |
| `tri` | 406 | x ~ w, x ~ u, bases pairwise disjoint → Q w u = 1 (from (U) at (x, u)) | propext, Quot.sound |
| `pair_eq` | 476 | complementary pairs c, d in the common complement contribute equally to (Q²)(x, y) | propext, Quot.sound |
| `no_twinQ` | 489 | `TwinQ X → False` | propext, Quot.sound |
| `no_twin_residual` | 527 | no flip-invariant Conway residual with X (rep o) v = 1 for both v in the orbit of rep (mate o), for all o | propext, Quot.sound |

Kernel-checked finite facts used: `rowB_sum` (2 + 10 = 12 for every base), `triB_sum`
(3 common disjoint edge-pairs for disjoint bases), `low_meet`, `high_free`, `bm_facts`
(axioms [propext]).  The contradiction is at x = orbit 0 over {0,1}, y = orbit 2 over
{0,2}: (U) gives (Q²)(x, y) = 3, the six edge-pairs inside {3,4,5,6} carry all of it, and
the complementary pairs ({3,4},{5,6}), ({3,5},{4,6}), ({3,6},{4,5}) contribute equally.

What this does not establish:
- It does not prove that every flip-invariant Conway residual is all-twin, and it does not
  prove hZ2.  Track C's `noInvolution_iff_twin_split` (feat/hz2-twin, Conway/Z2Twin.lean)
  states hZ2 ⟺ (case 1 empty ∧ case 0 empty ∧ ¬∃ X, FlipConway X ∧ Twin X).  With the
  bridge below, `no_twin_residual` discharges the third conjunct, so hZ2 would be
  equivalent to the emptiness of cases 1 and 0 (both PENDING).  That combination is not in
  this file and has not been compiled.
- The bridge from `Twin X` (`∀ y, PairAt X y (twinPair y)`) to the hypothesis of
  `no_twin_residual` is not written here: take y = rep o and use
  `twinPair (rep o) = rep (mate o)` for all 42 o, a `decide +kernel` check that needs both
  files imported (expected from `mate_twin` and the definition of `twinPair`, not run).
- The k = 14 specificity enters through `rowB_sum` (row sum 12 = 2 + C(5, 2)).  For BvLS
  (seven replaced by eleven edges, row sum 20 = 2 + 18 against C(9, 2) = 36) the saturation
  step has no analogue; no control script was run for this file.

## Reproduce

```bash
python3 "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/scratch/hz2_serial.py" \
  lake env lean -M2048 -j1 Conway/Z2Quotient.lean
python3 "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/scratch/hz2_serial.py" \
  lake build Conway.Z2Quotient   # needed before checking the next file
python3 "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/scratch/hz2_serial.py" \
  lake env lean -M2048 -j1 Conway/Z2TwinQuotient.lean
```
