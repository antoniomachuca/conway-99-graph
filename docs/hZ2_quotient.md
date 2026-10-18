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
- **Spectra (PENDING in Lean).**  The forced spectra of §4 are hand-derived only.
- **Nonexistence of a quotient system (PENDING).**  Nothing in this file refutes it.  The
  positive controls of §5 (Paley(9), BvLS(243)) satisfy the analogous equations with k in
  place of 14, so a refutation must use k = 14 arithmetic or a finite search.
- No CNF is proposed from this quotient here.

## Reproduce

```bash
python3 "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/scratch/hz2_serial.py" \
  lake env lean -M2048 -j1 Conway/Z2Quotient.lean
```
