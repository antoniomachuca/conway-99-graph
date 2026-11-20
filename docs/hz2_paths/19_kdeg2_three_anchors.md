# Path 19. Three anchors at an edge of K-degree 2

Date: 2026-10-27. Status of hZ2: **PENDING**. Status of an edge of K-degree 2: **PENDING**. Status of case q0: **PENDING**.

Scope: the row family note 16 §6 left out. Edge 0 carries exactly two kind-2 edge-pairs, {0,1} and {0,2}. Anchors 0 and 2 are the system of note 16. Anchor 4 is point 4, the even point of edge 2. The new rows are the one-point system at anchor 4, the cross links from anchor 4 to anchors 0 and 2, and the reading of the odd point 5 by flip. The letter-class products of note 16 §3 were encoded after that system stayed consistent. No Lean file was added. No SAT solver ran. No ssh, and no signal to any cadical, kissat, parafrost, or drat-trim process.

Every Python run went through `scripts/z2_q0_parity/run_child.py` (`nice 19`, hard kill of the child's process group at 280 s). The screen reads the cache of note 16, `/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl`, 363 involutions. Nothing was committed.

## Short answer

1. `Z2Q0Deg3.sB_oneK`, `noKDeg3`, and `noInvolution_iff_kdeg2` re-elaborated with the axiom lines below. They were already PROVED (choice-free). This note uses them and does not extend them.
2. On all 363 controls, the new cross links and the flip reading of point 5 have 0 failures. S1 fails on every control with m = 11 and has 0 failures on the controls with m = 2. The screen is EXPLORED.
3. NSAT = 3 stays inconsistent. The certificate is the same 51 anchor-0 rows as note 16 (orbit 27, Step A 12, Step B 12). Their integer sum has even coefficients and right-hand side 63. Anchor 4 does not remove it. The encoding of the old rows is not broken.
4. With NSAT = 2, sixteen drawn stars were run. Eight are consistent modulo 2, rank 886. Eight are inconsistent, rank 831. The inconsistent ones are exactly the draws in which the free cross identity between anchors 2 and 4 fails. That identity is not forced by NSAT = 2: the two stars are drawn independently, apart from the twin map on edge 0. A real residual would satisfy it. The 80-row sum is a certificate for those draws only.
5. On a draw that satisfies the free cross identity, the degree rows raise the rank by 12 and do not produce 0 = 1. The real relaxation is feasible. The letter-class product inequalities are feasible on the same draw. No row family in this note excludes every star of K-degree 2.
6. Cube 1007, the triangle {0,1}, {0,2}, {1,2}, is consistent modulo 2 in `two_anchor.py tri` and in the three-anchor triangle. It is not NSAT = 3.

## 1. What was re-elaborated

`lake env lean Conway/Z2Q0Deg3.lean`, worktree `.worktrees/hz2-cubes`, no other lake or lean process running. Exit 0 in 5.0 s. Physical footprint, `ri_phys_footprint` via `proc_pid_rusage` with `RUSAGE_INFO_V0`, peak 523.4 MiB. The cap of 2 GiB was not reached.

The three lines this note relies on:

```
'Matrix99.Z2Q0Deg3.sB_oneK' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Q0Deg3.noKDeg3' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Q0Deg3.noInvolution_iff_kdeg2' depends on axioms: [propext, Quot.sound]
```

The other 36 `#print axioms` lines in the same run are subsets of `[propext, Quot.sound]`. `etr_invol`, `etr_snd`, and `etr_inj` depend on no axioms. `disj20`, `c3_in0`, `ep0_ei0`, and `ei0_ep0` depend on `[propext]` only. Status of these three theorems: PROVED (choice-free). They do not assert hZ2. `noInvolution_iff_kdeg2` is the reduction to maximum K-degree at most 2.

## 2. Anchor 4

Point 4 is the even point of edge 2, whose points are 4 and 5. Kind 2 of {0,2} forces the twin map on edge 0 at point 4, in the same way kind 2 of {0,1} forces it at point 2: μ₀(4) = ν̃₀(4) = 5 and μ₄(0) = ν̃₄(0) = 1. The script checks both directions of that identity before solving, and the same identity between anchors 0 and 2. The remaining values of μ₂, ν̃₂, μ₄, and ν̃₄ are independent uniform fixed-point-free involutions. A drawn pair of stars need not be the star of one residual.

The one-point rows at anchor 4 are the rows of note 16: orbit, Step A, Step B, overlap, twin-side, C4, and the parity capacity row. The anchor edge is 2, so the domain is the twelve points off edge 2. The letter filter sees only the saturated edge 0.

Cross links, for a vertex v that avoids the two anchor edges. Each is an equality of two option-sums. There is no auxiliary variable.

- Anchors 0 and 2, as in note 16. Eighty rows, family `cross02`.
- Anchors 0 and 4, even points: 4 ∈ Φ₀(v) iff 0 ∈ Φ₄(v), and the same at tv. Forty rows, family `cross04`.
- Anchors 2 and 4, even points: 4 ∈ Φ₂(v) iff 2 ∈ Φ₄(v), and the same at tv. Forty rows, family `cross24`.
- Odd point 5, by flip. 5 ∈ Φ₀(v) iff 1 ∈ Φ₄(tv), and 5 ∈ Φ₀(tv) iff 1 ∈ Φ₄(v), for v avoiding edges 0 and 2. 5 ∈ Φ₂(v) iff 3 ∈ Φ₄(tv), and 5 ∈ Φ₂(tv) iff 3 ∈ Φ₄(v), for v avoiding edges 1 and 2. Eighty rows, family `flip5`.

The degree row on D is the row of note 16, `deg_D(v) = 2 + n₁₂(v)`, with n₁₂ read off Φ₂. The flip5 rows tie the two summands that mention point 5 to anchor 4. Adjacency on D is the same 132 flip-invariant bits. A control check that a far vertex is not adjacent to its flip is in section 3.

## 3. Screen

`scripts/z2_q0_kdeg2/screen_anchor4.py` on the 363 controls (354 with m = 11, 9 Paley with m = 2). Status of the screen: EXPLORED.

| check | instances | failures | what it is |
|---|---|---|---|
| CROSS04 | 50,976 | 0 | 4 ∈ Φ₀(v) iff 0 ∈ Φ₄(v), and at tv |
| CROSS24 | 50,976 | 0 | 4 ∈ Φ₂(v) iff 2 ∈ Φ₄(v), and at tv |
| FLIP5-04 | 50,976 | 0 | 5 ∈ Φ₀(v) iff 1 ∈ Φ₄(tv), and the swap of v with tv |
| FLIP5-24 | 50,976 | 0 | 5 ∈ Φ₂(v) iff 3 ∈ Φ₄(tv), and the swap of v with tv |
| NOTWIN | 38,958 | 0 | X(v, flip v) = 0, one representative per orbit |
| S1, m = 11 | 1,199,664 | 599,832 | k = 14 step, must fail |
| S1, m = 2 | 0 | 0 | no orbit is disjoint from the single edge pair |

The four link counts are the orbits on the 354 controls with m ≥ 3 that avoid the two edges, each tested at v and at tv. None of the lookups was missing. S1 at m = 2 holds because there is nothing to test. The m = 11 counts are the counts in note 16. S1 itself is PROVED (choice-free) as `sB_oneK`. The screen does not re-prove it.

The link identities are symmetry of Φ and flip invariance. Both are k-general. They do not use k = 14.

## 4. Positive control

NSAT = 3, kind-2 pairs {0,1}, {0,2}, {0,3}. Theorem P′ says this does not occur. Seed 7, the draw of note 16: μ₀ on 2..13 is [3, 2, 5, 4, 7, 6, 12, 10, 9, 13, 8, 11].

Anchor 0 alone (`a0 3 1 7`). Variables 10,368. Rows 384: orbit 30, A 60, B 120, overlap 12, twin-side 12, C4 144, capacity 6. GF(2) inconsistent, rank 121. Certificate: 51 rows, orbit 27, A 12, B 12. Integer re-sum: 0 odd coefficients, right-hand side 63.

All three anchors (`gf2 3 1 7`), same μ₀. Variables 106,368 = 10,368 + 48,000 + 48,000. Rows 1,392, including cross02 80, cross04 40, cross24 40, flip5 80, and the capacity rows. Inconsistent, rank 121, build 0.7 s, elimination under 0.1 s. The certificate is the same 51 anchor-0 rows. Anchor 4 does not remove it.

Status of Theorem P′: PROVED (choice-free), section 1. Status of this re-sum: EXPLORED. It reproduces the shape in note 16 and was not turned into a new Lean proof.

## 5. NSAT = 2, the equality system

Sixteen draws. Each has 117,888 variables and 1,392 rows. The row families are three copies of the 384 one-point rows, plus cross02 80, cross04 40, cross24 40, flip5 80. Build is about 0.8 s and elimination about 1.5 s.

The free cross identity between anchors 2 and 4 is the same identity as in section 2, applied to the undetermined stars: ν̃₂(4) = 5 iff μ₄(2) = 3, and ν̃₄(2) = 3 iff μ₂(4) = 5. NSAT = 2 does not force either side. The draws that fail it are not candidates for a residual.

| stream | draws | both identities true | one identity false |
|---|---|---|---|
| seed 1, 8 draws | 8 | 5, consistent, rank 886 | 3, inconsistent, rank 831 |
| seed 3, 6 draws | 6 | 3, consistent, rank 886 | 3, inconsistent, rank 831 |
| seed 11, 2 draws | 2 | 0 | 2, inconsistent, rank 831 |

In this sample the split is exact. Every consistent draw has rank 886. Every inconsistent draw has rank 831, and the certificate is 80 rows: Step A 10 and Step B 10 at anchor 2, the same two families at anchor 4, and all 40 `cross24` rows. The integer sum of those rows has 0 odd coefficients and right-hand side 57. The Step A rows are the non-μ pairs through point 4 at anchor 2, and the non-μ pairs through point 2 at anchor 4. Which pair is the μ-pair, and the right-hand sides of the Step B rows, depend on the random part of the two stars. The same formal sum is not available for a draw in which both cross identities hold, and those draws are consistent, so the sum is not a certificate for NSAT = 2.

One consistent draw, seed 1, with the 12 degree rows and the 132 adjacency bits (`gf2d 2 1 1`). Variables 118,020. Rows 1,404, the families above plus `deg` 12. Consistent, rank 898. The rank rose by 12. In this draw the degree rows are independent modulo 2 of the previous rows and do not produce 0 = 1.

Status of the sixteen draws and of the degree-row draw: EXPLORED.

## 6. Linear program and letter-class rows

The linear program is the equality system of section 5 on the consistent seed-1 draw, without the capacity rows. Capacity is a parity copied from `q0_onepoint_deg2.py`. Its integer lift was not derived, so it is not an equality over Z. Variables 118,020. Rows 1,386. `scipy.optimize.linprog`, method `highs`, bounds [0, 1], time limit 90 s. Status 0, optimal, 9.2 s. Maximum residual 9.304×10⁻¹³. Of the 118,020 coordinates, 877 lie strictly between 0 and 1. The returned point is not a 0-1 point. A 0-1 point of this relaxation would still be a point of one drawn star.

The letter-class rows are the products of note 16 §3, together with the only counting bound those products can carry inside D. For each of the 12 orbits in D, each of the edges 1 and 2, and each of the four letters (Φ or Ψ, even or odd point), ℓ is the sum of the anchor-0 option indicators of that letter. For each adjacency bit a between two orbits and each such ℓ, a variable y stands for the product aℓ, with the three inequalities y ≤ a, y ≤ ℓ, and y ≥ a + ℓ − 1. That is 2,112 products and 6,336 inequalities.

The count is an upper bound, not an equality. Note 14 §7(a) gives, at a kind-2 edge, the number of neighbours in W in each letter class: 1 if the classes have the same position or the same sign, and 2 if the position differs and the sign is opposite. D is the subset of W that also avoids edges 1 and 2, and the neighbour in a letter class may lie outside D, as note 16 §3 says. The inequality sums y over the other orbits of D and is at most that number. There are 96 such inequalities, 12 orbits times 2 edges times 4 letters. Common-neighbour rows inside D were not added.

On the same seed-1 draw: variables 120,132. Equality rows 1,386. Inequality rows 6,432. Status 0, optimal, 11.5 s. Maximum residual 6.253×10⁻¹³. Of the 120,132 coordinates, 1,041 lie strictly between 0 and 1. The letter-class rows do not make this relaxation infeasible.

The equitable counts are hand-derived in note 14 from λ, μ, and S1. They are not proved in Lean. The controls cannot test them, because S1 fails at m = 11. Status of both linear programs: EXPLORED. One draw each.

## 7. Cube 1007

The triangle is kind-2 pairs {0,1}, {0,2}, {1,2}. It is not NSAT = 3. NSAT = 3 would add {0,3}.

`two_anchor.py tri 2 1 1`, the mode named in the task. Seed 1, μ₀ = [3, 2, 5, 4, 13, 11, 10, 12, 8, 7, 9, 6]. Anchor 2 is twin on edges 0 and 2. Variables 43,908, of which 21,888 are at anchor 2. Rows 860, including 80 cross rows and 12 degree rows. Consistent, rank 509. Build 12.2 s, elimination 0.5 s.

The same triangle with anchor 4 (`three_anchor.py tri 2 1 1`). Anchor 4 is twin on edges 0 and 1, and anchor 2 is twin on edges 0 and 2, so both free cross identities of section 5 hold by the triangle. Variables 65,796 = 21,888 × 3 + 132. Rows 1,404. Consistent, rank 826. Build 0.6 s, elimination 0.9 s.

Status of both runs: EXPLORED. The triangle is not excluded.

## 8. What this does not touch

The system that was solved is one edge of K-degree 2, with no third kind-2 pair through that edge, and the triangle on edges 0, 1, and 2. Cube 1008 is that local picture. Cubes 985, 1004, 899, and 951 have further kind-2 pairs. Those pairs were not added, so these runs do not decide them. Cubes 0, 1009, 1002, and 897 have no edge with two kind-2 pairs. They were not run.

An inconsistent draw certifies that draw. The eight inconsistent draws fail a cross identity that a residual would have to satisfy. No certificate in this note is made of rows forced by NSAT = 2 alone.

## 9. Status of every claim

| claim | status |
|---|---|
| `sB_oneK`, `noKDeg3`, `noInvolution_iff_kdeg2` | PROVED (choice-free), axioms [propext, Quot.sound]. Re-elaborated, peak 523.4 MiB |
| cross links and the flip reading of point 5 | hand-derived from symmetry and flip. Screen EXPLORED, 0 failures in 50,976 instances each |
| a far vertex is not adjacent to its flip | screened, EXPLORED, 0 failures in 38,958 orbits |
| S1 fails on m = 11 and has no failure on m = 2 | EXPLORED. 599,832 failures in 1,199,664 tests, all on m = 11. Zero tests on m = 2 |
| NSAT = 3, three anchors, rank 121, 51 rows, rhs 63 | EXPLORED. Same shape as note 16. Theorem P′ is PROVED (choice-free) |
| NSAT = 2, 8 of 16 draws consistent, rank 886 | EXPLORED. These are the draws in which both free cross identities hold |
| NSAT = 2, 8 of 16 draws inconsistent, rank 831, 80 rows, rhs 57 | EXPLORED. A certificate for those draws. The rows use the random matching |
| NSAT = 2 with degree rows, 1 of 1 consistent, rank 898 | EXPLORED |
| NSAT = 2 linear program feasible, residual 9.304×10⁻¹³, 877 fractional coordinates | EXPLORED. One star |
| letter-class products and the D upper bound, feasible, residual 6.253×10⁻¹³, 1,041 fractional coordinates | EXPLORED. One star. The bound is hand-derived and is an inequality |
| cube 1007, two anchors, rank 509, and three anchors, rank 826 | EXPLORED. Both consistent |
| an edge of K-degree 2 | PENDING |
| case q0 | PENDING |
| hZ2 | PENDING |

## 10. Reproduction

From the worktree root. `CTL` is the cache of section 3.

```bash
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I -B scripts/z2_q0_kdeg2/screen_anchor4.py $CTL
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I -B scripts/z2_q0_kdeg2/three_anchor.py a0 3 1 7
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I -B scripts/z2_q0_kdeg2/three_anchor.py gf2 3 1 7
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I -B scripts/z2_q0_kdeg2/three_anchor.py gf2 2 8 1
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I -B scripts/z2_q0_kdeg2/three_anchor.py gf2 2 6 3
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I -B scripts/z2_q0_kdeg2/three_anchor.py gf2 2 2 11
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I -B scripts/z2_q0_kdeg2/three_anchor.py gf2d 2 1 1
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I -B scripts/z2_q0_kdeg2/three_anchor.py lp 2 1 1
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I -B scripts/z2_q0_kdeg2/three_anchor.py letters 2 1 1
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I -B scripts/z2_q0_kdeg2/two_anchor.py tri 2 1 1
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I -B scripts/z2_q0_kdeg2/three_anchor.py tri 2 1 1
```

The re-elaboration, from the same worktree, with the footprint sampled by `proc_pid_rusage`:

```bash
lake env lean Conway/Z2Q0Deg3.lean
```

## 11. Files

| file | content |
|---|---|
| `scripts/z2_q0_kdeg2/three_anchor.py` | the systems of sections 4, 5, 6, and the three-anchor triangle |
| `scripts/z2_q0_kdeg2/screen_anchor4.py` | the screen of section 3 |
| `scripts/z2_q0_kdeg2/two_anchor.py` | unchanged. Used for `tri` in section 7 |
| `docs/hz2_paths/19_kdeg2_three_anchors.md` | this note |

No `Conway/Z2Q0KDeg2.lean`. The cache stays outside the repo.

hZ2 stays **PENDING**. An edge of K-degree 2 is not excluded by anchor 4, the flip reading of point 5, or the letter-class products.
