# Path 16. Two anchors at an edge of K-degree 2

Date: 2026-10-23. Status of hZ2: **PENDING**. Status of case q0: **PENDING**.

Scope: the next system after note 14 §5. Edge 0 carries exactly two kind-2 edge-pairs, {0,1} and {0,2}. The system uses anchors 0 and 2, the one-point rows of note 14, the cross links between them, and the far-far adjacency on the vertices that avoid edges 0, 1 and 2. Computation searched for a certificate. No Lean file was added, because no hand obstruction appeared. No SAT solver and no drat-trim ran on this Mac for this note. The two CaDiCaL runs of section 7 are on omarchy, on Lean-exported cut CNFs, and they are separate from the linear system.

Every Python run of this note went through `scripts/z2_q0_parity/run_child.py` (`nice 19`, hard kill of the child's process group at 280 s). The cache is the rebuild in `/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/`: `q0_ctl.pkl`, 363 involutions, 84,799,821 bytes, written 2026-10-23 18:49. Nothing was committed.

## Short answer

1. The k-general identities used below hold on all 363 controls. S1, the only k = 14 step, fails on the controls with m = 11, as it must. The screen counts are in section 2. Status of the screen: EXPLORED.
2. With two kind-2 edge-pairs, the two-anchor system is consistent modulo 2 in every sample that was run, including the degree rows. The real relaxation of the degree rows is feasible for the one star that was solved. The 0-1 program has no verdict.
3. The same system with a third kind-2 edge-pair {0,3} is inconsistent modulo 2. The certificate is 51 rows of the anchor-0 system (orbit 27, Step A 12, Step B 12). Their integer sum has even coefficients and an odd right-hand side. This is Theorem P′, already PROVED (choice-free) as `Z2Q0Deg3.noKDeg3`. The port of the anchor-0 rows reproduces the shape in note 14 (10,368 variables, rank 121).
4. No identity in this note excludes a residual with an edge of K-degree 2. Anchor 4 was not added. hZ2 stays PENDING.

## 1. Setup

Anchor edge 0, kind-2 edge-pairs {0,1} and {0,2}, and no other kind-2 edge-pair through edge 0. Anchor 2 is the even point of edge 1. Kind 2 of {0,1} forces μ and ν̃ at each end to be the twin map on the other edge: μ₀(2) = ν̃₀(2) = 3 and μ₂(0) = ν̃₂(0) = 1. The script checks both directions of the cross identity ν̃_p(u) = u′ iff μ_u(p) = p′ before solving. The remaining values of the two involutions are a random fixed-point-free permutation. A drawn star need not extend to a 14-point star cocycle. A consistent sample is a relaxation. An inconsistent sample is a certificate only for that star.

D is the set of far vertices that avoid edges 0, 1 and 2. At k = 14 these are the 24 vertices on edges {3,4,5,6}, in 12 orbits of the involution. The degree row uses one representative of each orbit.

The one-point rows at each anchor are those of `scripts/z2_q0_parity/q0_onepoint_deg2.py`: one option (Φ(v), Φ(tv)) per orbit, both 2-subsets not equal to a μ-pair, kept only when the S1 letter count on each saturated edge is 0 or 1 as that edge requires. Families: orbit (exactly one option), Step A, Step B, overlap, twin-side, and the four-neighbour count on each avoided edge. The parity capacity row of that script is included in the GF(2) runs and omitted from the linear program. The reason is in section 3. The log of every run prints the size of each family.

## 2. Identities

Each screen line is `scripts/z2_q0_kdeg2/screen_kdeg2.py` on all 363 controls (354 with m = 11, 9 Paley with m = 2). Status of every screen line: EXPLORED.

**Symmetry of Φ.** If v avoids the edge of p and the edge of z, then z ∈ Φ_p(v) iff p ∈ Φ_z(v). Both sides say that {p,z} is adjacent to v. Screen: CROSS, 11,214,720 instances, 0 failures.

The four links imposed between anchors 0 and 2, for v avoiding edges 0 and 1, are this symmetry together with flip invariance. Flip swaps the two points of each edge and preserves adjacency, so tv avoids edges 0 and 1 whenever v does.

- 2 ∈ Φ₀(v) iff 0 ∈ Φ₂(v), and the same at tv.
- 1 ∈ Φ₂(v) iff {2,1} ~ v iff {3,0} ~ tv iff 3 ∈ Φ₀(tv), and the same at tv.

There are 20 such orbits and 4 links on each, so 80 rows. Each row is an equality of two option-sums, with no auxiliary variable.

**Far degree.** Every far vertex has k − 2 far neighbours. This is `Q_row` in `Conway/Z2Quotient.lean`. The screen checks the cache: FARDEG, 363 of 363.

**λ and μ.** Two far vertices have one common neighbour if they are adjacent and two if they are not. The count is the far common neighbours plus 1 when the two pairs share a point of N(a). The fixed vertex a is adjacent to neither far vertex, so it is not one of those common neighbours. Screen: LAMBDA, 778,836 instances, 0 failures. MU, 7,749,078 instances, 0 failures.

**Four neighbours on an avoided edge.** If v avoids edge i, it has four neighbours that meet edge i. Each endpoint p of the edge contributes |Φ_p(v)| = 2. Screen: C4, 700,920 instances, 0 failures. This is k-general. At k = 14 it is the 4 in the degree formula.

**Inclusion-exclusion.** A far vertex lies on exactly two matching edges, so no far neighbour can meet all three of the edges 0, 1 and 2. For v that already avoids those three edges,

deg_D(v) = (k − 2) − (c₀ + c₁ + c₂) + (n₀₁ + n₀₂ + n₁₂),

where c_i is the number of neighbours that meet edge i and n_ij is the number that lie over the edge-pair {i,j}. Screen: IE, 39,648 instances, 0 failures, and 0 neighbours that meet all three edges. The 39,648 instances are the vertices on the m = 11 controls whose edges miss {0,1,2}. The identity is a count. It does not use k = 14.

**Degree at k = 14.** For v in D, C4 gives c₀ = c₁ = c₂ = 4. S1 at the kind-2 pairs {0,1} and {0,2} gives n₀₁ = n₀₂ = 1. The far degree is 12. So

deg_D(v) = 12 − 12 + 1 + 1 + n₁₂(v) = 2 + n₁₂(v).

S1 is the only step that uses k = 14. The formula was not evaluated on the controls, because those controls have k = 22 and S1 fails there. Screen of S1, counted and not required to pass: 1,199,664 instances, 599,832 failures, all of them on the 354 controls with m = 11, and 0 failures on the 9 controls with m = 2. Both totals are divisible by 72 and by 36: 1,199,664 = 16,662 × 72 and 599,832 = 16,662 × 36. The mean is 36 failures among 72 orbits per kind-2 pair. The script does not store the per-pair histogram, so this is a mean, not a check that every pair has 36.

**Reading n₁₂ off Φ₂.** The four vertices over edges 1 and 2 are {2,4}, {2,5}, {3,4} and {3,5}.

- v ~ {2,4} iff 4 ∈ Φ₂(v), and v ~ {2,5} iff 5 ∈ Φ₂(v).
- Flip swaps 2 with 3 and 4 with 5, and adjacency is flip-invariant, so v ~ {3,4} iff tv ~ {2,5} iff 5 ∈ Φ₂(tv), and v ~ {3,5} iff 4 ∈ Φ₂(tv).

The sum of the four indicators is

n₁₂(v) = [4 ∈ Φ₂(v)] + [5 ∈ Φ₂(v)] + [4 ∈ Φ₂(tv)] + [5 ∈ Φ₂(tv)].

On an option (A, B) = (Φ₂(v), Φ₂(tv)) this number is a constant, so the degree row subtracts it from the option column. No product of an option variable and an adjacency variable enters the row. Screen of the flip step: FLIP-PHI, X(v, {3,4}) = [5 ∈ Φ₂(flip v)], 63,720 instances, 0 failures. FLIP-X failures on that one pair: 0.

Anchor 4 is not used. It would be needed to read the odd point of edge 2 in the same way. The degree row does not need it, and the system of section 5 stayed consistent, so a third anchor was not built.

## 3. What the rows are, and what was left out

Adjacency on D. There is no bit inside an orbit: v is not adjacent to tv. Between two of the 12 orbits there are two flip-invariant bits. That is C(12, 2) × 2 = 132 bits. The degree row of a representative sums both bits against each of the other 11 orbits, minus n₁₂ of its option, and equals 2.

Capacity. For an option (A, B) and an edge s with points e, o, the published row sums (q_e q_o) modulo 2, where q_e = [e ∈ A] + [e ∈ B] and q_o = [o ∈ A] + [o ∈ B]. The product is a constant of the option, so the row is linear in the option indicator. Only that parity was taken from `q0_onepoint_deg2.py`. No integer lift of the product was re-derived, so the capacity rows are in the GF(2) system and not in the linear program. Each anchor contributes 6 of them.

Letter-class rows were not added. S1 puts exactly one neighbour in each letter class, and that neighbour may lie outside D. A row that places it uses a product of an adjacency bit and a letter indicator. The linearization, not encoded, is the three inequalities for a product y = a ℓ: y ≤ a, y ≤ ℓ, and y ≥ a + ℓ − 1, with ℓ the sum of the option indicators of that letter. Common-neighbour rows inside D were not added either.

The two GF(2) row sets and the linear-program row set are therefore different. The first GF(2) runs have capacity and no degree rows. The `gf2d` run has both. The linear program has the degree rows and no capacity rows. Each log prints its families. No row that the run claims to include is omitted from that log.

## 4. Positive control

NSAT = 3 adds the kind-2 edge-pair {0,3}. Theorem P′ says this star does not occur on a residual.

Anchor 0 alone (`anchor0 3 1 7`), μ₀ = [3, 2, 5, 4, 7, 6, 12, 10, 9, 13, 8, 11] on the points 2..13. Build 16.2 s. Variables 10,368. Rows 384: orbit 30, A 60, B 120, overlap 12, twin-side 12, C4 144, capacity 6. GF(2) inconsistent, rank 121, elimination 0.1 s. Certificate: 51 rows, of which orbit 27, A 12, B 12. Re-sum of those rows over Z: every coefficient is even, and the right-hand side is odd. This is the shape reported in note 14 for the same system.

Both anchors (`gf2 3 1 7`), same μ₀. Variables 58,368 = 10,368 + 48,000. Rows 848, including 80 cross rows and the capacity rows, and not including degree rows. Inconsistent, rank 121, in 0.4 s after a 109.0 s build. The certificate is the same 51 anchor-0 rows. The second anchor does not remove it.

An integer sum with even coefficients and an odd right-hand side has no solution in Q. Any real or integer system that contains those 51 rows is infeasible, whether or not the capacity rows are present. The linear program was not rerun on NSAT = 3. The certificate does not use the random part of the star. It is Theorem P′ on the orbit, Step A and Step B rows at anchor 0. Status of Theorem P′: PROVED (choice-free), axioms [propext, Quot.sound], in note 14. Status of this re-sum: EXPLORED. It was not turned into a new Lean proof.

## 5. The edge of K-degree 2

Three samples of the GF(2) system with capacity and without the degree rows, all NSAT = 2. Each has 69,888 variables (48,000 of them at anchor 2), 80 cross rows and 848 rows in total, and each is consistent of rank 517.

| seed | case | μ₀ on 2..13 | build | elimination |
|---|---|---|---|---|
| 1 | 0 | [3, 2, 5, 4, 13, 11, 10, 12, 8, 7, 9, 6] | 116.0 s | 5.1 s |
| 11 | 0 | [3, 2, 5, 4, 13, 10, 11, 12, 7, 8, 9, 6] | 113.4 s | 4.2 s |
| 11 | 1 | [3, 2, 5, 4, 12, 10, 9, 8, 7, 13, 6, 11] | 119.0 s | 4.3 s |

The option count 48,000 at anchor 2 is the same for every fixed-point-free completion that is twin on edge 0. The letter filter at anchor 2 sees only that twin pair.

One sample of the same star as seed 1, with the 12 degree rows and the 132 adjacency bits added (`gf2d 2 1 1`). Variables 70,020. Rows 860, families as above plus `deg` 12. Consistent, rank 529, build 126.3 s, elimination 4.8 s. The rank rose by 12, so in this sample the degree rows are independent modulo 2 of the previous rows and do not produce 0 = 1.

The linear program is the same star, without the 12 capacity rows. Variables 70,020. Rows 848: both anchors' orbit, A, B, overlap, twin-side and C4 rows, 80 cross rows, 12 degree rows. `scipy.optimize.linprog`, method `highs`, bounds [0, 1], time limit 90 s. Status 0, optimal. A second call on the same seed, which counts coordinates strictly between 0 and 1, took 11.5 s and returned the same residual, 2.713×10⁻¹³. Of the 70,020 coordinates, 519 lie strictly between 0 and 1. The returned point is not a 0-1 point. A 0-1 point of this relaxation would still be a point of one drawn star, not a residual.

Two earlier attempts on the same matrix called `scipy.optimize.milp` with every variable declared continuous. Both hit the time limit with no primal point: 61.9 s (limit 60 s) and 141.0 s (limit 140 s). HiGHS status 13, `primal_status` none, `x` none. Those calls are not a verdict. The 0-1 program was never started: the first `milp` call returned at the continuous time limit, and the later call was linear-program only.

## 6. Obstacle

With two kind-2 edge-pairs at edge 0, S1 supplies the masses on {0,1} and {0,2}. The count of Theorem P′ needs a third saturated edge. The two-anchor rows, the cross links, the capacity parities and the degree rows on D do not replace it. In the samples of section 5 the system is consistent modulo 2, and the real relaxation of the degree rows is feasible.

What was not built, and why. Anchor 4 would determine the odd point of edge 2. The degree row is already determined by Φ₂, and the system stayed consistent, so a third anchor was not added. The letter-class products of section 3 were not added. There is no S1 input when K is empty, and no case split on K = ∅ was started. The drawn stars are a relaxation: an inconsistent star would have been a certificate for that star only, and none of the NSAT = 2 stars was inconsistent.

Status of the samples: EXPLORED. Status of an edge of K-degree 2: PENDING. Status of case q0: PENDING. Status of hZ2: PENDING.

## 7. Cut calibration

Both runs hit the cap. Neither log contains `s UNSATISFIABLE` or `s SATISFIABLE`. No DRAT was written. The other ten cut files were not started.

The three long jobs named in the task prompt were already gone at the check before launch. `ps` showed no cadical, kissat, parafrost or drat-trim process. Their own logs, from the earlier 24 hour cap, end in signal 15 at 86,400 s. They were not signalled from this session, and they were not restarted.

Export from commit `2f3020a63c37535b302bd7454bd0ad4cc253ec89`, worktree `.worktrees/hz2-cubes`. `lake exe z2cnfcut` wrote `cut_tail.cnf` and the twelve cut files. The footprint wrapper, measuring `ri_phys_footprint`, printed exit 0, peak 621.6 MiB, 26.6 s. The cap was 3072 MiB and was not reached. `lake exe z2cnf2` failed once because the output directory did not exist (footprint exit 1, peak 351.6 MiB). After `mkdir`, the retry printed exit 0, peak 558.2 MiB, 42.7 s, again under 2048 MiB. No other lake or lean process was running before either launch. The rebuilt `Z2_c1_s3_cut.cnf` and `Z2_c0_s2_cut.cnf` are byte-identical to the direct export. Header `p cnf 963144 1900896`.

| file | sha256 |
|---|---|
| `cut_tail.cnf` | `0313ed58cfc4fb3fc8274d60771269ab8aedac35b3a475be1a4dfc7b893f3623` |
| `Z2_c1_s3_cut.cnf` | `c4eacad9b956dfd1749e9fc275346fa3b0381a95657cc4d71528b3bdf8676541` |
| `Z2_c0_s2_cut.cnf` | `107f22c87cd35b34668dc3043b2604af57d7a99993fe322f3ce212aed62b4174` |

These are the values in note 15. On omarchy, `sha256sum` of the two CNFs in `~/conway_kit/z2_cutcal_20261023/` printed the same two hashes, and `status.log` records them.

Solver: CaDiCaL 2.1.3 at `~/conway_kit/tools/cadical2/build/cadical`, version line `2.1.3 f13d74439a5b5c963ac5b02d05ce93a8098018b8`. No DRAT. `nice 10`. One process per file. Cap `timeout -k 20 21600`. Started 2026-10-23T18:48:33+02:00. Both logs parsed `p cnf 963144 1900896`, 1,900,896 clauses, in 0.41 s.

`timeout` sent signal 15 at 2026-10-24T00:48:34+02:00. Both drivers exited with rc 124. `status.log` records no `s` line. The statistics blocks, written on SIGTERM, give:

| file | conflicts | process time | real time |
|---|---|---|---|
| `Z2_c1_s3_cut.cnf` | 44,512,525 | 21,550.41 s | 21,600.00 s |
| `Z2_c0_s2_cut.cnf` | 45,380,076 | 21,551.38 s | 21,600.00 s |

Free disk on omarchy at the reading was 229 GB. No DRAT was started. Status of both runs: EXPLORED, no verdict.

## 8. Status of every claim

| claim | status |
|---|---|
| symmetry of Φ, far degree on the cache, λ, μ, four neighbours on an avoided edge, inclusion-exclusion, the flip reading of n₁₂ | hand-derived, or the existing `Q_row`; screen EXPLORED, 0 failures on 363 controls |
| deg_D(v) = 2 + n₁₂(v) at k = 14 | hand-derived. Uses S1. Not evaluated on the controls |
| S1 fails on the m = 11 controls | EXPLORED. 599,832 failures in 1,199,664 tests. Mean 36 of 72. The per-pair histogram was not stored |
| capacity row is the parity from `q0_onepoint_deg2.py`, and is absent from the linear program | stated in the script and in section 3 |
| letter-class products | derived, not encoded |
| anchor-0 positive control, 10,368 variables, rank 121, 51 rows | EXPLORED. Matches the shape in note 14. The re-sum has even coefficients and an odd right-hand side |
| joint NSAT = 3 system inconsistent by those same 51 rows | EXPLORED |
| Theorem P′ | PROVED (choice-free), axioms [propext, Quot.sound], note 14. Not re-proved here |
| NSAT = 2, GF(2) without degree rows, 3 of 3 consistent, rank 517 | EXPLORED. A sample of drawn stars |
| NSAT = 2, GF(2) with degree rows, 1 of 1 consistent, rank 529 | EXPLORED |
| NSAT = 2 linear program feasible, residual 2.713×10⁻¹³, 519 fractional coordinates | EXPLORED. One star. The returned point is not 0-1 |
| two `milp` calls with continuous variables, time limit, no point | EXPLORED. No verdict |
| 0-1 program | no verdict |
| a residual with an edge of K-degree 2 | PENDING |
| case q0 | PENDING |
| hZ2 | PENDING |
| cut export sha256 equals note 15, rebuild byte-identical | EXPLORED (direct comparison) |
| the two CaDiCaL runs, cap 6 h, rc 124, no `s` line | EXPLORED, no verdict. Conflicts 44,512,525 and 45,380,076 |

## 9. Reproduction

From the worktree root. `CTL` is the cache of section 1.

```bash
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_kdeg2/screen_kdeg2.py $CTL
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_kdeg2/two_anchor.py anchor0 3 1 7
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_kdeg2/two_anchor.py gf2 2 1 1
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_kdeg2/two_anchor.py gf2 2 2 11
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_kdeg2/two_anchor.py gf2 3 1 7
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_kdeg2/two_anchor.py gf2d 2 1 1
python3 -I scripts/z2_q0_parity/run_child.py 280 -- python3 -I scripts/z2_q0_kdeg2/two_anchor.py lp 2 1 1
```

The cut files were exported outside the repo:

```bash
lake exe z2cnfcut /Users/antoniomachuca/conway_scratch/z2_cut_export_20261023
lake exe z2cnf2  /Users/antoniomachuca/conway_scratch/z2_cut_export_20261023/base
```

The second command needs the `base` directory to exist. Rebuild as in note 15: header `p cnf 963144 1900896`, the base file after its first line, then `cut_tail.cnf`. The omarchy directory is `~/conway_kit/z2_cutcal_20261023/`. Read `status.log` and the two `*.log` files after 2026-10-24 00:48:33 +02:00. Do not extend the cap.

## 10. Files

| file | content |
|---|---|
| `scripts/z2_q0_kdeg2/screen_kdeg2.py` | the screens of section 2 |
| `scripts/z2_q0_kdeg2/two_anchor.py` | the systems of sections 4 and 5 |
| `docs/hz2_paths/16_q0_kdeg2.md` | this note |

No `Conway/Z2Q0KDeg2.lean`. The CNFs and the cache stay outside the repo.

hZ2 stays **PENDING**. An edge of K-degree 2 is not excluded by the two-anchor system and the far-far adjacency on D.
