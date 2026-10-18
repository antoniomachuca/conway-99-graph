# hZ2 third level: Z2_c2_s2, Z2_c2_s6, Z2_c2_s45

Status summary (2026-10-18):

- Lean normalization, CNF soundness and bridges: PROVED (choice-free); each `#print axioms`
  output is a subset of [propext, Quot.sound] (`proofs/z2_cases3/axioms_20261018.txt`).
- The 32 child CNFs: exported and hash-validated; refutation PENDING.  No SAT run was
  started for them.
- hZ2: PENDING.  The bridges are implications.

Code commit: `fb35ded` (Conway/Z2Cases3.lean, Z2Cnf3.lean, lakefile target `z2cnf3`,
scripts/z2_cases3.py).  Lean 4.33.1.

## Why `level2` does not suffice

`Z2Cases2.level2` takes one hypothesis `PairAt X cy0 cn` and its conclusion keeps only that
pair.  Applied inside a second-level subcase it does not preserve `PairAt X y1 s`, so the
second pair would be lost.  `Z2Cases3.level3` (Conway/Z2Cases3.lean:89) instead keeps a list
`L` of partner pairs.  The kernel predicate `l3Check` (line 79) requires, for each z outside
the orbit of y2, a table row π that is a matching-preserving permutation (`permOK`), maps
every pair of `L` onto a pair of `L` as flip84-orbits in either order (`pairOK`, line 60;
uses `pair_symm`, line 46), fixes the orbit of y2, and sends some representative r into the
orbit of z.  `pairs_pull` (line 66) transports all pairs of `L`.  For the three subcases
L = [(cy0, cn2), (y1c2, s)], so all four distinguished orbits {0,2}, {0,3}, {4,6} and
the orbit of s are preserved (possibly permuted among themselves by the stabilizer).

## Choice of y2

`scripts/z2_cases3.py gen` enumerates W(B7) (645120 permutations), keeps the subgroup G
preserving the pair set L, and over the far vertices outside the four distinguished
orbits picks the y2 with the largest stabilizer H of its orbit, then the fewest H-classes
of the other 41 orbits.  Group orders are not used by any proof; the tables are checked by
`decide +kernel` (`l3_check_s2/s6/s45`, lines 417, 423, 429).

| subcase | s (pair) | G order | y2 (pair) | H order | classes |
|---|---|---|---|---|---|
| Z2_c2_s2 | 2 (0,4) | 192 | 3 (0,5) | 192 | 13 |
| Z2_c2_s6 | 6 (0,8) | 128 | 7 (0,9) | 128 | 13 |
| Z2_c2_s45 | 45 (4,7) | 6144 | 72 (8,10) | 1024 | 6 |

Full summary: `proofs/z2_cases3/gen_summary.txt`.  Rerunning `gen` (2026-10-18) reproduced
every data block of Conway/Z2Cases3.lean verbatim.

## Lean statements (Conway/Z2Cases3.lean, commit fb35ded)

- `cnfZ2c n y1 s y2 r` (line 436) = `cnfZ2b n y1 s` ++ [[x(y2, r)], [x(y2, flip84 r)]].
- `cnfZ2c_sound` (line 448): a flip-invariant Conway residual with the three partner pairs
  satisfies `cnfZ2c`.
- `no_sub_of_cnf3` (line 467), `no_c2_s2_of_cnf3` (478), `no_c2_s6_of_cnf3` (484),
  `no_c2_s45_of_cnf3` (490): if all children of the subcase are unsatisfiable, then
  `¬ ∃ X, FlipConway X ∧ PartnerAt X cn2 ∧ PairAt X y1c2 s`.  This is exactly the premise
  shape of `Z2Block.noInvolution_of_subcase_exclusions` (feat-hz2-reductions, cfc2ed5).
- `noInvolution_of_cnf3` (line 531): hZ2 from the 20 second-level CNFs outside `hard3` and
  the 32 child CNFs.  It does not use the lead's six kernel exclusions; combining with
  `noInvolution_of_subcase_exclusions` reduces the CNF obligations to 14 + 32.

Logical direction: refuting the children excludes the normalized graph configurations of
the parent subcase.  It does NOT establish that the parent CNF `cnfZ2b cn2 y1c2 s` is
unsatisfiable, because the normalization relabels X.  Do not feed these exclusions into
CNF-level premises such as those of `noInvolution_of_cnf17`.

## Children

Seven children put the partner of y2 on a distinguished orbit.  They are excluded in the
kernel by `Conway/Z2Cases3Reuse.lean` (below); 25 children need a CNF refutation.  The
table lists all 32 children.

Variable numbering: `xvar(y, z) = 1 + min(y,z)*84 + max(y,z)` (Z2CNF.lean:34).  Every child
has header `p cnf 963144 1897818` (parent + 2 clauses).

| child | parent | y2 (pair) | r (pair) | flip84 r | appended units | child sha256 | note |
|---|---|---|---|---|---|---|---|
| Z2_c2_s2_y3_r0.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 0 (0, 2) | 13 | 4 0, 266 0 | `aee86d865826cd8b0f66232090f3d275ef2798656bd9e458183c8db55c1bb5c5` | partner on orbit of y0 |
| Z2_c2_s2_y3_r2.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 2 (0, 4) | 15 | 172 0, 268 0 | `3d9371ba84822cec3a81ad5bef6285daef9c5b0a810093ea41ce76667fe08129` | partner on orbit of s |
| Z2_c2_s2_y3_r4.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 4 (0, 6) | 17 | 257 0, 270 0 | `527b38e77aedfafac5c612e2a333431a4599ca12c892df99222267688450d3de` |  |
| Z2_c2_s2_y3_r5.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 5 (0, 7) | 16 | 258 0, 269 0 | `a7832ccce80b5a9f44cb9d62e9ffb62aa926fbc754bd72d6688169ac0067ed0a` |  |
| Z2_c2_s2_y3_r6.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 6 (0, 8) | 19 | 259 0, 272 0 | `d1db144d7cbc134e2b033d31293396e2bb341c14b98804615811119aa51f4254` |  |
| Z2_c2_s2_y3_r24.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 24 (2, 4) | 35 | 277 0, 288 0 | `adadb608f7f9d523456fce9a3bce7ff160db9ee88c039c07732f49cffdb792ab` |  |
| Z2_c2_s2_y3_r26.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 26 (2, 6) | 37 | 279 0, 290 0 | `094795068ab8d34262794b2bfe5755dcd1e1c124c54d06f619e8ea5453be9d80` |  |
| Z2_c2_s2_y3_r28.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 28 (2, 8) | 39 | 281 0, 292 0 | `ed990d6e06d53235734fe234dff94fbe0f265be01c9d7197afac2dee2f92b540` |  |
| Z2_c2_s2_y3_r44.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 44 (4, 6) | 53 | 297 0, 306 0 | `a367c2ce87b28f8bf5cf45b346ae6417c764287aeee2931767c27d5c78649303` | partner on orbit of y1c2 |
| Z2_c2_s2_y3_r45.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 45 (4, 7) | 52 | 298 0, 305 0 | `17d8dd991fbf8bb80e444a4964647a5606bc4e5585dc6c08110807c448076bf1` |  |
| Z2_c2_s2_y3_r46.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 46 (4, 8) | 55 | 299 0, 308 0 | `38c0aef42869e3532b2f184a45f4f314f10da422255ca95cac7d4c885a81be5d` |  |
| Z2_c2_s2_y3_r60.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 60 (6, 8) | 67 | 313 0, 320 0 | `b1ef7e421ee4c135a7479a131e15e791a698cec5506e0b83fb0e767d85619e0a` |  |
| Z2_c2_s2_y3_r72.cnf | Z2_c2_s2.cnf | 3 (0, 5) | 72 (8, 10) | 77 | 325 0, 330 0 | `527bd9f08abaf65b4a9d2e3a5a6b4b9c4f8174aa5535b9e37f7cadf42384d495` |  |
| Z2_c2_s6_y7_r0.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 0 (0, 2) | 13 | 8 0, 602 0 | `3c5c626a065255e6b0130963250afdc50b8ace3116de3ff31102f67e4a08438c` | partner on orbit of y0 |
| Z2_c2_s6_y7_r2.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 2 (0, 4) | 15 | 176 0, 604 0 | `dceb76bf72c047de607c95c7199a1945d4a3e5b47271e1f24da1db6e425bb5f2` |  |
| Z2_c2_s6_y7_r6.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 6 (0, 8) | 19 | 512 0, 608 0 | `fa5b2acae5753e65b7f655b5b1ffb66773fdffeb8ba57d41c72caaf75e42266c` | partner on orbit of s |
| Z2_c2_s6_y7_r8.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 8 (0, 10) | 21 | 597 0, 610 0 | `1922ab21a0be6435970999a22243780606aae964617f5b630740ad592570af56` |  |
| Z2_c2_s6_y7_r24.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 24 (2, 4) | 35 | 613 0, 624 0 | `ca28812354d5f8aaf3d9aae51645bdf4cd72d48483375d34f802a37bff7a2906` |  |
| Z2_c2_s6_y7_r28.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 28 (2, 8) | 39 | 617 0, 628 0 | `cffe0d1e2a86ee35eb55639cc8934aaae6b9f2c7162b7514c77549fb6a6c857d` |  |
| Z2_c2_s6_y7_r30.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 30 (2, 10) | 41 | 619 0, 630 0 | `fba87bbccd2de6d590d8ab9f90349b90086dc16921cceba6e385d95cfa0fab19` |  |
| Z2_c2_s6_y7_r44.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 44 (4, 6) | 53 | 633 0, 642 0 | `c1745fdf96865a336523c21b7d9648810bd22c1f7a55303178dfd218a99be461` | partner on orbit of y1c2 |
| Z2_c2_s6_y7_r45.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 45 (4, 7) | 52 | 634 0, 641 0 | `3199a9eb50c4d4c37f337fc30a8ff55e603c0d3ea154870dd611ecf6818e9dcd` |  |
| Z2_c2_s6_y7_r46.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 46 (4, 8) | 55 | 635 0, 644 0 | `512d347cb6f4e5dbb50c26f62249f9de312402b750ecdd0bdf7f7c3eaba0b8db` |  |
| Z2_c2_s6_y7_r48.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 48 (4, 10) | 57 | 637 0, 646 0 | `772fa3e99c4f09b211f91c6808a094680589e1404dbabf767ce0ecb897def61e` |  |
| Z2_c2_s6_y7_r72.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 72 (8, 10) | 77 | 661 0, 666 0 | `040e5bd39cc544ed056b0aadafa447e4704f54136a812f283ebd5ea8b17f0e5c` |  |
| Z2_c2_s6_y7_r80.cnf | Z2_c2_s6.cnf | 7 (0, 9) | 80 (10, 12) | 83 | 669 0, 672 0 | `172ad94c836e9e34f85fdf4d11bc9942aaa31ab44e6b84ece8348a61311973cb` |  |
| Z2_c2_s45_y72_r0.cnf | Z2_c2_s45.cnf | 72 (8, 10) | 0 (0, 2) | 13 | 73 0, 1165 0 | `615786c30c5d9b70f7afed6659fa674339c0417d28d54a4e0116c007c950b41e` | partner on orbit of y0 |
| Z2_c2_s45_y72_r2.cnf | Z2_c2_s45.cnf | 72 (8, 10) | 2 (0, 4) | 15 | 241 0, 1333 0 | `c37960c760fd5651b40c36b6b0508cb282f662b24283f9f4e95c12f3e4b8b989` |  |
| Z2_c2_s45_y72_r6.cnf | Z2_c2_s45.cnf | 72 (8, 10) | 6 (0, 8) | 19 | 577 0, 1669 0 | `5bb9e219ceba1a06e6e84e574ea275e0d7bf02e45fbcd6bee66390e68dd54a53` |  |
| Z2_c2_s45_y72_r10.cnf | Z2_c2_s45.cnf | 72 (8, 10) | 10 (0, 12) | 23 | 913 0, 2005 0 | `988c2cd4c4bf7ae45d31eea5b151e10667636861fe8f141e4da76517c97ff716` |  |
| Z2_c2_s45_y72_r73.cnf | Z2_c2_s45.cnf | 72 (8, 10) | 73 (8, 11) | 76 | 6122 0, 6125 0 | `41a4e7b2fea2360b86a1b2dfd315e84515aee371a97f4999276edd4b3da39f12` |  |
| Z2_c2_s45_y72_r74.cnf | Z2_c2_s45.cnf | 72 (8, 10) | 74 (8, 12) | 79 | 6123 0, 6128 0 | `484436f38db5a0412d10f866ae6dc1ecd3c6ef3aefbfcc3e971765de828954aa` |  |

Parent sha256 (from `proofs/z2_cases/cnf_sha256.txt`, re-matched against a fresh
`lake exe z2cnf2` export):
Z2_c2_s2 `316111ed7113f87641914589871655990fad96d579e2437b3b550b256c9ddac1`,
Z2_c2_s6 `f606db57e27e9a4f068ede4f6f74affbc101462ceac2b95ed99760472a5eb858`,
Z2_c2_s45 `7b26f1611f13e455e7716590ae540cf79bc44532565c26a538d7366f5adba45e`.

## Kernel exclusion of reused partners (Conway/Z2Cases3Reuse.lean)

Requires the lead's Conway/Z2PartnerStructure.lean at cfc2ed5 (`pairAt_no_reuse`,
`elementaryCheck`, `subcase_excluded_of_reuse`, `remainingSubcases`,
`noInvolution_of_subcase_exclusions`).  That file is not on this branch.  The module was
checked against an untracked copy (sha256
6a2c1045f610d86f8b46db65990b6e26dd966f6e954882cfb5b34686ef2a2d48, identical to
feat-hz2-reductions at 96e6880), which was then deleted.  So on this branch alone the module
does not build; it builds after integration into feat-hz2-reductions.  Nothing imports it.

- `reuse3 L y2 r`: some pair p of L has y2 outside both orbits of p, and r on one of them.
- `not_reuse3`: if all pairs of L hold and PairAt X y2 r, then `reuse3 L y2 r = false`.
- `no_sub_of_cnf3r`, `no_c2_s{2,6,45}_of_cnf3r`: graph-level exclusions from the remaining
  children `reps3s2r` = [4, 5, 6, 24, 26, 28, 45, 46, 60, 72], `reps3s6r` =
  [2, 8, 24, 28, 30, 45, 46, 48, 72, 80], `reps3s45r` = [2, 6, 10, 73, 74] (`reps3r_vals`,
  `decide +kernel`).
- `remaining14` = `remainingSubcases` minus `hard3` (`hard3_remaining`,
  `remaining14_length`): Z2_c2_s46, Z2_c2_s72, Z2_c1_s{3,4,24,25,26,44,60},
  Z2_c0_s{2,6,45,46,72} (evaluated by `#eval`).
- `noInvolution_of_cnf14_25`: hZ2 from the 14 second-level and 25 third-level CNF
  refutations.  PROVED (choice-free) as an implication, axioms [propext, Quot.sound].

All axiom sets: `proofs/z2_cases3/axioms_reuse_20261018.txt` (audit stem
`feat-hz2-third-level_1792319602399869000`, rc 0); `lake build Conway.Z2Cases3Reuse` rc 0.

## Export and validation

```
python3 scratch/hz2_serial.py lake build z2cnf3
python3 scratch/hz2_serial.py lake exe z2cnf3 <dir> [2|6|45]
python3 -I scripts/z2_cases3.py validate <dir> proofs/z2_cases/cnf_sha256.txt <out>
python3 -I scripts/z2_cases3.py rebuild Z2_c2_s<s>.cnf <y2> <r> out.cnf   # then compare sha256
```

Evidence in `proofs/z2_cases3/`:

- `cnf3_sha256.txt`: sha256 of the 32 full files from `lake exe z2cnf3` (2026-10-18 09:50 UTC,
  audit stem `feat-hz2-third-level_1792317001407009000`, rc 0).
- `tails.txt`: `validate` output.  For every child it strips the last two lines, decrements
  the header by 2, and requires the remainder to hash to the committed parent; the two
  removed lines must equal the units computed in Python from `xvar` and the flip table.
- `roundtrip_20261018.txt`: the 23 parents from a fresh `lake exe z2cnf2` (audit stem
  `feat-hz2-third-level_1792317285215696000`, rc 0) match `proofs/z2_cases/cnf_sha256.txt`;
  `rebuild(parent, y2, r)` for all 32 children, the recorded sha256 and the sha256 of the
  exported file agree.  0 mismatches.
- After the docstring-only edit in fb35ded, `lake build z2cnf3` was rerun and the six s45
  children were re-exported; their sha256 values were identical to `cnf3_sha256.txt`.
- `axioms_20261018.txt`: `#print axioms` output of `lake env lean -M2048 -j1
  Conway/Z2Cases3.lean` (audit stem `feat-hz2-third-level_1792319329243051000`, rc 0, peak
  RSS 1.35 GB, about 20 s).

The full child files (about 36 MB each, 1.1 GB total) are not committed.  Rebuild them as
parent + two units and check the sha256 before use.

## Limitations

- No child CNF has been run.  Their difficulty compared with the parents is unknown: the two
  units fix one more partner orbit, and that need not make the CDCL search easier.
- The choice of y2 maximizes the stabilizer and minimizes the class count.  It was not tuned
  for solver behaviour.
- `noInvolution_of_cnf3` (Z2Cases3) still takes the 20 other second-level CNFs as
  hypotheses; `noInvolution_of_cnf14_25` (Z2Cases3Reuse) needs 14 + 25, but only after
  integration with Z2PartnerStructure.
