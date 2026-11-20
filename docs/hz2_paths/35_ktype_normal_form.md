# Path 35. K-stabilizer normal form for the sparse K-types r01–r07

Date: 2026-10-29. Branch `feat/hz2-cube-and-conquer`. One agent, prompt 29 (Orca task
task_0a7300667643). No SAT solver and no drat-trim were run. hZ2 stays **PENDING**.

## Short answer

For each sparse K-type r = 1..7 (P2, P3, 2P2, C3, P4, P3+P2, 3P2) the partner orbit of a far
vertex y1 off K, and then of a second far vertex y2, is normalized under the relabellings that
fix the K-vector `repTab[r]` bit for bit. The normalizing permutations are data, checked by
`decide +kernel`. This gives 30 level-1 cases and 260 level-2 cases in total. The plain
split (`Conway/Z2KTypeCubes.lean`) has 42 level-1 and 1602 level-2 cubes per type, so 294
and 11214 for the seven types. A new bridge `noInvolution_of_ktype_nf_mixed` derives hZ2 if,
for each r = 1..7, every level-1 case is refuted or all of its level-2 children are; the other
types and the K = ∅ part keep the alternatives of the earlier bridge. The bridge is PROVED
(choice-free) as an implication. **None of the 290 case CNFs is refuted.** A normal form reduces
the number of cases. It does not make any single case easier: each case CNF is, up to a
renaming of variables, one of the plain cubes of its class. The 60 s triage of the plain
r01 level-2 cubes below the forced cube (prompt 29 §8: 38 of 40 timed out) suggests these cases are hard.

## Why y1 must be off K

On a K edge-pair c the partner is forced: kind 2 at c means `lo c` and `hi c` are each other's
partners (`kPairs_pair` below). So a split on a far vertex on K re-proves a unit. All split
vertices chosen here lie off K. For r01 the orbits 22–41 tie at 4 classes, and the lowest, o22, was
taken.

## Checkpoint 1 (Step 1, EXPLORED: Python data, `scripts/z2_ktype_nf_plan.py`)

G_r = {π ∈ Z₂ ≀ S₇ : `fixG π repTab[r]`} (exact equality of 21-bit vectors).
`groupcheck` confirms two facts exhaustively. Every one of the 128 within-edge swap patterns
passes `fixG` for all 29 types, as `K2_pull_iff` predicts, since swaps keep each edge-pair.
For r = 1..7 the σ ∈ S₇ that pass are exactly the stabilizer of the labelled edge set. Hence
|G_r| = 128 · |Aut|. Candidates for the partner of y exclude y's own orbit, its mate when
bs y ∉ K (`excl_mate`), and both ends of every known pair unless y is the other end
(`excl_known`). Classes are orbits of Stab(y) in G_r, and at level 2 of the stabilizer of the
pair {y1, s1} as a set.

```
plain cubes (Conway/Z2KTypeCubes.lean): ktTree1 42 cubes, ktTree2 1602 cubes
r  type   |G_r|   y1 (ties)                      cand1 cls1 | lvl-2 total  per level-1 case (y2: cands -> classes)
1  P2      30720  y1=o22(y44={4,6}) ties[22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]   38    4 |    32  [9 10 7 6]
     s1=o2(y2={0,4})  y2=o4(y4={0,6}) ties[4,5]  |stab|=192 cands=36 classes=9
     s1=o6(y6={0,8})  y2=o7(y7={0,9}) ties[7,16,17,23,40,41]  |stab|=128 cands=37 classes=10
     s1=o24(y46={4,8})  y2=o30(y60={6,8}) ties[30,31]  |stab|=256 cands=36 classes=7
     s1=o36(y72={8,10})  y2=o10(y10={0,12}) ties[10,11,20,21]  |stab|=128 cands=36 classes=6
2  P3       6144  y1=o2(y2={0,4}) ties[2,3]   36    3 |    21  [8 6 7]
     s1=o4(y4={0,6})  y2=o22(y44={4,6}) ties[22,23]  |stab|=192 cands=34 classes=8
     s1=o14(y26={2,6})  y2=o3(y3={0,5}) ties[3,15]  |stab|=384 cands=35 classes=6
     s1=o30(y60={6,8})  y2=o3(y3={0,5}) ties[3,31,40,41]  |stab|=256 cands=35 classes=7
3  2P2      6144  y1=o36(y72={8,10}) ties[36,37,38,39,40,41]   36    4 |    34  [8 13 9 4]
     s1=o2(y2={0,4})  y2=o3(y3={0,5}) ties[3,14,15,37]  |stab|=128 cands=35 classes=8
     s1=o6(y6={0,8})  y2=o8(y8={0,10}) ties[8,9]  |stab|=64 cands=34 classes=13
     s1=o10(y10={0,12})  y2=o11(y11={0,13}) ties[11,20,21,37]  |stab|=128 cands=35 classes=9
     s1=o38(y74={8,12})  y2=o40(y80={10,12}) ties[40,41]  |stab|=512 cands=34 classes=4
4  C3      18432  y1=o30(y60={6,8}) ties[30,31,32,33,34,35,36,37,38,39,40,41]   34    4 |    28  [9 9 6 4]
     s1=o4(y4={0,6})  y2=o6(y6={0,8}) ties[6,7]  |stab|=128 cands=32 classes=9
     s1=o8(y8={0,10})  y2=o9(y9={0,11}) ties[9,31]  |stab|=128 cands=33 classes=9
     s1=o32(y62={6,10})  y2=o36(y72={8,10}) ties[36,37]  |stab|=384 cands=32 classes=6
     s1=o40(y80={10,12})  y2=o31(y61={6,9}) ties[31,41]  |stab|=768 cands=33 classes=4
5  P4       1536  y1=o4(y4={0,6}) ties[4,5]   34    4 |    38  [7 12 12 7]
     s1=o2(y2={0,4})  y2=o3(y3={0,5}) ties[3,5,14,15]  |stab|=192 cands=33 classes=7
     s1=o6(y6={0,8})  y2=o30(y60={6,8}) ties[30,31]  |stab|=64 cands=32 classes=12
     s1=o16(y28={2,8})  y2=o2(y2={0,4}) ties[2,3,5,17,24,25,40,41]  |stab|=32 cands=32 classes=12
     s1=o36(y72={8,10})  y2=o5(y5={0,7}) ties[5,37]  |stab|=128 cands=33 classes=7
6  P3+P2    1024  y1=o2(y2={0,4}) ties[2,3,40,41]   34    6 |    61  [12 12 9 9 13 6]
     s1=o4(y4={0,6})  y2=o22(y44={4,6}) ties[22,23]  |stab|=64 cands=32 classes=12
     s1=o8(y8={0,10})  y2=o26(y48={4,10}) ties[26,27]  |stab|=64 cands=32 classes=12
     s1=o14(y26={2,6})  y2=o3(y3={0,5}) ties[3,15,16,17,40,41]  |stab|=128 cands=33 classes=9
     s1=o18(y30={2,10})  y2=o3(y3={0,5}) ties[3,19]  |stab|=128 cands=33 classes=9
     s1=o32(y62={6,10})  y2=o3(y3={0,5}) ties[3,16,17,20,21,33,36,37,38,39]  |stab|=64 cands=33 classes=13
     s1=o40(y80={10,12})  y2=o3(y3={0,5}) ties[3,41]  |stab|=256 cands=33 classes=6
7  3P2      6144  y1=o10(y10={0,12}) ties[10,11,20,21,28,29,34,35,38,39,40,41]   34    5 |    46  [12 12 5 10 7]
     s1=o2(y2={0,4})  y2=o28(y50={4,12}) ties[28,29]  |stab|=64 cands=32 classes=12
     s1=o12(y24={2,4})  y2=o11(y11={0,13}) ties[11,13,14,15]  |stab|=64 cands=33 classes=12
     s1=o20(y32={2,12})  y2=o11(y11={0,13}) ties[11,21]  |stab|=256 cands=33 classes=5
     s1=o24(y46={4,8})  y2=o11(y11={0,13}) ties[11,20,21,25,32,33]  |stab|=64 cands=33 classes=10
     s1=o28(y50={4,12})  y2=o2(y2={0,4}) ties[2,3]  |stab|=128 cands=32 classes=7
fixG: every within-edge swap fixes all 29 types; on S7, fixG = edge-set stabilizer for r = 1..7
```

Stop condition (r01 level-1 count > 15, or any level-2 total > 400): **not triggered** (4; max 61).

Lean `#eval` cross-check (scratch/hz2_nf_20261029/EvalCheck.lean against the script's
`evalcheck`): flip84, orb, rep, e1/e2, bs∘orb, rhoP of a test permutation, fixG of that
permutation on all 29 types, repTab bit positions: all MATCH. Before any kernel run, a Python
replica of `lkCheck` passed every generated table. Two negative controls fail as they should.
With identity tables, 56–68 far vertices fail per type. With the first representative dropped,
8–32 fail.

## Case counts

| r | type | \|G_r\| | y1 | level-1 cases | level-2 cases (per level-1 case) | plain L1 / L2 |
|---|---|---|---|---|---|---|
| 1 | P2 | 30720 | 44 = {4,6} | 4 | 32 (9 10 7 6) | 42 / 1602 |
| 2 | P3 | 6144 | 2 = {0,4} | 3 | 21 (8 6 7) | 42 / 1602 |
| 3 | 2P2 | 6144 | 72 = {8,10} | 4 | 34 (8 13 9 4) | 42 / 1602 |
| 4 | C3 | 18432 | 60 = {6,8} | 4 | 28 (9 9 6 4) | 42 / 1602 |
| 5 | P4 | 1536 | 4 = {0,6} | 4 | 38 (7 12 12 7) | 42 / 1602 |
| 6 | P3+P2 | 1024 | 2 = {0,4} | 6 | 61 (12 12 9 9 13 6) | 42 / 1602 |
| 7 | 3P2 | 6144 | 10 = {0,12} | 5 | 46 (12 12 5 10 7) | 42 / 1602 |
| | total | | | 30 | 260 | 294 / 11214 |

`nf_counts` checks the level-1 and level-2 counts in the kernel. The y2 of each level-1 case
is in the docstring of the case `c{i}` in Conway/Z2KTypeNFR{r}.lean and in `export_stdout.txt`.

## Lean (Steps 2–3)

New modules: `Conway/Z2KTypeNF.lean` (generic), `Conway/Z2KTypeNFR1.lean` … `R7.lean`
(data and kernel checks, generated by `python3 -I scripts/z2_ktype_nf_plan.py lean Conway`),
`Conway/Z2KTypeNFData.lean` (assembly and bridge). No `sorry`, `admit`, `axiom`,
`native_decide`, `grind`, `by_cases` or `set_option` occurs in them.

Key statements (Conway/Z2KTypeNF.lean):

```
theorem ktype_pull (hC : FlipConway X) (π : Fin 14 → Fin 14) (hok : permOK π = true)
    {g : List Bool} (hfix : fixG π g = true) (e : kvec X = g) :
    kvec (pullX X (rhoP π)) = g

theorem levelK (g : List Bool) (kn : List (Fin 84 × Fin 84)) (y : Fin 84)
    (reps : List (Fin 84)) (tab : List (List Nat))
    (hchk : (List.finRange 84).all (lkCheck g kn y reps tab) = true)
    (hC : FlipConway X) (e : kvec X = g) (hkn : ∀ p ∈ kn, PairAt X p.1 p.2) :
    ∃ X' : Matrix 84 84, FlipConway X' ∧ kvec X' = g ∧ (∀ p ∈ kn, PairAt X' p.1 p.2) ∧
      ∃ s ∈ reps, PairAt X' y s

def cnfZ2KN (r : Nat) (ss : List (Fin 84 × Fin 84)) : Nat × CNF :=
  (nvarsK, baseNP ++ cutV2 ++ (typeTail (KType.repTab.getD r []) ++ pairUnits ss))

theorem cnfZ2KN_sound {Y : Matrix 84 84} (hC : FlipConway Y) {r : Nat}
    (e : kvec Y = KType.repTab.getD r []) {ss : List (Fin 84 × Fin 84)}
    (h : ∀ p ∈ ss, PairAt Y p.1 p.2) : Satisfiable (cnfZ2KN r ss).2

def NFRefuted (r : Nat) (T : TypeNF) : Prop :=
  ∀ c ∈ T.cases, ¬ Satisfiable (cnfZ2KN r [(T.y1, c.s1)]).2 ∨
    ∀ s ∈ c.reps2, ¬ Satisfiable (cnfZ2KN r [(T.y1, c.s1), (c.y2, s)]).2

theorem noType_of_nf (r : Nat) (T : TypeNF) (h1 : check1 r T = true)
    (h2 : T.cases.all (check2 r T.y1) = true) (hR : NFRefuted r T) :
    ¬ ∃ X : Matrix 84 84, FlipConway X ∧ kvec X = KType.repTab.getD r []
```

`levelK` is `level2_KE` generalized. The check `lkCheck` either excludes z in the kernel
(own orbit; mate off K; an end of a K pair or of the fixed pair (y1, s1)), or gives a
matching-preserving π with `fixG π g`. That π keeps each fixed pair as a set, fixes the orbit
of y, and sends a representative into the orbit of z. Excluding z in the kernel replaces
solver work by `pairAt_unique`, `pairAt_not_self` and `K2_of_mate`.

Bridge (Conway/Z2KTypeNFData.lean):

```
def TypeAlt (r : Fin 29) : Prop :=
  ¬ Satisfiable (cnfZ2K r.val).2 ∨
  ¬ Satisfiable (cnfZ2K2 r.val).2 ∨
  (∀ p ∈ ktTree1.cubes, ¬ Satisfiable ((cnfZ2K2 r.val).2 ++ units p)) ∨
  (∀ p ∈ ktTree2.cubes, ¬ Satisfiable ((cnfZ2K2 r.val).2 ++ units p)) ∨
  (r.val ≤ 7 ∧ NFRefuted r.val (nfT r.val))

theorem noInvolution_of_ktype_nf_mixed
    (hK : ∀ r : Fin 29, r.val ≠ 0 → TypeAlt r)
    (hE : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable ((cnfKE tailKE c).2 ++ units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)
```

The normal-form alternative excludes *residuals* of type r, not models of `cnfZ2K2 r`. So
`noInvolution_of_ktype_cubes_mixed` cannot be called with it. The new bridge instead calls
`KEmpty.noInvolution_of_split` with the constant family `nfF r = [[]]` (r < 29). Its soundness
hypothesis is discharged by `noType_of_alt`. That lemma turns the first four alternatives into
`¬ Satisfiable (cnfZ2K2 r)` with the same lemmas the older bridge uses
(`unsat_v2_of_v1`, `cnfZ2K2_of_cubes1/2`) and applies `noType_nfT` for the fifth. The K = ∅
part is `kempty_of_cubes` as before. With the fifth alternative unused, the hypotheses are
those of the older bridge.

### `#print axioms` (verbatim, final replay `lake build Conway.<M>` of each module)

```
Conway/Z2KTypeNF.lean:283:0: 'Matrix99.Z2Block.KTypeNF.ktype_pull' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNF.lean:284:0: 'Matrix99.Z2Block.KTypeNF.pair_of_two' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNF.lean:285:0: 'Matrix99.Z2Block.KTypeNF.kPairs_pair' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNF.lean:286:0: 'Matrix99.Z2Block.KTypeNF.inOrb_of' depends on axioms: [propext]
Conway/Z2KTypeNF.lean:287:0: 'Matrix99.Z2Block.KTypeNF.inOrb_symm' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNF.lean:288:0: 'Matrix99.Z2Block.KTypeNF.pairAt_left' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNF.lean:289:0: 'Matrix99.Z2Block.KTypeNF.excl_known' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNF.lean:290:0: 'Matrix99.Z2Block.KTypeNF.excl_mate' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNF.lean:291:0: 'Matrix99.Z2Block.KTypeNF.levelK' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNF.lean:292:0: 'Matrix99.Z2Block.KTypeNF.pairUnits_eval' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNF.lean:293:0: 'Matrix99.Z2Block.KTypeNF.cnfZ2KN_sound' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNF.lean:294:0: 'Matrix99.Z2Block.KTypeNF.noType_of_nf' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFData.lean:147:0: 'Matrix99.Z2Block.KTypeNF.nf_counts' does not depend on any axioms
Conway/Z2KTypeNFData.lean:148:0: 'Matrix99.Z2Block.KTypeNF.noType_nfT' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFData.lean:149:0: 'Matrix99.Z2Block.KTypeNF.cnfZ2KN_parts' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFData.lean:150:0: 'Matrix99.Z2Block.KTypeNF.noType_of_alt' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFData.lean:151:0: 'Matrix99.Z2Block.KTypeNF.nfF_unsat' does not depend on any axioms
Conway/Z2KTypeNFData.lean:152:0: 'Matrix99.Z2Block.KTypeNF.nfF_sound' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFData.lean:153:0: 'Matrix99.Z2Block.KTypeNF.noInvolution_of_ktype_nf_mixed' depends on axioms: [propext, Quot.sound]
```

Data modules (each check is `decide +kernel`):

```
Conway/Z2KTypeNFR1.lean:501:0: 'Matrix99.Z2Block.KTypeNF.R1.check1_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR1.lean:502:0: 'Matrix99.Z2Block.KTypeNF.R1.check2_0' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR1.lean:503:0: 'Matrix99.Z2Block.KTypeNF.R1.check2_1' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR1.lean:504:0: 'Matrix99.Z2Block.KTypeNF.R1.check2_2' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR1.lean:505:0: 'Matrix99.Z2Block.KTypeNF.R1.check2_3' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR1.lean:506:0: 'Matrix99.Z2Block.KTypeNF.R1.check2_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR2.lean:407:0: 'Matrix99.Z2Block.KTypeNF.R2.check1_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR2.lean:408:0: 'Matrix99.Z2Block.KTypeNF.R2.check2_0' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR2.lean:409:0: 'Matrix99.Z2Block.KTypeNF.R2.check2_1' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR2.lean:410:0: 'Matrix99.Z2Block.KTypeNF.R2.check2_2' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR2.lean:411:0: 'Matrix99.Z2Block.KTypeNF.R2.check2_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR3.lean:501:0: 'Matrix99.Z2Block.KTypeNF.R3.check1_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR3.lean:502:0: 'Matrix99.Z2Block.KTypeNF.R3.check2_0' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR3.lean:503:0: 'Matrix99.Z2Block.KTypeNF.R3.check2_1' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR3.lean:504:0: 'Matrix99.Z2Block.KTypeNF.R3.check2_2' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR3.lean:505:0: 'Matrix99.Z2Block.KTypeNF.R3.check2_3' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR3.lean:506:0: 'Matrix99.Z2Block.KTypeNF.R3.check2_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR4.lean:501:0: 'Matrix99.Z2Block.KTypeNF.R4.check1_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR4.lean:502:0: 'Matrix99.Z2Block.KTypeNF.R4.check2_0' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR4.lean:503:0: 'Matrix99.Z2Block.KTypeNF.R4.check2_1' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR4.lean:504:0: 'Matrix99.Z2Block.KTypeNF.R4.check2_2' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR4.lean:505:0: 'Matrix99.Z2Block.KTypeNF.R4.check2_3' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR4.lean:506:0: 'Matrix99.Z2Block.KTypeNF.R4.check2_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR5.lean:501:0: 'Matrix99.Z2Block.KTypeNF.R5.check1_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR5.lean:502:0: 'Matrix99.Z2Block.KTypeNF.R5.check2_0' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR5.lean:503:0: 'Matrix99.Z2Block.KTypeNF.R5.check2_1' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR5.lean:504:0: 'Matrix99.Z2Block.KTypeNF.R5.check2_2' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR5.lean:505:0: 'Matrix99.Z2Block.KTypeNF.R5.check2_3' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR5.lean:506:0: 'Matrix99.Z2Block.KTypeNF.R5.check2_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR6.lean:689:0: 'Matrix99.Z2Block.KTypeNF.R6.check1_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR6.lean:690:0: 'Matrix99.Z2Block.KTypeNF.R6.check2_0' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR6.lean:691:0: 'Matrix99.Z2Block.KTypeNF.R6.check2_1' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR6.lean:692:0: 'Matrix99.Z2Block.KTypeNF.R6.check2_2' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR6.lean:693:0: 'Matrix99.Z2Block.KTypeNF.R6.check2_3' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR6.lean:694:0: 'Matrix99.Z2Block.KTypeNF.R6.check2_4' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR6.lean:695:0: 'Matrix99.Z2Block.KTypeNF.R6.check2_5' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR6.lean:696:0: 'Matrix99.Z2Block.KTypeNF.R6.check2_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR7.lean:595:0: 'Matrix99.Z2Block.KTypeNF.R7.check1_ok' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR7.lean:596:0: 'Matrix99.Z2Block.KTypeNF.R7.check2_0' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR7.lean:597:0: 'Matrix99.Z2Block.KTypeNF.R7.check2_1' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR7.lean:598:0: 'Matrix99.Z2Block.KTypeNF.R7.check2_2' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR7.lean:599:0: 'Matrix99.Z2Block.KTypeNF.R7.check2_3' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR7.lean:600:0: 'Matrix99.Z2Block.KTypeNF.R7.check2_4' depends on axioms: [propext, Quot.sound]
Conway/Z2KTypeNFR7.lean:601:0: 'Matrix99.Z2Block.KTypeNF.R7.check2_ok' depends on axioms: [propext, Quot.sound]
```

State: every theorem above is **PROVED (choice-free)**: `inOrb_of` [propext], `nf_counts` and
`nfF_unsat` no axioms, all others [propext, Quot.sound]. All are reductions or
implications. **No CNF is refuted.**

### Build commands and resources

Each command ran alone under `scratch/lead_bounded_long_20261011.py` with
CONWAY_LONG_SECONDS=1200 and CONWAY_LONG_RSS_GIB=4 (physical footprint).

| target | wall (first build) | peak footprint |
|---|---|---|
| `lake build Conway.Z2KTypeNF` | 4 s | (small) |
| `lake build Conway.Z2KTypeNFR1` … `R7` | 63, 41, 63, 59, 101, 88, 99 s | 2441, 2259, 2381, 2334, 2232, 2422, 2308 MiB |
| `lake build Conway.Z2KTypeNFData` | 4 s | (small) |
| `lake build z2ktnf` | 6 s | (small) |

Per-declaration kernel times. `lake env lean -Dprofiler=true` ran on each data module, one at a
time, after the builds, so these are second runs; R3 and R4 ran slower than their builds:

```
r01: check1_ok, check2_0..check2_3: 10.9s 17.6s 17.2s 15.7s 11.3s 
r02: check1_ok, check2_0..check2_2: 9.83s 11.2s 11s 11.5s 
r03: check1_ok, check2_0..check2_3: 11.3s 34.4s 47.6s 14.4s 17.2s 
r04: check1_ok, check2_0..check2_3: 20.8s 16s 17.2s 19.4s 31.8s 
r05: check1_ok, check2_0..check2_3: 15.1s 14.9s 15.4s 12.8s 14.9s 
r06: check1_ok, check2_0..check2_5: 10.9s 12.3s 11.4s 10.8s 10.9s 10.8s 11.7s 
r07: check1_ok, check2_0..check2_4: 9.38s 11.5s 10.8s 10.8s 11.6s 12.5s
```

No `maxRecDepth` or `maxHeartbeats` option was added.

## Export (Step 4)

`lake exe z2ktnf ~/conway_scratch/z2_ktype_nf_20261029` wrote 290 units files:
`KN_r{rr}_s{ii}_units.cnf` (level-1 case ii, pairs (y1, s1)) and
`KN_r{rr}_s{ii}_t{jj}_units.cnf` (level-2 child jj, pairs (y1, s1), (y2, s2)), plus
`export_stdout.txt` (file, clause count, fixed pairs). Each units file is the corresponding
`Z2K2_r0r_units.cnf` of the v2 export followed by 2 or 4 unit clauses (checked with `cmp` for
r01 and r06). The case CNF is `p cnf 963144 C` + `Z2K_base.cnf` + `cut_tail_v2.cnf` + units
file, C = 1897812 + 12642 + (lines of the units file) (`cnfZ2KN_parts`, by `rfl`).

- Manifest: `~/conway_scratch/z2_ktype_nf_20261029/MANIFEST.tsv`, header plus 290 rows,
  built by streaming sha256 with no full file written. All 290 hashes are distinct.
  sha256 of MANIFEST.tsv: `4dc30651cb54b4bd8e3019aa858ea6fcca455fc75e3d3c2c855fe23498c0e23f`;
  of export_stdout.txt: `0e3ca090067de7be221da936493d306dec8757a69f0d2892edb717e09af9d7f7`.
- Self-check (SELFCHECK.txt): `self-check full/Z2K2_r01.cnf header p cnf 963144 1910658
  composed 0b656b7ca33ff325f26fbb4b2fe418db31ecb57bfac8718f330fb4e8c8c426af manifest
  0b656b7ca33ff325f26fbb4b2fe418db31ecb57bfac8718f330fb4e8c8c426af MATCH`.
- First rows:
  ```
  KN_r01_s00_t00_units.cnf	p cnf 963144 1910662	ae9bbd41089799f85d0a5271bf92f8dad7896c60383ac8197e8560cbc80f130a
  KN_r01_s00_t01_units.cnf	p cnf 963144 1910662	6eba468807974cbbd7e4d11adecd1bc542b6eadc38805c449198c050d8f6c441
  KN_r01_s00_t02_units.cnf	p cnf 963144 1910662	cbd1feef9808ece092b363bf58685ce55af52da02553ebb14543f5b748a4deee
  ```
  (Lexicographic order puts `_t00` before the level-1 file `_units`.)

## Limits

- Per-case hardness is unknown. Each case is one representative of a class of plain cubes,
  so it is no easier than those cubes. The only evidence is the plain r01 triage (prompt 29
  §8, EXPLORED, no DRAT, omarchy `~/conway_kit/z2_ktcube_r01_l2_20261029`): below the forced
  cube `[pv cy0 1]`, a split on yc = 2 (Python `tree2 [] cy0 2`, not the Lean `ktTree2`)
  left 38 of 40 cubes open at 60 s.
- Whether to triage the 30 level-1 or 260 level-2 cases, and with which caps, is Antonio's
  decision; it runs on omarchy. The parts (base and cut tail) are already there from note 32.
- The choice of y1, y2 minimizes the class count only. A tie is broken by the lowest orbit
  index, and nothing is tuned for solver behaviour.
- `Conway.lean` (imports) and `lakefile.toml` (`z2ktnf` exe) carry this task's additions next
  to the uncommitted prompt-28 edits. They are not committed, because committing them would
  also commit the prompt-28 lines. The root target `Conway` was not built.

## Status

| item | state |
|---|---|
| Normal-form lemmas `ktype_pull`, `levelK`, `cnfZ2KN_sound`, `noType_of_nf` | PROVED (choice-free) |
| Tables and kernel checks for r = 1..7 (`check1_ok`, `check2_i`, `check2_ok`), `nf_counts` | PROVED (choice-free) |
| Bridge `noInvolution_of_ktype_nf_mixed` | PROVED (choice-free), implication |
| 30 level-1 and 260 level-2 case CNFs | PENDING (no solver run) |
| G_r sizes, class counts, choice of y1/y2 (Python) | EXPLORED (data; the kernel re-checks the tables, not minimality) |
| hZ2 | PENDING |
