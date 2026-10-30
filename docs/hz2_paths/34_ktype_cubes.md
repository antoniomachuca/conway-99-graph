# Path 34. v1→v2 lift and cube trees for K-types r01–r07

Date: 2026-10-29. Branch `feat/hz2-cube-and-conquer`. One agent, prompt 28.
No solver was run for this construction. hZ2 stays **PENDING**.

## Short answer

`Conway/Z2KTypeMix.lean` shows that a model of the v2 K-type CNF is a model of the v1 CNF, so a refutation of either one refutes v2. `Conway/Z2KTypeCubes.lean` splits every `cnfZ2K2 r` on the partner orbit of `ya = cy0` (42 cubes) and then on `yb` (1602 cubes). The level-1 units for r = 1..7 are exported. Nothing here refutes a CNF.

## Statements

All nine theorems below are implications. Each `#print axioms` line is copied from the build.

```
theorem unsat_v2_of_v1 (r : Nat) :
    ¬ Satisfiable (cnfZ2K r).2 → ¬ Satisfiable (cnfZ2K2 r).2
```

```
'Matrix99.Z2Block.KTypeMix.unsat_v2_of_v1' depends on axioms: [propext, Quot.sound]
```

PROVED (choice-free).

```
theorem noInvolution_of_ktype_mixed
    (hK : ∀ r : Fin 29, r.val ≠ 0 →
      ¬ Satisfiable (cnfZ2K r.val).2 ∨ ¬ Satisfiable (cnfZ2K2 r.val).2)
    (hE : ∀ c ∈ remainingSubcases10, ¬ Satisfiable (cnfKE tailKE c).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)
```

```
'Matrix99.Z2Block.KTypeMix.noInvolution_of_ktype_mixed' depends on axioms: [propext, Quot.sound]
```

PROVED (choice-free), as an implication.

```
theorem noInvolution_of_ktype_mixed_cubes
    (hK : ∀ r : Fin 29, r.val ≠ 0 →
      ¬ Satisfiable (cnfZ2K r.val).2 ∨ ¬ Satisfiable (cnfZ2K2 r.val).2)
    (hE : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable ((cnfKE tailKE c).2 ++ units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)
```

```
'Matrix99.Z2Block.KTypeMix.noInvolution_of_ktype_mixed_cubes' depends on axioms: [propext, Quot.sound]
```

PROVED (choice-free), as an implication.

```
theorem ktTree1_wf : ktTree1.wf = true
theorem ktTree2_wf : ktTree2.wf = true
```

```
'Matrix99.Z2Block.KTypeCubes.ktTree1_wf' depends on axioms: [propext]
'Matrix99.Z2Block.KTypeCubes.ktTree2_wf' depends on axioms: [propext]
```

PROVED (choice-free). The level-2 check is one `decide +kernel`. It was not split.

```
theorem cnfZ2K2_of_cubes1 (r : Nat)
    (h : ∀ p ∈ ktTree1.cubes, ¬ Satisfiable ((cnfZ2K2 r).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2K2 r).2
theorem cnfZ2K2_of_cubes2 (r : Nat)
    (h : ∀ p ∈ ktTree2.cubes, ¬ Satisfiable ((cnfZ2K2 r).2 ++ units p)) :
    ¬ Satisfiable (cnfZ2K2 r).2
```

```
'Matrix99.Z2Block.KTypeCubes.cnfZ2K2_of_cubes1' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KTypeCubes.cnfZ2K2_of_cubes2' depends on axioms: [propext, Quot.sound]
```

PROVED (choice-free), as implications. Both are `unsat_of_cubes`.

```
theorem ktCube_parts (r : Nat) (p : List Lit) :
    (cnfZ2K2 r).2 ++ units p =
      baseNP ++ cutV2 ++ (typeTail (KType.repTab.getD r []) ++ units p)
```

```
'Matrix99.Z2Block.KTypeCubes.ktCube_parts' depends on axioms: [propext, Quot.sound]
```

PROVED (choice-free).

```
theorem noInvolution_of_ktype_cubes_mixed
    (hK : ∀ r : Fin 29, r.val ≠ 0 →
      ¬ Satisfiable (cnfZ2K r.val).2 ∨
      ¬ Satisfiable (cnfZ2K2 r.val).2 ∨
      (∀ p ∈ ktTree1.cubes, ¬ Satisfiable ((cnfZ2K2 r.val).2 ++ units p)) ∨
      (∀ p ∈ ktTree2.cubes, ¬ Satisfiable ((cnfZ2K2 r.val).2 ++ units p)))
    (hE : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable ((cnfKE tailKE c).2 ++ units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)
```

```
'Matrix99.Z2Block.KTypeCubes.noInvolution_of_ktype_cubes_mixed' depends on axioms: [propext, Quot.sound]
```

PROVED (choice-free), as an implication. hZ2 stays PENDING.

## Cubes

- `ya : Fin 84 := cy0` (value 0).
- `yb : Fin 84 := (freeReps [cy0]).headD cy0`.
- `ktTree1 = tree1 [] ya`. `#eval ktTree1.cubes.length` printed `42`.
- `ktTree2 = tree2 [] ya yb`. `#eval ktTree2.cubes.length` printed `1602`.
- Exported, level 1 only, r = 01..07: 42 cubes each, 294 cubes in all.
- Units and `export_stdout.txt`: `~/conway_scratch/z2_ktype_cubes_20261029/`.
- Manifest: `~/conway_scratch/z2_ktype_cubes_20261029/MANIFEST.tsv` (header plus 294 rows).
- Self-check. Header `p cnf 963144 1910658` plus `Z2K_base.cnf`, `cut_tail_v2.cnf` and `Z2K2_r01_units.cnf` hashes to `0b656b7ca33ff325f26fbb4b2fe418db31ecb57bfac8718f330fb4e8c8c426af`, the `full/Z2K2_r01.cnf` row of the v2 manifest.

## Limits

The trees fix no partner in advance, so there is no symmetry breaking. Many of the 42 level-1 cubes are equivalent under relabellings that fix the K-vector. A later step could reduce that. Level 2 was proved well-formed and was not exported. No `set_option maxRecDepth` was added. `Conway/Z2KTypeMix.lean` is 83 lines; the prompt expected under 80. The proof does not `decide` over a CNF.

## Status

| item | state |
| --- | --- |
| `unsat_v2_of_v1` | PROVED (choice-free) |
| `noInvolution_of_ktype_mixed` | PROVED (choice-free), implication |
| `noInvolution_of_ktype_mixed_cubes` | PROVED (choice-free), implication |
| `ktTree1_wf`, `ktTree2_wf` | PROVED (choice-free), axioms [propext] |
| `cnfZ2K2_of_cubes1`, `cnfZ2K2_of_cubes2` | PROVED (choice-free), implications |
| `ktCube_parts` | PROVED (choice-free) |
| `noInvolution_of_ktype_cubes_mixed` | PROVED (choice-free), implication |
| 294 level-1 cube CNFs, r01–r07 | PENDING |
| 1602 level-2 cubes | not exported; refutations PENDING |
| hZ2 | PENDING |

## Sample after the export

Ten level-1 cubes were started on this Mac after the export, with CaDiCaL 2.1.3 and binary DRAT on `/Volumes/Untitled` (`z2_ktcube_sample_20261029`, 1200 s wall cap, two at a time). This is not part of the bridge.

Two cubes are **PROVED at CNF scope**. Neither refutes `cnfZ2K2 1`. hZ2 stays PENDING.

- `KT_r01_c020`, sha256 `451dfa1568914b50b8b5516022621ac1093dad0fa3a0d10636c035ecf1e3f75d`. CaDiCaL `s UNSATISFIABLE`, exit 20, 0.50 s real time, search time 0.00 s, DRAT 706766 bytes. `drat-trim -i` exit 0, `s VERIFIED`.
- `KT_r01_c041` (the all-negative leaf), sha256 `c59cffedf157290e4649ee57aa2a3e4579158890fd493a866952328bea078848`. CaDiCaL `s UNSATISFIABLE`, exit 20, 0.69 s real time, search time 0.00 s. `drat-trim -i` exit 0, `s VERIFIED`, 1.206 s, core 5 clauses. The checker says the instance is unsatisfiable by unit propagation.

`KT_r01_c000` was still in search at 30 s (about 21000 conflicts) when this paragraph was written. The other seven cubes of the sample had not started. The driver's `CHECK` line looks for `^s ` and misses `s VERIFIED` when the checker prefixes a carriage return; the check file is the record.
