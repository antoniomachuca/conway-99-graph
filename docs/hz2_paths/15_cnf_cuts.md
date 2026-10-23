# 15. Cuts on the residual CNF

`Conway/Z2CnfCuts.lean` appends 3080 clauses to `cnfZ2b`. The variable count stays 963144. Every literal is a primary variable `Cnf.xl`. There are no new variables.

`deg3Clauses` (140 clauses) forbids three kind-2 edge-pairs through one matching edge. That is Theorem P′, `Z2Q0Deg3.noKDeg3`. `s1Clauses` (2940 clauses) is S1, `Z2Q0Deg3.sB_oneK`: if edge-pair `c` is kind 2 and orbit `o` lies over an edge-pair disjoint from `c`, then exactly one of the four primary edges from `rep o` to the two orbits over `c` is present. `cutClauses` is the concatenation. `cnfZ2bc n y1 s` is `cnfZ2b n y1 s` with `cutClauses` appended.

## Lean

All of the following are PROVED (choice-free). None of them is a refutation. hZ2 stays PENDING.

| Theorem | Axioms |
| --- | --- |
| `Z2Block.Cuts.k2_iff` | [propext, Quot.sound] |
| `Z2Block.Cuts.deg3_data` | [propext] |
| `Z2Block.Cuts.s1_data` | [propext, Quot.sound] |
| `Z2Block.Cuts.deg3Clauses_length` (140) | [propext, Quot.sound] |
| `Z2Block.Cuts.s1Clauses_length` (2940) | [propext, Quot.sound] |
| `Z2Block.Cuts.cut_lit_lt` | [propext, Quot.sound] |
| `Z2Block.Cuts.cut_eval` | [propext, Quot.sound] |
| `Z2Block.Cuts.cnfZ2bc_sound` | [propext, Quot.sound] |
| `Z2Block.Cuts.cutClauses_sat` | [propext, Quot.sound] |
| `Z2Block.Cuts.noInvolution_of_cnf12_cut` | [propext, Quot.sound] |
| `Z2Block.Cuts.noInvolution_of_cubes12_cut` | [propext, Quot.sound] |
| `Z2Block.Cuts.noInvolution_of_cubes_level3_cut` | [propext, Quot.sound] |

The three bridges are implications. A refutation of the twelve `cnfZ2bc` formulas, or of their 456 level-2 cubes, or of their 15,576 level-3 cubes, gives hZ2. `cutClauses` alone is satisfiable: the all-false assignment works, because every cut clause contains a negative literal.

`GrandClassification.noInvolutionOneFixed_iff_kdeg2` is the same reduction as `Z2Q0Deg3.noInvolution_iff_kdeg2`. Axioms [propext, Quot.sound].

## Export

```
lake exe z2cnfcut DIR
```

`Z2CnfCutsTxt.lean` writes `cut_tail.cnf` (the 3080 clause lines, no header) and `Z2_c{t}_s{s}_cut.cnf` for each `c` in `remainingSubcases10`. The run on 23 October 2026 wrote twelve files, each `p cnf 963144 1900896`. The corresponding `lake exe z2cnf2` files are `p cnf 963144 1897816`. The difference is 3080.

No solver was run. Every refutation is PENDING.

| File | Bytes | sha256 |
| --- | --- | --- |
| `cut_tail.cnf` | 79608 | `0313ed58cfc4fb3fc8274d60771269ab8aedac35b3a475be1a4dfc7b893f3623` |
| `Z2_c0_s2_cut.cnf` | 36467012 | `107f22c87cd35b34668dc3043b2604af57d7a99993fe322f3ce212aed62b4174` |
| `Z2_c0_s6_cut.cnf` | 36467012 | `9fba1d4cf0b04793cb5376f9d1b8a188a0d9e08ae17f84f04453fe5037e68a94` |
| `Z2_c0_s45_cut.cnf` | 36467013 | `9c0bfe1cee9e235cb1858e407b59d708c20e3ff8df0195366a3f6e2a439bf022` |
| `Z2_c0_s46_cut.cnf` | 36467013 | `5362d36d7a2015524aea2ed8323af5a1e571ca2f04d35654182ad8924b07de23` |
| `Z2_c0_s72_cut.cnf` | 36467013 | `78a5d00e93c133b8e86dbf63831469ae058927f81da55f4e1c95fe9514a2a6eb` |
| `Z2_c1_s3_cut.cnf` | 36467010 | `c4eacad9b956dfd1749e9fc275346fa3b0381a95657cc4d71528b3bdf8676541` |
| `Z2_c1_s4_cut.cnf` | 36467011 | `cfee76ed4acb1f99f8657196c4e534968e64c699017ef32e1f893b2b74fef448` |
| `Z2_c1_s24_cut.cnf` | 36467012 | `485d3a674d61e90f218aaaa5f0f362b31ff1c35453ce3f112b044e85ac0cf495` |
| `Z2_c1_s25_cut.cnf` | 36467012 | `3ab39ea400c9c7a0da62268e4d0f0b28618192ca95b5702e124f9de33c5b618a` |
| `Z2_c1_s26_cut.cnf` | 36467012 | `943d3adb4ed35d9fa0529c4ce450c6b65c92f4281cee21298ceeb2f753525f66` |
| `Z2_c1_s44_cut.cnf` | 36467012 | `477942d3cc5092f65413152244fb0e22ea83c3b72d9136c745e024f2b9523146` |
| `Z2_c1_s60_cut.cnf` | 36467012 | `b8717533fa734c3ecd47fb5916bed07de77d3561385fe6a9a9c74842dd966bdb` |

## Rebuild

`toDimacs` writes `p cnf V C`, a newline, the clauses joined by newlines, and a final newline. `cut_tail.cnf` is the cut clauses in that clause syntax, with no header. For a base file `Z2_c{t}_s{s}.cnf` with header `p cnf V C`, the cut file is

```
p cnf V (C+3080)
```

followed by the base file after its first line, followed by `cut_tail.cnf`. Rebuilding all twelve files this way reproduced the exported bytes. The sha256 values above are those exports.
