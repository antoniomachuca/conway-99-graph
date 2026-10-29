# Path 30. K-type residual CNFs with the proved cuts, and their bridge to hZ2

Date: 2026-10-29. Branch feat/hz2-cube-and-conquer. Worker B1 (cuts-ktype-lean), Track B stage 1 of
prompt 25 §5. No solver was run, on the Mac or on omarchy.

Notation as in notes 21, 22, 25 and 27. K is the kind-2 graph on the 7 matching edges
(edge-pair c ∈ K iff `K2 X c`). Theorem P′ (`Z2Q0Deg3.noKDeg3`) gives max degree ≤ 2. There are
15,796 labelled graphs of max degree ≤ 2 on 7 vertices, in 29 isomorphism types.

## Short answer

The 29 K-type CNFs `cnfZ2K r` and the bridge `noInvolution_of_ktype_cnfs` are in Lean. The
bridge is PROVED (choice-free), axioms [propext, Quot.sound], as an implication: refutations of
all 29 CNFs give hZ2. Each CNF carries the cuts of Theorem P′, S1, noBlockUnion3 and BL2 (both
directions) and fixes the kind-2 graph K to one isomorphism type. The canonical form is checked in
the kernel by 292 `decide +kernel` declarations of at most 253 leaves each. The exporter wrote all
29 files (963144 variables, 1904427 to 1904434 clauses each). No solver has been run on them: none
of the 29 is refuted, and hZ2 stays PENDING.

## 1. New cut clauses (Conway/Z2CnfCuts2.lean)

All clauses use only the primary variables `Cnf.xl y z`. Each one is satisfied by `Cuts.tau X` for
every flip84-invariant Conway residual X (`cut2_eval`). `cutAll = cutClauses ++ cutTail2`, where
`cutClauses` holds the 3080 clauses of Conway/Z2CnfCuts.lean (Theorem P′ and S1).

| Block | Clauses | Source theorem | Clause form |
|---|---|---|---|
| `bu3Clauses` | 70 | `Z2BlockUnion.noBlockUnion3` | for an edge i and T = {m0 i, s2, s3} (m0 i the smallest edge ≠ i, m0 i < s2 < s3, all ≠ i), the clause `crossLits i T`: some X-edge leaves the union of the blocks of T at i |
| `bl2fClauses` | 3360 | `Z2BlockUnion.block_of_K2` (BL2) | K2 at c = {i, s} forces {s} to be block-closed at i: `[-ka c, -kb c, -xl y z]` for each crossing pair (y, z) of {s} at i |
| `bl2rClauses` | 84 | `Z2BlockLaw.bl2` (BL2 converse) | {s} block-closed at i forces both kind-2 literals: `ka c :: crossLits i {s}` and `kb c :: crossLits i {s}` |

`noFullL` and `noAllPairs` are not encoded. They need auxiliary counter variables and constrain only
the K = ∅ type; the coordinator approved deferring them until after the bridge.

## 2. K-type split and canonical form (Conway/Z2KTypeDefs.lean, Conway/Z2KTypeChunks/, Conway/Z2KType.lean)

### 2.1 What is split

For a residual X, `kvec X` is the 21-bit vector of `K2 X c`. It is *not* assumed that X is in
partner normal form: the base CNF `baseNP` is `Cnf.cnfZ2 n` without its two partner units (it is
satisfied by every residual, `baseNP_eval`, via `Z2Block.partner`).

`cnfZ2K r = baseNP ++ cutAll ++ kUnits repTab[r]`, r = 0..28, where `kUnits g` holds, for each
c, the units `[ka c]`, `[kb c]` if bit c of g is set (both primary edges, `Cuts.k2_iff`), and the
binary clause `[-ka c, -kb c]` otherwise (`Cuts.clause_of_notK2`). So `cnfZ2K r` fixes K exactly
to the representative graph repTab[r].

### 2.2 Canonical form (option A', kernel-checked witness tables)

Relabelling by a transposition t = (e1 t, e2 t) of matching edges (`piT t = pperm (etr …)`)
keeps a flip84-invariant Conway residual (`Z2Cases.relabel`) and acts on K-vectors by the
permutation table `tcTab` (`K2_tr`, `kvec_pull`; the data facts `tc_data*`, `rho_invol*` are
`decide +kernel`). `relabel_seq` iterates this over a list of transpositions.

Completeness: the walk `walkG` runs over the 21-bit tree, pruned so that no edge gets K-degree 3
(`tmaxR`, the 140 triples, checked against `inB` by `tmax_data`). `kvec_step` shows from
`noKDeg3` that the K-vector of every residual passes every pruning step, so it is a leaf
(`walkG_mem`, `kvec_mem`). The leaves are the 15,796 graphs of max degree ≤ 2 (generator
self-test against a 2^21 brute force, EXPLORED as a cross-check only; the Lean argument does not
depend on the count).

Witnesses: for each leaf in walk order, an entry `r :: ts` with `applyTs ts g = repTab[r]`.
Python writes the entries (scripts/z2_ktype/gen_witness_table.py, from BFS over the 29 orbits),
and the kernel checks them: `allW (walkG List.reverse 10 rp) tab = true` by `decide +kernel`, one
declaration per 11-bit prefix rp (292 declarations in 22 files, at most 253 leaves each). The
prefix list `prefixesR` is itself checked to be the full depth-11 walk (`top_ok`). No witness or
leaf list is trusted without the kernel check.

Calibration history (Mac, 4 GiB wrapper, `lake env lean`):

| Run (stem) | Walk form | Leaves per declaration | rc | Time | Peak |
|---|---|---|---|---|---|
| c00_01 | state-threading `goT` (table consumed along the walk) | 1858 | memory_limit | killed at 24.8 s | 4.37 GB |
| c03_01 | same | 538 | memory_limit | killed at 26.5 s | 4.35 GB |
| diag D1-D4 | literal check and 3/13/33-leaf sub-walks | ≤ 33 | 0 | 2-4 s | not sampled |
| c03b_01 | stateless `walkG` + `allW` zip, one declaration | 538 | 0 | 32.8 s | 4.05 GB |
| c00_02 | stateless, one declaration per 11-bit prefix (16 declarations) | ≤ 253 | 0 | 44.8 s | 2.32 GB |

Diagnosis of the first two failures: in `match goT n (pre++[false]) ws with some ws' => …` the
kernel substitutes the left subtree's result by name and reduces it again, so the work grows with
the depth. The stateless walk removes this. The remaining cost is about 4.7 MB of kernel memory per
leaf and is held per declaration, hence the depth-11 split. The short runs of the diagnostics were
too brief for the wrapper to sample; readings of 8-69 MB from such runs are sampling misses, not
measurements.


## 3. The CNF family and the exporter

`lake exe z2cnfktype DIR` (Z2CnfKTypeTxt.lean, `[[lean_exe]] z2cnfktype` in lakefile.toml) writes
into DIR = `~/conway_scratch/z2_ktype_20261029` (run 2026-10-29, stem export_01: rc 0, 17.7 s, peak
1.00 GB; stdout kept in DIR/export_stdout.txt):

- `Z2K_base.cnf`: `baseNP`, 1897812 clauses (the 1897814 of `Cnf.cnfZ2 n` minus the two partner
  units), no header;
- `cut_tail.cnf`: `cutAll`, 6594 clauses (3080 + 70 + 3360 + 84), no header;
- `Z2K_rNN_units.cnf`: `kUnits repTab[NN]`, no header;
- `Z2K_rNN.cnf`: `toDimacs` of `cnfZ2K NN`, i.e. the header line followed by base, tail and units,
  so it can be rebuilt as `header + Z2K_base.cnf + cut_tail.cnf + Z2K_rNN_units.cnf`.

All 29 full files have `p cnf 963144 C`. The units file of a type with e edges has 21 + e lines
(two units per set bit, one binary clause per clear bit). Bit c is edge-pair c of the 21 pairs of
matching edges, in the order of `Z2Quotient.lo`/`hi`.

| r | edges | K (set bits c) | clauses C | unit lines |
|---|---|---|---|---|
| 00 | 0 | `[]` | 1904427 | 21 |
| 01 | 1 | `[0]` | 1904428 | 22 |
| 02 | 2 | `[0, 6]` | 1904429 | 23 |
| 03 | 2 | `[0, 11]` | 1904429 | 23 |
| 04 | 3 | `[0, 1, 6]` | 1904430 | 24 |
| 05 | 3 | `[0, 6, 11]` | 1904430 | 24 |
| 06 | 3 | `[0, 6, 15]` | 1904430 | 24 |
| 07 | 3 | `[0, 11, 18]` | 1904430 | 24 |
| 08 | 4 | `[0, 1, 6, 15]` | 1904431 | 25 |
| 09 | 4 | `[0, 2, 6, 11]` | 1904431 | 25 |
| 10 | 4 | `[0, 6, 11, 15]` | 1904431 | 25 |
| 11 | 4 | `[0, 6, 11, 18]` | 1904431 | 25 |
| 12 | 4 | `[0, 6, 15, 18]` | 1904431 | 25 |
| 13 | 4 | `[0, 6, 15, 20]` | 1904431 | 25 |
| 14 | 5 | `[0, 1, 6, 15, 18]` | 1904432 | 26 |
| 15 | 5 | `[0, 1, 6, 15, 20]` | 1904432 | 26 |
| 16 | 5 | `[0, 2, 6, 11, 18]` | 1904432 | 26 |
| 17 | 5 | `[0, 3, 6, 11, 15]` | 1904432 | 26 |
| 18 | 5 | `[0, 6, 11, 15, 18]` | 1904432 | 26 |
| 19 | 5 | `[0, 6, 11, 15, 20]` | 1904432 | 26 |
| 20 | 5 | `[0, 6, 11, 18, 20]` | 1904432 | 26 |
| 21 | 6 | `[0, 1, 6, 15, 16, 18]` | 1904433 | 27 |
| 22 | 6 | `[0, 1, 6, 15, 18, 20]` | 1904433 | 27 |
| 23 | 6 | `[0, 2, 6, 11, 18, 20]` | 1904433 | 27 |
| 24 | 6 | `[0, 3, 6, 11, 15, 20]` | 1904433 | 27 |
| 25 | 6 | `[0, 4, 6, 11, 15, 18]` | 1904433 | 27 |
| 26 | 6 | `[0, 6, 11, 15, 18, 20]` | 1904433 | 27 |
| 27 | 7 | `[0, 2, 6, 11, 18, 19, 20]` | 1904434 | 28 |
| 28 | 7 | `[0, 5, 6, 11, 15, 18, 20]` | 1904434 | 28 |

The byte identity of each full file with base + tail + units, the headers, the K-units (checked
against an independent Python mirror of `xvar`, `rep` and `flip84`) and the sha256 of all 60 files
are in the helper manifest `scripts/z2_ktype/logs/cnf_manifest.md`:

Checker `scripts/z2_ktype/check_ktype_cnfs.py` (helper H5, 2026-10-29, all wrapper calls rc 0, ending
`ALL CHECKS PASSED`; report `scripts/z2_ktype/logs/H5_cnf_check_report.md`). "Clause Lines" of a
full file excludes the header. Spot checks by the B1 worker and the coordinator: the sha256 of
`Z2K_r28.cnf` and of `cut_tail.cnf` recomputed and equal to the table.

| File | p cnf Header | Clause Lines | Bytes | SHA-256 | K Edge List |
| --- | --- | ---: | ---: | --- | --- |
| `Z2K_r00.cnf` | `p cnf 963144 1904427` | 1904427 | 36611116 | `b479813be5d1121db4b42e5312305bdfb67a1b9da453281f278b12b8b8154b01` | `[]` |
| `Z2K_r01.cnf` | `p cnf 963144 1904428` | 1904428 | 36611116 | `c7fbe64dd078f4e1b95940523aab0050d525dabd89ccee8b03412be3410f5723` | `[0]` |
| `Z2K_r02.cnf` | `p cnf 963144 1904429` | 1904429 | 36611116 | `97b74cde3055b871ca072b6a589e1fb94322b93815c0e4f9a89fd3f43862a791` | `[0, 6]` |
| `Z2K_r03.cnf` | `p cnf 963144 1904429` | 1904429 | 36611116 | `23234f582ded83f6d6353ac7ec3e79640f409147c4546c93c1ecec43014e424c` | `[0, 11]` |
| `Z2K_r04.cnf` | `p cnf 963144 1904430` | 1904430 | 36611116 | `7123439239013186b2550a9399b9f296121cfaca706316f5526e3e186ab6dcb5` | `[0, 1, 6]` |
| `Z2K_r05.cnf` | `p cnf 963144 1904430` | 1904430 | 36611116 | `0560e5f037406ef6a72b183780ea451539c72afbff71120a80152b7ce28f22fb` | `[0, 6, 11]` |
| `Z2K_r06.cnf` | `p cnf 963144 1904430` | 1904430 | 36611116 | `396ebcdb2295e034afa89a6cb394085b4f92af3128a98cc3dd018993ad3d5a31` | `[0, 6, 15]` |
| `Z2K_r07.cnf` | `p cnf 963144 1904430` | 1904430 | 36611116 | `5a0cd75d036435558ea6ba9fff7a893aa1a8bdbf01bf7e9d9cbdd629ac72b365` | `[0, 11, 18]` |
| `Z2K_r08.cnf` | `p cnf 963144 1904431` | 1904431 | 36611116 | `a5e4bf672c2c5602e933e24ee0bc8d76f0a6872ead9ac9ca1bb92dbecb1fbe35` | `[0, 1, 6, 15]` |
| `Z2K_r09.cnf` | `p cnf 963144 1904431` | 1904431 | 36611116 | `b02dcfcd4816d32247a9587dbaa15a83e467d5e88d4d22de2c6161049be6c3ff` | `[0, 2, 6, 11]` |
| `Z2K_r10.cnf` | `p cnf 963144 1904431` | 1904431 | 36611116 | `24262d5493469b7d5e2f70d2d63c4cc0e1f567bf38bd503b245db6924e4cd895` | `[0, 6, 11, 15]` |
| `Z2K_r11.cnf` | `p cnf 963144 1904431` | 1904431 | 36611116 | `0e9217184cfe2c90098572284f00e86ba2a7995e740dd0de39942cef39ec3158` | `[0, 6, 11, 18]` |
| `Z2K_r12.cnf` | `p cnf 963144 1904431` | 1904431 | 36611116 | `0371b743692f6aec58425c76d951972c6a51cda33855b53c95cad767eb9e54be` | `[0, 6, 15, 18]` |
| `Z2K_r13.cnf` | `p cnf 963144 1904431` | 1904431 | 36611116 | `759c1401f740f929f8f57521d77dac66495a26d48f393754b72cbdb4137a1e4f` | `[0, 6, 15, 20]` |
| `Z2K_r14.cnf` | `p cnf 963144 1904432` | 1904432 | 36611116 | `0abfda66c1b78468d2e18684b951e87d939525497511c6a716c597cf8e522965` | `[0, 1, 6, 15, 18]` |
| `Z2K_r15.cnf` | `p cnf 963144 1904432` | 1904432 | 36611116 | `aad35c7465764c919ab27a534ee2b8ca603cc813ddf02600ccf13d44a8470b0c` | `[0, 1, 6, 15, 20]` |
| `Z2K_r16.cnf` | `p cnf 963144 1904432` | 1904432 | 36611116 | `552dba551ea0296790b04b363404fe0e70ca7c45c4275deddbb9334b8ed38b26` | `[0, 2, 6, 11, 18]` |
| `Z2K_r17.cnf` | `p cnf 963144 1904432` | 1904432 | 36611116 | `74fb564163f457546ece1c72bfde165f6dbf6ed79d27beb1f69cd06bf6644e24` | `[0, 3, 6, 11, 15]` |
| `Z2K_r18.cnf` | `p cnf 963144 1904432` | 1904432 | 36611116 | `e6d0edc4d1f734db1797a48037151a140496b6a29963f363f16df7cf7140f26b` | `[0, 6, 11, 15, 18]` |
| `Z2K_r19.cnf` | `p cnf 963144 1904432` | 1904432 | 36611116 | `38cde79142222f7d98bbf92f4454e0f289f62328174f7623acaa86e05cf8834e` | `[0, 6, 11, 15, 20]` |
| `Z2K_r20.cnf` | `p cnf 963144 1904432` | 1904432 | 36611116 | `8a088a05fd2584f3c3c19639adac439cdcc271aaf971a2f82491adef05ec2640` | `[0, 6, 11, 18, 20]` |
| `Z2K_r21.cnf` | `p cnf 963144 1904433` | 1904433 | 36611116 | `35cc7e67d59acbff2efba798fa8969fc7c5c82eb805d13b2fc23c6d253879e4b` | `[0, 1, 6, 15, 16, 18]` |
| `Z2K_r22.cnf` | `p cnf 963144 1904433` | 1904433 | 36611116 | `954bd93b68cf30e06c46dbe8fd0a39dc7fd367ddd71ea2e1dad9624b20f063f0` | `[0, 1, 6, 15, 18, 20]` |
| `Z2K_r23.cnf` | `p cnf 963144 1904433` | 1904433 | 36611116 | `655f3064a8ca94aac8237ea7073e5fbc3c522b02ec2c76153d014d3e2e962d93` | `[0, 2, 6, 11, 18, 20]` |
| `Z2K_r24.cnf` | `p cnf 963144 1904433` | 1904433 | 36611116 | `ecade05ab295d77b5d8cb0db1d218701b1cf6f3776f06d6347604e74839dfab3` | `[0, 3, 6, 11, 15, 20]` |
| `Z2K_r25.cnf` | `p cnf 963144 1904433` | 1904433 | 36611116 | `8c75d0e95ed8a5469b069fa84bf0a9feaddcc7cbd2f47906747e0b88489f5530` | `[0, 4, 6, 11, 15, 18]` |
| `Z2K_r26.cnf` | `p cnf 963144 1904433` | 1904433 | 36611116 | `163ba124a42a2a2fec5b56b537f3736502cdac8257acb7ad1135e44155f1c0d6` | `[0, 6, 11, 15, 18, 20]` |
| `Z2K_r27.cnf` | `p cnf 963144 1904434` | 1904434 | 36611116 | `75eedaca058612f961f235e87ea197a33f496e938c29a9bed806aab5a1bb51a6` | `[0, 2, 6, 11, 18, 19, 20]` |
| `Z2K_r28.cnf` | `p cnf 963144 1904434` | 1904434 | 36611116 | `536b9278454929c4c48546f321ceed28b27aa735b1a95709095add77ff2ee0e5` | `[0, 5, 6, 11, 15, 18, 20]` |
| `Z2K_base.cnf` | `-` | 1897812 | 36387362 | `d7650c89f663bac059b44380380743ea929077099f4e661094515240a00fe013` | `-` |
| `cut_tail.cnf` | `-` | 6594 | 223454 | `42b95496b6f6cbb1bdefd129ba0dcb2854bf3b559e37ee76d4cebddd9fa0d4fe` | `-` |
| `Z2K_r00_units.cnf` | `-` | 21 | 279 | `a74fbb3a271b45a1bebc4dbeb2a8d61394ae5d7166b92ecebf61d7ddb55f7dbd` | `-` |
| `Z2K_r01_units.cnf` | `-` | 22 | 279 | `8c2e577c891d32bf32e4ebe6a430c8a8bd73ca8546fcae36e3a49bfa6c24f8ac` | `-` |
| `Z2K_r02_units.cnf` | `-` | 23 | 279 | `404213ef15ff3658e98edbe35d8e27e6e4116ede13499ff23c06d0feb474b139` | `-` |
| `Z2K_r03_units.cnf` | `-` | 23 | 279 | `78edf324fc8806d5147dba5ba0c7572e896c66f4858aa9f01e0b443726b5d951` | `-` |
| `Z2K_r04_units.cnf` | `-` | 24 | 279 | `2ce6227b32d9989d5f1145a18dd1694998861706a62f4bd0252ac940b417f44a` | `-` |
| `Z2K_r05_units.cnf` | `-` | 24 | 279 | `113a5c1cde671523438f1647259daa2b4ae21fcadc119f3bf4beacca92bb8f5a` | `-` |
| `Z2K_r06_units.cnf` | `-` | 24 | 279 | `db8a0e297ae1c8d6505e57f2a67d7fd49ae9828bb2da91f9bd5bb9b0975b9130` | `-` |
| `Z2K_r07_units.cnf` | `-` | 24 | 279 | `2992ba44f4902d905cd0ce34b26bca340f4087c9119c8dc41bdeec7cbc6c6b63` | `-` |
| `Z2K_r08_units.cnf` | `-` | 25 | 279 | `084518191ada35d64034afe4b55f72d5c922546bea10c7c9fb44f9eac8a463ed` | `-` |
| `Z2K_r09_units.cnf` | `-` | 25 | 279 | `54f85d24ca6cd050e7bebdc3acff743769b67d6c956f031080f0ddb2926a3078` | `-` |
| `Z2K_r10_units.cnf` | `-` | 25 | 279 | `6ead1072ece213848e305a66a2965f64f529a863a173fa22fb69133308cccf92` | `-` |
| `Z2K_r11_units.cnf` | `-` | 25 | 279 | `1ab6d768f8f802d974257fe7e04dfb8a7487f9f35c0304fec82fd74055f4b78a` | `-` |
| `Z2K_r12_units.cnf` | `-` | 25 | 279 | `e49d6e5522d706a9b5f94d8ea611530a1d92f2931f301518d939cc3182de7cd7` | `-` |
| `Z2K_r13_units.cnf` | `-` | 25 | 279 | `f9af256adff9e853e2a9bd1ac42dcc965cf47833076e1c71f2e67a0b1022e583` | `-` |
| `Z2K_r14_units.cnf` | `-` | 26 | 279 | `f0229512f4613a44637c5b9cb5d242cae4176c44ae4b57b69fcf9e8869da8966` | `-` |
| `Z2K_r15_units.cnf` | `-` | 26 | 279 | `0ea4b396a714f7c3abcef192e3de9b1140511169cd78d20c77327f714c731285` | `-` |
| `Z2K_r16_units.cnf` | `-` | 26 | 279 | `ac4972f3d57114b4a7eb8c415bb72ae2727dbd87b7d7bfe662a81bdf83783ee2` | `-` |
| `Z2K_r17_units.cnf` | `-` | 26 | 279 | `372a54438f8ff42e5908af9aead5b8f2c2785f134cf025eef41dc9f5c23c7ceb` | `-` |
| `Z2K_r18_units.cnf` | `-` | 26 | 279 | `7f228f5f71eee61c22aa3652dd7ccc9e3b704632e3c6271ef49b2341de72acfa` | `-` |
| `Z2K_r19_units.cnf` | `-` | 26 | 279 | `e179ee553336e33aa6b804dabfe24852abaf36bf59bdfab6d7d4c7dfa3cd7369` | `-` |
| `Z2K_r20_units.cnf` | `-` | 26 | 279 | `d021302fbe77485564cde48e2cd281e552ba4b7bebf6889e742afaaf23929619` | `-` |
| `Z2K_r21_units.cnf` | `-` | 27 | 279 | `c2a4e17e893da3c700a0508666d1d6f9dbe5d0af1dbbc11b84e45a2b74c807b5` | `-` |
| `Z2K_r22_units.cnf` | `-` | 27 | 279 | `d8b51a605a0f3bf5cfdaeb3e6c62323785a795b4059204bdabff392bb018078a` | `-` |
| `Z2K_r23_units.cnf` | `-` | 27 | 279 | `71fa391e646718c2f5036f054949c33616f46cc0205383d0503030ca8d8d0739` | `-` |
| `Z2K_r24_units.cnf` | `-` | 27 | 279 | `fae7ee012433fcca72c1c98dd5494479d9032a5807490a77fbd97b0cd1df10e2` | `-` |
| `Z2K_r25_units.cnf` | `-` | 27 | 279 | `cf42f2a1f4ccd302498c58ac8ec9b64314ad6b58c9376725c599bfba15ab99fd` | `-` |
| `Z2K_r26_units.cnf` | `-` | 27 | 279 | `efcc96a5c56d14add22196cbbd5fd73cd41f5f67fc459605cc09acfc3d922160` | `-` |
| `Z2K_r27_units.cnf` | `-` | 28 | 279 | `d4618f9146920948833c4dd104b98ad2f0f3d149bee2a3d9aaceb1753c6c8a79` | `-` |
| `Z2K_r28_units.cnf` | `-` | 28 | 279 | `f7232d14a4431069a8b676a9edbed2225d73f2fb557a1fed4ef60f546c4c1bd4` | `-` |

## 4. Bridge theorem (verbatim)

```lean
theorem noInvolution_of_ktype_cnfs (h : ∀ r : Fin 29, ¬ Satisfiable (cnfZ2K r.val).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  rw [noInvolution_iff_noFlipResidual]
  rintro ⟨X, hX, hinv⟩
  have hC : FlipConway X := ⟨hX, hinv⟩
  obtain ⟨r, hr, ts, hts, e⟩ := kvec_good hC
  obtain ⟨Y, hY, eY⟩ := relabel_seq ts X hC hts
  exact h ⟨r, hr⟩ (cnfZ2K_sound hY (eY.trans e))
```

(Conway/Z2KType.lean, namespace `Matrix99.Z2Block.KType`.)

Hypotheses of the bridge: exactly one, `h`, the unsatisfiability of the 29 Lean-defined CNFs
`cnfZ2K 0` .. `cnfZ2K 28`. Nothing else is assumed: no `axiom`, no `sorry`, no `native_decide`.
The only non-default setting is `set_option maxRecDepth 8192 in` on `chunks_all`: the 292-fold
conjunction of the chunk theorems exceeded the default elaborator recursion depth (build
ktype_build_01, rc 1). It is an elaboration option and adds nothing to the axiom set.

The conclusion is the body of `GrandClassification.NoInvolutionOneFixed` (Conway/GrandClassification.lean
line 150), written out character for character, because GrandClassification imports far more than
this module needs. A bridge from the exported files to the theorem goes through the exporter: a
refutation of `Z2K_rNN.cnf` refutes `cnfZ2K NN` because the file is `toDimacs` of that CNF, as for
the earlier cnfZ2 routes.

## 5. Axioms (raw `lake env lean` output)

Reproduced by helper H6 (2026-10-29): `scripts/z2_ktype/AxiomsKType.lean` imports Conway.Z2KType and
prints the axioms of all 355 theorems of Conway/Z2CnfCuts2.lean (20), Conway/Z2KTypeDefs.lean (36),
Conway/Z2KTypeChunks/C00..C21 (292) and Conway/Z2KType.lean (7). One `lake env lean` run, stem
scratch/b1_ktype/h5_axioms_01: rc 0. Tally: 8 with no axioms, 302 [propext], 45 [propext, Quot.sound];
no `Classical.choice`, no `sorryAx`. Raw lines (`scripts/z2_ktype/logs/axioms_raw.txt`, sha256
`cc3c6d4d1199185c1028004e129786feba1fbfac164fdf7db8824318047a2ec9`):

```
'Matrix99.Z2Block.Cuts2.crossPairs_mem' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.crossPairs_spec' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.crossB_of' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.crossB_props' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.closed_of_false' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.cross_true' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.m0_ne' depends on axioms: [propext]
'Matrix99.Z2Block.Cuts2.bu3Clauses_length' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.bu3_props' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.ne7' does not depend on any axioms
'Matrix99.Z2Block.Cuts2.bu3_one' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.isPairs_ne' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.bl2rClauses_length' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.bl2f_one' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.bl2r_one' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.cut2_eval' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.cutAll_eval' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.crossLits_lt' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.cut2_lit_lt' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.Cuts2.cutAll_lit_lt' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.f21_val' depends on axioms: [propext]
'Matrix99.Z2Block.KType.f21_val_of_lt' depends on axioms: [propext]
'Matrix99.Z2Block.KType.nth_tabB' does not depend on any axioms
'Matrix99.Z2Block.KType.length_tabB' does not depend on any axioms
'Matrix99.Z2Block.KType.tabB_snoc' does not depend on any axioms
'Matrix99.Z2Block.KType.tabB_add' does not depend on any axioms
'Matrix99.Z2Block.KType.map_tabN' does not depend on any axioms
'Matrix99.Z2Block.KType.beqL_sound' depends on axioms: [propext]
'Matrix99.Z2Block.KType.piT_inj' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.piT_surj' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.piT_tw' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.tc_data0' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.rho_invol0' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.tc_data1' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.rho_invol1' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.tc_data2' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.rho_invol2' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.tc_data' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.rho_invol' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.tcTab_rows' depends on axioms: [propext]
'Matrix99.Z2Block.KType.K2_tr' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.nth_kvec' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.kvec_pull' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.relabel_seq' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.tmax_data' depends on axioms: [propext]
'Matrix99.Z2Block.KType.length_rtab' does not depend on any axioms
'Matrix99.Z2Block.KType.nth_rtab' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.reverse_rtab' depends on axioms: [propext]
'Matrix99.Z2Block.KType.kvec_step' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.leafOk_sound' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.walkG_succ' depends on axioms: [propext]
'Matrix99.Z2Block.KType.walkG_mem' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.allW_sound' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.beqLL_sound' depends on axioms: [propext]
'Matrix99.Z2Block.KType.top_ok' depends on axioms: [propext]
'Matrix99.Z2Block.KType.kvec_mem' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.chunkS000' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS001' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS002' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS003' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS004' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS005' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS006' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS007' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS008' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS009' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS010' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS011' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS012' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS013' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS014' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS015' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS016' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS017' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS018' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS019' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS020' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS021' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS022' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS023' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS024' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS025' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS026' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS027' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS028' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS029' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS030' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS031' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS032' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS033' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS034' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS035' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS036' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS037' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS038' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS039' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS040' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS041' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS042' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS043' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS044' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS045' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS046' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS047' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS048' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS049' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS050' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS051' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS052' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS053' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS054' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS055' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS056' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS057' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS058' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS059' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS060' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS061' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS062' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS063' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS064' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS065' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS066' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS067' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS068' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS069' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS070' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS071' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS072' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS073' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS074' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS075' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS076' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS077' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS078' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS079' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS080' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS081' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS082' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS083' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS084' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS085' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS086' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS087' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS088' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS089' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS090' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS091' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS092' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS093' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS094' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS095' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS096' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS097' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS098' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS099' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS100' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS101' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS102' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS103' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS104' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS105' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS106' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS107' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS108' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS109' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS110' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS111' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS112' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS113' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS114' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS115' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS116' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS117' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS118' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS119' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS120' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS121' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS122' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS123' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS124' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS125' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS126' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS127' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS128' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS129' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS130' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS131' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS132' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS133' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS134' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS135' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS136' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS137' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS138' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS139' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS140' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS141' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS142' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS143' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS144' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS145' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS146' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS147' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS148' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS149' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS150' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS151' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS152' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS153' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS154' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS155' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS156' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS157' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS158' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS159' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS160' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS161' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS162' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS163' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS164' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS165' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS166' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS167' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS168' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS169' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS170' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS171' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS172' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS173' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS174' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS175' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS176' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS177' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS178' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS179' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS180' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS181' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS182' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS183' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS184' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS185' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS186' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS187' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS188' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS189' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS190' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS191' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS192' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS193' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS194' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS195' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS196' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS197' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS198' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS199' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS200' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS201' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS202' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS203' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS204' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS205' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS206' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS207' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS208' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS209' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS210' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS211' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS212' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS213' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS214' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS215' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS216' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS217' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS218' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS219' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS220' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS221' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS222' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS223' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS224' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS225' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS226' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS227' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS228' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS229' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS230' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS231' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS232' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS233' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS234' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS235' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS236' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS237' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS238' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS239' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS240' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS241' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS242' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS243' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS244' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS245' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS246' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS247' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS248' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS249' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS250' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS251' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS252' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS253' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS254' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS255' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS256' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS257' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS258' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS259' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS260' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS261' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS262' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS263' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS264' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS265' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS266' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS267' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS268' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS269' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS270' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS271' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS272' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS273' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS274' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS275' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS276' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS277' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS278' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS279' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS280' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS281' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS282' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS283' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS284' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS285' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS286' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS287' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS288' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS289' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS290' depends on axioms: [propext]
'Matrix99.Z2Block.KType.chunkS291' depends on axioms: [propext]
'Matrix99.Z2Block.KType.baseNP_eval' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.kUnits_eval' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.cnfZ2K_sound' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.allP_mem' does not depend on any axioms
'Matrix99.Z2Block.KType.chunks_all' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.kvec_good' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2Block.KType.noInvolution_of_ktype_cnfs' depends on axioms: [propext, Quot.sound]
```

## 6. Status

| Item | State | Evidence |
|---|---|---|
| Cut clauses `cutTail2`, `cutAll_eval` (Conway/Z2CnfCuts2.lean) | PROVED (choice-free), axioms within [propext, Quot.sound] | cuts2_build_01 rc 0; §5 |
| Relabelling, pruned walk, `kvec_mem`, `top_ok` (Conway/Z2KTypeDefs.lean) | PROVED (choice-free), axioms within [propext, Quot.sound] | defs_build_04 rc 0, 22.4 s, 1.65 GB; §5 |
| 292 chunk checks `chunkS000`..`chunkS291` (Conway/Z2KTypeChunks/C00..C21) | PROVED (choice-free), axioms [propext] | chunkbuild_KK_01, all rc 0, peaks 1.09-2.34 GB; §5 |
| `kvec_good`, `cnfZ2K_sound`, bridge `noInvolution_of_ktype_cnfs` (Conway/Z2KType.lean) | PROVED (choice-free), axioms [propext, Quot.sound], as an implication | ktype_build_03 rc 0; §5 |
| Exporter `z2cnfktype` and the 29 DIMACS files | COMPILED | exe_build_01, export_01 rc 0; manifest in §3 |
| Leaf count 15796 and the 29 orbits (Python generator self-test) | EXPLORED (cross-check only; the Lean argument does not use it) | gen_witness_table.py --selftest rc 0 |
| Refutations of the 29 `cnfZ2K r` | PENDING | no solver run |
| hZ2 | PENDING | |
| `noFullL`, `noAllPairs` as clauses | PENDING (deferred, coordinator-approved) | |

## 7. Size estimate for cuts from the A3 laws (note 29 §Lean), not built

Requested by the coordinator after the bridge. These are estimates from the statements, not
measurements. Nothing below was encoded or built. Subsumption by the existing 6594 cut clauses was
not checked.

The literals: `tA X e s` is the single primary variable `X (fv (p0 e) (p0 s)) (fv (p0 e) (p1 s))`,
written o_s below; `tA X s e` is i_s. Write o and i for the out- and in-literals at the anchor e. In
`cnfZ2K r`, K is fixed by units, so κ_e and the set K_e are constants for each type. Block closure of
a set T at e is the clause `crossLits e T` (Cuts2). It is a disjunction of primary literals: by the
bl2f count, 3360 / 42 = 80 literals for a singleton T.

| Law (Lean) | k | Clause form | Clauses | Aux | Where |
|---|---|---|---|---|---|
| G1 `no_cross'` | general | ¬o(ot y) ∨ o(ot z) ∨ ¬i(ot z) ∨ ¬xl y z, for each ordered crossing pair (y, z) at e | at most 7 · 2 · 240 = 3360 (240 = 6 · 80 / 2 unordered crossing pairs per anchor; to be counted from `crossPairs`), 4 literals each | none | shared tail |
| G3 `g3_out`, `g3_in` (P1 is the case T = all six) | general | `crossLits e T` ∨ o_s ∨ ⋁_{t ∈ T, t ≠ s} ¬o_t (and the same with i), for s ∈ T ⊆ the six edges ≠ e | 7 · 2 · 6 · 2^5 = 2688, of which P1 is 84 (6 literals each); the others have up to 6 + \|crossLits\| literals | none | shared tail |
| G2 `orient_closed_on` | general | a closure implication between closure clauses; not a single clause | not estimated (it needs closure of U ∩ O_e as an aux, or a split) | needed | — |
| P0 (`p0_k0/k1/k2`, in `vtx_law`) | 14 | for each forbidden set O at e: ⋁_{s∈O} ¬o_s ∨ ⋁_{s∉O} o_s ∨ ⋁_{s∉O} ¬i_s. The cube is "O_e = O and every s ∉ O covered by i_s", i.e. z_e = 0 | per anchor: κ_e = 0: 32 odd O (26 after removing \|O\| = 5); κ_e = 1, 2: 62 forbidden O (56). At most 7 · 56 = 392 per type, ≤ 12 literals | none | per-type tail (depends on K_e) |
| P0′ `p0_src_sink`, `p0_bip` | 14 | implied at each vertex by P0 once K_e is fixed (the allowed O are K_e and all six) | 0 new | — | — |
| `lawO` | 14 | needs "Z_e closed and nonempty". Z_s = ¬o_s ∧ ¬i_s is not a literal, so either enumerate full (o, i) assignments per Z set S (about (4^6 − 3^6) / 2 ≈ 1680 blocking clauses per anchor, each with 12 + \|crossLits e S\| literals) or add aux | ≈ 7 · 1680 ≈ 12 k per type without aux; with aux: 7 · 63 closure variables plus 42 z-variables, each with a proved-sound definition | optional | per type |
| `noEvenHandshake` | 14 | applies only to the types ∅, C₄, C₆, 2C₃ (r00 = ∅). It forbids "Q ≥ 1 on all 21 bases", i.e. it requires ∃c: Q(c) = 0. Not a clause: 21 aux q_c ↔ (¬ka c ∧ ¬kb c) with 3 definition clauses each, plus one clause ⋁ q_c, so 64 clauses; or instead a 21-cube split with `unsat_of_cubes` | 64 per type with aux | 21 | 4 types |

Cheapest first, all aux-free: P0 (≤ 392 per type), then G3 / P1 (2688 shared), then G1 (≤ 3360
shared). Each needs its own soundness lemma of the `cut2_eval` form, from the A3 theorem, and an
extended bridge. lawO and noEvenHandshake need either aux definitions with Lean soundness (as for
`allocSpecs`) or a further split.
