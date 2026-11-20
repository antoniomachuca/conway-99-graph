# Path 32. K-type CNF family v2: K = ∅ split and aux-free orientation cuts

Date: 2026-10-29. Branch feat/hz2-cube-and-conquer (worktree `.worktrees/hz2-cubes`). Worker T2
(`cnf-v2-lean`), Track 2 of prompt 26 §4. No SAT solver and no drat-trim ran, on the Mac or on
omarchy. The v1 family of note 30 (`~/conway_scratch/z2_ktype_20261029`, Conway/Z2KType.lean)
is unchanged.

## Short answer

The v2 bridge `KTypeV2.noInvolution_of_ktype_cnfs_v2` is in Lean. It is PROVED (choice-free),
axioms [propext, Quot.sound], as an implication: refutations of the 28 non-empty v2 K-type CNFs
and of 12 K = ∅ subcase CNFs give hZ2. The K = ∅ type of v1 (`cnfZ2K 0`, one CNF with the
full partner symmetry) is replaced by the 12 subcases of `remainingSubcases10` under the
partner normal form. Every v2 file also carries the orientation cuts G3/P1, G1 and P0 of note 29,
plus units saying that a kind-2 pair forces both orientations. All cuts use only the primary
variables. The exporter wrote all 40 files (963144 variables, 1910566 to 1910661 clauses).
None of the 40 is refuted, and hZ2 stays PENDING.

## Bridge (verbatim, Conway/Z2KTypeV2.lean)

```lean
theorem noInvolution_of_ktype_cnfs_v2
    (hK : ∀ r : Fin 29, r.val ≠ 0 → ¬ Satisfiable (cnfZ2K2 r.val).2)
    (hE : ∀ c ∈ remainingSubcases10, ¬ Satisfiable (cnfKE tailKE c).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_split (fun r => (cnfZ2K2 r).2) (fun _ _ hY e => cnfZ2K2_sound hY e) tailKE
    (fun _ hC hE => tailKE_eval hC hE) hK hE
```

with

```lean
def cutV2 : CNF := cutAll ++ g3Clauses ++ g1Clauses
def typeTail (g : List Bool) : CNF := kTA g ++ p0Clauses g ++ kUnits g
def cnfZ2K2 (r : Nat) : Nat × CNF := (nvarsK, baseNP ++ cutV2 ++ typeTail (KType.repTab.getD r []))
def tailKE : CNF := cutV2 ++ typeTail (KType.repTab.getD 0 [])
-- Conway/Z2KEmptySplit.lean
def partUnits (c : Fin 84 × Fin 84 × Fin 84) : CNF :=
  [[xl cy0 c.1], [xl cy0 (flip84 c.1)], [xl c.2.1 c.2.2], [xl c.2.1 (flip84 c.2.2)]]
def cnfKE (tail : CNF) (c : Fin 84 × Fin 84 × Fin 84) : Nat × CNF :=
  (nvarsK, baseNP ++ tail ++ partUnits c)
```

(`partUnits` and `cnfKE` are paraphrased from the source for layout. The
`#print axioms` lines and the source are authoritative.)

## 1. K = ∅ split (Conway/Z2KEmptySplit.lean)

`KE X := ∀ c : Fin 21, ¬ K2 X c`. The route to the 12 subcases is the existing one
(`noInvolution_iff_case10`): `Z2Twin.twin_of_no10` (cases 1 and 0 excluded ⇒ twin), then
`Z2NoTwin.noTwin`, and `Z2Cases2.level2` for cases 1 and 0, with the four partner-reuse
exclusions of `remainingSubcases10`. The case-2 branch and `three_cases` are not used.

- Invariance. Every relabelling on that route is `pullX X (rhoP π)` with `permOK π`. `mate_pidx`
  (one `decide +kernel` table over pairs of N(a)-vertices) and `mate_rho` show that `rhoP π` sends
  the two orbits over an edge-pair to the two orbits over the image edge-pair. Hence
  `K2_pull_iff : K2 (pullX X (rhoP π)) c ↔ K2 X (bs (orb (rhoP π (rep (lo c)))))` and
  `ke_pull`: K = ∅ is kept by every such relabelling. No per-table data was needed.
- `twin_of_no10_KE`, `level2_KE`: the two arguments re-proved with K = ∅ carried along (the
  originals return an unspecified relabelled residual).
- `ke_of_kvec`, `kvec_of_ke`: K = ∅ iff `kvec X = repTab[0]` (`rep0_false`).
- `cnfKE_sound`, `subcase10_KE`, `cases10_KE`, `noKE_of_cnf`: if the 12 `cnfKE tail c` are
  unsatisfiable for a tail that every K = ∅ residual satisfies, no flip84-invariant Conway
  residual has K = ∅.
- `noInvolution_of_split`: hZ2 from any K-type family F r (r = 1..28) with a soundness lemma,
  plus the 12 K = ∅ subcases. `noInvolution_of_ktype_kempty` instantiates it with v1
  (`KType.cnfZ2K r` and the tail `cutAll ++ kUnits repTab[0]`). That is a v1/K = ∅ hybrid,
  which was not exported.

Subcases (n, y1, s), from `remainingSubcases10`: case 1 (n = cn1 = 2, y1 = 1),
s ∈ {3, 4, 24, 25, 26, 44, 60}; case 0 (n = cn0 = 44, y1 = 1), s ∈ {2, 6, 45, 46, 72}. The
four units are `partUnits` above (partner orbit of cy0 is {n, flip84 n}, partner orbit of y1 is
{s, flip84 s}).

## 2. Orientation cuts (Conway/Z2CnfCuts3.lean)

Literals: `oL e s := Cnf.xl (fv (p0 e) (p0 s)) (fv (p0 e) (p1 s))`, the literal of
`Z2Orient.tA X e s` (o_s at anchor e). The literal i_s at e is `oL s e`. No auxiliary variables.
Each family has an evaluation lemma: every flip84-invariant Conway residual X satisfies it under
`Cuts.tau X` (the per-type families at g = `kvec X`).

| Block | Clauses | Scope | Source theorem | Clause form |
|---|---|---|---|---|
| `g3Clauses` | 2688 (`g3Clauses_length`) | shared | `Z2OrientParity.g3_out`, `g3_in` (G3; T = all six edges is P1) | for the 42 pairs (e, s), the 32 sets T ∋ s of edges ≠ e and both directions: `crossLits e T ∨ d_s ∨ ⋁_{t ∈ T, t ≠ s} ¬d_t`, d = o or i |
| `g1Clauses` | 3360 (`g1Clauses_length`) | shared | `Z2OrientParity.no_cross'` (G1) | per anchor e and ordered far pair (y, z) on e with different other edges: `¬x(y,z) ∨ ¬o_{ot y} ∨ o_{ot z} ∨ ¬i_{ot z}` |
| `kTA g` | 2·\|K\| units | per type | `Z2Orient.K2_tA` | for each kind-2 pair {a, b}: units `oL a b`, `oL b a` |
| `p0Clauses g` | 77 to 182 (§3) | per type | `Z2OrientParity.vtx_law` (P0) | at anchor e, out-set O (bit e clear, \|O\| ≠ 5, K_e ⊆ O, (κ_e, \|O\|) forbidden by `p0Bad`): `⋁_{s ∈ O} ¬o_s ∨ ⋁_{s ∉ O} (o_s ∨ ¬i_s)` |

`p0Bad k o := (k = 0 ∧ o odd) ∨ (k = 1 ∧ o ∉ {1, 6}) ∨ (k = 2 ∧ o ∉ {2, 6})`, checked against the
P0 table by `p0Bad_spec` (`decide +kernel` over Fin 3 × Fin 7).

Track 3 mixed-block laws (Conway/Z2MixedBlock.lean): none were relayed to T2 before this
note, so v2 carries none of them.

## 3. The 40 files

Every file is `p cnf 963144 C`, then `Z2K_base.cnf` (`baseNP`, 1897812 clauses, the same bytes
as v1: sha256 `d7650c89…e013` in both directories), then `cut_tail_v2.cnf` (`cutV2`, 12642
clauses = 6594 v1 cuts + 2688 G3/P1 + 3360 G1), then the units file of the type. The units file
is `typeTail repTab[r]` for r = 1..28, and `typeTail repTab[0] ++ partUnits c` for the 12 K = ∅
subcases. The edge list of K is the representative `repTab[r]` printed by the exporter.

| File | K (edge-pairs) | \|K\| | kTA | P0 | kUnits | partUnits | units lines | C |
|---|---|---|---|---|---|---|---|---|
| `Z2K2_r01` | {0} | 1 | 2 | 181 | 21 | 0 | 204 | 1910658 |
| `Z2K2_r02` | {0, 6} | 2 | 4 | 166 | 21 | 0 | 191 | 1910645 |
| `Z2K2_r03` | {0, 11} | 2 | 4 | 180 | 21 | 0 | 205 | 1910659 |
| `Z2K2_r04` | {0, 1, 6} | 3 | 6 | 137 | 21 | 0 | 164 | 1910618 |
| `Z2K2_r05` | {0, 6, 11} | 3 | 6 | 151 | 21 | 0 | 178 | 1910632 |
| `Z2K2_r06` | {0, 6, 15} | 3 | 6 | 165 | 21 | 0 | 192 | 1910646 |
| `Z2K2_r07` | {0, 11, 18} | 3 | 6 | 179 | 21 | 0 | 206 | 1910660 |
| `Z2K2_r08` | {0, 1, 6, 15} | 4 | 8 | 136 | 21 | 0 | 165 | 1910619 |
| `Z2K2_r09` | {0, 2, 6, 11} | 4 | 8 | 122 | 21 | 0 | 151 | 1910605 |
| `Z2K2_r10` | {0, 6, 11, 15} | 4 | 8 | 136 | 21 | 0 | 165 | 1910619 |
| `Z2K2_r11` | {0, 6, 11, 18} | 4 | 8 | 150 | 21 | 0 | 179 | 1910633 |
| `Z2K2_r12` | {0, 6, 15, 18} | 4 | 8 | 150 | 21 | 0 | 179 | 1910633 |
| `Z2K2_r13` | {0, 6, 15, 20} | 4 | 8 | 164 | 21 | 0 | 193 | 1910647 |
| `Z2K2_r14` | {0, 1, 6, 15, 18} | 5 | 10 | 121 | 21 | 0 | 152 | 1910606 |
| `Z2K2_r15` | {0, 1, 6, 15, 20} | 5 | 10 | 135 | 21 | 0 | 166 | 1910620 |
| `Z2K2_r16` | {0, 2, 6, 11, 18} | 5 | 10 | 121 | 21 | 0 | 152 | 1910606 |
| `Z2K2_r17` | {0, 3, 6, 11, 15} | 5 | 10 | 107 | 21 | 0 | 138 | 1910592 |
| `Z2K2_r18` | {0, 6, 11, 15, 18} | 5 | 10 | 121 | 21 | 0 | 152 | 1910606 |
| `Z2K2_r19` | {0, 6, 11, 15, 20} | 5 | 10 | 135 | 21 | 0 | 166 | 1910620 |
| `Z2K2_r20` | {0, 6, 11, 18, 20} | 5 | 10 | 135 | 21 | 0 | 166 | 1910620 |
| `Z2K2_r21` | {0, 1, 6, 15, 16, 18} | 6 | 12 | 92 | 21 | 0 | 125 | 1910579 |
| `Z2K2_r22` | {0, 1, 6, 15, 18, 20} | 6 | 12 | 106 | 21 | 0 | 139 | 1910593 |
| `Z2K2_r23` | {0, 2, 6, 11, 18, 20} | 6 | 12 | 106 | 21 | 0 | 139 | 1910593 |
| `Z2K2_r24` | {0, 3, 6, 11, 15, 20} | 6 | 12 | 106 | 21 | 0 | 139 | 1910593 |
| `Z2K2_r25` | {0, 4, 6, 11, 15, 18} | 6 | 12 | 92 | 21 | 0 | 125 | 1910579 |
| `Z2K2_r26` | {0, 6, 11, 15, 18, 20} | 6 | 12 | 106 | 21 | 0 | 139 | 1910593 |
| `Z2K2_r27` | {0, 2, 6, 11, 18, 19, 20} | 7 | 14 | 77 | 21 | 0 | 112 | 1910566 |
| `Z2K2_r28` | {0, 5, 6, 11, 15, 18, 20} | 7 | 14 | 77 | 21 | 0 | 112 | 1910566 |
| `Z2KE_c1_s3` | ∅ | 0 | 0 | 182 | 21 | 4 | 207 | 1910661 |
| `Z2KE_c1_s4` | ∅ | 0 | 0 | 182 | 21 | 4 | 207 | 1910661 |
| `Z2KE_c1_s24` | ∅ | 0 | 0 | 182 | 21 | 4 | 207 | 1910661 |
| `Z2KE_c1_s25` | ∅ | 0 | 0 | 182 | 21 | 4 | 207 | 1910661 |
| `Z2KE_c1_s26` | ∅ | 0 | 0 | 182 | 21 | 4 | 207 | 1910661 |
| `Z2KE_c1_s44` | ∅ | 0 | 0 | 182 | 21 | 4 | 207 | 1910661 |
| `Z2KE_c1_s60` | ∅ | 0 | 0 | 182 | 21 | 4 | 207 | 1910661 |
| `Z2KE_c0_s2` | ∅ | 0 | 0 | 182 | 21 | 4 | 207 | 1910661 |
| `Z2KE_c0_s6` | ∅ | 0 | 0 | 182 | 21 | 4 | 207 | 1910661 |
| `Z2KE_c0_s45` | ∅ | 0 | 0 | 182 | 21 | 4 | 207 | 1910661 |
| `Z2KE_c0_s46` | ∅ | 0 | 0 | 182 | 21 | 4 | 207 | 1910661 |
| `Z2KE_c0_s72` | ∅ | 0 | 0 | 182 | 21 | 4 | 207 | 1910661 |

## 4. Export and composition check

`lake exe z2cnfktype2 DIR [full]` (Z2CnfKTypeV2Txt.lean). Without `full` it writes the 42 part
files (base, tail, 28 + 12 units files) and prints each full header. With `full` it also writes
the 40 `toDimacs` files. Output directory: `~/conway_scratch/z2_ktype_v2_20261029`. The parts are
at top level and the 40 full files in `full/` (1.5 GB in all). The stdout of the full run is in
`export_stdout.txt` there.

- Run 1 (parts only): stem `scratch/hz2_p26/T2/export_01`, rc 0, 10.2 s, peak 0.78 GiB.
- Run 2 (`full`, into `full/`): stem `export_full_01`, rc 0, 22.4 s, peak 1.18 GiB. The 42 part
  files written by run 2 were compared with `cmp` against run 1, found identical, and deleted
  from `full/`; those duplicates are the only files T2 deleted.
- Shell check by T2: for each of the 40 full files, `tail -n +2 F` equals
  `cat Z2K_base.cnf cut_tail_v2.cnf <stem>_units.cnf` byte for byte (`cmp`), and the first line
  is `p cnf 963144 C`, where C is the total line count of the three parts. 40/40 passed.
- Independent check by helper T2_01 (shell and Python, read only): 40/40 full files OK, 82/82
  `MANIFEST.tsv` rows match (size and sha256), base sha256 matches v1.
- The 40 files in `full/` (1.4 GB) are a convenience only: each can be rebuilt as its header
  line (in `MANIFEST.tsv`) + base + tail + units from the 42 part files (about 38 MB) and
  checked against its sha256. Deleting `full/` from the Mac is Antonio's decision.
- `MANIFEST.tsv` in the export directory lists path, size, header and sha256 of all 82 files.
  The 40 full files and the shared parts:

| Path | Bytes | Header | sha256 |
|---|---|---|---|
| `Z2K_base.cnf` | 36387362 |  | `d7650c89f663bac059b44380380743ea929077099f4e661094515240a00fe013` |
| `cut_tail_v2.cnf` | 1881056 |  | `9acfe0de52b4841edffeccdffc1612ff0c6169cdebf0e9fd865b77642387fdc0` |
| `full/Z2K2_r01.cnf` | 38277992 | p cnf 963144 1910658 | `0b656b7ca33ff325f26fbb4b2fe418db31ecb57bfac8718f330fb4e8c8c426af` |
| `full/Z2K2_r02.cnf` | 38277100 | p cnf 963144 1910645 | `9d2a46d38ab1194ea44cc2616cdaf8ec9974a5f29e9ef16d7e3c40368b0898d4` |
| `full/Z2K2_r03.cnf` | 38277734 | p cnf 963144 1910659 | `414eaf7e024b6380386f9fdb20ebf9b6a8cc7ff7b965933b154149f8c9b491eb` |
| `full/Z2K2_r04.cnf` | 38275707 | p cnf 963144 1910618 | `47875ef244e25308a532cec36700cabd7050402a64ec9abcd6d992f690df5f5b` |
| `full/Z2K2_r05.cnf` | 38276201 | p cnf 963144 1910632 | `4ccc6404819aa6a53e439e143b237f603dab3211105ccc2f6af91163c8b9c189` |
| `full/Z2K2_r06.cnf` | 38276842 | p cnf 963144 1910646 | `f1f7d671bd126682ba157a240a646985b71be2d1d0b86a9f076fbea1a89d704b` |
| `full/Z2K2_r07.cnf` | 38277476 | p cnf 963144 1910660 | `25433e596de78089d32c1a14d9853a326076cf829fc31366b12b7aa95332de62` |
| `full/Z2K2_r08.cnf` | 38275449 | p cnf 963144 1910619 | `7e396684948f46fc28774f160bab40b7d88d40d97cea56da58cc2994cf1a7f61` |
| `full/Z2K2_r09.cnf` | 38274808 | p cnf 963144 1910605 | `1999fd45df0d38b9984f5cdc59c39c52aeb3fa203a3b72925deca3237dd90c10` |
| `full/Z2K2_r10.cnf` | 38275302 | p cnf 963144 1910619 | `38124872c59603a9375b2d8394593d5ff0060b81f7dd48740f0468f3dbcc1844` |
| `full/Z2K2_r11.cnf` | 38275943 | p cnf 963144 1910633 | `6095d81d3181d7cdebd14a9d715a319d8afedba14b38ebc91f2e3d9c4ebef6fc` |
| `full/Z2K2_r12.cnf` | 38275943 | p cnf 963144 1910633 | `6cdfbb56a319816626417d41029e79960368e885087bdef5af717b1755d81202` |
| `full/Z2K2_r13.cnf` | 38276584 | p cnf 963144 1910647 | `1f1baae62ab8ab4991cf503701cdc1b708d877b66aafd8f09115a8b25c6eeb52` |
| `full/Z2K2_r14.cnf` | 38274550 | p cnf 963144 1910606 | `44beff0c5a3e4740bb5f176e319d8d3d655b0e0deae4cc85fb9f4c5f0c9a9683` |
| `full/Z2K2_r15.cnf` | 38275191 | p cnf 963144 1910620 | `97fc0fad04da7e50422a033b731a6a6333a7e220d4de506e5d9dff76f362766c` |
| `full/Z2K2_r16.cnf` | 38274550 | p cnf 963144 1910606 | `8825bfb5f159690643036c48c496c042b76cdae7ff73a39a32a048fe8ae0d6b9` |
| `full/Z2K2_r17.cnf` | 38273909 | p cnf 963144 1910592 | `71095ffbdaecb85bb4fa18bbd06d4179bcd0d8bd87ec006fb70afda05ce5950f` |
| `full/Z2K2_r18.cnf` | 38274403 | p cnf 963144 1910606 | `3fa370aa17d08410f88afb26e4f4ffe8d853a4179120d455975030090a271ad6` |
| `full/Z2K2_r19.cnf` | 38275044 | p cnf 963144 1910620 | `5999f2c0a0bccd095b4cfa4dd008a528961a385e364eccef3da90b66b8c13661` |
| `full/Z2K2_r20.cnf` | 38275044 | p cnf 963144 1910620 | `3db8b8e4bf76521dafc6d09cd9e3a1b9181b2215b68465ae08a72893957b429e` |
| `full/Z2K2_r21.cnf` | 38273010 | p cnf 963144 1910579 | `4b35ae6341d8bf20950c4ca9d1cf65ef36751d6653093196ccc3ead68c9386ec` |
| `full/Z2K2_r22.cnf` | 38273651 | p cnf 963144 1910593 | `be245f724faed0dcc234d1472a4b84f6e3caafa74aa2e35c2ad00f651c43e7c0` |
| `full/Z2K2_r23.cnf` | 38273651 | p cnf 963144 1910593 | `53b7b6f3dbe4cd5ac6a2d9f1c3b3c30594f1a0fb1e4ba69dd27308ebf6f42f5e` |
| `full/Z2K2_r24.cnf` | 38273651 | p cnf 963144 1910593 | `9d19ec22c6f455075fe4637dba5f06094c0e83e55238b58043ad6bc2262f985f` |
| `full/Z2K2_r25.cnf` | 38273010 | p cnf 963144 1910579 | `246d03b37f329f31f3aa4f2acc9650cf11e896a49a6249a39a6268b09fb8a484` |
| `full/Z2K2_r26.cnf` | 38273504 | p cnf 963144 1910593 | `607baefb065b602931eaded6681e7efdffec67d5c0a9cca9958032a794e7c023` |
| `full/Z2K2_r27.cnf` | 38272111 | p cnf 963144 1910566 | `d39067a3d5e04a2ae146bd244126af2cc0cdb08eaf65df12607ee78c520f7fa6` |
| `full/Z2K2_r28.cnf` | 38272111 | p cnf 963144 1910566 | `41a5004dbae8107f1f643f3adeca19dd115c4da15d66ce44bc20efda68a465cc` |
| `full/Z2KE_c0_s2.cnf` | 38278190 | p cnf 963144 1910661 | `4179fe741ef9d979e163d059f999aca46eeb1978a83524b0fa8e1d9c74b8ee75` |
| `full/Z2KE_c0_s45.cnf` | 38278191 | p cnf 963144 1910661 | `3ce5822136f72b0de643c1191e22afc1007b862836d0d77a3ca2d6cb474e25fd` |
| `full/Z2KE_c0_s46.cnf` | 38278191 | p cnf 963144 1910661 | `cb1856f51271cc64292a24cbf11c9e43c08193a64cec04197556abb2791050c2` |
| `full/Z2KE_c0_s6.cnf` | 38278190 | p cnf 963144 1910661 | `7f0b023ac18b14ffa3caaa2360ba4c601f785762e3513fd4d8c620d893b8f8a6` |
| `full/Z2KE_c0_s72.cnf` | 38278191 | p cnf 963144 1910661 | `f0678202abc37379075fb557835e726e8ec40226cfa6dc6092698a0b70d9dae1` |
| `full/Z2KE_c1_s24.cnf` | 38278190 | p cnf 963144 1910661 | `53cb7f36441c86b69345e20c2a2598edf1072c3a7cfdc3933cf89e9c56073aa8` |
| `full/Z2KE_c1_s25.cnf` | 38278190 | p cnf 963144 1910661 | `725ff1fe63007db7d9ad275ccaf400849a914fe33a5dfd1147b797c1571f3dee` |
| `full/Z2KE_c1_s26.cnf` | 38278190 | p cnf 963144 1910661 | `6d1375719333935d892151d1754d421009df32ee9b44146b3660b46d49f8bfa1` |
| `full/Z2KE_c1_s3.cnf` | 38278188 | p cnf 963144 1910661 | `5a9ddc17eabe17288c76d7532f64f28cb9be49a31bb29493ae715a0cd9345494` |
| `full/Z2KE_c1_s4.cnf` | 38278189 | p cnf 963144 1910661 | `49db38c75cbbeb38c872ad52a9c12918dcfa9f421757da5f654bb33bdbd2f30f` |
| `full/Z2KE_c1_s44.cnf` | 38278190 | p cnf 963144 1910661 | `7bc732d61df0208bfd44a4642534b51ec63a00359b4876d1ac9af42ac2400731` |
| `full/Z2KE_c1_s60.cnf` | 38278190 | p cnf 963144 1910661 | `d711bce5850baa9ab84455db2f9d909cb872f9ff65e5f621f83408c1b879c91d` |

The sha256 of the 40 units files is in `MANIFEST.tsv`.

## 5. Builds (Mac, wrapper `scratch/lead_bounded_long_20261011.py`, 4 GiB / 1800 s)

| Stem (`scratch/hz2_p26/T2/`) | Command | rc | s | peak GiB |
|---|---|---|---|---|
| `kempty_02` | `lake env lean Conway/Z2KEmptySplit.lean` | 0 | 6.1 | 0.33 |
| `kempty_build_01` | `lake build Conway.Z2KEmptySplit` | 0 | 6.6 | 0.29 |
| `cuts3_02` | `lake env lean Conway/Z2CnfCuts3.lean` | 0 | 8.2 | 0.96 |
| `build_Z2CnfCuts3_01` | `lake build Conway.Z2CnfCuts3` | 0 | 24.8 | 1.20 |
| `build_Z2KTypeV2_01` | `lake build Conway.Z2KTypeV2` | 0 | 2.0 | n/a (2.0 s run; the wrapper sampled 2.7 MB) |
| `exe_build_01` | `lake build z2cnfktype2` | 0 | 4.1 | 0.07 |

No `maxRecDepth`. The first attempts failed for reasons outside Lean: `kempty_01` stopped at the
wrapper's 5 GiB free-disk check, and `cuts3_01` hit a `rw … at` elaboration error, fixed before
`cuts3_02`. `six_mem` got its `#print axioms` line after these builds; the helper run in §6
rebuilds the module with it.

## 6. Axioms

Reproduced by helper T2_01 (logs `scratch/hz2_p26/T2_01/lean_{kempty,cuts3,ktypev2}.log`, all five
wrapper runs rc 0; report `scratch/hz2_p26/helper_out/T2_01_axioms_manifest.out.md`), and checked
by T2 with `grep` on those logs: 19 + 23 + 5 = 47 `#print axioms` lines, 0 `Classical.choice`,
0 `sorryAx`, 0 errors, no warnings in the three modules, no `maxRecDepth`.

| Module | Theorems | Axioms |
|---|---|---|
| Conway/Z2KEmptySplit.lean | `rep0_false` | [propext] |
| | the other 18 (`rep_lohi`, `mate_pidx`, `mate_rho`, `K2_of_mate`, `K2_pull_iff`, `ke_pull`, `ke_of_kvec`, `kvec_of_ke`, `twin_of_no10_KE`, `level2_KE`, `partUnits_eval`, `cnfKE_sound`, `subcase10_KE`, `cases10_KE`, `noKE_of_cnf`, `noInvolution_of_split`, `tailV1_eval`, `noInvolution_of_ktype_kempty`) | [propext, Quot.sound] |
| Conway/Z2CnfCuts3.lean | `p0Bad_spec` | none |
| | `six_mem`, `neg_false`, `e12_data` | [propext] |
| | the other 19 (`xl_true`, `xl_false`, `lits_false`, `clause_false_of`, `oL_true`, `oL_false`, `oL_negF`, `dL_ne`, `g3Clauses_length`, `g3_one`, `g3_eval`, `g1Clauses_length`, `g1Pairs_spec`, `g1_one`, `g1_eval`, `kTA_eval`, `kS_kSet`, `p0_one`, `p0_eval`) | [propext, Quot.sound] |
| Conway/Z2KTypeV2.lean | `cutV2_eval`, `typeTail_eval`, `cnfZ2K2_sound`, `tailKE_eval`, `noInvolution_of_ktype_cnfs_v2` | [propext, Quot.sound] |

All 47 are PROVED (choice-free). `six_mem` has no docstring in the source; its axiom set is
recorded here. Helper timings: `lake build Conway.Z2CnfCuts3` 10.2 s / 0.95 GiB (rebuilt with the
`six_mem` line), `lake env lean` of the three modules 6.1 s, 8.2 s and 4.1 s.

## 7. Status

| Item | State |
|---|---|
| `noInvolution_of_ktype_cnfs_v2`, `noInvolution_of_split`, `noInvolution_of_ktype_kempty` | PROVED (choice-free), axioms [propext, Quot.sound], as implications |
| `ke_pull`, `twin_of_no10_KE`, `level2_KE`, `noKE_of_cnf` and the other lemmas of §1 | PROVED (choice-free); axiom sets in §6 |
| `g3_eval`, `g1_eval`, `kTA_eval`, `p0_eval`, `cutV2_eval`, `typeTail_eval`, `cnfZ2K2_sound`, `tailKE_eval` | PROVED (choice-free), axioms [propext, Quot.sound] |
| Exporter `z2cnfktype2` | COMPILED; output checked as in §4 |
| Refutations of the 28 `cnfZ2K2 r` and the 12 `cnfKE tailKE c` | PENDING; no solver run |
| hZ2 | PENDING |
| Track 3 mixed-block cuts | not included (none relayed) |
| Stretch: K = ∅ version of the 456-cube level-2 tree (`noInvolution_of_cubes12_cut`) | not started |

Independence: the cuts come from parity and k = 14 counting (notes 29 and 30) and the K/L/block
reductions. No eigenlattice, discriminant, 7-adic, tight-frame or Borcherds argument is used.

## 8. Stretch: K = ∅ through the level-2 cube tree (worker T2b, 2026-10-29)

Worker T2b (`cnf-v2-cubes`). No SAT solver and no drat-trim ran, on the Mac or on omarchy. The
row "Stretch … not started" of §7 is superseded by this section.

### Bridge (verbatim, Conway/Z2KEmptyCubes.lean)

```lean
def cubeUnits (c : Fin 84 × Fin 84 × Fin 84) (p : List Lit) : CNF :=
  typeTail (KType.repTab.getD 0 []) ++ partUnits c ++ units p

theorem kemptyCube_parts (c : Fin 84 × Fin 84 × Fin 84) (p : List Lit) :
    (cnfKE tailKE c).2 ++ units p = baseNP ++ cutV2 ++ cubeUnits c p

theorem kempty_of_cubes
    (h : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable ((cnfKE tailKE c).2 ++ units p)) :
    ∀ c ∈ remainingSubcases10, ¬ Satisfiable (cnfKE tailKE c).2 :=
  fun c hc => unsat_of_cubes _ (Cube.treeFor c) (Cube.treeFor_wf c hc) (h c hc)

theorem noInvolution_of_ktype_kempty_cubes
    (hK : ∀ r : Fin 29, r.val ≠ 0 → ¬ Satisfiable (cnfZ2K2 r.val).2)
    (hE : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable ((cnfKE tailKE c).2 ++ units p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  noInvolution_of_ktype_cnfs_v2 hK (kempty_of_cubes hE)

theorem noInvolution_of_ktype_kempty_cubes_parts
    (hK : ∀ r : Fin 29, r.val ≠ 0 → ¬ Satisfiable (cnfZ2K2 r.val).2)
    (hE : ∀ c ∈ remainingSubcases10, ∀ p ∈ (Cube.treeFor c).cubes,
      ¬ Satisfiable (baseNP ++ cutV2 ++ cubeUnits c p)) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)

theorem kempty_cube_count :
    (remainingSubcases10.map fun c => (Cube.treeFor c).cubes.length) =
      [38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38]
```

(Proof bodies of `kemptyCube_parts`, `_parts` and `kempty_cube_count` are omitted here: the
first is `unfold` + `simp only [List.append_assoc]`, the second rewrites with it, the third is
`decide +kernel`. The source is authoritative.)

The tree is the one of `noInvolution_of_cubes12_cut` (Conway/Z2CnfCuts.lean), `Cube.treeFor c`
(Conway/Z2Cubes12.lean), with its existing `treeFor_wf`; only the base formula changes, from
`cnfZ2bc` to the K = ∅ subcase CNF `cnfKE tailKE c` of §3. `unsat_of_cubes` is propositional,
so it needs no fact about the split variables. They are the AND variables
`Cube.pv y2 k = Cnf.andvar y2 k (flip84 y2)`, whose defining clauses `Cnf.andClauses` are part of
`baseNP`, so the split has the same meaning in the K = ∅ files as in the `cnfZ2bc` cubes.
No new kernel table: `kempty_cube_count` is the only `decide +kernel` of the module.

### Cubes

12 subcases × 38 cubes = 456 (`kempty_cube_count`). Cube k = 0..36 of a subcase is
¬pv y2 r_0, …, ¬pv y2 r_{k-1}, pv y2 r_k (r_j the j-th element of `freeReps (y2 :: Uc c)`);
cube 37 is the all-negative cube (37 negative literals).

| Subcase | y2 | first literal of cube 0 |
|---|---|---|
| c1_s3 | 4 | 36714 |
| c1_s4 | 3 | 29406 |
| c1_s24, c1_s25, c1_s26, c1_s44, c1_s60, c0_s2 | 3 | 29405 |
| c0_s6, c0_s45, c0_s46, c0_s72 | 2 | 22432 |

### Export (parts only)

`lake exe z2cnfkemptycubes DIR` (Z2CnfKEmptyCubesTxt.lean) writes into
`DIR = ~/conway_scratch/z2_ktype_v2_20261029/kempty_cubes/` (42 MB; 459 files written by the exporter, plus `export_stdout.txt` and `SHA256SUMS`; no full files):

- `Z2K_base.cnf` (1897812 clauses) and `cut_tail_v2.cnf` (12642 clauses): `cmp`-identical to the
  files of the same name in the parent directory (§4);
- `Z2KEC_cT_sS_kNN_units.cnf`, NN = 00..37: the clause lines of `cubeUnits c p`, i.e. the 207
  lines of `Z2KE_cT_sS_units.cnf` (§3) followed by one unit line per cube literal; 208 to 244
  lines (12 files of each length 208..243, 24 of length 244);
- `MANIFEST.tsv` (sha256 `b3648a24c76b54bce8d4ce85821db07bc768da6425c911fc3865bdc5e8fdc4c1`):
  per units file the subcase, n, y1, s, y2, cube index, cube literals, units clause count and
  the header `p cnf 963144 C` of the full cube CNF, C = 1910454 + units clauses
  (1910662 to 1910698).

Rebuild of a cube CNF: header line from `MANIFEST.tsv`, then `cat Z2K_base.cnf cut_tail_v2.cnf
<units file>`. By `kemptyCube_parts` this is `toDimacs` of `(cnfKE tailKE c).2 ++ units p`.
The exporter stdout is in `DIR/export_stdout.txt`.

### Runs (Mac, wrapper `scratch/lead_bounded_long_20261011.py`, 4 GiB / 1800 s)

| Stem (`scratch/hz2_p26/T2b/`) | Command | rc | s | peak GiB |
|---|---|---|---|---|
| `kcubes_01` | `lake env lean Conway/Z2KEmptyCubes.lean` | 0 | 6.1 | 0.35 |
| `kcubes_build_02` | `lake build Conway.Z2KEmptyCubes` | 0 | 4.1 | n/a (4 s run; 0.07 sampled) |
| `kcubes_exe_build_02` | `lake build z2cnfkemptycubes` | 0 | 2.0 | n/a (2 s run) |
| `kcubes_export_01` | `.lake/build/bin/z2cnfkemptycubes DIR` | 0 | 8.6 | 0.68 |

`kcubes_build_01` and `kcubes_exe_build_01` did not start (the command was passed as one
string, wrapper `FileNotFoundError`); no Lean ran in them. No `maxRecDepth`.

### Axioms

Reproduced by helper T2b_01 (report `scratch/hz2_p26/helper_out/T2b_01_axioms_cubes.out.md`, logs
`scratch/hz2_p26/T2b_01/{build,lean}_kempty_cubes.log`; `lake build Conway.Z2KEmptyCubes` rc 0,
2.0 s; `lake env lean Conway/Z2KEmptyCubes.lean` rc 0, 4.1 s, 0.07 GiB), and checked by T2b with
`grep` on those logs: 5 `#print axioms` lines, 0 `Classical.choice`, 0 `sorryAx`, no error or
warning located in Conway/Z2KEmptyCubes.lean (the build log's warnings are replayed from other
modules, e.g. Conway/SquareZeroTrace.lean). No `sorry`, `axiom`, `native_decide` or
`maxRecDepth` in the two new files (grep, rc 1).

| Theorem (`Matrix99.Z2Block.KEmptyCubes.`) | Axioms |
|---|---|
| `kemptyCube_parts` | [propext, Quot.sound] |
| `kempty_of_cubes` | [propext, Quot.sound] |
| `noInvolution_of_ktype_kempty_cubes` | [propext, Quot.sound] |
| `noInvolution_of_ktype_kempty_cubes_parts` | [propext, Quot.sound] |
| `kempty_cube_count` | [propext] |

The same helper checked the export (read only, shell and Python): base and tail `cmp`-identical
to the parent directory, base sha256 `d7650c89…e013`; for all 456 `MANIFEST.tsv` rows the line
count matches, the first 207 lines equal `Z2KE_<subcase>_units.cnf`, the remaining lines are the
cube literals as `<lit> 0` in order, and the header count is 1897812 + 12642 + units (456/456 for
each check); 38 rows and cube indices 0..37 per subcase, one y2 per subcase. It wrote
`DIR/SHA256SUMS` (459 lines: base, tail, `MANIFEST.tsv`, 456 units files; its sha256
`6220a228a3055f43619012b4ded94d1d0292d6f7d173b734250eb9fc517ed4bc`); T2b re-ran
`shasum -a 256 -c SHA256SUMS`: 459/459 OK.

### Status

| Item | State |
|---|---|
| `noInvolution_of_ktype_kempty_cubes`, `noInvolution_of_ktype_kempty_cubes_parts`, `kempty_of_cubes` | PROVED (choice-free), axioms [propext, Quot.sound], as implications |
| `kemptyCube_parts` | PROVED (choice-free), axioms [propext, Quot.sound] |
| `kempty_cube_count` | PROVED (choice-free), axioms [propext] |
| Exporter `z2cnfkemptycubes` | COMPILED; output checked as above |
| Refutations of the 456 K = ∅ cube CNFs and of the 28 `cnfZ2K2 r` | PENDING; no solver run |
| hZ2 | PENDING |

The cube CNFs are a refinement of the 12 `cnfKE tailKE c`: refuting all 456 refutes the 12
(`kempty_of_cubes`). Whether the K = ∅ restriction and the v2 cuts make these cubes easier than
the level-2 cubes of the proof-free 2026-10-19 triage (AGENTS.md §7: 310 positive leaves timed
out at 600 s, 134 unattempted) is not known; nothing was run.
