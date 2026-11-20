# Note 76. K-type r06 refuted: a levelled symmetry certificate

Date 2026-11-20. Branch `feat/lean-r07-proved`. SAT runs on omarchy, under
`~/conway_kit/ktype_sym_20261120`. Evidence: `proofs/z2_r06_sym/`.

**Result.** K-type r06 has no flip-invariant Conway residual, given 151 cube refutations. Here
K = edge-pairs {0, 6, 15}, the type P₂ + P₃.

* **Lean bridge.** `R06Cert.no_r06` is **PROVED (choice-free)** as an implication, with axioms
  `[propext, Quot.sound]`. If every cube CNF `(cnfZ2K2 6).2 ++ units c` with c ∈ `r06Cubes` is
  unsatisfiable, then no residual has K-vector `repTab[6]`.
* **Refutations.** All 151 cube CNFs are **PROVED at CNF scope**. Each CaDiCaL 2.1.3 log ends
  in `s UNSATISFIABLE` and each drat-trim log in `s VERIFIED` (§3).
* **Hook.** `R06Cert.noInvolution_of_ktype_mixed_r06_r07` (Conway/Z2R06R07Hook.lean) is
  **PROVED (choice-free)** as an implication, with axioms `[propext, Quot.sound]`. It derives
  hZ2 from four sets of refutations. The first is the v1 file `cnfZ2K r` or the v2 file
  `cnfZ2K2 r` for each r ∉ {0, 6, 7}, so the v1 certificates of r08–r28 (note 54) count. The
  others are the r06 cubes, the r07 cubes (note 75) and the 12 K = ∅ subcase CNFs.

hZ2 stays **PENDING**. These are still open:

* r00 (K = ∅), r01, r02, r03: no certificate (notes 70–74).
* r04, r05: the same method is running on omarchy. Their CD08 exhaustion (note 73) is
  **EXPLORED** only.

## 1. Lean tool: `Conway/Z2SymCert.lean`

The certificate is a list of levels. Each level is a list of entries `(pre, tree)`:

* `tree = none` means the cube `pre` is refuted externally, by DRAT.
* `tree = some T` means T splits on positive variables under `pre`. Every leaf `fold k i`
  relabels its full path by permutation k of a table `ps`. The image must land on entry i of
  the next level (`litsOK`). The target is looked up by index, so no cubes are compared.

Each table permutation is checked once by `permGood`: it must pass `permOK` (matching
preserving) and `fixG` (it fixes the K-vector). It is not checked again at every fold.
`chain_kill` / `none_of_chain` derive the result. Suppose every level passes `entryOK`
against the next one and every DRAT cube (`dratCubes`) is refuted. Then no entry of level 0
is satisfiable together with a residual of K-vector g. Since level 0 is the empty cube, there is
no residual at all.

The soundness of one fold is `fold_step` from `Conway/Z2SymTree.lean` (note 75): the relabelling
`pullX X (rhoP π)` keeps `FlipConway` and the K-vector. Z2SymCert generalizes the per-stage
bridge of Z2R07Sym. The membership proofs of Z2R07Sym grow quadratically with the number of
stages, while the levelled form grows linearly. Every theorem in Z2SymCert is PROVED
(choice-free), axioms `[propext, Quot.sound]` (`all_app`: `[propext]`).

## 2. The r06 certificate

The generator is `scripts/ktype_sym/ktsym.py`, driven by `drive.py` (state `r06.json`).

1. Level 0 is the empty cube. A rep is first triaged: CaDiCaL runs with `-t 120`, then DRAT
   and drat-trim.
2. A rep that is refuted becomes a `drat` entry. A rep that times out is `expanded`: the next
   group of the 60-group sequence is split under it. Each child is folded, by a relabelling in
   the stabiliser of g, onto a canonical rep of the next level. The all-negative child is folded
   the same way.
3. `gen_cert.py` writes `Conway/Z2R06Cert{Perms,Data0,Levels,Ok0,OkP0,}.lean` and
   `Z2R06CertTxt.lean` from `r06.json`.

Sizes: 26 levels, 217 reps (151 `drat`, 66 `expanded`), a table of 18 permutations, 66 stages.

| level | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| reps | 1 | 2 | 4 | 3 | 8 | 7 | 13 | 15 | 9 | 15 | 16 | 6 | 6 | 15 | 35 | 12 | 8 | 6 | 6 | 10 | 10 | 2 | 2 | 2 | 2 | 2 |
| drat | 0 | 1 | 3 | 1 | 5 | 4 | 9 | 12 | 6 | 11 | 13 | 3 | 3 | 8 | 29 | 8 | 5 | 3 | 4 | 8 | 9 | 1 | 1 | 1 | 1 | 2 |

The run took 1 h 28 min of wall time (18:38–20:06). Over the 151 refuted cubes, solving took
3213 s in total (longest 119.5 s) and drat-trim took 2857 s. The DRAT files total 1.7 GB.
The kernel checks of the Lean modules take a few seconds each (`lake build`, 300 s / 2 GiB
wrapper).

## 3. Audit

* **On omarchy.** `audit_cert.py 6 r06_cubes_lean.txt --sha` checks four things: the cubes
  written by `Z2R06CertTxt.lean` are distinct and equal the `drat` reps as a set; every solve
  log has `s UNSATISFIABLE`; every trim log has `s VERIFIED` and no `s NOT VERIFIED`; and every
  DRAT file's sha256 equals the hash recorded at solve time. Result: `lean cubes 151, drat reps
  151, bad 0`.
* **On the Mac.** The same checks were repeated from the files in `proofs/z2_r06_sym/`, with
  the DRAT hashes recomputed on omarchy at 23:27. Result: `bad 0` (`reaudit_mac.txt`).
* **Cube export.** The Lean export (`r06_cubes_lean.txt`, sha256 `3e5a1778…`) is identical
  for the first build (20:15) and the regenerated modules (22:04). The committed
  `Conway/Z2R06Cert*.lean` are byte-identical to the generator output.
* **Base CNF parts.** A fresh `lake exe z2cnfktype2` gives the same sha256 as the omarchy
  files for `Z2K_base.cnf`, `cut_tail_v2.cnf` and `Z2K2_r06_units.cnf`.
* **Negative controls (kernel).** `lean/r06_negctl.lean` has four mutated checks. A
  permutation that breaks the matching fails `permGood`. Table entry 1 replaced by the
  identity fails at level 0. Level 0 checked against level 2 fails. Entry 0 replaced by
  entry 1 fails at level 12. All four evaluate to `false`, and the unmutated check to `true`.
  Claiming the unmutated check `= false` makes the file fail (`lean/harness_check.log`).

Build commands (one target per `lake build`):

```bash
lake build Conway.Z2R06Cert        # no_r06: [propext, Quot.sound]
lake build Conway.Z2R06R07Hook     # noInvolution_of_ktype_mixed_r06_r07: [propext, Quot.sound]
lake env lean --run Z2R06CertTxt.lean r06_cubes.txt
```

## 4. What this does not show

* The certificate is specific to r06. r04 and r05 need their own runs. Their levels are much
  wider (at 23:12, `drive_r05.log` on omarchy has 1110 reps at level 16; r06 never had more
  than 35 per level), so the r06 cost does not predict theirs.
* `scripts/ktype_sym/drive.py` was edited after the r06 run (23:05, for the r04/r05 runs,
  which expand bin-negative reps without triage). The r06 run used the earlier version. This does not affect the
  result: the Lean kernel checks the certificate itself, and the audit checks every DRAT.
* hZ2 is not proved. r00–r05 remain.
