# hZ2 certificate record (Track A)

Branch `feat/hz2-certificates`, Lean checkout at 3c9c665. Remote host omarchy. Every remote
time is the omarchy clock (CEST, UTC+2). Every local Lean time is UTC, taken from the
`scratch/hz2_team_audit` JSON records. Track A only read files on omarchy. It did not start,
restart, pause or signal any solver, and it did not edit any queue file.

## Snapshot times

| What | Time |
|---|---|
| `z2b_lean_20261017/status.log` read (37 lines, last entry 08:57:04) | 2026-10-18 12:19:21 CEST |
| sha256 of all remote CNFs, the six certified DRATs, the cores and the cube files | 2026-10-18 12:32:41 CEST |
| Fresh `lake exe z2cnf2` export (23 CNFs) | 2026-10-18 10:31:37Z |
| Fresh `audit_export.lean` export (cube texts, 7 cube CNFs, decoding tables) | 2026-10-18 10:32:01Z |
| Final read of `z2cube_20261018/status.log` (24 lines, last entry `SAMPLE DONE` 12:47:58) | 2026-10-18 12:49:27 CEST |

## Status summary

| Object | State | Evidence |
|---|---|---|
| hZ2 (`NoInvolutionOneFixed`) | PENDING | 17 of the 23 level-2 CNFs are unrefuted |
| Z2_c2_s0, Z2_c2_s1, Z2_c1_s0, Z2_c1_s2, Z2_c0_s0, Z2_c0_s44 | PROVED at CNF scope (each subcase only) | `proofs/z2_cases/audit_manifest.json`, re-audit `proofs/z2_cases/audit_recheck_20261018.json` |
| Z2_c2_s2, Z2_c2_s6, Z2_c2_s45 | EXPLORED (12 h timeout, rc 124, `s UNKNOWN`) | `proofs/z2_cases/remote_snapshot_20261018/` |
| Z2_c2_s46, Z2_c2_s72, Z2_c1_s3 | EXPLORED (SIGTERM at the 08:57 pause, rc 143, `s UNKNOWN`) | same |
| The other 11 level-2 subcases | PENDING (never started) | `queue.txt` lines 13-23, no START line in `status.log` |
| Cube leaf `treeA2` line 37 of Z2_c2_s2 (`A2_0037`) | PROVED at CNF scope for this one leaf only | `proofs/z2_cubes/audit_manifest.json` |
| The other sample leaves `A1_002`, `A2_0002`, `A2_0009`, `A2_0016`, `A2_0023`, `A2_0030` | EXPLORED (3 h timeout at 12:47:58, rc 124, `s UNKNOWN`) | `proofs/z2_cubes/remote_snapshot_20261018/` |
| Parent Z2_c2_s2 via cubes | PENDING (1 of 1298 `treeA2` leaves and 0 of 38 `treeA1` leaves refuted) | `Conway/Z2Cube.lean` |

"PROVED at CNF scope" means CaDiCaL 1.9.5 ended with `s UNSATISFIABLE` and drat-trim returned
`s VERIFIED` on the DRAT file, for the exact CNF that Lean exports. The Lean bridges
(`Z2Block.noInvolution_of_cnf2`, `Cube.z2_c2_s2_of_cubes1/2`, axioms `[propext, Quot.sound]`) take
`¬ Satisfiable` of the Lean CNF term as a hypothesis. The step from the DIMACS text to that
hypothesis (`toDimacs`, then drat-trim) is not checked by the Lean kernel.

## Level-2 subcases (`proofs/z2_cases`)

The files committed on 2026-10-17 (`status.log`, `audit_manifest.json`, the `Z2_*` logs and
cores) are left unchanged. The new material is in separate files:

- `remote_snapshot_20261018/`: verbatim copies of the current remote `status.log`, `queue.txt`,
  `queue.out`, `run_one.sh`, `provenance.txt`, `sha256.txt` and every solver, check, core and
  time file, plus `SNAPSHOT.txt` (times, unfinished runs) and two hash lists.
- `audit_recheck_20261018.json`: one record per certified subcase, generated from the hash lists.
- `core_decode_20261018/`: `decode_core.py` output for the six cores.

Checks and outcomes:

1. The fresh `z2cnf2` export gives 23 CNFs (`p cnf 963144 1897816` each). Their sha256 values
   equal the current remote CNFs, the remote `sha256.txt` and `proofs/z2_cases/cnf_sha256.txt`.
2. The current remote DRAT sha256 of the six certified subcases equals the 2026-10-17 manifest.
   The remote core files equal the committed cores, and the committed solver and check logs equal
   the remote ones (`cmp`). The `s UNSATISFIABLE` and `s VERIFIED` lines are present. drat-trim
   was not re-run on these six on 2026-10-18.
3. The committed `status.log` is the first 27 lines of the current remote one. The 10 later
   lines record the three 12 h timeouts (07:54:44-45), the three starts of c2_s46, c2_s72 and
   c1_s3, the operator pause (08:57:02) and their termination (08:57:04).

Unfinished runs (no certificate; the partial DRAT files on omarchy are not proofs):

| Subcase | rc | Wall time | Conflicts | Partial DRAT bytes |
|---|---|---|---|---|
| Z2_c2_s2 | 124 | 43200 s | 7977452 | 1793781760 |
| Z2_c2_s6 | 124 | 43200 s | 7133764 | 1917353984 |
| Z2_c2_s45 | 124 | 43200 s | 7068436 | 1958363136 |
| Z2_c2_s46 | 143 | 3738.8 s | 697294 | 213401600 |
| Z2_c2_s72 | 143 | 3738.5 s | 582652 | 179548160 |
| Z2_c1_s3 | 143 | 3738.4 s | 765395 | 244523008 |

### Reading of the six level-2 cores

Notation: far vertex `y{p,q}` is the pair {p, q} of N(a) points, and `flip84` swaps p <-> p xor 1.
`K(i,j)` is the counter `Σ_k a(i,k,j) + x(i,j) = K_val i j`. `NF(a=0, j)` is
`Σ_{k ∋ 0} x(k, j) = 2 - B_val 0 j - mterm 0 j`, which equals 1 for every `j` that occurs below.
Each core is located clause by clause in the fresh Lean export (`missing=0` in every decode).

- **Z2_c2_s0** (52 clauses). The units are x(0,1), x(0,12) (partner of 0 is {1,12}) and the
  subcase units x(0,44), x(13,44). With three flip clauses and three AND clauses this makes 12,
  44 and 53 common neighbours of 0 and 13 = flip84 0. The counter K(0,13) (μ = 2) allows only
  two of them (42 counter clauses).
- **Z2_c2_s1** (52). The same count for the pair (1, 12): its common neighbours would be 13,
  44 and 53, but K(1,12) allows 2.
- **Z2_c1_s0** (4). x(0,2) (case 1) and x(0,1) (subcase) give two neighbours of {0,2} among
  the 12 far vertices that contain point 0, while NF(0, j=0) = 1.
- **Z2_c1_s2** (4). x(0,2) and x(1,2) give two neighbours of {0,4} through point 0, while
  NF(0, j=2) = 1.
- **Z2_c0_s0** (53). x(0,44), x(0,53) (case 0) and x(0,1), x(1,13) (subcase) make 12, 44 and 53
  common neighbours of 0 and 13. K(0,13) allows 2.
- **Z2_c0_s44** (16). x(0,44), x(0,53) and x(1,44), x(1,53) make 44 and 53 common neighbours
  of 0 = {0,2} and 1 = {0,3}. K(0,1) = 1. The core does not contain x(0,1), so the
  contradiction holds whether or not 0 and 1 are adjacent. The 2026-10-17 manifest calls them an
  "adjacent pair". The core does not support that phrase. The verdict does not depend on it.

These six are the configurations excluded in Lean by `elementary_subcase_excluded` on the lead
branch (`Conway/Z2PartnerStructure.lean:157`). That file is not part of this branch.

## Cube leaves of Z2_c2_s2 (`proofs/z2_cubes`)

`Conway/Z2Cube.lean:63-64` defines `treeA1 = tree1 U22 y2a` and `treeA2 = tree2 U22 y2a y3a`
with `U22 = [0, 1, 44, 2]`. The fresh export gives `y2a = 3 = {0,5}` (flip 14),
`y3a = 4 = {0,6}` (flip 17) and 38 free orbit representatives. `treeA1` has 38 cubes and
`treeA2` has 1298. Both trees are alternatives: refuting all cubes of either one refutes
Z2_c2_s2 (`z2_c2_s2_of_cubes1/2`, `Conway/Z2Cube.lean:69-77`).

Literal `a(y,k,j)` is DIMACS variable `7057 + 7056 y + 84 j + k`. It means that k is a common
neighbour of y and j.

Shape of `treeA2`, counted from the exported text: line 1 is `[a(3,4,14)]`, where the partner
of orbit 3 is orbit 4. Lines 2-37 begin with `-a(3,4,14) a(3,5,14)`, where the partner of orbit
3 is orbit 5. In those 36 lines the partner of orbit 4 is one of the 35 free orbits, or
(line 37) none of them. 1260 cubes contain two positive literals, 37 contain one and line 1298
contains none.

### A2_0037: the one certified leaf

- Cube: `treeA2` line 37, 37 literals
  `-29405 29406 -36715 ... -36790`, which is `-a(3,4,14) a(3,5,14)` followed by `-a(4,k,17)`
  for the 35 free representatives k (orbits other than those of 0, 1, 2, 44, 3, 4, 5).
- Leaf scope: the partner orbit of {0,5} is {5,16}. The partner orbit of {0,6} is none of the
  35 free orbits. Nothing else is asserted. This is 1 of 1298 `treeA2` leaves. It is not a
  refutation of Z2_c2_s2.
- CNF: `p cnf 963144 1897853`, sha256 `6a4ab41b...831d`. That is the 1897816 clauses of
  Z2_c2_s2 (sha256 `316111ed...dac1`) followed by the 37 unit clauses, checked line by line
  against the fresh Lean exports.
- CaDiCaL 1.9.5: rc 20, `s UNSATISFIABLE`, 5.4 s wall. DRAT 856849 bytes, sha256
  `1bc15ad0...b35c` (2026-10-18 09:48:04).
- drat-trim: `s VERIFIED` at 09:48:08 and again in the Track A re-check at 11:32 (nice 19,
  `-t 600`). Both runs produced the same core of 444 clauses, sha256 `c443ebe1...f431`; 44 of
  66303 lemmas are in the core.

Core decoding (`proofs/z2_cubes/A2_0037.decode.txt`; all 444 clauses were found in the fresh
export, and one, `-x(4,17)`, occurs twice in the unit block):

| Origin | Clauses |
|---|---|
| counter K(4,17), sum 2 over 85 literals | 126 |
| counter K(2,15), sum 2 | 37 |
| counter K(44,53), sum 2 | 14 |
| counters NF(0, j) for j = 0, 1, 3, 5, 12, 14, sum 1 over 12 literals | 20 |
| AND clauses: a(4,k,17) for 82 values of k (all except 31, 40), a(2,k,15) for k = 17, 44, 53, a(44,k,53) for k = 2, 4, 15, a(3,5,14) | 128 |
| flip clauses x(y,z) -> x(flip y, flip z) | 76 |
| base units -x(4,4), -x(17,17), -x(4,17), x(0,1), x(0,12) | 5 |
| subcase units x(2,44), x(15,44) | 2 |
| cube units (all except -a(3,4,14)) | 36 |

Reading. 4 = {0,6} and 17 = {1,7} are non-adjacent, and K(4,17) requires exactly two of the 85
literals a(4,k,17), x(4,17) to be true. The core makes 84 of them false:

- x(4,17), a(4,4,17) and a(4,17,17), by the base units.
- Orbit {0,13}: a(4,0,17) needs x(0,4), but NF(0, j=0) = 1 and x(0,1) holds. a(4,13,17) needs
  x(13,17), which flips to x(0,4).
- Orbit {1,12}: x(1,4) is excluded by NF(0, j=1) with x(0,1). x(4,12) is excluded by NF(0, j=12)
  with x(0,12).
- Orbits {3,14} and {5,16}: the cube unit a(3,5,14) gives x(3,5) and x(5,14). NF(0, j=3),
  NF(0, j=14) and NF(0, j=5) then exclude x(3,4), x(4,14) and x(4,5). The last one also covers
  a(4,16,17) through the flip x(16,17) -> x(4,5).
- Orbit {2,15}: 44 and 53 are already the two common neighbours of 2 and 15 (subcase units plus
  flips). a(4,2,17) or a(4,15,17) would, through a flip clause, make 17 a third common neighbour
  (a(2,17,15)), which K(2,15) forbids.
- Orbit {44,53}: 2 and 15 are already the two common neighbours of 44 and 53. a(4,44,17) or
  a(4,53,17) would make 4 a third one (a(44,4,53)), which K(44,53) forbids.
- The 35 free orbits {k, flip k}: the cube negates a(4,k,17). For flip k, a(4, flip k, 17) needs
  x(4, flip k) and x(flip k, 17). These flip to x(17,k) and x(4,k), and then the AND clause gives
  a(4,k,17), against the cube unit. The core has this chain for 34 orbits. For {31,40} it has
  only the unit -a(4,31,17) and leaves a(4,40,17) undetermined.

With at most one literal left undetermined, the count is at most 1 < 2. In words: orbit {0,6}
cannot take any orbit already used by the partner pairs (0,1), (44,2), (3,5), nor its own orbit,
as its partner. This is the CNF form of the partner-reuse exclusion that `pairAt_no_reuse`
states on the lead branch (`Conway/Z2PartnerStructure.lean:92`). This reading was written by
hand from the decoded core. It is not an independent proof. The certificate is the drat-trim
verdict.

Remark (an inference from the tree shape, not a refutation): the same exclusion applies to the
other 35 lines of the form "partner of 3 is orbit r, partner of 4 is no free orbit" and to the
all-negative line 1298 (partner of 3 is no free orbit). 37 of the 1298 leaves are therefore
expected to be easy. None of them except line 37 has been run.

### Other sample leaves

`run_sample.sh` started all seven at 09:47:58 with a 10800 s limit (CaDiCaL + DRAT, nice 5).
At 12:47:58 `status.log` records rc 124 and `s UNKNOWN` for the other six, then `SAMPLE DONE`.
At the final read (12:49:27) no z2cube process was running. Their cube CNFs also equal the fresh
Lean export. They are EXPLORED, and no certificate exists for them.

| Leaf | Scope | Conflicts in 10800 s | Partial DRAT bytes |
|---|---|---|---|
| A1_002 (`treeA1` line 2) | partner of 3 is orbit 5 | 2556323 | 524468224 |
| A2_0002 | ... and partner of 4 is orbit 6 = {0,8} | 2538633 | 489848832 |
| A2_0009 | ... partner of 4 is orbit 25 = {2,5} | 2497175 | 514531328 |
| A2_0016 | ... partner of 4 is orbit 32 = {2,12} | 2480028 | 501317632 |
| A2_0023 | ... partner of 4 is orbit 50 = {4,12} | 2379313 | 484597760 |
| A2_0030 | ... partner of 4 is orbit 65 = {6,13} | 2713824 | 476147712 |

The plain 12 h run on Z2_c2_s2 reached 7977452 conflicts. Each leaf reached 2.4M to 2.7M
conflicts in 3 h. Fixing the partner of one more orbit (A1_002) or two more orbits (the A2
leaves) did not give a refutation within 3 h for any of the six. This is a timing observation
from one sample on a loaded machine, not a bound.

## Reproduction

All Lean commands ran through `scratch/hz2_serial.py`. Logs are in
`scratch/hz2_team_audit/feat-hz2-certificates_*`.

```bash
python3 ".../scratch/hz2_serial.py" lake exe z2cnf2 "$PWD/scratch/trackA_20261018/z2b_export"
python3 ".../scratch/hz2_serial.py" lake env lean --run proofs/z2_cubes/audit_export.lean \
  "$PWD/scratch/trackA_20261018/lean_cube" A1_002:A1:2 A2_0002:A2:2 A2_0009:A2:9 \
  A2_0016:A2:16 A2_0023:A2:23 A2_0030:A2:30 A2_0037:A2:37
python3 -I proofs/z2_cubes/decode_core.py scratch/trackA_20261018/lean_cube/A2_0037.cnf \
  proofs/z2_cubes/remote_snapshot_20261018/A2_0037.core.cnf scratch/trackA_20261018/lean_cube
```

## Limitations

- Six of the 23 level-2 CNFs have SAT certificates. The seventh certificate covers one cube
  leaf of Z2_c2_s2, not a whole subcase. hZ2 stays PENDING.
- The DRAT files and the 36 MB CNFs are only on omarchy. The repository holds their sha256
  values, the logs and the cores.
- drat-trim was re-run on 2026-10-18 only for A2_0037. For the six level-2 certificates, Track A
  checked that the files and hashes are unchanged but did not re-run the checker.
- The core readings are hand interpretations of decoded clauses. They explain why each core is
  contradictory. They are not a second proof.
