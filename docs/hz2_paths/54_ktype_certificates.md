# Note 54. K-type certificates r08–r28 (prompt 42): on disk and rechecked on the Mac

**Result.** The refutations of all 21 dense K-type CNFs `cnfZ2K r`, r = 08–28, are **PROVED at CNF scope** on this Mac. For each type, the CNF has the sha256 of note 30 §3, the solver log ends with `s UNSATISFIABLE`, and drat-trim printed `s VERIFIED` and exited 0.

- **17 types** (r08, r09, r11, r13–r17, r20–r28): the proof comes from Zenodo draft 23763227 and was checked on 2026-11-05. Every Mac core has the clause count of note 31 and is byte-identical to omarchy's core.
- **r18, r19**: filed from the Mac check of 2026-10-29, not checked again, as prompt 42 §1 asks (§5).
- **r10, r12**: the draft held no file for either, contrary to note 31 §3 (§6). Both were solved again on the Mac with Kissat 4.0.4, and the new proofs were checked (§4). The omarchy CaDiCaL proofs of r10 and r12 are "omarchy log only". Their files are still on omarchy (§11). The Mac files of both were added to the draft on 2026-11-05 (§12).

hZ2 is still **PENDING**. The bridge `noInvolution_of_ktype_cnfs` also needs refutations of r00–r07. Update 2026-11-20: r07 is refuted by symmetry-folded cubes (note 75), and `noInvolution_of_ktype_mixed_r07` combines it with these v1 certificates. r06 is refuted by a levelled symmetry certificate (note 76), and `noInvolution_of_ktype_mixed_r06_r07` combines r06, r07 and these v1 certificates; r00–r05 have none.

Date 2026-11-05. Worktree `.worktrees/hz2-cubes`, branch `feat/hz2-cube-and-conquer`. The prompt 42 run committed and uploaded nothing, and wrote nothing on omarchy. The upload and the commit made afterwards are in §12. Scripts, `status.log` and the JSON intermediates are in `~/conway_scratch/ktype_certs_20261104/`. Large files are listed in §8. The small files are in `proofs/z2_ktype/`: `README.md` indexes them and `manifest.json` holds the per-type data.

## 1. Method

1. **Listing.** `scripts/zen_get.py` sent GET requests to `/api/deposit/depositions/23763227` and `/files`, and nothing else. It reads the token from `~/.zenodo_token` itself and sends it only in the `Authorization` header, which it drops on a redirect to another host. The draft is `unsubmitted`, was last modified on 2026-10-29 at 15:53 UTC, and holds 57 files (525,998,753 bytes): `Z2K_rNN.cnf.zst`, `Z2K_rNN.core.cnf.zst` and `Z2K_rNN.drat.zst` for 19 types (r08, r09, r11, r13–r28). The name, size and md5 of each file are in `proofs/z2_ktype/zenodo_23763227_listing.tsv`.
2. **Download.** 51 files (17 types) went to `/Volumes/Untitled/conway_certs_20261104/rNN/`. Each was written to a `.part` file and renamed only after its md5 and size equalled the listing. All 51 did. r18 and r19 were not downloaded again, because their 2026-10-29 copies in `~/conway_scratch/zenodo_recheck_20261029/` also match the listing md5.
3. **CNF.** All 19 draft CNFs decompress to the sha256 in note 30 §3. That table is identical to `scripts/z2_ktype/logs/cnf_manifest.md`. `H5_cnf_check_report.md` was not used. For the 17 types checked today, the hash was computed again on the decompressed file right before drat-trim (the `CNF_OK` lines of `status.log`). For r10 and r12, the Lean export `~/conway_scratch/z2_ktype_20261029/Z2K_rNN.cnf` has the note 30 hash (`LEAN_EXPORT_CNF` lines), and so does its copy on the external volume (`CNF_OK` lines).
4. **Check.** The checks ran one at a time, on the external volume, through `check_one.sh`: `nice -n 10 ~/conway_scratch/tools/drat-trim/drat-trim CNF DRAT -t 50000 -c CORE`. The drat-trim binary is commit 2e3b2dc, sha256 `42a69f9a17bcd58001676abf02d58992bd0ede58410a467dda07a350fec498c9`.
   - Verdict rule: VERIFIED only if the result line, with carriage returns stripped, is `s VERIFIED` and the exit code is 0.
   - `s NOT VERIFIED` with exit 1 is NOT VERIFIED. Every other combination is INCONCLUSIVE.
5. **Clean up.** After each check, the decompressed CNF and DRAT were deleted (the `CLEANUP` lines). No uncompressed CNF or DRAT is left on the external volume. The `.zst` files stay there, and the Mac core is kept next to them as `Z2K_rNN.mac.core.cnf.zst`.
6. **Logs.** `proofs/z2_ktype/rNN/` holds the omarchy solve log, check log and sha256 file of each type, copied by `scp` from `~/conway_kit/z2_ktype_20261029/zen/`. `drat/status.log` and `zen/provenance.txt` are copied alongside.
   - The six r10 and r12 files were copied from the main checkout's untracked `proofs/z2_ktype/`, as prompt 42 §0 says.
   - All 63 files (21 types × 3), including those six, are byte-identical to the `zen/` files fetched today.
   - The `try1` logs of r12 and r19 are byte-identical to omarchy's `drat/` files.
   - The Mac check log `Z2K_rNN.mac.check.log` sits next to the omarchy files.
7. **Missing files.** The draft has no files for r10 and r12, so both were solved again on the Mac (§4).

**Gate.** A drat-trim or solver run started only when `pgrep -f 'kissat|cadical|drat-trim' | wc -l` printed 0 or 1 right before the start, because prompt 43 has priority.
- From 02:46 to 03:43 the count was 2 or 3, and nothing started. At 03:48 it was 1, and the first check started.
- The count includes three kinds of process:
  - the solver processes themselves, such as prompt 43's drat-trim (pid 61978, logged at 03:05);
  - `caffeinate -i nice -n 10 /opt/homebrew/bin/kissat …` wrappers for runs under `~/conway_scratch/c3b_20261104/`. These were seen in `ps` listings during the session but not logged in `status.log`;
  - other sessions' zsh wrappers whose command text contains one of the three words (pids 762 and 77073, logged at 03:12).
- Four times a run found the gate closed, each time with a count of 2 (`GATE_CLOSED`): the checks of r21 (03:58:44) and r25 (03:59:08), and the checks of r12 (04:13:30) and r10 (04:49:41) right after their solves (§7 item 6). Each started at a later reading. All 21 `CHECK_START` and `SOLVE_START` lines record `gate=1`, except the r21 check (03:58:57), which records `gate=0`.

**Disk.**
- Before each of the 17 decompressions, `zstd -lv` gave the uncompressed size. Every type fitted, with at least 39 GiB left on `/Volumes/Untitled` and 18 GiB on `/`.
- The r10 and r12 re-solves decompressed nothing, because their CNF was copied from the Lean export.
- `solve_one.sh` required 20 GiB free on the external volume and 6 GiB on `/` before a solve. It would have stopped Kissat below 10 GiB or 6 GiB. It logged neither a refusal (`DISK_RULE`) nor a stop (`DISK_STOP`).

`status.log` has a `CHECK_START` and a `CHECK_FINISH` line for each of the 19 checks run today (the 17 draft types, r12 and r10), and a `SOLVE_START` and a `SOLVE_FINISH` line for each of the two re-solves.

## 2. The 21 types

| r | K | \|K\| | Proof checked on the Mac | CNF sha256 = note 30 | drat-trim result, rc | Core (Mac) | Core (note 31) | State |
|---|---|---|---|---|---|---|---|---|
| 08 | C3+P2 | 4 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 60,899 | 60,899 | PROVED at CNF scope (Mac check 2026-11-05) |
| 09 | C4 | 4 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 14,547 | 14,547 | PROVED at CNF scope (Mac check 2026-11-05) |
| 10 | P5 | 4 | Mac Kissat 4.0.4 proof (2026-11-05) | yes | `s VERIFIED`, 0 | 386,955 | 345,342 (omarchy CaDiCaL proof; not comparable) | PROVED at CNF scope (Mac Kissat proof, Mac check 2026-11-05) |
| 11 | P2+P4 | 4 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 109,195 | 109,195 | PROVED at CNF scope (Mac check 2026-11-05) |
| 12 | 2P3 | 4 | Mac Kissat 4.0.4 proof (2026-11-05) | yes | `s VERIFIED`, 0 | 330,707 | 314,372 (omarchy CaDiCaL proof; not comparable) | PROVED at CNF scope (Mac Kissat proof, Mac check 2026-11-05) |
| 13 | 2P2+P3 | 4 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 31,099 | 31,099 | PROVED at CNF scope (Mac check 2026-11-05) |
| 14 | C3+P3 | 5 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 17,670 | 17,670 | PROVED at CNF scope (Mac check 2026-11-05) |
| 15 | C3+2P2 | 5 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 46,460 | 46,460 | PROVED at CNF scope (Mac check 2026-11-05) |
| 16 | C4+P2 | 5 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 53,955 | 53,955 | PROVED at CNF scope (Mac check 2026-11-05) |
| 17 | C5 | 5 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 285,700 | 285,700 | PROVED at CNF scope (Mac check 2026-11-05) |
| 18 | P6 | 5 | Zenodo `.zst` (2026-10-29) | yes (hash taken 2026-11-05 from the same `.zst`) | `s VERIFIED`, 0 | 215,802 | 215,802 | PROVED at CNF scope (Mac check 2026-10-29) |
| 19 | P2+P5 | 5 | Zenodo `.zst` (2026-10-29) | yes (hash taken 2026-11-05 from the same `.zst`) | `s VERIFIED`, 0 | 62,326 | 62,326 | PROVED at CNF scope (Mac check 2026-10-29) |
| 20 | P3+P4 | 5 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 51,961 | 51,961 | PROVED at CNF scope (Mac check 2026-11-05) |
| 21 | 2C3 | 6 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 41,697 | 41,697 | PROVED at CNF scope (Mac check 2026-11-05) |
| 22 | C3+P4 | 6 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 41,442 | 41,442 | PROVED at CNF scope (Mac check 2026-11-05) |
| 23 | C4+P3 | 6 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 38,535 | 38,535 | PROVED at CNF scope (Mac check 2026-11-05) |
| 24 | C5+P2 | 6 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 87,589 | 87,589 | PROVED at CNF scope (Mac check 2026-11-05) |
| 25 | C6 | 6 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 152,746 | 152,746 | PROVED at CNF scope (Mac check 2026-11-05) |
| 26 | P7 | 6 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 109,468 | 109,468 | PROVED at CNF scope (Mac check 2026-11-05) |
| 27 | C3+C4 | 7 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 26,376 | 26,376 | PROVED at CNF scope (Mac check 2026-11-05) |
| 28 | C7 | 7 | Zenodo `.zst` (2026-11-05) | yes | `s VERIFIED`, 0 | 205,795 | 205,795 | PROVED at CNF scope (Mac check 2026-11-05) |

The K and |K| columns are copied from note 31.

"Core (Mac)" counts the clauses in the core file that drat-trim wrote on this Mac. For every type whose proof came from the draft, that file is byte-identical to omarchy's core: its sha256 equals the `Z2K_rNN.core.cnf` line of `Z2K_rNN.sha256`. For r10 and r12 the Mac proof is a new Kissat proof, so its core cannot be compared with the note 31 core, which comes from the CaDiCaL proof.

"PROVED at CNF scope" is the SAT clause of AGENTS §2: the solver log ends with `s UNSATISFIABLE` and drat-trim returns `s VERIFIED` (here also exit code 0), for a CNF with the note 30 sha256. For the draft proofs the solver log is omarchy's CaDiCaL log. For r10 and r12 it is the Mac Kissat log. Each row certifies one CNF, not hZ2.

## 3. What agrees with note 31 and with omarchy

Each item below was compared against the files and matched.

1. **Solve logs.** All 21 omarchy solve logs come from CaDiCaL 2.1.3 f13d744. Each reads `cnf/Z2K_rNN.cnf`, writes a binary proof and ends with `s UNSATISFIABLE` and `c exit 20`. For all 21, the `c conflicts:` count equals the Conflicts column of note 31.
2. **Check logs.** All 21 omarchy check logs end with `s VERIFIED` once carriage returns are stripped. For each type, the last `CHECKED` line in `omarchy_drat/status.log` has `rc=0`. For all 21, the core count equals the Core column of note 31. Each core is drawn from a CNF of 1,904,431 to 1,904,434 clauses and contains 0 RAT lemmas, as note 31 §2 states.
3. **CNF hashes.** For all 21 types, omarchy's sha256 of `Z2K_rNN.cnf` equals note 30 §3. All 19 CNFs in the draft decompress to that hash, which confirms the "hash spot checks" of note 31 §3.
4. **Same proof.** Each of the 19 DRATs in the draft decompresses to omarchy's sha256 of `Z2K_rNN.drat`. Its size equals the number of bytes that omarchy's drat-trim reports reading. The proof checked on the Mac is therefore the proof omarchy checked.
5. **Same core.** For each of the 17 types checked today, drat-trim on the Mac wrote a core byte-identical to omarchy's (same sha256). The cores stored in the draft also have omarchy's sha256. So does the r10 core in `~/conway_scratch/ktype_cores_20261030/`.
6. **omarchy hash files.** By file name, every hash in the omarchy `drat/*.sha256` files equals the hash in `zen/*.sha256`: 60 lines compared, 0 differences. The files differ only in path prefixes (`cnf/`, `drat/`) and in that `zen/` also lists the core and the other two `.zst` files. r18 has no `drat/` sha256 file.
7. **Draft state.** The draft is not published (note 31 §3). Its state is `unsubmitted`.
8. **Uploads.** `omarchy_drat/status.log` has `UPLOADED` lines for the 19 types in the draft, each with "md5 matched".
9. **Incidents (note 31 §4).**
   - r12 try 1: the check log reads "wrong binary prefix, stop reading proof", then "read 109751259 bytes from proof file", "ERROR: no conflict" and `s NOT VERIFIED`. `status.log` gives rc=1 and a proof of 201,132,355 bytes.
   - r19 try 1: the first check line in `status.log` reads `s NONE` because of the carriage return. Both tries wrote proofs of 48,899,702 bytes, and both have a core of 62,326.

## 4. r10 and r12

**What omarchy recorded.** The omarchy files are in `proofs/z2_ktype/r10/` and `r12/`. They describe a CaDiCaL proof that omarchy checked:

| | r10 | r12 (rerun after try 1) |
|---|---|---|
| Solve (CaDiCaL 2.1.3 f13d744) | `s UNSATISFIABLE`, `c exit 20` | `s UNSATISFIABLE`, `c exit 20` |
| Conflicts | 3,226,693 | 1,122,939 |
| Process time / real time | 3,067.44 s / 3,076.80 s | 1,498.79 s / 1,504.31 s |
| Proof (binary DRAT) | 543,289,954 bytes | 201,124,103 bytes |
| drat-trim on omarchy | `s VERIFIED`, `CHECKED … rc=0`, 6,954.4 s | `s VERIFIED`, `CHECKED … rc=0`, 1,586.4 s |
| Core | 345,342 of 1,904,431 clauses, 0 RAT lemmas | 314,372 of 1,904,431 clauses, 0 RAT lemmas |

These figures agree with note 31. Its Wall column (3,077 s and 1,505 s) is the `wall=` field of the `SOLVED` lines in `omarchy_drat/status.log`.

The proofs themselves are neither in the draft nor on the Mac, so they could not be checked here. By prompt 42 §3 they are **omarchy log only**. The Mac holds the core of the r10 proof (`~/conway_scratch/ktype_cores_20261030/Z2K_r10.core.cnf.zst`, with omarchy's sha256), but drat-trim cannot recheck a proof from its core.

**Mac re-solve (prompt 42 §2 step 7).**
- **Input:** the Lean export `~/conway_scratch/z2_ktype_20261029/Z2K_rNN.cnf` (36,611,116 bytes, sha256 = note 30 §3), copied to `/Volumes/Untitled/conway_certs_20261104/rNN/`.
- **Solver:** `/opt/homebrew/bin/kissat`, sha256 `133a270aeea70311365efaf5a243f14bfedde4c74606220b9896119de8c561c3`. Its log reads `c Version 4.0.4 unknown`, built with Apple clang 17.0.0 (clang-1700.0.13.3).
- **Command:** `nice -n 10 kissat --time=14400 Z2K_rNN.cnf Z2K_rNN.mac.drat`, default options, which write binary DRAT.

| | r12 | r10 |
|---|---|---|
| Solve (CET) | 04:05:09–04:13:30 | 04:27:20–04:49:41 |
| Kissat result, exit code | `s UNSATISFIABLE`, 20 | `s UNSATISFIABLE`, 20 |
| Conflicts | 1,535,242 | 5,421,320 |
| Process time / wall | 484.47 s / 501 s | 1,315.05 s / 1,341 s |
| Proof | 242,780,461 bytes, sha256 `807d7a52b77f1f1ef1fe81bd53d57f4763be96c3c40c0217911ab87d0a0e9825` | 706,174,101 bytes, sha256 `46ccd768d5e2beed941106b3684ade00e20dc29a9cc646b1a5f54bc9352d1836` |
| Check (CET) | 04:14:08–04:26:57 | 04:50:05–05:15:24 |
| drat-trim result, exit code | `s VERIFIED`, 0 | `s VERIFIED`, 0 |
| Verification time | 765.8 s | 1,516.9 s |
| Core | 330,707 of 1,904,431 clauses, 12,500 RAT lemmas, sha256 `01dd4d7a460c45af716ce9ccfba172114134428d912038d2f5cbb97d9074935e` | 386,955 of 1,904,431 clauses, 20,028 RAT lemmas, sha256 `a1a3d27d2058c2c4d6734a81183b83e3263aa9a0a4439653929199888228ef60` |
| Kept | `Z2K_r12.mac.drat.zst` (117,767,266 bytes, md5 `7f23e79e5418669ee3e25e0257dd9d2d`), `Z2K_r12.mac.core.cnf.zst` (1,089,512 bytes) | `Z2K_r10.mac.drat.zst` (361,851,335 bytes, md5 `4d9aa154a3aca7ea131a714fe4333371`), `Z2K_r10.mac.core.cnf.zst` (1,269,452 bytes) |

- **Round trip.** At 06:14 each of the four `.zst` files was decompressed again (`ROUNDTRIP` lines). Each gives the sha256 of the proof or core that was checked. The full hash lists are in `proofs/z2_ktype/rNN/Z2K_rNN.mac.sha256`. Nothing was uploaded.
- **RAT lemmas.** The Kissat proofs contain RAT lemmas, and the CaDiCaL proofs do not. drat-trim checks RAT steps, so the verdicts stand.
- **Cores.** The Mac cores come from different proofs, so their clause counts cannot be compared with note 31.
- **Memory figure.** The Kissat logs give `maximum-resident-set-size` as 336,366,403,584 bytes (r12) and 366,615,724,032 bytes (r10), more than the Mac's 16 GiB. The figures are wrong. Each is 1,024 times a plausible value (about 313 MiB and 341 MiB), which suggests that Kissat scales the macOS `ru_maxrss`, given in bytes, as if it were kilobytes. That was not checked, and it does not affect any verdict.

## 5. r18 and r19

These two were filed and not checked again, as prompt 42 §1 item 3 asks. On 2026-10-29, `proofs/z2_ktype/mac_recheck_20261029/recheck.sh` ran `nice -n 10 drat-trim Z2K_rNN.cnf Z2K_rNN.drat -t 50000 -c Z2K_rNN.mac.core.cnf` with the same drat-trim binary. The binary's mtime is 2026-10-29 12:05, before the recheck at 13:11.

- Its `status.log` has `Z2K_r18 rc=0 wall=56s` and `Z2K_r19 rc=0 wall=10s`.
- The logs `proofs/z2_ktype/r18/Z2K_r18.mac.check.log` and `r19/Z2K_r19.mac.check.log` end with `s VERIFIED`. The cores have 215,802 and 62,326 of 1,904,432 clauses, with 0 RAT lemmas.
- Both Mac cores are byte-identical to omarchy's cores.

That recheck did not log the sha256 of the CNF it read. The uncompressed CNF and DRAT it read were deleted afterwards. `mac_recheck_20261029/provenance.txt` is a copy of omarchy's `zen/provenance.txt` and does not say how the Mac files were made. The link to note 30 therefore rests on facts established today, plus one inference:
1. The `.zst` files kept in that directory (md5 equal to the listing) decompress to the note 30 sha256 (`PRECHECK` line, 02:43).
2. Their DRATs decompress to the sha256 of the proof that omarchy checked.
3. The inference: the checked CNF and DRAT were decompressed from these `.zst` files. This is supported by the file times (`.zst` 13:09, logs 13:11) and by the byte-identical cores, but no hash records it.

## 6. Disagreements

Two statements disagree with the files. Both concern r10 and r12. For each, AGENTS §3 applies:

> **The claim is false according to the current state of the repository.**

1. Prompt 42 §1 (`docs/hz2_paths/prompt_42_ktype_certificates.md`): "The Zenodo draft keeps `Z2K_rNN.drat.zst`, `Z2K_rNN.cnf.zst` and `Z2K_rNN.core.cnf.zst` for each type (note 31 §3)."
   - This is false for r10 and r12.
   - The listing of 2026-11-05 (`proofs/z2_ktype/zenodo_23763227_listing.tsv`) has 57 files, and none is named `Z2K_r10.*` or `Z2K_r12.*`.
2. Note 31 §3 (`docs/hz2_paths/31_ktype_triage.md`, lines 92–93): "Zenodo draft deposition 23763227 (https://zenodo.org/deposit/23763227), **not published**. Per type: `Z2K_rNN.drat.zst` (binary DRAT), `Z2K_rNN.cnf.zst`, `Z2K_rNN.core.cnf.zst`." The header (line 5) says the same: "VERIFIED certificates to Zenodo, local copies deleted".
   - For r10 and r12 this is false. The draft holds no file for either.
   - `omarchy_drat/status.log` has `UPLOADED` lines for the other 19 types and none for r10 or r12.
   - Their DRAT checks finished on 2026-10-29 at 17:43 CET (r12) and 21:13 CET (r10). The draft was last modified that day at 15:53 UTC, which is 16:53 CET, before both.
   - Note 31 §6 ("proofs staged") is consistent with the files. The omarchy `Z2K_r10.sha256` and `Z2K_r12.sha256` list hashes for `.zst` files, so the compressed files were made. Whether they still exist on omarchy was not checked, because the prompt allows only copying named small files there. They do (§11).

Note 31 was left unchanged.

## 7. Other observations

1. **Note 31 is uncommitted for r10 and r12.** At HEAD (b86634a), note 31 lists r10 as EXPLORED (rc 139) and r12 as EXPLORED (try 1 NOT VERIFIED). Note 31 was last committed in 509912a. The working-tree version is an uncommitted edit (13 lines changed), and it lists both as PROVED (CNF) with the rerun numbers. This note quotes the working-tree version. Its r10 and r12 numbers match the omarchy logs.
2. **The r12 conflict counts differ.**
   - Try 1 had 1,122,890 conflicts, the same as the triage run according to note 31 §4. The rerun had 1,122,939.
   - Both logs show the same build line (2.1.3 f13d744, g++ 16.2.1), "all options are set to their default value", `-t 10800` and the header `p cnf 963144 1904431`. The rerun's CNF sha256 equals note 30.
   - The logs do not explain the difference, which matters only for the omarchy proof. The Mac proof of r12 comes from a separate run.
3. **What the note 31 Wall column measures.**
   - For 19 types it is the triage run. For r08 that is 1,305 s, while the DRAT run's solve log gives 852.7 s.
   - For r10 and r12 it is the DRAT rerun.
   - The triage `status.log` lies outside `zen/` and `drat/` and was not copied, so the 19 triage times were not checked.
4. **Speed.** The Mac checks of the 17 draft proofs took 6.4–235.8 s (drat-trim's verification time). omarchy's check logs record 27.2–979.0 s for the same proofs, for example 235.8 s against 979.0 s for r17. This does not affect any verdict.
5. **Order.**
   - The checks followed §1: r13, r15, r20, r22, r23, r24, r26, r27, r28, then r08, r09, r11, r14, r16, r17, r21, r25.
   - r12 and r10 came last, in that order, because each needed a re-solve before it could be checked.
   - r18 and r19 were filed without a check.
6. **The gate counts command lines, not solvers.**
   - The gate closed twice right after a Mac solve ended: r12 at 04:13:30 and r10 at 04:49:41, each time with a count of 2.
   - The process list was not recorded at those moments. Two processes were running then: prompt 43's drat-trim (pid 73585) and one of my own waiting commands, whose text contained the solver's log file name. Together they account for the count, but this is an inference.
   - The checks started 38 s and 24 s later. Monitoring commands after 04:50 avoid the three words.

## 8. Where the large files are

| Location | Contents | Bytes |
|---|---|---|
| `/Volumes/Untitled/conway_certs_20261104/rNN/`, 17 draft types | Draft copies `Z2K_rNN.cnf.zst`, `.drat.zst`, `.core.cnf.zst` (md5 = listing; 472,805,154 bytes), the Mac core `Z2K_rNN.mac.core.cnf.zst` and the Mac check log | 477,266,319 |
| `/Volumes/Untitled/conway_certs_20261104/r12/` | `Z2K_r12.mac.drat.zst`, `Z2K_r12.mac.core.cnf.zst`, Kissat log, check log; since §12 also `Z2K_r12.cnf.zst` (4,790,466) | 123,801,289 |
| `/Volumes/Untitled/conway_certs_20261104/r10/` | `Z2K_r10.mac.drat.zst`, `Z2K_r10.mac.core.cnf.zst`, Kissat log, check log; since §12 also `Z2K_r10.cnf.zst` (4,790,469) | 368,157,030 |
| `~/conway_scratch/zenodo_recheck_20261029/` | r18 and r19: draft `.zst` copies, uncompressed Mac cores, 10-29 logs | 58,353,861 |
| `~/conway_scratch/z2_ktype_20261029/Z2K_r10.cnf`, `Z2K_r12.cnf` | Lean export CNFs used for the re-solves, uncompressed, sha256 = note 30 | 36,611,116 each |
| `~/conway_scratch/ktype_cores_20261030/Z2K_r10.core.cnf.zst` | Core of the omarchy CaDiCaL proof of r10 | 1,607,259 |
| `~/conway_scratch/ktype_certs_20261104/` | Scripts, `status.log`, `results.jsonl`, JSON intermediates | 1,154,631 |
| Zenodo draft 23763227 (unpublished) | 63 files for 21 types since §12. Before: 57 files, 19 types, nothing for r10 or r12 (525,998,753 bytes) | 1,017,557,253 |
| omarchy `~/conway_kit/z2_ktype_20261029/` | Logs and sha256 files. In `zen/`, the r10 and r12 CaDiCaL proofs with their CNF and core, as `.zst` files (§11) | 250,546,536 + 84,592,717 (the two proofs) |

The external volume is exFAT, and macOS added 112 `._*` metadata files there. They belong to no type and can be ignored. The sha256 and md5 of every `.zst` file are in `proofs/z2_ktype/manifest.json`.

## 9. Status

| Item | State | Evidence |
|---|---|---|
| `cnfZ2K r` for the 17 types r08, r09, r11, r13–r17, r20–r28 | **PROVED** at CNF scope: draft proof, Mac check 2026-11-05 | §2, `proofs/z2_ktype/rNN/` |
| `cnfZ2K 18`, `cnfZ2K 19` | **PROVED** at CNF scope: draft proof, Mac check 2026-10-29 | §5 |
| `cnfZ2K 12` | **PROVED** at CNF scope: Mac Kissat proof, Mac check 2026-11-05, in the draft since 2026-11-05 | §4, §12 |
| `cnfZ2K 10` | **PROVED** at CNF scope: Mac Kissat proof, Mac check 2026-11-05, in the draft since 2026-11-05 | §4, §12 |
| omarchy CaDiCaL proofs of r10 and r12 | omarchy log only: not in the draft and not on the Mac. The files are on omarchy, with the sha256 of omarchy's hash lists (§11) | §4, §6, §11 |
| Bridge `noInvolution_of_ktype_cnfs` | PROVED (choice-free) as an implication, axioms [propext, Quot.sound], as recorded in note 30; not checked again here | note 30 |
| `cnfZ2K r` for r00–r07 | **PENDING**. The 3 h runs of note 31 are EXPLORED | note 31 |
| hZ2 | **PENDING** | |

## 10. Files Antonio may want to commit

All of these are new and untracked, and none is over 5 MB. Whether and when to commit them is Antonio's decision.

- `docs/hz2_paths/54_ktype_certificates.md` (this note)
- `proofs/z2_ktype/README.md`
- `proofs/z2_ktype/manifest.json`
- `proofs/z2_ktype/zenodo_23763227_listing.tsv`
- `proofs/z2_ktype/audit_manifest.json`, a copy. The original stays untracked in the main checkout's `proofs/z2_ktype/`, which was copied, not moved.
- `proofs/z2_ktype/omarchy_zen/provenance.txt`
- `proofs/z2_ktype/omarchy_drat/status.log`
- `proofs/z2_ktype/mac_recheck_20261029/recheck.sh`, `status.log`, `provenance.txt`
- `proofs/z2_ktype/rNN/` for r08–r28, 92 files:
  - the omarchy solve log, check log and sha256 file of each type (63);
  - the Mac check log of each type (21);
  - the `try1` logs of r12 and r19 (4);
  - the Kissat log and Mac sha256 list of r10 and r12 (4).

Not for the repository: the proofs, CNFs and cores listed in §8.

`docs/hz2_paths/31_ktype_triage.md` has uncommitted edits made before prompt 42 (§7 item 1). This note did not touch them, and committing them is a separate decision.

## 11. Check after the run

Claude Code checked this note against the files on 2026-11-05. The check was read-only and ran no solver or drat-trim. The scripts and their output are in `~/conway_scratch/ktype_certs_check_20261105/` (`run_all.sh`, `output_20261105T062327.txt`). The last run of `run_all.sh` went from 06:23:27 to 06:24:16.

Recomputed from the files, and found as this note states:
- The 21 Mac check logs each have exactly one result line, `s VERIFIED`, once carriage returns are stripped. The exit code is 0 in `status.log` for the 19 checks of 2026-11-05, and in `mac_recheck_20261029/status.log` for r18 and r19.
- The core counts of §2 agree with note 31 for the 19 draft proofs, and every check log reports the clause count of note 30. The 17 Mac cores have the sha256 of the draft cores and of the core lines in omarchy's hash files.
- For the 17 types, the draft `.cnf.zst` and `.drat.zst` files decompress to the sha256 in omarchy's hash files, and each proof also to the `drat sha256` of its `CNF_OK` line. The CNF hashes in omarchy's hash files and in the `CNF_OK` lines equal note 30 §3.
- The r10 and r12 figures of §4: Kissat results, exit codes, conflicts, cores and RAT counts, the hashes of the kept `.mac.drat.zst` files, and the note 30 hash of the Lean export CNFs.
- The quotations and times of §6, the gate fields and `ROUNDTRIP` lines of `status.log`, and the conflict counts of the 21 omarchy solve logs.
- The counts in §8 and §10: 93 files and 959,643,703 bytes on the external volume, 92 files under `rNN/`, none over 5 MiB.
- The git facts of §7 item 1.
- The Zenodo token occurs in no file under `~/conway_scratch/ktype_certs_20261104/` or `proofs/z2_ktype/`, in this note, or in the agent's transcript. `zen_get.py` sends only GET requests.
- On omarchy, no file under `~/conway_kit` changed after 02:35 outside `z2_sparse_eval_20261102` and `ta_split_b0_20261105`.

One addition. The omarchy CaDiCaL proofs of r10 and r12 still exist, in `~/conway_kit/z2_ktype_20261029/zen/`: `Z2K_r10.drat.zst` (250,546,536 bytes) and `Z2K_r12.drat.zst` (84,592,717 bytes), next to their `.cnf.zst` and `.core.cnf.zst`. All six files, compressed and decompressed, have the sha256 listed in `Z2K_r10.sha256` and `Z2K_r12.sha256`. The decompressed proofs have 543,289,954 and 201,124,103 bytes, the byte counts that omarchy's drat-trim reports reading in its VERIFIED checks of 2026-10-29. They were not checked again with drat-trim. They keep the label "omarchy log only" of prompt 42 §3, because no check of them ran on this Mac. The files needed to complete the draft, or to check them here, do exist.

One figure is out of date: §8 gives 1,154,631 bytes for `~/conway_scratch/ktype_certs_20261104/`, and at 06:23 it held 1,155,339 bytes in 167 files.

## 12. Zenodo upload and commit, 2026-11-05

On 2026-11-05 Antonio asked to add to the draft only files that are verified. Claude Code added the Mac files of r10 and r12, whose proofs were checked on this Mac (§4). The omarchy CaDiCaL proofs of r10 and r12 were not added, because no check of them ran on this Mac (§11).

- Script and logs: `~/conway_scratch/zenodo_upload_20261105/` (`zen_put.py`, `expected.sha256`, `put.log`, `info_before.json`, `listing_after.json`). The script reads the deposition and refuses to upload unless it is an unsubmitted draft. It also refuses any file whose name is already in the draft or whose sha256 differs from `expected.sha256`. It uploads with PUT to the draft's bucket and compares Zenodo's md5 and size with the local file. It makes no publish, delete, metadata or new-version call.
- CNFs: `Z2K_r10.cnf.zst` and `Z2K_r12.cnf.zst` were compressed on the Mac (`zstd -19`) from the Lean export `~/conway_scratch/z2_ktype_20261029/Z2K_rNN.cnf`, and each decompresses to the note 30 sha256. They are not byte-identical to omarchy's `.cnf.zst` files of the same name, which are not in the draft.
- Expected hashes: `proofs/z2_ktype/rNN/Z2K_rNN.mac.sha256` for the four `.mac.*.zst` files, and for the two `.cnf.zst` files their sha256 after the decompression check.
- The upload ran from 11:49:05 to 11:51:55 CET. All six files ended `UPLOADED_MD5_OK`:

| File | Bytes | md5 |
|---|---|---|
| `Z2K_r10.cnf.zst` | 4,790,469 | `20339ac16f9572382e0e8d3027f30117` |
| `Z2K_r10.mac.drat.zst` | 361,851,335 | `4d9aa154a3aca7ea131a714fe4333371` |
| `Z2K_r10.mac.core.cnf.zst` | 1,269,452 | `fb51ae8e76638c5e1efae68e29c34bab` |
| `Z2K_r12.cnf.zst` | 4,790,466 | `857123e5673665f9e2251e33344a3b1c` |
| `Z2K_r12.mac.drat.zst` | 117,767,266 | `7f23e79e5418669ee3e25e0257dd9d2d` |
| `Z2K_r12.mac.core.cnf.zst` | 1,089,512 | `fa3e1caf921d69e55eeb76638fe94bff` |

- A second listing after the upload is `proofs/z2_ktype/zenodo_23763227_listing_after_upload.tsv`: 63 files for 21 types, 1,017,557,253 bytes. The 57 earlier files have the same names, sizes and md5. The draft is still `unsubmitted`, and nothing was published.
- The proofs and cores keep the `.mac.` names of `Z2K_rNN.mac.sha256` and `manifest.json`, so they cannot be taken for the CaDiCaL proofs `Z2K_rNN.drat.zst` of note 31.
- Not changed: the draft's description says each certificate comes from "CaDiCaL 2.1.3 `s UNSATISFIABLE`", and that each instance comes with "the solver and checker logs, and sha256 hashes", which the draft does not hold (note 31 §5 item 2). Editing the description is Antonio's decision. `manifest.json` was built before the upload: its `zenodo` block lists 57 files and its `zenodo_files` field is null for r10 and r12.
- The token appears in no file under `~/conway_scratch/zenodo_upload_20261105/`.

The files of §10, the new listing and this section were committed on 2026-11-05. Nothing was pushed.
