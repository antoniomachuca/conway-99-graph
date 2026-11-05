# Path 31. Triage of the 29 K-type CNFs, and DRAT certificates for the easy ones

Date: 2026-10-29. Branch feat/hz2-cube-and-conquer. Coordinator of prompt 25, Track B stage 2,
widened by Antonio ("triage all 29 K-types once", plus the no-cut variants of cubes 0, 282, 918;
DRAT reruns of the easy ones approved; VERIFIED certificates to Zenodo, local copies deleted).
Machine: omarchy. Files: the v1 family of note 30 (`cnfZ2K r`, Conway/Z2KType.lean, commit
0191537). The v2/v3 families of notes 32 ff. were not run.

## Short answer

21 of the 29 `cnfZ2K r` are PROVED at CNF scope: CaDiCaL 2.1.3 `s UNSATISFIABLE`, drat-trim
`s VERIFIED` with exit code 0, on the Lean-exported file (sha256 equal to note 30 §3). They are
r08–r28 (every K-type with |K| ≥ 4 kind-2 edge-pairs). Through `noInvolution_of_ktype_cnfs`
(PROVED (choice-free), axioms [propext, Quot.sound]) hZ2 now follows from the refutations of
the remaining 8 sparse CNFs: r00–r07 (|K| ≤ 3: ∅, P2, P3, 2P2, C3, P4, P2+P3, 3P2). The Lean bridge
still needs all 29 hypotheses; no new Lean statement was made. r00–r07 reached the 3 h cap
without a verdict (EXPLORED). Reruns of r10 (3,226,693 conflicts, 3,077 s; check 6,954 s, core 345,342)
and r12 (1,122,939 conflicts, 1,505 s; check 1,586 s, core 314,372) are both VERIFIED (rc 0) on
omarchy. Those two proofs never reached the Zenodo draft. The draft's certificates for r10 and
r12 are Mac Kissat proofs, added on 2026-11-05 (correction in §3). All 21 dense K-types
(|K| ≥ 4) are now certified. hZ2 stays PENDING (8 sparse K-types unrefuted).

## 1. Setup

- Run dir: omarchy `~/conway_kit/z2_ktype_20261029` (provenance.txt, status.log,
  drat/status.log, logs/, scripts build.sh, one.sh, run.sh, drat_one{,2,3}.sh, auto_drat.sh,
  zen_*.sh).
- Inputs: Z2K_base.cnf, cut_tail.cnf and the 29 unit files were copied from the Mac export
  (`~/conway_scratch/z2_ktype_20261029`); build.sh rebuilt `header + base + tail + units`. All
  60 sha256 of note 30 §3 matched, on the Mac (`shasum -c`) and on omarchy (`sha256sum -c`).
- No-cut variants (`header + base + units`): Z2K_r00_nocut, Z2K_r18_nocut, Z2K_r19_nocut. They
  have no Lean statement; they only measure the effect of the cut tail.
- Triage: CaDiCaL 2.1.3 (`~/conway_kit/tools/cadical2/build/cadical`), `-t 10800`, no DRAT,
  nice 10, 8 in parallel, started 2026-10-29 11:58, queue done 16:30.
- DRAT reruns: same solver writing a binary DRAT proof, then
  `drat-trim cnf proof -t 50000 -c core`. Verdict VERIFIED only if the CR-stripped log line is
  `s VERIFIED` and drat-trim exits 0 (drat_one3.sh, see §5).
- Cube ↔ type: `kcubes.py` orders the 21 kind-2 units lexicographically on vertex pairs, as the
  Lean `repTab`. Cube 0 = r00 (∅), cube 282 = r19 (P5+P2), cube 918 = r18 (P6). With that order
  the 29 `repTab` rows are 29 pairwise non-isomorphic graphs of max degree ≤ 2.

## 2. Results

|K| = number of kind-2 edge-pairs. Triage = the no-DRAT run. Conflicts and wall from status.log.

| r | K | \|K\| | Triage | Conflicts | Wall (s) | DRAT check | Core (clauses) | State |
|---|---|---|---|---|---|---|---|---|
| 00 | ∅ | 0 | no verdict | 4,340,278 | 10,800 | – | – | EXPLORED |
| 01 | P2 | 1 | no verdict | 3,638,968 | 10,800 | – | – | EXPLORED |
| 02 | P3 | 2 | no verdict | 3,955,524 | 10,800 | – | – | EXPLORED |
| 03 | 2P2 | 2 | no verdict | 3,754,823 | 10,800 | – | – | EXPLORED |
| 04 | C3 | 3 | no verdict | 4,778,996 | 10,800 | – | – | EXPLORED |
| 05 | P4 | 3 | no verdict | 3,513,936 | 10,800 | – | – | EXPLORED |
| 06 | P2+P3 | 3 | no verdict | 4,137,718 | 10,801 | – | – | EXPLORED |
| 07 | 3P2 | 3 | no verdict | 3,633,974 | 10,800 | – | – | EXPLORED |
| 08 | C3+P2 | 4 | UNSAT | 686,004 | 1,305 | VERIFIED | 60,899 | PROVED (CNF) |
| 09 | C4 | 4 | UNSAT | 47,302 | 90 | VERIFIED | 14,547 | PROVED (CNF) |
| 10 | P5 | 4 | UNSAT (rerun) | 3,226,693 | 3,077 | VERIFIED (rc 0, 6954s) | 345,342 | PROVED (CNF) |
| 11 | P2+P4 | 4 | UNSAT | 227,474 | 749 | VERIFIED | 109,195 | PROVED (CNF) |
| 12 | 2P3 | 4 | UNSAT (rerun) | 1,122,939 | 1,505 | VERIFIED (rc 0, 1586s) | 314,372 | PROVED (CNF) |
| 13 | 2P2+P3 | 4 | UNSAT | 26,980 | 104 | VERIFIED | 31,099 | PROVED (CNF) |
| 14 | C3+P3 | 5 | UNSAT | 24,095 | 90 | VERIFIED | 17,670 | PROVED (CNF) |
| 15 | C3+2P2 | 5 | UNSAT | 29,251 | 108 | VERIFIED | 46,460 | PROVED (CNF) |
| 16 | C4+P2 | 5 | UNSAT | 43,444 | 160 | VERIFIED | 53,955 | PROVED (CNF) |
| 17 | C5 | 5 | UNSAT | 726,213 | 1,835 | VERIFIED | 285,700 | PROVED (CNF) |
| 18 | P6 | 5 | UNSAT | 172,539 | 338 | VERIFIED | 215,802 | PROVED (CNF) |
| 19 | P2+P5 | 5 | UNSAT | 30,973 | 60 | VERIFIED | 62,326 | PROVED (CNF) |
| 20 | P3+P4 | 5 | UNSAT | 33,050 | 145 | VERIFIED | 51,961 | PROVED (CNF) |
| 21 | 2C3 | 6 | UNSAT | 32,477 | 118 | VERIFIED | 41,697 | PROVED (CNF) |
| 22 | C3+P4 | 6 | UNSAT | 39,687 | 113 | VERIFIED | 41,442 | PROVED (CNF) |
| 23 | C4+P3 | 6 | UNSAT | 33,188 | 115 | VERIFIED | 38,535 | PROVED (CNF) |
| 24 | C5+P2 | 6 | UNSAT | 39,644 | 112 | VERIFIED | 87,589 | PROVED (CNF) |
| 25 | C6 | 6 | UNSAT | 142,905 | 427 | VERIFIED | 152,746 | PROVED (CNF) |
| 26 | P7 | 6 | UNSAT | 39,259 | 150 | VERIFIED | 109,468 | PROVED (CNF) |
| 27 | C3+C4 | 7 | UNSAT | 26,179 | 88 | VERIFIED | 26,376 | PROVED (CNF) |
| 28 | C7 | 7 | UNSAT | 81,901 | 189 | VERIFIED | 205,795 | PROVED (CNF) |

All cores out of 1,904,431–1,904,434 clauses; every check reported 0 RAT lemmas. "no verdict":
CaDiCaL stopped at `-t 10800` with exit 0 and no `s` line.

No-cut comparison (EXPLORED, one run each):

| Instance | With cuts | Without cuts | Ratio of conflicts |
|---|---|---|---|
| r19 (cube 282) | 30,973 conflicts, 60 s | 74,221 conflicts, 89 s | 2.4 |
| r18 (cube 918) | 172,539, 338 s | 454,252, 795 s | 2.6 |
| r00 (cube 0) | no verdict, 4,340,278 | no verdict, 3,216,560 (try 2) | not comparable |

The cut tail roughly halves the conflicts on the two instances that finish. That is two runs, not
a measurement of the cuts in general. On r00 neither variant finishes in 3 h.

## 3. Certificates

Zenodo draft deposition 23763227 (https://zenodo.org/deposit/23763227), **not published**. Per
type: `Z2K_rNN.drat.zst` (binary DRAT), `Z2K_rNN.cnf.zst`, `Z2K_rNN.core.cnf.zst`. After every
upload the draft's file listing was compared with the local files (size and md5) before the
local copies on omarchy were deleted. The solve and check logs, the per-type sha256 files
(CNF, proof, core, compressed files) and provenance.txt stay on omarchy in `zen/` and `drat/`;
they will go to the draft as one archive (§5, Zenodo limit). Check: `zstd -d`, then
`drat-trim Z2K_rNN.cnf Z2K_rNN.drat`.

Hash spot checks: each uploaded CNF's sha256 equals the note 30 manifest (checked by
zen_stage.sh against manifest.full.sha256 for r08, r11, r17, r22–r28, and by hand for r09,
  r13–r16, r18–r21).

**Correction, 2026-11-05 (note 54 §6).** The first paragraph of this section does not hold for
r10 and r12. Their omarchy checks ended on 10-29 at 17:43 CET (r12) and 21:13 CET (r10), after
the last change to the draft (16:53 CET). Their proofs were staged in `zen/` but never uploaded:
on 2026-11-05 the draft held 57 files for 19 types and none for r10 or r12. Those CaDiCaL proofs
are still in omarchy's `zen/` and were not checked on the Mac. On 2026-11-05 both CNFs were
solved again on the Mac with Kissat 4.0.4, and the new proofs were checked there (`s VERIFIED`,
exit code 0; note 54 §4). The same day these files went to the draft: `Z2K_rNN.cnf.zst`,
`Z2K_rNN.mac.drat.zst` and `Z2K_rNN.mac.core.cnf.zst` for r = 10, 12 (note 54 §12).

## 4. Incidents

- r00_nocut try 1: SIGTERM (rc 143) at 4,699 s from an unknown sender. CaDiCaL logged
  `raising signal 15`. The journal 13:00–13:20 shows no OOM event and no login. The other runs
  were untouched. It counts for nothing; try 2 ran to the cap.
- r10: SIGSEGV (rc 139) at 5,537 s, 467 MB peak. It counts for nothing (single-bit RAM error
  found on omarchy 2026-10-22). Rerun started 16:52 (triage, no DRAT).
- r12: the DRAT run reproduced `s UNSATISFIABLE` (1,122,890 conflicts, the same count as the
  triage run), but drat-trim stopped at byte 109,751,259 of 201,132,355 with "wrong binary
  prefix, stop reading proof", then "ERROR: no conflict", `s NOT VERIFIED`, exit 1. The proof file
  was corrupt. Cause unconfirmed; the RAM fault is one candidate. The proof was deleted as
  FAILED. DRAT rerun started 16:52.
- r19 try 1: drat-trim printed `\rs VERIFIED` (leading carriage return). The first script's
  `grep '^s '` missed it and deleted the proof. Try 2 produced a proof of the same size (48,899,702 bytes)
  and the same core, and was kept. Fixed in drat_one2.sh (CR strip) and drat_one3.sh (§5).

## 5. Lessons and proposed corrections

1. drat-trim result parsing: the result line starts with `\r`; strip CRs before matching. Its
   exit code is 0 only on success and 1 on any failure, including its "trivial UNSAT" path, which
   still prints `s VERIFIED`; it also exits 0 after `s TIMEOUT` and MEMOUT. drat_one3.sh counts
   VERIFIED only for text match AND rc 0, and deletes a proof only for `s NOT VERIFIED` AND rc 1;
   anything else is INCONCLUSIVE and the proof is kept. Worth adding to AGENTS.md §2/§3.
2. Zenodo allows 100 files per record. With 6 files per type the draft hit the limit at r25. The
   49 small files were removed from the draft (each had an md5-identical local copy) and will be
   replaced by one archive; three files per type fit all 29 types.
3. omarchy `ssh host 'cmd &'` keeps the ssh session open; `(setsid nohup … &)` in a subshell
   returns at once.

## 6. Status

| Item | State |
|---|---|
| `cnfZ2K r` for r ∈ {08–28} (21 CNFs, all \|K\| ≥ 4) | PROVED at CNF scope (CaDiCaL + drat-trim `s VERIFIED`, rc 0) |
| Bridge `noInvolution_of_ktype_cnfs` | PROVED (choice-free) as an implication, [propext, Quot.sound] |
| `cnfZ2K r` for r ∈ {00–07} (8 sparse CNFs) | EXPLORED (3 h, no verdict) |
| `cnfZ2K 10`, `cnfZ2K 12` | PROVED at CNF scope. The omarchy rerun proofs were verified on omarchy, staged in `zen/` and never uploaded. Mac Kissat proofs, verified on the Mac, are in the draft since 2026-11-05 (§3) |
| No-cut runs (r00, r18, r19) | EXPLORED |
| hZ2 | PENDING (8 sparse K-type CNFs unrefuted) |
