# proofs/z2_ktype: certificates for the K-type CNFs r08–r28

This directory holds the evidence for the refutations of the 21 dense K-type CNFs `cnfZ2K r`, r = 08–28. The CNFs are defined in note 30 and `Conway/Z2KType.lean`, and the bridge to hZ2 is `noInvolution_of_ktype_cnfs`. Prompt 42 collected the files and rechecked them on the Mac on 2026-11-05. The full record is `docs/hz2_paths/54_ktype_certificates.md`.

Every file here is small: a log, a hash list or a listing. The proofs are stored outside the repository (see "Large files").

hZ2 is **PENDING**. The bridge also needs refutations of r00–r07. Update 2026-11-20: r07 is refuted (note 75, `proofs/z2_r07_sym/`) and r06 is refuted (note 76, `proofs/z2_r06_sym/`); r00–r05 have none.

## Contents

| Path | What it is | Where it came from |
|---|---|---|
| `manifest.json` | One entry per type. Fields: the CNF sha256 and whether it matches note 30; md5 and sha256 of each `.zst`; core sha256 and clause count; solver and version; solve verdict; check verdict and exit code; machine and date of each check; storage; state | Built by prompt 42 from the files below, before the upload of note 54 §12: its Zenodo fields list 57 files and nothing for r10 or r12 |
| `rNN/Z2K_rNN.solve.log` | CaDiCaL 2.1.3 solve log of the run that wrote the omarchy DRAT proof | omarchy `~/conway_kit/z2_ktype_20261029/zen/`. For r10 and r12, copied from the main checkout's `proofs/z2_ktype/`, byte-identical to `zen/` |
| `rNN/Z2K_rNN.check.log` | omarchy drat-trim log for that proof | Same |
| `rNN/Z2K_rNN.sha256` | omarchy sha256 of the CNF, the proof, the core and the three `.zst` files | Same |
| `rNN/Z2K_rNN.mac.check.log` | drat-trim log of the Mac check | This Mac. r18 and r19 from 2026-10-29, the rest from 2026-11-05 |
| `rNN/Z2K_rNN.try1.*.log` | First attempts, discarded. r12: the proof was corrupt. r19: a grep bug deleted the proof | omarchy `~/conway_kit/z2_ktype_20261029/drat/` |
| `r10/`, `r12/`: `Z2K_rNN.mac.kissat.log`, `Z2K_rNN.mac.sha256` | Mac Kissat re-solve: the solver log, and the sha256 of the CNF, the proof, the core and their `.zst` files | This Mac, 2026-11-05 |
| `omarchy_zen/provenance.txt` | Provenance of the omarchy run | omarchy `zen/` |
| `omarchy_drat/status.log` | SOLVED, CHECKED and UPLOADED events of the omarchy DRAT runs | omarchy `drat/` |
| `mac_recheck_20261029/` | `recheck.sh`, `status.log` and `provenance.txt` from the 2026-10-29 Mac recheck of r18 and r19. That `provenance.txt` is a copy of the omarchy one | `~/conway_scratch/zenodo_recheck_20261029/` |
| `audit_manifest.json` | r10/r12 summary written 2026-11-02, before this check | Copy from the main checkout's `proofs/z2_ktype/` |
| `zenodo_23763227_listing.tsv` | Name, size and md5 of every file in Zenodo draft 23763227 before the r10/r12 upload: 57 files | Zenodo API, 2026-11-05 02:38 |
| `zenodo_23763227_listing_after_upload.tsv` | The same after the r10/r12 upload: 63 files | Zenodo API, 2026-11-05 11:52 (note 54 §12) |

## Large files (not in the repository)

| Location | Contents | Bytes |
|---|---|---|
| `/Volumes/Untitled/conway_certs_20261104/rNN/`, 17 draft types | Draft copies `Z2K_rNN.cnf.zst`, `.drat.zst`, `.core.cnf.zst` (md5 = listing), the Mac core `Z2K_rNN.mac.core.cnf.zst`, the Mac check log | 477,266,319 |
| `/Volumes/Untitled/conway_certs_20261104/r12/` | Mac Kissat proof `Z2K_r12.mac.drat.zst`, its core `Z2K_r12.mac.core.cnf.zst`, the compressed Lean export `Z2K_r12.cnf.zst`, Kissat log, check log | 123,801,289 |
| `/Volumes/Untitled/conway_certs_20261104/r10/` | Mac Kissat proof `Z2K_r10.mac.drat.zst`, its core `Z2K_r10.mac.core.cnf.zst`, the compressed Lean export `Z2K_r10.cnf.zst`, Kissat log, check log | 368,157,030 |
| `~/conway_scratch/zenodo_recheck_20261029/` | r18 and r19: draft `.zst` copies, uncompressed Mac cores, 10-29 logs | 58,353,861 |
| `~/conway_scratch/z2_ktype_20261029/Z2K_r10.cnf`, `Z2K_r12.cnf` | Lean export CNFs used for the r10 and r12 re-solves, uncompressed, sha256 = note 30 | 36,611,116 each |
| `~/conway_scratch/ktype_cores_20261030/Z2K_r10.core.cnf.zst` | Core of the omarchy CaDiCaL proof of r10 | 1,607,259 |
| Zenodo draft 23763227, unpublished | 63 files for 21 types since 2026-11-05 (note 54 §12): the 57 earlier files, plus `Z2K_rNN.cnf.zst`, `Z2K_rNN.mac.drat.zst` and `Z2K_rNN.mac.core.cnf.zst` for r10 and r12 | 1,017,557,253 |
| omarchy `~/conway_kit/z2_ktype_20261029/zen/` | CaDiCaL proofs of r10 and r12 (`Z2K_r10.drat.zst`, `Z2K_r12.drat.zst`) with their `.cnf.zst` and `.core.cnf.zst`, sha256 = omarchy's hash lists (note 54 §11) | 250,546,536 + 84,592,717 (the two proofs) |

The external volume is exFAT, and macOS added `._*` metadata files there. Ignore them. The sha256 and md5 of every `.zst` file are in `manifest.json`.

## How to recheck one type

```bash
X=/Volumes/Untitled/conway_certs_20261104/rNN
zstd -d $X/Z2K_rNN.cnf.zst -o $X/Z2K_rNN.cnf
shasum -a 256 $X/Z2K_rNN.cnf     # must equal note 30 §3
zstd -d $X/Z2K_rNN.drat.zst -o $X/Z2K_rNN.drat
nice -n 10 ~/conway_scratch/tools/drat-trim/drat-trim $X/Z2K_rNN.cnf $X/Z2K_rNN.drat \
  -t 50000 -c $X/Z2K_rNN.mac.core.cnf > Z2K_rNN.mac.check.log 2>&1; echo "rc=$?"
tr -d '\r' < Z2K_rNN.mac.check.log | grep '^s '
rm $X/Z2K_rNN.cnf $X/Z2K_rNN.drat
```

Notes on the other types:
- r18 and r19: the `.zst` files are in `~/conway_scratch/zenodo_recheck_20261029/`.
- r10 and r12: decompress `Z2K_rNN.cnf.zst` and the Mac proof `Z2K_rNN.mac.drat.zst`, from the external volume or the draft. The Lean-export CNF `~/conway_scratch/z2_ktype_20261029/Z2K_rNN.cnf` is the same file.
- The scripts used are in `~/conway_scratch/ktype_certs_20261104/scripts/`: `check_one.sh`, `solve_one.sh` and `check_resolved.sh`.

## Verdict rule

A check counts as VERIFIED only if two things hold: the result line, with carriage returns stripped, is `s VERIFIED`, and drat-trim exits 0. Both are needed because of three drat-trim quirks:
- it prints its result line with a leading `\r`;
- it exits 0 after `s TIMEOUT`;
- it exits 1 on its "trivial UNSAT" path even though that path prints `s VERIFIED`.

`s NOT VERIFIED` with exit 1 counts as NOT VERIFIED, and any other combination as INCONCLUSIVE.

The tools:
- drat-trim: `~/conway_scratch/tools/drat-trim/drat-trim`, commit 2e3b2dc, sha256 `42a69f9a17bcd58001676abf02d58992bd0ede58410a467dda07a350fec498c9`.
- Kissat: `/opt/homebrew/bin/kissat`, version 4.0.4, sha256 `133a270aeea70311365efaf5a243f14bfedde4c74606220b9896119de8c561c3`.

## Status

| Types | State |
|---|---|
| r08, r09, r11, r13–r17, r20–r28 (17) | **PROVED** at CNF scope: Zenodo draft proof, Mac check 2026-11-05, core byte-identical to omarchy's |
| r18, r19 | **PROVED** at CNF scope: Zenodo draft proof, Mac check 2026-10-29 (filed, not rechecked; see note 54 §5) |
| r10, r12 | **PROVED** at CNF scope: Mac Kissat 4.0.4 proof, Mac check 2026-11-05, in the draft since 2026-11-05 (note 54 §12). The omarchy CaDiCaL proofs of note 31 are omarchy log only: they are not in the draft and not on the Mac. Their files are on omarchy, `~/conway_kit/z2_ktype_20261029/zen/` (note 54 §11) |
| r06, r07 | Refuted outside this family: symmetry certificates over the v2 files, cubes **PROVED** at CNF scope, Lean bridges **PROVED** (choice-free) as implications (notes 75, 76; `proofs/z2_r07_sym/`, `proofs/z2_r06_sym/`) |
| r00–r05 | **PENDING**: no refutation |
| hZ2 | **PENDING** |

"PROVED at CNF scope" means the solver log ends with `s UNSATISFIABLE` and drat-trim returned `s VERIFIED` with exit code 0, for a CNF with the note 30 sha256. Each row certifies one CNF, not hZ2.
