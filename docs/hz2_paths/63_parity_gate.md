# Note 63. Gate 0 of proof-producing parity solving: tool chain verified, search gate failed

Date: 2026-11-06. Session: three subagents of Antonio's Mistral Vibe team (scout, gate
runner, adversarial auditor), all on the same model with a rigour profile, coordinated
from the advisory session. Machine: the Mac (Apple M2, 8 cores, 16 GiB), one solver at a
time, `nice -n 10`, `pgrep` before every run, ≥6 GiB free checked. The repo was **read
only** for the whole session: no file of the repository was created or edited by this
session except this note. Nothing ran on omarchy, nothing ran under ssh, and **no SAT
solver ran on r00–r07 or on any K-type CNF**: the gate runs entirely on the note 56
instances (N1, P1) of the even-block campaign. Scratch: `~/conway_scratch/parity_gate_p50/`
(briefings, `INFORME_SCOUT.md`, `LOG.md`, `gate/`, `audit/`).

Status of hZ2: **PENDING**. This note changes no state. Its operative outcome is the
closure, under the rule signed before the run, of the SAT track on r00–r07 **for this
phase of the project**.

## 1. What was asked

Gate 0 for proof-producing parity reasoning, the one solver class this project had never
tried, after three independent CDCL failures on parity-refutable instances: `gate_N`
(Kissat: `s UNKNOWN` at 6 h, 92 M conflicts, 2026-11-06), and the N1/P1 gate drives of
note 56 (Kissat and CP-SAT: no verdict at 1,800 s). Two tools were in scope:
CryptoMiniSat with Gauss–Jordan elimination (Soos & Bryant, arXiv:2304.04292) and PGPBS
(Bryant, Biere & Heule, TACAS 2022).

## 2. Scoping (scout): the chain exists and is verifiable

- **CryptoMiniSat 5.16.0** (tag `release/v5.16.0`, commit `2bf89cfb`, built arm64;
  sha256 `f7ba41a8…c434`) natively writes **XLRUP** proofs. No released CryptoMiniSat
  contains the TBUDDY code path of the paper; the release path is Gauss justifications
  in XLRUP, which is enough. PGPBS is secondary here: it is unsat-only and its bundled
  `lrat-check` prints "VERIFIED" on an empty clause, so it is not a verdict source.
- **Checker:** `cake_xlrup` of `meelgroup/frat-xor` (commit `18cd6bc1`; binary compiled
  from the CakeML-generated assembly, sha256 `2cc8459d…1074`), formally verified. Two
  traps, both confirmed empirically: (i) it returns rc 0 **also on failure**, so a
  verdict is only `grep -c '^s VERIFIED UNSAT$' == 1`; (ii) the checker requires the
  DIMACS header to declare the total of clauses + XOR lines, so instances built by
  `cat CNF xors` need the header line normalized (only line 1; solver and checker then
  read the same file, which is stronger than the plan).
- Known dead ends recorded: the classical `frat-rs` rejects the proofs of CryptoMiniSat
  ≥ 5.14.5 ("bad step 'x'"); `lrat-trim` rejects the PGPBS LRAT flavour; the classical
  `lrat-check` of Heule is untrustworthy (see above). `lrat_isa` (Isabelle/HOL, verified,
  built native arm64) is a working alternative checker for standard LRAT/LRUP. There is
  **no XLRUP→LRAT converter** today: a future kernel integration of this chain in Lean
  needs a new piece and the owner's amendment of AGENTS.md §2 (a SAT refutation state
  only exists for `drat-trim s VERIFIED`); neither is done here.

## 3. The gate, and its outcome

Instances (fingerprints against note 56 artefacts, `map.json`, and the scripts'
self-tests; sha256 prefixes, 16 hex):

| instance | file | vars / clauses | sha256 |
|---|---|---|---|
| N1 (option form of the P′ K-degree-3 system, k3_00) | `cnf/k3_00.cnf` | 391,482 / 1,650,714 | `71419031…fd95` |
| N1 orbit-value | `cnf/ov_k3_00.cnf` | 33,774 / 283,836 | `7e1c508a…f8715` |
| P1 (Γ₃ restricted, known point) | `cnf/gamma.cnf` | 158,590 / 631,191 | `6dac432c…a097` |
| P1 orbit-value | `cnf/ov_gamma.cnf` | 74,188 / 299,011 | `f3157b15…7703e` |

Injected XORs (mod-2 projections of the OPB rows, sound by the exact-count encoding;
the injection preserves every model of the CNF, and this was verified in two ways):
`k3_00_cms_xors.txt`, 51 lines over the variables of the note 56 parity certificate
(`e3beb235…e466`), aggregate 0 = 1 in GF(2); `gamma_cms_xors.txt`, 1,056 lines
(`26c01ce0…5ce4`), all true at the known point of P1.

**Half 1, parity refutation: PASSED.** N1 flat and N1 orbit-value with the 51 lines:
`s UNSATISFIABLE` with **0 conflicts** (14 s flat, 2 s ov; in the flat case CryptoMiniSat
recovered 1,455 further XORs from the clauses themselves, all inside the verified proof).
XLRUP proofs 262 MB (flat) and 12.6 MB (ov); `cake_xlrup` prints
`s VERIFIED UNSAT` on both, grep == 1. The negative control (corrupted proof) prints
`Checking failed` and gives grep == 0. EXPLORED. This is conditional on the injected
premises (AGENTS.md §3); N1 was refuted at CNF scope already by note 56, so the value of
this half is the **tool chain**, not a new mathematical result.

**Half 2, search: FAILED.** P1 flat and P1 orbit-value with the 1,056 lines,
`--maxtime 3600` each: both `s INDETERMINATE` (rc 15) at exactly the limit; conflicts
17,713,576 (flat) and 15,420,723 (ov); no `s SATISFIABLE` at any point; no model.
Against note 56, which reached 17.6 M conflicts in 1,800 s without XORs, the rates are
4,920 and 4,284 conflicts/s against 9,788 and 9,583: with double the budget the totals
are 1.006× and 0.897× of the baseline. **The injected parity information did not change
the scale of the search.** This is a statement about the gate, not about the system.

## 4. Adversarial audit

A separate subagent re-verified everything it could execute: all fingerprints (0
mismatches), byte-identical reconstruction of the four gate instances and of the two XOR
injectors from the OPBs, an independent re-derivation of the GF(2) aggregate 0 = 1,
independent evaluation of all 1,056 P1 lines at the known point (`violated 0` with the
repo's `rowcheck.py`), re-runs of `cake_xlrup` on both proofs (grep == 1) and of the
negative and corrupt controls (grep == 0), and the header diff (line 1 only). Verdict:
**SUSTAINED (the FAIL stands)**. Its findings were eight minor transcription errata in
the expedition log (sha suffixes, one timestamp, SLS figures); none touches the verdict.
It also re-checked the comparison rates and confirmed the timeout runs are genuine.

## 5. Status

| Item | State |
|---|---|
| Chain CryptoMiniSat (XOR/Gauss) → XLRUP → `cake_xlrup` on this Mac | EXPLORED, working end to end, with negative controls |
| N1 + 51 XOR: refutation with verified XLRUP proof | EXPLORED (conditional; 0 conflicts; tool demonstration) |
| P1 + 1,056 XOR: known-point search | EXPLORED: `s INDETERMINATE` at 1 h in both encodings |
| Gate 0 | **FAILED** (half 1 passed, half 2 failed) |
| Solver work on r00–r07 | **closed for this phase**, by the rule signed before the run |
| AGENTS.md §2 amendment (XLRUP/LRAT chains as CNF-scope verdicts) | not done; owner's decision, unchanged by this note |
| hZ2, r00–r07, δ(Δ) ≥ 1 | PENDING (unchanged) |

## 6. Process

Subagent briefings, the scout report, the gate report and the audit verdict are under
`~/conway_scratch/parity_gate_p50/` (read them there; nothing is duplicated here). The
gate kept the machine discipline the prompts of this project require. No commit was made
by the subagents; this note is the only repository write of the session.
