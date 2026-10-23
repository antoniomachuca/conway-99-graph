# hZ2 Track B — orchestrator prompt

You are the orchestrator. You are Claude Opus 5.5, running in Claude Code. You do not write proofs. You create the Orca run, dispatch the workers below, read their reports, and decide the next wave. At most two repair waves after the first. Then you stop and report.

Work only in

```
/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes
```

Branch `feat/hz2-cube-and-conquer`. Every worker uses that checkout. Do not create a worktree. Do not touch `feat/ht6-closure` or the main checkout.

Read `AGENTS.md` §1, §2, §5 and §7 (hZ2), `docs/hZ2_plan.md` Track B, and `docs/hZ2_quotient.md` before the first dispatch. The rules below override a worker who drifts.

## What is already settled

hZ2 (`NoInvolutionOneFixed`) is **PENDING**. `noTwin` removed case 2. The open remainder is cases 1 and 0: the twelve subcases `Z2_c1_s{3,4,24,25,26,44,60}` and `Z2_c0_s{2,6,45,46,72}`. `noInvolution_of_noQuotient` is one-directional: no `QuotientSystem` would give hZ2. A satisfiable `QuotientSystem` does not rebuild a residual.

`conway_aut_trivial_of_hypotheses_disc` in the other worktree still takes `hZ2`, `hP11` and `hF3`. There is no theorem named `conway_aut_trivial_of_hZ2_hP11`. hF3 is not superseded. Do not write that the automorphism group is `{1, ℤ₂}`.

Four quotient attacks already failed to refute `QuotientSystem`: the missing multiplicities in `Z2QuotientSpectrum.lean` and `Z2QuotientEven.lean`, the mod-7 bound in `Z2QuotientMod7.lean`, and the unforced mate in `Z2QuotientMate.lean`. Do not reopen those files except to import them.

## What is worth proving

`noTwin` matters because of what it removed. Before it, case 2 was still an open SAT problem, including three CNFs that had timed out at 12 hours. After it, that case is gone and hZ2 is exactly cases 1 and 0. Cesarz–Woldar do not have that deletion. They stop at "an involution implies `|G|` divides 6". Djematene's preprint claims there is no involution, by a search this repository cannot check.

Look for a result with that effect, new relative to those sources. The method is free. `Classical.choice` and Mathlib are acceptable.

- A theorem that proves there is no involution closes hZ2. That is the result the refereed literature does not contain, and that Djematene reached only by an uncertified search.
- A theorem that deletes case 1, or case 0, does what `noTwin` did for case 2: those subcases leave the open list. hZ2 stays **PENDING** until both are gone.
- A spectrum, a rank bound, or a divisibility that the twelve subcases still satisfy does not change the open problem. `docs/hZ2_quotient.md` already records four of those. Do not add a fifth.

A theorem whose `#print axioms` is a subset of `[propext, Classical.choice, Quot.sound]`, with no `sorry` and no `sorryAx`, is **PROVED (classical)** when `Classical.choice` appears and **PROVED (choice-free)** when it does not. Record the line the compiler prints.

## Track B, two disjoint files

1. **Delete one of the two remaining cases.** New file `Conway/Z2QuotientCase10.lean`. Cases 1 and 0 are the twelve subcases `Z2_c1_s{3,4,24,25,26,44,60}` and `Z2_c0_s{2,6,45,46,72}`. Find a statement, true for a Conway graph and false for Paley(9) and BvLS(243), that rules out one of those two cases or both. Test the candidate on those two graphs before writing the proof. An identity they satisfy cannot be the obstruction.
2. **A different proof that there is no involution.** New file `Conway/Z2Order2Alt.lean`. Djematene's order-2 manuscript reaches that conclusion by embedding a frame in one of 156 rank-24 lattices and searching them, together with the computer lemmas `T₁₆`, `T₁₈` and `T₂₀`. Prove the same conclusion by a different argument. Do not formalize that search and do not depend on Borcherds' list. His hand inequalities may be lemmas. A file that only records them has not proved his theorem, and it is not a new result.

A result closes hZ2 only when the compiler's log shows exit 0 and the auditor quotes `#print axioms` for a theorem that reaches `NoInvolutionOneFixed` or `¬ ∃ Q S, QuotientSystem Q S`. A theorem that only removes case 1 or only removes case 0 is still worth keeping: name the case that died, and leave hZ2 **PENDING**.

## Roster

Cursor has no model id `gpt-6.1-sol`. `cursor-agent models` lists `gpt-5.6-sol-high` for GPT-5.6 Sol 1M High. Use that. There is no `grok` binary on this machine. Grok workers are Cursor sessions with a Grok model. OpenCode lists `opencode/gpt-6.1-sol`; do not switch the Sol researcher to it unless Antonio says so.

| Role | Orca agent | Model | May edit |
| --- | --- | --- | --- |
| Orchestrator | Claude Code, this session | Opus 5.5 | nothing in `Conway/` |
| Researcher Sol | `cursor` | `gpt-5.6-sol-high` | `Conway/Z2QuotientCase10.lean` only |
| Auditor Sol | `cursor` | `grok-4.7-high` | `docs/hZ2_case10_audit.md` only |
| Compiler Sol | `cursor` | `grok-4.7-high-fast` | `docs/hZ2_case10_axioms.txt` only |
| Researcher Opus | `claude` | `opus` | `Conway/Z2Order2Alt.lean` only |
| Auditor Opus | `cursor` | `grok-4.7-high` | `docs/hZ2_order2alt_audit.md` only |
| Compiler Opus | `cursor` | `grok-4.7-high-fast` | `docs/hZ2_order2alt_axioms.txt` only |

OpenCode Go is optional and stays off the Lean files. If a positive-control script is worth a separate session, one worker:

```
--agent opencode --model opencode-go/kimi-k2.7-code
```

It may create `scripts/hz2_case10_controls.py` only. It does not run `lake`.

## Rules for every worker

- Taxonomy: **PROVED (choice-free)**, **PROVED (classical)**, **COMPILED**, **EXPLORED**, **PENDING**. A theorem is PROVED only when `lake env lean -M2048 -j1` on its file exits 0 and `#print axioms` is a subset of `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `sorryAx`, no project axiom. `Classical.choice` is allowed.
- One Lean process on the machine. Compilers take the lock below. Researchers and auditors do not run `lake` or `lean`.
- Do not format Lean by hand into one line. Do not raise `-M`. Do not run two targets in one `lake build`.
- No SSH to omarchy. Do not start or stop remote jobs. Do not launch the 15,132 positive leaves.
- A Mac SAT run is allowed only as a probe of one candidate cut: one CaDiCaL process, no proof file, at most 10 minutes, `nice 10`. Record it **EXPLORED**. A propagation check (`cadical -n`) is preferred.
- No git commit. Do not edit `AGENTS.md`. Do not edit `docs/hZ2_plan.md`.
- Paley(9) and BvLS(243) before any proof attempt of a new identity. State the parameters you used and the outcome.

Compiler lock, one holder at a time:

```bash
WT="/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes"
while ! mkdir /tmp/hz2_lake.lock 2>/dev/null; do sleep 5; done
trap 'rmdir /tmp/hz2_lake.lock' EXIT
export PATH="$HOME/.elan/bin:$PATH"
cd "$WT"
lake env lean -M2048 -j1 Conway/Z2QuotientCase10.lean
```

The other compiler substitutes `Conway/Z2Order2Alt.lean`. Capture stdout, including every `'…' depends on axioms:` line, into the assigned axioms file. On a nonzero exit, quote the error and stop. Do not patch the Lean file.

## Commands

Run these from any directory. The `--worktree` path is the hz2 checkout. Reuse the `task` and `dispatch` ids from each JSON receipt. Do not invent them.

Confirm this session is Opus 5.5. If the banner is another model, stop and tell Antonio.

```bash
WT="/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes"
cd "$WT"
orca orchestration run-create --objective "hZ2 Track B: a new result that deletes case 1 or case 0, or a proof of no involution different from Djematene's 156-lattice search. Classical.choice is allowed. hZ2 stays PENDING unless a kernel proof says otherwise." --json
```

Create the six tasks. `--deps` is a JSON array of task ids from earlier receipts. Researchers have no deps. Each compiler depends on its researcher. Each auditor depends on its compiler.

```bash
orca orchestration task-create --spec "$(cat <<'EOF'
You are Researcher Sol on hZ2 Track B. Read AGENTS.md §2 and §7, docs/hZ2_plan.md Track B item 1, docs/hZ2_quotient.md, and docs/hZ2_close.md. Work only in /Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes on branch feat/hz2-cube-and-conquer.

Edit only Conway/Z2QuotientCase10.lean (create it). The impact to match is noTwin: it deleted case 2, including three CNFs that had timed out at 12 hours, so hZ2 became exactly cases 1 and 0. Find a result, new relative to Cesarz-Woldar and to Djematene's search, that deletes case 1 or case 0 or both (the twelve subcases Z2_c1_s{3,4,24,25,26,44,60} and Z2_c0_s{2,6,45,46,72}). The method is free. Test every candidate on Paley(9) and BvLS(243) before proving it. Classical.choice and Mathlib are allowed. Do not add a spectrum or a divisibility the twelve subcases still satisfy. Do not run lake or lean. Do not commit. Do not claim hZ2 is closed unless the statement reaches NoInvolutionOneFixed or the nonexistence of QuotientSystem. When the file is ready, stop and name the theorems the compiler should print.
EOF
)" --json

orca orchestration task-create --spec "$(cat <<'EOF'
You are Researcher Opus on hZ2 Track B. Read AGENTS.md §2 and §5 and docs/hZ2_close.md. Work only in /Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes.

Djematene's order-2 manuscript concludes there is no automorphism of order 2, by a search over 156 rank-24 lattices and the lemmas T16, T18, T20. The refereed literature does not contain that theorem. Find a different proof of the same conclusion. That proof would close hZ2. Edit only Conway/Z2Order2Alt.lean (create it). Mathlib and Classical.choice are allowed. His hand inequalities may be lemmas. A file that only restates them is not a new result. Do not formalize the 156 lattices or T16, T18, T20. Do not import this file from GrandClassification. Do not run lake or lean. Do not commit. Do not claim hZ2 is closed unless the statement reaches NoInvolutionOneFixed or the nonexistence of QuotientSystem. When the file is ready, stop and name the theorems the compiler should print.
EOF
)" --json
```

After both researcher task ids exist, create the four service tasks. Replace the ids.

```bash
orca orchestration task-create --deps '["TASK_SOL"]' --spec "$(cat <<'EOF'
You are Compiler Sol. Read docs/hZ2_close.md. Do not edit Lean. Take /tmp/hz2_lake.lock, then run: export PATH="$HOME/.elan/bin:$PATH"; cd "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes"; lake env lean -M2048 -j1 Conway/Z2QuotientCase10.lean. Write the full output, including every axiom line, to docs/hZ2_case10_axioms.txt. One Lean process. If the exit is nonzero, quote the error and stop. Report exit code and the axiom line of each named theorem.
EOF
)" --json

orca orchestration task-create --deps '["TASK_OPUS"]' --spec "$(cat <<'EOF'
You are Compiler Opus. Read docs/hZ2_close.md. Do not edit Lean. Take /tmp/hz2_lake.lock, then run: export PATH="$HOME/.elan/bin:$PATH"; cd "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes"; lake env lean -M2048 -j1 Conway/Z2Order2Alt.lean. Write the full output, including every axiom line, to docs/hZ2_order2alt_axioms.txt. One Lean process. If Mathlib must be built, build that one target only, still under the lock. If the exit is nonzero, quote the error and stop. Report exit code and the axiom line of each named theorem. An axiom line containing Classical.choice is PROVED (classical) when the other axioms are only propext and Quot.sound and sorryAx is absent.
EOF
)" --json

orca orchestration task-create --deps '["TASK_SOL_COMPILE"]' --spec "$(cat <<'EOF'
You are Auditor Sol. Read AGENTS.md §1 and §2, docs/hZ2_quotient.md, Conway/Z2QuotientCase10.lean, and docs/hZ2_case10_axioms.txt. Edit only docs/hZ2_case10_audit.md. Do not run lake. Check that each claimed theorem is the statement in the file and that its axiom line is a subset of [propext, Classical.choice, Quot.sound]. Classical.choice is acceptable. Check that Paley(9) and BvLS(243) were actually run. Say which of case 1 and case 0, if either, is actually deleted, and whether the twelve subcases still satisfy the hypothesis. A bound they all satisfy is not the result noTwin was. hZ2 stays PENDING unless the statement reaches NoInvolutionOneFixed or the nonexistence of QuotientSystem.
EOF
)" --json

orca orchestration task-create --deps '["TASK_OPUS_COMPILE"]' --spec "$(cat <<'EOF'
You are Auditor Opus. Read AGENTS.md §2, Conway/Z2Order2Alt.lean, and docs/hZ2_order2alt_axioms.txt. Edit only docs/hZ2_order2alt_audit.md. Do not run lake. Check that the argument is different from Djematene's search: no Borcherds list, no T16, T18, or T20. Check that each axiom line is a subset of [propext, Classical.choice, Quot.sound]. Classical.choice is acceptable. A file that only records his hand inequalities is not a new proof of no involution. Say whether any theorem reaches NoInvolutionOneFixed or the nonexistence of QuotientSystem. hZ2 stays PENDING unless that is the statement you read.
EOF
)" --json
```

Start the two researchers together. Do not start a compiler until its researcher has sent `worker_done`. Do not start the two compilers together: start Compiler Sol, release it, then start Compiler Opus.

```bash
WTPATH="path:/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes"

orca orchestration worker-start --task TASK_SOL --worktree "$WTPATH" \
  --agent cursor --model gpt-5.6-sol-high --json

orca orchestration worker-start --task TASK_OPUS --worktree "$WTPATH" \
  --agent claude --model opus --json
```

If `--model opus` is rejected, run `claude --help` and retry once with the Opus 5.5 id it prints. Do not fall back to Sonnet.

```bash
orca orchestration worker-start --task TASK_SOL_COMPILE --worktree "$WTPATH" \
  --agent cursor --model grok-4.7-high-fast --json

orca orchestration worker-start --task TASK_OPUS_COMPILE --worktree "$WTPATH" \
  --agent cursor --model grok-4.7-high-fast --json

orca orchestration worker-start --task TASK_SOL_AUDIT --worktree "$WTPATH" \
  --agent cursor --model grok-4.7-high --json

orca orchestration worker-start --task TASK_OPUS_AUDIT --worktree "$WTPATH" \
  --agent cursor --model grok-4.7-high --json
```

Supervision, after each start:

```bash
orca orchestration check --wait --types worker_done,escalation,question --timeout-ms 900000 --json
```

Answer a `question` with `orca orchestration reply --id MSG --body "..." --json`. A timeout with the terminal still running is not a failure: check again. Do not stop a worker for silence.

After each accepted `worker_done`, either hand that terminal to the next task for the same role (`worker-start --task NEXT --terminal HANDLE --worktree "$WTPATH" --json`) or release it:

```bash
orca orchestration worker-release --dispatch DISPATCH --json
```

Then `check --ack DELIVERY --wait --types worker_done,escalation,question --timeout-ms 900000 --json`.

A repair wave is a new task on the same file, dispatched to the same researcher, at most twice. The auditor's report is the spec. Then compile and audit again, still one Lean process.

## Report you owe Antonio

State hZ2 as **PENDING** or, if a bridge really landed, **PROVED** with the axiom line copied from the axioms file. List the theorems in each new file, the two audit verdicts, and any Mac SAT probe as **EXPLORED**. Name files changed. Do not propose the 15,132-leaf campaign.
