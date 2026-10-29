# Helper spec H5: independent `#print axioms` reproduction (B1, hZ2 prompt 25 §5)

Section 0 of `scripts/z2_ktype/helper_spec_witness_table.md` (location and shared rules) applies,
with one exception: this task makes exactly one Lean run (below), and only after the coordinator
has given you the Lean slot. Read section 0 first.

```
cd "/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/.worktrees/hz2-cubes"
```

Files you may create: `scripts/z2_ktype/gen_axioms_check.py`, `scripts/z2_ktype/AxiomsKType.lean`,
`scripts/z2_ktype/logs/axioms_raw.txt` and `scripts/z2_ktype/logs/H5_report.md`. Do not edit any
other file. Do not run `lake build`; the oleans are already built.

## 1. Generator `scripts/z2_ktype/gen_axioms_check.py`

Read these source files:
`Conway/Z2CnfCuts2.lean`, `Conway/Z2KTypeDefs.lean`, `Conway/Z2KType.lean`, and
`Conway/Z2KTypeChunks/C00.lean` .. `C21.lean`.

For each file, list every declaration line that starts with `theorem NAME` at column 0, in file
order. Work out the namespace from the `namespace X` / `end X` lines in force at that line (ignore
`section` and `end` lines that close a section). The fully qualified name is the namespaces joined
by `.` followed by `.NAME`. Assert that the counts per file are 20, 36, 7 and 16 for C00..C15, 6
for C16..C21 (355 in all), and that no name occurs twice.

Write `scripts/z2_ktype/AxiomsKType.lean`:

```
import Conway.Z2KType

#print axioms <qualified name 1>
#print axioms <qualified name 2>
...
```

one line per theorem, in the order: Z2CnfCuts2, Z2KTypeDefs, C00..C21, Z2KType.

## 2. The single Lean run (after the coordinator grants the slot)

```
CONWAY_LONG_RSS_GIB=4 CONWAY_LONG_SECONDS=1800 python3 -I -B scratch/lead_bounded_long_20261011.py \
  scratch/b1_ktype/h5_axioms_01 lake env lean scripts/z2_ktype/AxiomsKType.lean
```

The stem `scratch/b1_ktype/h5_axioms_01` must not exist yet; if it does, use `_02` and so on. The
wrapper writes `<stem>.json` and `<stem>.log`. Release the slot (tell the coordinator) right after.

## 3. Tally (Python, through the run_child wrapper)

From `<stem>.log`, copy every line containing `depends on axioms` or `does not depend on any axioms`
into `scripts/z2_ktype/logs/axioms_raw.txt`, verbatim and in order. Then assert:
- there is exactly one such line per generated `#print axioms` line, in the same order and naming
  the same declaration;
- no line mentions `sorryAx`, `Classical.choice`, or any axiom other than `propext` and `Quot.sound`.
Print the number of lines for each distinct axiom set (`[]`, `[propext]`, `[Quot.sound]`,
`[propext, Quot.sound]`, other), and the full lines for these six names:
`Cuts2.cutAll_eval`, `KType.kvec_mem`, `KType.top_ok`, `KType.chunks_all`, `KType.kvec_good`,
`KType.noInvolution_of_ktype_cnfs`.

## 4. Deliverables (in `scripts/z2_ktype/logs/H5_report.md` and the worker_done body)

- The `<stem>.json` contents (returncode, peak_rss_bytes, elapsed_seconds, stop_reason).
- The raw stdout/stderr and exit code of each Python call.
- The tally of section 3 and the six full lines.
- The sha256 of `AxiomsKType.lean` and `axioms_raw.txt`.
- No interpretation and no status labels.
