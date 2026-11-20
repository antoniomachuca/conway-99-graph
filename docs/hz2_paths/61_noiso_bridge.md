# Note 61. The no-isolated-line bridge: NoIsoK + ten certificates ⟹ hZ2, in Lean

Date: 2026-11-06. Session: two subagents (builder, then independent auditor) of the
Mistral Vibe session for Antonio. Nothing here was produced by the note 60 session.
No SAT solver, no ssh. Builds one target at a time through the wrapper of the main
checkout (`scratch/lead_bounded_20261007.py`, 300 s / 2 GiB), with `pgrep` checked before
each run; the machine was otherwise idle.

Status of hZ2: **PENDING**. Nothing here proves "no isolated line" and nothing here
refutes a CNF. The module is an implication, like its sibling bridges.

## 1. What is proved

`Conway/Z2KTypeNoIso.lean` (namespace `Matrix99.Z2Block.KType`), with
`Conway/TestZ2KTypeNoIso.lean` as its test module. All items are **PROVED
(choice-free)**, axioms ⊆ [propext, Quot.sound]; the per-theorem set is recorded in the
docstrings and printed at the end of both files.

```lean
/-- No isolated line: every matching edge i : Fin 7 of the residual X has some other
    edge s with the edge-pair {i, s} of kind 2. -/
def noIsoK (X : Matrix 84 84) : Prop :=
  ∀ i : Fin 7, ∃ s : Fin 7, s ≠ i ∧ K2 X (bidx i s)

theorem noInvolution_of_noIsoK
    (hNoIso : ∀ X : Matrix 84 84, FlipConway X → noIsoK X)
    (hc10 : ∀ r : Fin 29, r.val ∈ [13, 15, 19, 20, 22, 23, 24, 26, 27, 28] →
        ¬ Satisfiable (cnfZ2K r.val).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)
```

`noIsoK` is the involution form of minimum degree ≥ 1 in the kind-2 graph K on the
seven matching edges of N(a) (note 47 §1, problem_K_ge_4.md). The bridge says: hZ2
follows from (i) no residual has an isolated line, and (ii) refutations of exactly the
ten K-type CNFs of note 47 §1. It strengthens `noInvolution_of_ktype_cnfs` (which needs
all 29 refutations) by trading the 19 CNFs of the rows with an isolated vertex for the
single structural hypothesis (i).

The proof is the skeleton of `noInvolution_of_ktype_cnfs` (Conway/Z2KType.lean:443):
`rw [noInvolution_iff_noFlipResidual]`, `kvec_good`, `relabel_seq`, and
`cnfZ2K_sound`; no invariance lemma is needed because `hNoIso` quantifies over every
residual, so it applies to the relabelled `Y` directly. The bit—pair conversion is the
existing `nth_kvec` (Conway/Z2KTypeDefs.lean:251) at `c = bidx i s`.

## 2. The kernel classification

`md1` is the Bool form of minimum degree ≥ 1 on a 21-bit K-vector. Twenty-nine
one-row lemmas `md1_r00` … `md1_r28` (each `by decide +kernel`), the dispatch lemma
`md1_mem`, and the test lemmas `ten_rows`, `md1_iff_mindeg`, `rows_maxdeg` certify:

- Rows passing `md1` are exactly **[13, 15, 19, 20, 22, 23, 24, 26, 27, 28]** =
  P3∪2P2, C3∪2P2, P5∪P2, P4∪P3, P4∪C3, C4∪P3, C5∪P2, P7, C4∪C3, C7 — the ten graphs of
  note 47 §1, the ten rows of note 31 marked `s VERIFIED`.
- The eleven |K| ≥ 4 rows with an isolated line (r08, r09, r10, r11, r12, r14, r16,
  r17, r18, r21, r25) fail `md1`, exactly as problem_K_ge_4.md lists them.
- All 29 rows have maximum degree ≤ 2 (consistency with Theorem P′).
- The builder's transcription of three degree profiles in passing comments was wrong
  (r03, r06, r07); the kernel statements were already correct and the comments were
  fixed against the `#eval` table of the test module.

## 3. Verification record

Builder stems `scratch/p48_bridge/b01`–`b09` plus the H1-fix rerun `b10` (module build),
`b11` (test build), `b12` (fresh `lake env lean`, 33 axiom lines). Independent auditor
stems `scratch/p48_audit/a01`–`a06` (rebuilds, fresh elaborations, a use-simulation
file outside the repo, and an own Python cross-check of repTab that reproduces every
|K|, degree profile and the ten-row set).

Auditor verdict: APTO CON RESERVA; the single finding (two docstrings overstating the
axiom set of `md1_mem`/`stmt_md1_mem` as [propext, Quot.sound]) is fixed in the
committed files (docstrings now record [propext], matching the printed lines). Fresh
verification after the fix: module and test build clean; axiom lines unchanged;
`noInvolution_of_noIsoK`: [propext, Quot.sound].

Known limitation: the root module `Conway.lean` does not import
`Conway.Z2KTypeNoIso` yet (the precedent is note 24, which also left the wiring for a
later pass). Wiring it needs a root build outside the 300 s wrapper; it is pending.

## 4. Status

| Item | State |
|---|---|
| `noInvolution_of_noIsoK`, `md1_mem`, `md1_of_noIsoK`, `md1_r00`–`md1_r28` | PROVED (choice-free), axioms ⊆ [propext, Quot.sound] |
| 13 test theorems (`stmt_*`, `ten_rows`, `bidx_*`, `pair_decode`, `edge_pairs`, `md1_iff_bits`, `md1_iff_mindeg`, `rows_maxdeg`) | PROVED (choice-free) |
| (i) `noIsoK` for every residual (t-free form: every triangle of an srg(99,14,1,2) lies in a 3×3 grid) | PENDING |
| (ii) the ten refutations | not asserted here; the drat-trim certificates under `proofs/z2_ktype` are PROVED at CNF scope (notes 31, 54) and are not integrated in the kernel |
| hZ2 | PENDING |
