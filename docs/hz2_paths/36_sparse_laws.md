# Path 36. Structural laws for the sparse K-types (|K| ≤ 3)

Date: 2026-10-30. Branch feat/hz2-cube-and-conquer (worktree `.worktrees/hz2-cubes`). Prompt 30,
one research agent. No SAT solver, no drat-trim, no ssh. Python screens ran through
`scripts/z2_q0_parity/run_child.py` (`nice 19`, kill at 280 s); every run below exited 0 in at
most 2.6 s. Nothing here uses odd eigenlattices, discriminant groups, 7-adic or det-N arguments,
tight frames or lattice embeddings. No Lean module was written: no law was proved, so nothing
was formalized and nothing was committed.

Status of hZ2: **PENDING**. Status of the lower bound conjecture |K| ≥ 4: **PENDING**. None of
r00–r07 is removed by this note.

## Short answer

1. **Forensics (lead A).** The three available cores (r10 P5, r18 P6, r19 P5 + P2) are not
   local:
   - each touches all 84 far vertices;
   - each has 62,326 to 345,342 clauses, 83 % to 90 % of them λ/μ counter clauses and the AND
     clauses feeding them;
   - none can be read by hand the way the 51-row certificate of Theorem P′ was.

   The K-units each core uses:
   - r19 uses only the 10 positive K-units, so it refutes "K ⊇ P5 + P2" (monotone in K);
   - r18 uses its 10 positive units and 3 of its 16 non-edge binaries;
   - r10 uses all 8 of its positive units and 10 of its 17 binaries.

   No core refutes a configuration with fewer than four K-edges.
2. **Controls.** Every control has a dense K:

   | controls | involutions | \|K\| |
   |---|---|---|
   | BvLS, Γ′ | 246 | 55 (K complete on 11 vertices) |
   | Γ₃ | 27 | 23 |
   | Γ₄ | 81 | 31 |
   | Paley(9) | 9 | 1 = C(2, 2) |

   No control has |K| ≤ 3 at m ≥ 3, so no control can locate the k = 22 failure of a lower
   bound.
3. **Candidate law, PENDING (the even-block conjecture).** At the line L_e = {a, p, p′}, every
   block that is not a singleton has even size. Equivalently, deg_K(e) ≡ m − 1 (mod 2).
   - It holds on all 363 control involutions, at every anchor.
   - At k = 14 it is equivalent to "no anchor has block pattern (5,1)", i.e. "no K-degree 1"
     (§3.1). That would remove r01, r02, r03, r05, r06, r07 and leave r00 (∅) and r04 (C₃).
   - I have no proof. The controls cannot test it: they have no Q = 1 base and no odd block.
   - Its graph-wide analogue is **false**. On Γ′, 240 lines lie in exactly one grid (§3.2).
   - The local tools are consistent with the (5,1) pattern (notes 29, 33, and §3.3 here).
4. **Leads B–D.** No identity was found that excludes a sparse type. §4 records where each
   attempt stops.

## 1. Lead A: certificate forensics (EXPLORED, read-only)

### 1.1 Method

`scripts/z2_sparse/core_forensics.py` matches every core clause, as a sorted literal tuple,
against the v1 parts of note 30 (`Z2K_base.cnf`, `cut_tail.cnf`, `Z2K_rNN_units.cnf` in
`~/conway_scratch/z2_ktype_20261029`). Every core clause matched (0 unmatched in all three). The
clause layout of `baseNP` was dumped from Lean, not re-derived. The scratch scripts
`DumpSpecs.lean` and `DumpFar.lean` in `~/conway_scratch/sparse_math_20261030` print
`allocSpecs Cnf.specs` and `eqEncode` lengths, B_val rows, flip84, orb, rep and e1/e2. The
resulting layout is:

| block | clauses |
|---|---|
| `andClauses` | 444,528 |
| `flipClauses` | 3,486 |
| `unitNP` | 168 |
| counter blocks | 1,449,630 |
| total = `baseNP` | 1,897,812 (matches note 30) |

The counter blocks are 84 `deg`, 1,764 `k` (λ/μ) and 1,176 `nf` specs. The cut tail splits into
P′ 140, S1 2,940, BU3 70, BL2f 3,360 and BL2r 84 clauses. Cores:

- r18, r19: `~/conway_scratch/zenodo_recheck_20261029/Z2K_r{18,19}.mac.core.cnf`;
- r10: `~/conway_scratch/ktype_cores_20261030/Z2K_r10.core.cnf.zst`.

Pair numbering: c = 0 is {0,1}, 6 is {1,2}, 11 is {2,3}, 15 is {3,4}, 18 is {4,5}, 20 is {5,6}.

### 1.2 Family histogram (clauses in the core; distinct specs in parentheses)

| family | r19 (P5+P2, 5 edges) | r18 (P6, 5 edges) | r10 (P5, 4 edges) |
|---|---|---|---|
| core size | 62,326 | 215,802 | 345,342 |
| AND | 13,002 (337 pairs) | 52,815 (992) | 82,555 (1,209) |
| flip | 794 | 2,109 | 2,683 |
| diagonal / self-flip units | 62 | 116 | 119 |
| degree counters | 25 (5 of 84) | 0 (0) | 2,189 (47) |
| λ/μ counters (k) | 38,951 (335 of 1,764) | 142,044 (984) | 224,357 (1,196) |
| N×Δ counters (nf) | 8,401 (216 of 1,176) | 17,580 (660) | 32,520 (892) |
| cut P′ | 0 | 1 | 2 |
| cut S1 | 332 | 388 | 307 |
| cut BU3 | 0 | 0 | 0 |
| cut BL2f | 749 | 736 | 592 |
| cut BL2r | 0 | 0 | 0 |
| K-units: positive / binary | 10 / 0 | 10 / 3 | 8 / 10 |

Binaries used:

- r18: the non-edges {0,6}, {2,6}, {5,6}. With P′ this means "K = P6, or K = C6 through {0,5}";
  the binary {2,6} is redundant with P′ at vertex 2.
- r10: {0,5}, {0,6}, {1,5}, {1,6}, {2,4}, {2,5}, {2,6}, {3,6}, {4,6}, {5,6}.

### 1.3 Where the cores sit (`scripts/z2_sparse/core_by_kedge.py`)

S1 and BL2f clauses are spread over every K-edge of the type. Per K-edge, the cores use
47–91 S1 clauses (out of 140 per K-edge) and 142–160 BL2f clauses (out of 160).

λ/μ specs used, against all specs of that class. The class key is (#bases of the two far
vertices that lie in K, same base); counts are for b = 1 and b = 2.

| class | r19 | r18 | r10 |
|---|---|---|---|
| no base in K, b = 1 / 2 | 31/232, 9/728 | 187/236, 123/724 | 228/272, 356/816 |
| one base in K | 105/176, 68/464 | 153/168, 386/472 | 119/136, 373/408 |
| both bases in K (different) | 12/12, 68/68 | 16/16, 64/64 | 12/12, 36/36 |
| same base in K | 10/10, 10/10 | 10/10, 10/10 | 8/8, 8/8 |

r19 is the most concentrated core:

- 40 of its 960 "no base in K" λ/μ specs;
- 200 of its 216 nf specs sit on far vertices over a K-base.

r18 and r10 use most of the graph.

### 1.4 Reading

None of the three is a local argument around K3□K3 grids that could be written by hand. The
smallest K-configuration a core refutes is K ⊇ P5 + P2 (r19, 5 K-edges). Nothing about |K| ≤ 3
can be read off these cores. Status: EXPLORED.

## 2. K-types of the controls (EXPLORED)

`scripts/z2_sparse/control_ktypes.py` on the q0 cache
(`~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl`, 363 involutions). Kind 2 of {i, j} was
computed two ways, and the two agree on every pair of every control:

- from the grid definition (note 22 §1.2): {x,y} ~ {x,y′} and {x,y} ~ {x′,y};
- from the stars: μ_{2i} twin on E_j and μ_{2j} twin on E_i.

| graph | m | involutions | \|K\| | K-degree sequence | max deg |
|---|---|---|---|---|---|
| BvLS | 11 | 243 | 55 | 10¹¹ | 10 |
| Γ′ | 11 | 3 | 55 | 10¹¹ | 10 |
| Γ₃ | 11 | 27 | 23 | 2² 4⁸ 10 | 10 |
| Γ₄ | 11 | 81 | 31 | 4⁴ 6⁶ 10 | 10 |
| Paley(9) | 2 | 9 | 1 | 1² | 1 |

Theorem P′ (max degree ≤ 2) uses k = 14 and fails on every k = 22 control, as it must.

No control has a sparse K. So a lower bound on |K| cannot be screened against a control that
violates it, and the prompt's question ("which step must fail at k = 22") has no data to answer
it. Any lower bound must use k = 14, and its k = 14 step will be untested by the controls.

## 3. Candidate law: even blocks at the lines through a (PENDING)

### 3.1 Statement and reduction

At the anchor e the blocks are the orbits of ⟨μ_p, ν̃_p, τ⟩ on the 2m − 2 points off E_e,
read on edges (BL1). The singleton blocks are exactly K_e (BL2, PROVED).

**Even-block conjecture.** Every non-singleton block at every anchor has even size.

Since the blocks partition the m − 1 other edges, this gives κ_e ≡ m − 1 (mod 2) at every e.

Reduction at m = 7 (k = 14), from PROVED Lean results:

- by `Z2BlockUnion.noBlockUnion3` and `Z2BlockLaw.bl2`, the patterns are (6), (4,2), (2,2,2)
  at κ_e = 0, (5,1) at κ_e = 1 and (4,1,1) at κ_e = 2 (note 23 §3; note 29 §2.4);
- the only odd non-singleton block in these patterns is the 5-block of (5,1).

So at k = 14:

  even blocks ⟺ no anchor has pattern (5,1) ⟺ no edge has K-degree 1.

With P′ this makes K a disjoint union of cycles. The types removed would be:

- r01 (P2), r02 (P3), r03 (2P2), r05 (P4), r06 (P2+P3), r07 (3P2);
- r08, r10–r20, r22, r24, r26 among the dense types, all already refuted at CNF scope.

r00 (∅) and r04 (C₃) would remain.

### 3.2 Screens

- `control_ktypes.py`: every K-degree of every control involution is ≡ m − 1 (mod 2). So
  0 failures in 363 × m anchors (354 × 11 + 9 × 2 = 3,912).
- The block patterns at the lines through a (note 23 §2.1) are (1,1,4,4), (1⁴,6), (1⁶,4) and
  all-singletons. They have no odd non-singleton block.
- **Graph-wide analogue fails.** `scripts/z2_sparse/screen_line_grids.py` counts the induced
  K3□K3 grids through every line of every control graph:

  | graph | lines | grids | grids per line |
  |---|---|---|---|
  | Paley(9) | 6 | 1 | 1 on all 6 |
  | Γ₃ | 891 | 621 | 2: 162, 4: 648, 10: 81 |
  | Γ₄ | 891 | 837 | 4: 324, 6: 486, 10: 81 |
  | Γ′ | 891 | 405 | **1: 240**, 2: 540, 10: 111 |
  | BvLS | 891 | 1,485 | 10 on all 891 |

  So "every line lies in g ≡ k/2 − 1 (mod 2) grids" is false on Γ′. Note 23 §1.3 lists the Γ′
  line patterns (6,54), i.e. a block of size 9. A proof of the conjecture must therefore use
  the involution t (the line L_e is t-invariant and τ = t on N(a)), or k = 14, or both.

**Vacuity.** The controls have no Q = 1 base (notes 29 §4, 33). Every non-singleton block of a
control is pure Z. The conjecture is therefore untested on blocks that contain A- or B-edges,
which is where the (5,1) pattern of a sparse type would live. The 3,912 passes are weak evidence.

### 3.3 Where a proof stops

1. **Local consistency.** Notes 29 §2.5 and 33 §4 treat the (5,1) pattern at z_e = 0 as locally
   admissible, with the 5-block pure A (source, μ_p = τ) or pure B (sink, ν̃_p = τ). No
   constraint internal to the 24 far vertices over E_e excludes it. So the law, if true, needs
   input from other anchors or from A_W.
2. **Block-union parity does not extend to |T| = 5.** I redid Step 1 of note 23 §3 for a union
   T of t blocks:

   S = [30 − C(t,2)] + [C(2t,2) − t] + 4t(t − 1) ≡ C(t,2) (mod 2).

   - For t = 3 this gives 63 (odd), as in note 23.
   - For t = 5 it gives 140 (even).
   - Step 2 at t = 5: the block law reads e_T(v) + k̂(v) + k̂(tv) = 5. The 10 orbits with
     e_T = 1 have f = 5 each, and the 20 orbits inside P_T have odd f. The total is even, so
     there is no contradiction.
   - At (5,1) the block law of the 5-block is equivalent to S1 at the K-edge (note 33 §1,
     table of inputs: "at (5,1) and (4,1,1) it equals S1"), so it adds nothing.
3. **S1 at the K-edge, read through PIN1 and PIN2.** Let c = {e, s0} be the K-edge at e. For
   every point w of the 5-block, S1 gives μ_w(p), μ_w(p′) ∉ E_{s0}. It gives nothing else new.
   The v1 CNF already contains this through S1 and the λ/μ rows. r01 has no verdict after 3 h
   (note 31).
4. **Partner coincidences (k-general, hand proof, not screened).** Let Fix = Fix(μ_p ν̃_p) on
   the 12 points off E_e. Then:
   - the partner orbit of {p, x} meets E_e iff x ∈ Fix;
   - Fix is μ_p-closed, and |Fix| = 2κ_e + 2f_e, where f_e counts the pairs
     μ_p(x) = ν̃_p(x) ≠ x′.

   This expresses κ_e through partner data, but I found no constraint on |Fix| mod 4.
5. **t-quotient of a block component.** t acts on the component Γ_B (6|B| vertices) of
   A_N(L_e) without fixed points and fixes exactly the |B| twin edges z–z′. The quotient is
   cubic with |B| semi-edges. Handshake holds for every |B|, so there is no parity constraint.
6. **Alternating cycles of M ∪ N on the far vertices over E_e.**
   - A t-invariant cycle has length ≡ 0 (mod 4): t fixes no vertex and no edge, so it acts as
     the half-turn, which preserves the M/N colouring only for length ≡ 0 (mod 4).
   - On the p-side the cycles are the orbits of ⟨μ_p, (ν̃_p μ_p)²⟩. Their lengths are 4ℓ (ℓ odd)
     or 2ℓ (ℓ even) for a μ_p/ν̃_p cycle of length 2ℓ on Y.
   - Both are ≡ 0 (mod 4), so this gives no constraint on |B|.

I stopped here. Each of these is either a reformulation or vacuous at (5,1).

### 3.4 Status

| item | state |
|---|---|
| Even-block conjecture (κ_e ≡ m − 1 mod 2 at lines through a) | PENDING; screen EXPLORED (3,912 anchors, 0 failures, vacuous on Q = 1 blocks) |
| k = 14 equivalence: even blocks ⟺ no K-degree 1 ⟺ no (5,1) | hand proof from PROVED Lean results (`noBlockUnion3`, `bl2`); not formalized |
| Graph-wide "grids per line ≡ k/2 − 1 (mod 2)" | false (Γ′, 240 lines), EXPLORED |
| Step 1 sum S ≡ C(t,2) (mod 2) for a block union of size t | hand computation; t = 5 gives no contradiction |

Novelty: note 26 lists no source that states a parity law for kind-2 degrees or for block
sizes. The conjecture is not proved, so novelty is moot for now.

## 4. Leads B, C, D

### 4.1 Lead B (grids and outside vertices)

These facts are hand proofs from G3 and S1 (k = 14), not formalized. The 40 far vertices over the
10 bases disjoint from a K-edge c split into four letter classes of exactly 10 (one per far cell
of H_c). Every far cell has 10 outside neighbours, all in that set. In orbit terms the 20
disjoint orbits split 10 / 10 between lo c and hi c. For two disjoint K-edges c₁, c₂ (r03), the
far cells of H_{c₁} and H_{c₂} are joined by a t-invariant perfect matching. That matching
induces a bijection between the two orbits over c₁ and the two over c₂.

These are recombinations of S1. I found no sum that is forced negative or odd at |K| ≤ 3. That
agrees with note 22 §6 and §10: counts linear in the option variables are LP-feasible on closed
stars at K = {01} and K = {01, 02}, so they cannot give such a sum.

### 4.2 Lead C (direction-sensitive counts)

One asymmetry is real.

- Direction e → s (μ_p twin on E_s) means the lines {p, {p,x}, {p,x′}} through p.
- Direction s → e means the lines {x, {x,p}, {x,p′}} through the points x of E_s (CROSS).

So the arc direction is "which end carries the twin lines". I found no global symmetry of
residuals that reverses all arcs, so a direction-sensitive law is not excluded in principle.
I did not find one, and I did not carry a second-order count (pairs of far vertices, or a
vertex and two partners) through to a closed identity. This lead is untried beyond the
observation above, not refuted.

### 4.3 Lead D (exact cover)

I did not reach a usable form. The exact-cover rows of note 22 §3.4 at a (5,1) anchor need the
A_W bits. Python is limited to screens and certificate reading here, so the integer feasibility
of a (5,1) star with A_W could not be explored on this Mac within the rules.

## 5. Which of r00–r07 this note removes

None.

| type | K | removed? | what would remove it |
|---|---|---|---|
| r00 | ∅ | no | (needs a K = ∅ argument; not touched by the even-block conjecture) |
| r01 | P2 | no | even-block conjecture |
| r02 | P3 | no | even-block conjecture |
| r03 | 2P2 | no | even-block conjecture |
| r04 | C₃ | no | (not touched by the even-block conjecture) |
| r05 | P4 | no | even-block conjecture |
| r06 | P2+P3 | no | even-block conjecture |
| r07 | 3P2 | no | even-block conjecture |

## 6. Four-state table

| item | state | evidence |
|---|---|---|
| hZ2 | PENDING | r00–r07 unrefuted |
| \|K\| ≥ 4 (lower bound conjecture) | PENDING | — |
| Core forensics r10, r18, r19 | EXPLORED | §1, `core_forensics.py`, `core_by_kedge.py` |
| Control K-types | EXPLORED | §2, `control_ktypes.py` |
| Even-block conjecture | PENDING | §3 |
| Grids-per-line parity, graph-wide | false at k = 22 (Γ′), EXPLORED | §3.2, `screen_line_grids.py` |
| New Lean modules | none | no law was proved |

## Files

New, uncommitted:

- `scripts/z2_sparse/core_forensics.py` (§1.1–1.2);
- `scripts/z2_sparse/core_by_kedge.py` (§1.3);
- `scripts/z2_sparse/control_ktypes.py` (§2, §3.2);
- `scripts/z2_sparse/screen_line_grids.py` (§3.2);
- this note.

Scratch (outside the repository): `~/conway_scratch/sparse_math_20261030/`, holding
`DumpSpecs.lean`, `DumpFar.lean` (run with `lake env lean --run`; they import Conway.Z2KType
and only print), `specs.txt`, `far.txt` and `forensics_r{10,18,19}.json`.
