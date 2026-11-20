# Note 65. Round 3–4 audited: Z2Assembly in Lean, the mod-4 law falsified, RowUe in Lean, and the Layer-2 wall of 6,818 witnesses

Date: 2026-11-07. Session: note65, pure drafting from already verified artifacts on disk (no heavy re-computation, no SAT/CDCL, no Lean re-elaboration, no commit, no push). The worktree remained in **read-only** mode except for this note. Each figure below cites its artifact; where two artifacts disagree, the discrepancy is documented, not forced (§4). hZ2: **PENDING**; nothing in this note refutes a `QuotientSystem`, and no graph existence is claimed. The skeleton-level tests cited here are conditional on the block↔matchings identification (hypothesis (b) of cross34, Lean-PENDING), as in theo34/exhaust/r3audA.

Day's balance in one line: the round-3 assembly lemmas are now Lean theorems with OUR coefficients (`Conway/Z2Assembly.lean`, PROVED (choice-free), commit c4fbd99, **unpushed**); the external consultant's round-4 "obstruction" (identity (A) + mod-4 law) is falsified as a kernel law across three independent measurements, with its sound core being the row identity, now also a Lean theorem (`Conway/Z2RowIdentity.lean`, PROVED (choice-free), branch feat/z2-row-identity, **unpushed**); and the Layer-2 linear system kills 100% of the 6,818 sound-complete witnesses examined (EXPLORED), alongside the honest erratum that the no-split columns of exhaust_p64 are dead as exclusions.

## 1. Conway/Z2Assembly.lean — the L1/L2/L3 assembly lemmas, PROVED (choice-free)

`Conway/Z2Assembly.lean` (2,007 lines, namespace `Matrix99.Z2Assembly`, commit c4fbd99 on feat/hz2-cube-and-conquer; `origin` remains at e585a8e, hence the commit is **unpushed**) formalizes the reconstructive direction of the consultant's Thm 2 (QuotientSystem ⟶ SRG): the orthogonal split $U_+ \oplus U_-$ of the 9,801 cells of $A^2 + A - 12I = 2J$, its equivalence with the block-plus/block-minus conditions, and the expansion of these blocks cell by cell. The forward direction $\implies$ (`quotient_forward`) was already PROVED in `Conway/Z2Quotient.lean`; this module provides the core of the converse $\impliedby$. Nothing is refuted: hZ2 remains PENDING.

Content, with exact axioms (all 46 `#print axioms` entries read from `~/conway_scratch/r3lean_p65/checkpoints/AXIOMTABLE.txt`; axiom counts per class re-verified via grep in this session):

| Group | Statements | Axioms | State |
|---|---|---|---|
| L1 structure (`asm_symm`, `asm_diag`, `asm_range`, `asm_tswap`, `asm_comm`, `tinv_invol`, `tinv_inj`, `tinv_eq_self`, `tinv_bijective`) | The assembled 99×99 matrix on `ZV` = {a} ⊎ 7 signed pairs ⊎ 42 signed pairs is symmetric, zero diagonal, binary (0/1), commutes with $t$, $\mathrm{Fix}(t) = \{a\}$ | ∅ | PROVED (choice-free) |
| L2 (`srg_iff_block_pm`) | All 9,801 cells hold $\iff$ block-plus (a-row + `sumres`) $\land$ block-minus (`diffres`) | [propext, Quot.sound] | PROVED (choice-free) |
| L2 automatic cells (`res_va_va`: 14−12−2 = 0; `res_va_v1`: 1+1−2 = 0) | The families (a,a) and (a,u) vanish unconditionally by star identities | [propext, Quot.sound] | PROVED (choice-free) |
| L3 (`shapes_11/12/22`, `srg_iff_shapes`, `res11tt`…`res22tf`, `srg_impl_*`) | The seven shapes: a-column $\sum E_{\mathrm{str}} = 2$; $EE^T = 10\cdot I_7 + 2\cdot J_7$; $B_- B_-^T = 12\cdot I_7$; (Ue): $\sum E_{\mathrm{str}}\cdot Q_f + 2\cdot E_{\mathrm{str}} = 4$; (So): $\sum b_m\cdot a_m = 0$; (U): $Q_f^2 + Q_f + E^T E = 16\delta + 4$; (S): $a_m^2 + a_m + B_-^T B_- = 12\delta$ | [propext, Quot.sound] | PROVED (choice-free) |
| Star checks (`eGram_check`, `colsum_check`, `estr_check`) | Kernel `decide` on 7×7 / 42 / 7×42 star tables | [propext] | PROVED (choice-free) |
| Fixed star (`star_EE`, `star_colsum`, `posneg_eq_E`) | **$EE^T = 10\cdot I_7 + 2\cdot J_7$** (diagonal 12, off-diagonal 2), $\sum E\,v\,o = 2$, $\|B_-\| = E$; cell (1,1)− $B_- B_-^T = 12\cdot I_7$ reuses `gram` (already PROVED) | [propext, Quot.sound] | PROVED (choice-free) |
| Bridge (`asHyp_ofQ`, `estr_ofQ`, `qf_ofQ`) | A `QuotientSystem Q S` supplies distant data ($a_m := S$, $mt := [Q = 2]$, $E_{\mathrm{str}} = E$, $Q_f = Q$) | [propext, Quot.sound] | PROVED (choice-free) |
| Capstone (`quotient_system_assembles`) | `QuotientSystem Q S → AsHyp (asDataOfQ Q S) ∧ ∀ x y : ZV, Res (asDataOfQ Q S) x y = 0` | [propext, Quot.sound] | PROVED (choice-free) |

Audit totals: 0 `sorry`, 0 custom `axiom`s, 0 `sorryAx`, 0 `Classical.choice`; among the 46 audited theorems, 9 do not depend on any axiom, 3 depend on [propext], and 34 on [propext, Quot.sound] — all subsets of [propext, Quot.sound] (the file contains 105 `theorem` declarations in total; 46 have entries in the audit block). The architecture avoided constructing the consultant's orthogonal matrix $Q$: every 2×2 sector of a $t$-commuting assembly is of the form $[[m,n],[n,m]]$, so that in the unnormalized basis $p^+ + p^- / p^+ - p^-$, the block-plus is `sumres` and the block-minus is `diffres` (the scaling factor $\sqrt{2}$ is irrelevant for "$= 0$"). That no other honest route existed was later confirmed independently by r4audB (§3.4: a *signed* marginal by class is not well-defined).

Build evidence (on disk): `~/conway_scratch/r3lean_p65/scratch/stem_build1.log`, `stem_final.log`, `stem_fresh.log` — three times "Build completed successfully (23 jobs).", the last after deleting `.olean` (clean build from scratch, exit code 0); the session LOG (`~/conway_scratch/r3lean_p65/LOG.md`) timestamps them at 14:39/14:43/14:45 CET with footprint peaks of 762 MiB / 746 MiB. Each build ran a single target under the 300 s / 2 GiB wrapper required by AGENTS.md §6. Coordination reported a build re-verification, but no disk artifact from that run exists; the three exit code 0 logs cited are the grounding evidence for this note (see §4.5).

Provenance, in one plain line: statements L1–L3 arrived labeled "PROVED" by the external consultant (round-3, `~/conway_scratch/round_p61/CONSULTANT_ROUND3_P1P4.md`) — their labels are external input, not repository states — and formalization was carried out against OUR coefficients (`~/conway_scratch/lift_p63/INFORME_LIFT.md`, triple method), not their text: their round-2 cell $B_+ B_+^T = 8\cdot I_7 + 4\cdot J_7$ is **false** (off-diagonal is 2, not 4; their own round-3 text concedes this), and pasting round-3 lost all LaTeX, so formulas were reconstructed from lift_p63 §2/§4 and verified entry by entry ($X+Y = |A_2^-| + 2M_\tau$ ✓, $X-Y = A_2^-$ ✓, $B_{\mathrm{same}} - B_{\mathrm{opp}} = B_-$ ✓). Two more labels remaining from the report: their "rows of $B_-$ sum to 12" is not a cell of L1–L3 (it is `gram`, a table identity, not an equation on the unknowns), and their split $\frac{1}{2}(E \pm B_-)$ is implemented as positive/negative parts via `Int.toNat` (entrywise equivalent in $\{0,\pm 1\}$).

What is NOT done (PENDING, declared in the module and in `~/conway_scratch/r3lean_p65/INFORME_LEAN_P4.md` §8): transport to the Matrix99 model (`block_A X` / `ConwayAdj` / `checkConway`) — the capstone lives on `ZV`; passing to the repository residual requires the bijection $ZV \simeq \mathrm{Fin}\,99$ (or the 84×84 assembly in rep/flip84 coordinates with 1,001 transported cells). Neither existence nor refutation is asserted: the capstone is a structural lemma (if a `QuotientSystem` exists, a 99×99 candidate in the ZV model exists), useful solely in combination with a future `noQuotient`.

## 2. The round-4 "obstruction": mod-4 law falsified; the sound core is RowUe

### 2.1 What the consultant proposed

Round 4 (`~/conway_scratch/round_p61/CONSULTANT_ROUND4_L2.md`, VERBATIM record of an unrefereed external text; pasting also lost LaTeX, reconstructions marked) proposed, among three candidates, identity **(A)**: $\sum_{k\notin\{i,j\}} s^+(O,k) + 2\cdot\sum_{k\notin\{i,j\}} \tau_{O,k} = 8$, labeled "PROVED from (Ue), (So), $K_5$ double-counting", along with law **(iii)**: $\sum_{k\notin\{i,j\}} s^-(O,k) \equiv 0 \pmod 4$, and derived from (A) a "5-line refutation" of r01–r07 and of $f>0$ in r00. This section records the audit outcome: (A) is not a kernel identity — it is strictly the $\alpha$ case of the universal fiscal identity — and (iii) is not a valid law.

### 2.2 The universal identity and row taxonomy (three independent measurements)

The correct identity is **F-1** (r3audA, `~/conway_scratch/r3audA_p65/INFORME_AUDIT_P1P3.md` §2.6; derived by hand from `quotient_Ue` + `row_square` + `Q_two_unique`): with $A$ = number of determined $\pm 1$ entries of the row in single-anchor classes and $B$ = number toward the class partner orbit, every row of a complete system satisfies:

> $\sum_{k\notin\{i,j\}} d(O,k) = 2\cdot(10 - A - B)$, equivalently $A + 2B = 4\cdot[\tau(O)\text{ is Kneser-disjoint}]$.

"$\sum_k d = 12$" (the consultant's claim D3/C3) is the same assertion as (A) (r4audA §2.2) and holds only in case $\alpha$. The measured row taxonomy — three independent sessions agreeing on the classes, with different populations (DIAG2, advisory session: replay of the 6,523-skeleton corpus, 273,966 rows, plus the 16 theo34 witnesses measured separately, `~/conway_scratch/finalw_p65/INFORME_DIAG2.md` §2.3; r4audA: 2,079 fresh witnesses + 952 regenerated, 127,974 rows, `~/conway_scratch/r4audA_p66/INFORME_AUDIT_R4_DIAG_CAND2.md` §3; r4audC: 2,095 corpus, 87,990 rows, `~/conway_scratch/r4audC_p66/INFORME_AUDIT_R4_CAND3.md` §2.3):

| Class DIAG2 (= r4audA = r4audC) | $(\sum_k s^+, Q(o,\mathrm{co}), \tau)$ | $D = \sum_k(d_+ + d_-)$ | LHS of (A) | Verdict (measured) |
|---|---|---|---|---|
| Clean (= alpha = f0) | (4, 0, disjoint) | 12 (6 Kneser edges) | 8 | Passes everything |
| Open-run (= f1kill = mate1) | (3, 1, disjoint) | **13 — odd** | 7 | Killed by F-1 (odd row demand) |
| Legal-adjacent (= a1b = mate2same; 2 half-edges, same bit) | (2, 1, disjoint) | 14 | 6 | Passes (F) (2+2 = 4); **legality disputed, §4.2** |
| Co-X2 (= a1a = mate2diff; 2 half-edges, complementary bits) | (2, 2, —) | 14 | 6 | Killed: $Q(o,\mathrm{co}) = 2$ with $\mathrm{co} \neq \tau$ (`Q_two_unique`), 2+4 $\neq$ 4 |
| Grid ($\{i,j\} \in E(K), \tau = \mathrm{co}$) | (0, 2, co) | **20 — 10 Kneser edges** | 0 | Legal; consistent with kernel ((2,2)×5 demands satisfiable) |

The grid row provides the refutation of (A) as a kernel identity: a grid row has FORCED $\sum_k s^+ = 0$, $\sum_k \tau_{\mathrm{Kn}} = 0$, $\mathrm{LHS}(A) = 0 \neq 8$, with $d_+ = d_- = 2$ in each of the five funnels, i.e., ten free, perfectly legal Kneser edges (formal refutation from (K2)+(K3) in r4audA §2.3; same from (Ue)+`row_square` in r4audB §3.1; same from `quotient_Ue`+`Q_row`+`Q_two_unique` in r4audC §2.3). Consequence: "each orbit has exactly 6 Kneser edges" — a phrase from OUR round-4 prompt, audited here — is strictly case $\alpha$; the constant "2" in $d_\pm = 2 - \tau - (s^+ \pm s^-)/2$ is the mass $\mu=2$ per point (`incidence`, PROVED choice-free) and does not vary by type. Class counts (DIAG2 §2.3, 273,966 rows): grid 30,568; $C=0$ 173,432 (all $R=8, D=12$); legal-adjacent 4,208; open-run 61,634; co-X2 4,124 — and identity (F) is violated by exactly $61,634 + 4,124 = 65,758$ rows, all the $c_1$ rows and no others. Archived corpus counts of r4audA (87,318 rows): alpha 58,044 (66.5%), f1kill 17,838 (20.4%), a1a 1,194, a1b 1,256, grid 8,990 (10.3%) — LHS(A) takes exactly the four values $\{8, 7, 6, 0\}$, and value 8 only in class alpha.

### 2.3 The mod-4 law, falsified (triple independent measurement)

Law (iii) is not a theorem and as a test would be a false-killer. Figures, each with its population:

- Advisory session (DIAG2 §1, the 16 witnesses): **142/302** clean $A=4$ rows of the A-variants have $\sum_k s^- \equiv 2 \pmod 4$ — **47%** of them; 0 odd; and the arithmetic equivalence "$\sum s^- \equiv 0 \pmod 4 \iff \prod_{i=1}^4 \mathrm{sign}_i = +1$" holds entrywise (0 failures): the reported law simply fails. Across the corpus (§2.3): 85,471 of the 173,432 clean rows are $\equiv 2$ — **49.3%**.
- r4audA (§4.2, fresh corpus of 39,984 alpha rows): 12,987 $\equiv 0$ vs 12,941 $\equiv 2$ — **49.4%** of perfectly sound $\alpha$ rows violate it; as a filter it triggers on **100% of the measured L1-sound witnesses** — 2,079/2,079 of the archived corpus and 952/952 of the regenerated corpus, including all r00-SYSA witnesses (83/83 archived, 44/44 fresh), the $f=0/E(K)=\emptyset$ regime that the consultant's own summary declared a surviving case.
- r4audC (§3.2, corpus 2,095): **28,908 perfectly legal f0 rows** (identity (A) = 8 ✓, $\sum_k d = 12$ ✓) with $\sum_k s^- \equiv 2 \pmod 4$ — present across all regimes, including the 679 residual SYSA witnesses; its B2 bucket as a kill hits **2,095/2,095 (100%)**, including the 688 clean-sound witnesses of §3.2.

The triple verification: the original advisory measurement (DIAG2, which did not read the other sessions before recording its verdicts) plus two blind in-house sessions (r4audA and r4audC; the underlying root cause was derived blindly from two directions: r4audA §4.1 and r4audB §3.4). A test that fires on 100% of sound witnesses cannot be an obstruction: it would eliminate the very population it was meant to certify.

### 2.4 The technical root cause: the signed marginal by class is not well-defined

The deep reason, established independently from two sides (r4audA §4.1 via the parity $D_a \equiv D_b$; r4audB §3.4 via a synthetic parameterization proof): the gauge sign $\Delta k$ of a single Kneser edge is measured against $\mathrm{rep}^k w$ in one funnel of class $P_{kl}$ and against $\mathrm{rep}^l w$ in the other; on an odd-type orbit $O$, the representative flips (only on its major line), so that the same physical edge enters as side-$a$ in one funnel and side-$b$ in the other. Measured consequences: a per-class pair $(x_+, x_-)$ shared by the degrees of the five funnels **does not exist** (r4audB S0: 400/400 consistent synthetic rows non-parameterizable; 63.4% of class readings $y_1 \neq y_2$), "$D_+(O) = 2n_+$" is false ($D_a$ is odd in 49.9% of $\alpha$ rows; $D_a \equiv \text{#edges-to-}O\text{-orbits} \pmod 2$, and aggregated (So) is *blind* to entries of columns $O$, $g(k,w)+g(l,w) = 0$), and $\sum_k s^- = -2\cdot(\text{signed net on free } S \text{ columns})$, whose value mod 4 depends on the free assignment: free upon completion. The consultant's derivation of (iii) quietly assumed that this flip does not happen. (Lean-ready statements: r4audB §7.3 `funnel_side_swap`, §7.4 blindness of aggregated (So); formalization PENDING.)

### 2.5 What IS a theorem: RowUe — Conway/Z2RowIdentity.lean

The sound core of the round is the row identity, formalized choice-free in `.worktrees/z2row/Conway/Z2RowIdentity.lean` (451 lines; branch **feat/z2-row-identity**, commit 6a318f2 on base ab87607, **unpushed, no upstream**; `Conway.lean` imports the module at line 37). Literal statements:

```lean
theorem row_identity {Q : Fin 42 → Fin 42 → Nat} {S : Fin 42 → Fin 42 → Int}
    (h : QuotientSystem Q S) (i j : Fin 7) (hij : i ≠ j) (o : Fin 42)
    (hi : E i o = 1) (hj : E j o = 1) :
    sumFin (fun k => if k ≠ i ∧ k ≠ j then sPlus Q o i j k else 0) +
      2 * Q o (mate o) = 4

theorem row_identity_residual {X : Matrix 84 84} (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) (i j : Fin 7) (hij : i ≠ j)
    (o : Fin 42) (hi : E i o = 1) (hj : E j o = 1) :
    sumFin (fun k => if k ≠ i ∧ k ≠ j then sPlus (Q X) o i j k else 0) +
      2 * Q X o (mate o) = 4
```

This is form (F) of DIAG2 §1: $\sum_{k\in U(o)} s^+(o,k) + 2\cdot Q(o,\mathrm{co}(o)) = 4$, where $s^+$ here is the even quotient content (the mass $Q$ of row $o$ over line $L(o,k) = P_{ik} \sqcup P_{jk}$; the two summands of `sPlus` are $s_a/s_b$ of theo34 §2.2) and $\mathrm{co}(o) =$ `mate o`. The chain is precisely that of the report: two instances of (Ue) (`Ue_at`) at own anchors plus orbit bookkeeping (`row_mass_eq`, `own_mass`, `third_sum`, `side_mass`). Status: 12 theorems, **PROVED (choice-free)**; `sumFin_zero` [propext] and the other 11 — including the two main theorems — [propext, Quot.sound]; 0 `sorry`, 0 custom `axiom`; audit lines are in `~/conway_scratch/z2row/lean_audit.log` and the build log contains "Build completed successfully (23 jobs)." (`build.log:1349`). Modeling honesty: the module invents no skeleton layer — bits $(a_w,b_w)$, matchings $M_a/P_a$ per anchor, gauge $\varepsilon_a$, $\tau$ and $\tau_{\mathrm{Kn}}$, 3B conservation, and law (iii) are explicitly OUTSIDE Lean (docstring + INFORME_Z2ROW §4); the branch is based on ab87607 because main (f07a3d0) does not contain the quotient lineage modules, and the commit is cherry-pickable onto any branch that has them; it must not be merged into main before that quotient layer lands.

What separates the theorem from operational filter $c_1$ (measured: open-run 61,634 rows + co-X2 4,124 = 65,758 $\to$ 4,782/6,523 = **73.3%** of the exhaust corpus, 100% of RAW and SYSB, 0% of SYSA — DIAG2 §2.2) is the **skeleton bit-layer** (Level-1 of theo34 §7, explicitly irreducible), through which a skeleton row (Python) violating (F) becomes an impossible $Q$ row, killed by `row_identity_residual` without L2. Until that layer exists, $c_1$ is a Python-side filter whose quotient-level soundness certificate is precisely this module.

### 2.6 What dies and what survives

- Law (iii) **dies** as a kernel law (and as a filter would kill 100% of sound witnesses: a false-killer, the arithmetic twin of the round-3 "prod+1 ILLEGAL" mistake). Likewise dead: (A) as a universal identity, the "5-line refutation of r01–r07", the "8 Kneser edges" alternative, and the anti-$\tau$-local corollary (DIAG2 (T): the local-partner configuration is legal for the kernel; it is banned solely by our sampling policy, discriminated to 0 rows in corpus and witnesses).
- The **mod-2** laws survive: per funnel, $s^+ \equiv |s^-| \pmod 2$ is a tautology — 0 violations in 1,369,830 funnels of the corpus (DIAG2 §2.3: 6,523×210) — and per row $\sum_k s^-$ is even in every completion (derivation shared by r4audA §4.1 and r4audC §3.2: odd-type Kneser columns cancel pairwise); the consultant's "odd coins" alarm is sound *via this mod-2 law* (r4audC §3.2). Status: measured tautology EXPLORED; completion law hand-derived from PROVED inputs, formalization PENDING.
- The two bounds survive and are tight: $\sum_k s^+ \le 4$ (the kernel yields the exact value $4 - 2\cdot\mathrm{mass}(P_{ij})$; measured $\le 4$ in 127,974 rows; the consultant's "multiplicity up to 8" is false) and $\sum_k \tau_{\mathrm{Kn}} \le 2$.
- Collision cases I/II/III are **complete and correct** (r4audC §2.2: the 17-point kill region is exactly $I \cup II \cup III$ on the 30-point legal lattice, 0 surplus / 0 missing; $W(O,k) = 2\tau + s^+ + |s^-| \ge 6 \equiv \min(d_+,d_-) < 0$ on 30/30). Measured: B3 triggers 0 times on the L1 corpus (the C1 chain pre-filters it) but is the dominant kill at entry (60–77% of first failures; 96.5% of collision cells are 3-same-sign; r4audC §4.4). Status: EXPLORED (exact lattice + measurement); formalization PENDING.
- The actual local sound battery on the 2,079-witness corpus (r3audA §4): F-1 kills 1,398/2,079 = **67.2%** (RAW 678/680 = 99.7%, SYSB 720/720 = 100%, SYSA 0/679); A-1 (cross-anchor conflicts) 484/2,079 = 23.3%; union 1,399 = 67.3%; with the corrected per-box test of P1, 69.9%; with the PSD minors $E_{-4}^-$ and corrected rule 3.3, 1,794/2,079 = **86.3%**. The remaining 285 (almost all SYSA) die strictly via L2. On the exhaust corpus, the same content measures differently because the population differs ($c_1 = 73.3\%$ of skeletons; DIAG2 §2.2). Both numbers are cited; neither is averaged.

## 3. The Layer-2 wall: 6,818 sound-complete witnesses, 0 feasible (EXPLORED)

The exhaustification campaign (`~/conway_scratch/exhaust_p64/INFORME_EXHAUST.md`, canonical figures in `out/final_table.json` v2 — totals re-summed from that JSON in this session: 22,061 attempts, 6,523 witnesses, 6,523 L2-killed, 0 L2-feasible, 25 Hall-fails) sampled the 24 cells (8 sparse types r00–r07 × RAW/SYSA/SYSB) through the SOUND chain: C1 (the config-part of Thm 5/3) → Hall ($\tau$-existence via exact bipartite matching; 25 failures in 22,061, concentrated in types with deg-2 anchors) → T11/T3 audit → **Layer-2 linear kernel-only** (the double-$\mu$ funnel degree system, literal `incidence`). Result: **6,523/6,523 L1-sound-complete skeletons INFEASIBLE in Layer-2**, with two independent engines (in-house propagation+CP and `layer2b` from theo34) agreeing on every verdict — 0 disagreements. Adding the 16 theo34 witnesses re-checked from scratch (identical funnel-$s$ in 2,100 funnels per witness, `out/wit_recheck.json`) and the 279 from rerun3 (cited): **6,818 sound-complete witnesses, 0 L2-feasible**. This entire paragraph is EXPLORED (measured, reproducible with recorded seeds); nothing is excluded.

Ancillary findings of the campaign, all EXPLORED: C3 is vacuous under (b) (0 deaths in 22,061 attempts; grid pair rows are determined within the pair itself); the SOUND-L1 chain is permissive — $\tau$ exists in 99.9% of C1 survivors and the audit always passes, so that **19–52% of random skeletons pass the entire sound chain up to L2** (the brutal pruning of round-1 was almost entirely in non-sound components); spaces are exact for the first time: $10^{56.06}$ (r07) to $10^{72.96}$ (r00) skeletons with $\tau$, with exact $\tau$ counts (`out/tau_r*.json`, `sizes.json`; r00: 5,213,744,192,417,628,160 = $5.21\times 10^{18}$), and sampled fractions are $1.7\times 10^{-39} \dots 7.8\times 10^{-52}$ of the spaces. Per-type verdict: **UNDECIDED-budget** — PENDING in repo taxonomy, with the quantification above. The only theorem that would convert this into an exclusion is L2 infeasibility $\forall$-skeletons (PENDING), whose measured signature is a 1–2 round propagation kill with hand-verifiable certificates.

### 3.1 Mandatory erratum: no-split columns are dead as exclusions

The audit of P2 of round-3 (r3audB, `~/conway_scratch/r3audB_p65/INFORME_AUDIT_P2.md` §4; double/quadruple method on 3,912 control anchors) invalidated an element of the [AUGMENTED] chain of exhaust_p64: the "+NOSPLIT" columns — (2,2,2): 0 of 207,360 (aliveA) and 960 of 724,800 (aliveB); (4,2): 0 of 3,801,600 and 302,400 of 12,398,400 — count configurations where a class pair is split between two components of $M \cup P$, and interpreted them as kills. Under audited Thm 2.2, a split pair does not die: the pair is an edge of the 3-matching $M_1 \cup P_1 \cup M_{\mathrm{pair}}$ and components **merge** ($f=0$: no merger, 3,372/3,372; $f>0$: merger, 540/540, with exactly 8 / 4 split pairs per anchor in $\Gamma_3(2,8)$ / $\Gamma_4(6,4)$); the 540 control $f>0$ anchors are *real SRGs* bearing split pairs. The old reading of Lemma 1.3 as an exclusion is false as an exclusion (definitional at block level). Corrections:

- The **+NOSPLIT numbers remain valid as censuses** ("how many configs have every column unsplit") but are **withdrawn as exclusions**; split configs remap into the merged (6) family: the actual family (6) is $\approx 16,780,800$ A-configs ($= 12,771,840 + 3,801,600 + 207,360$) and $\approx 53,040,000$ B-configs (vs the 12,771,840 / 39,916,800 assumed). The **AUGA/AUGB spaces of sizes.json are stale**, pending re-census under complete R1 rules.
- The RAW/SYSA/SYSB columns of the per-anchor census and all SOUND chain measurements remain valid; **the 6,818 Layer-2 verdicts DO NOT change** — the sound chain and L2 engines never used no-split.
- The correction opens a bounded PENDING issue (r3audB §4.5): the "edge-pairs" cell — the 960/302,400 configs where the pair falls on $M/P$ *edges* of a 4-cycle. $X \ge 2$ (Cor 3.4(2) of cross34) kills only diagonal cells; a data law measured across the 3,912 anchors ($M_{\mathrm{pair}}$ coincides with an $M$ edge only inside grid squares) likely excludes them at $k=14$-deg-0, but formal exclusion remains PENDING.

### 3.2 The actual frontier: the 688 residual class

Within the 2,095 corpus of round-4 audits, the local sound battery (86.3%) leaves a residual class (r4audC §4.3): **688 witnesses** — 687 SYSA (679 fresh + 8 theo-A) plus 1 RAW (fw_r04_RAW_071), or 32.8% — that die only at the system level (387 dry-funnel traces + 301 DFS traces). For them, demands lie **inside the column space** of the funnel system: $b \in \mathrm{col}(A)$ in the 679 fresh SYSA witnesses (complete GF2 + GF3/GF5 census + exact $\mathbb{Q}$ sample), so no equality certificate — with any weight structure — can trigger; the missing theorem for this class is necessarily one of inequalities/integrality (flow), which is the terminal objective (r4audC), and these witnesses are precisely the enforced $f=0$ regime (all rows $\alpha$ or grid). Here lies the actual frontier of the hZ2 campaign.

## 4. Tensions between sources, documented (not forced)

1. **Axiom arithmetic of Z2Assembly.** The session briefing and §3 of INFORME_LEAN_P4 state "9 without axioms, 37 {propext, Quot.sound}" (§1 of that same report writes "37 with [propext] $\subseteq$ {propext, Quot.sound}", which is accurate); the canonical artifact `r3lean_p65/checkpoints/AXIOMTABLE.txt` records **9 ∅ / 3 [propext] / 34 [propext, Quot.sound]**: 37 theorems carry `propext`, but only 34 also carry `Quot.sound`. This note cites the artifact.
2. **Legality of "same-bit" rows toward co-orbit.** r4audA (§3.1, §5): the 1,256 a1b rows (bit repeated twice toward class partner) are **killed** by a new sound kill ("T3-new": the same physical member pair with two $\lambda$ completions $\implies \lambda = 1$ violated; undetected by any wave chain; marginal measured value +1 witness over A-1 $\cup$ F-1: fw_r07_RAW_012 is caught only by it). r4audC (§2.3, §4.5) and DIAG2 (§1): the same rows ("mate2same" / "legal-adjacent"; identical count 1,256 in the r4audC corpus) are **legal** ("the same bit claimed twice is the same edge"; explicitly not false-killed by their F-1-strict). Same phenomenon, identical counts, opposite verdicts: recorded here as an open disagreement; the table in §2.2 follows each session's measurement and marks the class as disputed.
3. **"67.2% / 67.3% / 1,407" are distinct unions and populations.** F-1 alone: 1,398/2,079 = 67.2% (r3audA §2.6). A-1 $\cup$ F-1: 1,399/2,079 = 67.3% (r3audA §4). The pure-equality certificate set of r4audC: 1,407/2,095 = 67.2% (corpus including the 16 theo34 witnesses; set difference against the empty sound union). And DIAG2's $c_1 = 73.3\%$ is measured on the 6,523-skeleton corpus: a different population.
4. **"688" are not 688 SYSA.** The briefing formula ("688 SYSA witnesses of enforced $f=0$ regime") is imprecise against the artifact: 688 = 687 SYSA (679 fresh + 8 theo-A) + 1 RAW (fw_r04_RAW_071) (r4audC §4.3). The $b \in \mathrm{col}(A)$ check ran on the 679 fresh SYSA.
5. **The coordinator's "~13:50" build.** No disk artifact of a coordinated re-verification at that hour exists (searched across `~/conway_scratch`); the builds with disk artifacts are the three exit code 0 logs of r3lean_p65 timestamped 14:39–14:45 CET (and the session window "13:00–13:55" of the REPORT itself does not cover them). This note cites only builds with artifacts.

## 5. Status Table

| Item | State |
|---|---|
| `Z2Assembly.lean` L1/L2/L3, bridge, capstone `quotient_system_assembles`, star identities (`star_EE` $EE^T = 10I_7+2J_7$, `star_colsum`, `posneg_eq_E`) — commit c4fbd99, **unpushed** | **PROVED (choice-free)**; axioms: 9 ∅, 3 [propext], 34 [propext, Quot.sound]; 0 sorry/sorryAx/Classical.choice |
| Transport to `Matrix99` / `block_A` ($\impliedby$ of Thm 2 at repository level; $ZV \simeq \mathrm{Fin}\,99$, 1,001 cells) | PENDING |
| `Z2RowIdentity.lean` `row_identity`/`row_identity_residual` — branch feat/z2-row-identity, commit 6a318f2 (base ab87607), **unpushed** | **PROVED (choice-free)**; [propext, Quot.sound] (`sumFin_zero` [propext]); 12 theorems, 0 sorry |
| Skeleton bit-layer ($M_a/P_a$ derivable from graph, bits $(a_w,b_w)$, gauge $\varepsilon_a$, $\tau/\tau_{\mathrm{Kn}}$; theo34 §7 Level-1) — prerequisite of all operational $c_1$ | PENDING |
| Consultant's identity (A) as kernel law | Refuted (grid rows: LHS = 0; measured 30,568 rows DIAG2, 8,990+9,058 rows r4audA+r4audC); holds only as $\alpha$ case of F-1; EXPLORED (triple independent measurement) |
| Consultant's mod-4 law (iii) | Refuted as law (EXPLORED: 47% / 49.3% / 49.4% / 28,908 legal rows $\equiv 2$); as filter, false-killer of 100% (including r00-SYSA: $\ge 83/83$) |
| mod-2 laws (per funnel $s^+ \equiv \|s^-\|$; per row $\sum_k s^-$ even in every completion) | EXPLORED (0/1,369,830 funnels; completion law hand-derived from PROVED inputs); formalization PENDING |
| Bounds $\sum_k s^+ \le 4$ (exact: $4 - 2\cdot\mathrm{own\ mass}$) and $\sum_k \tau_{\mathrm{Kn}} \le 2$; complete cases I/II/III (17-point region on 30-point lattice; $W \ge 6 \equiv \min(d_+,d_-) < 0$) | EXPLORED (measurement + exact lattice); formalization PENDING |
| Fiscal battery F-1 (and A-1 $\cup$ F-1 … full battery 86.3%) | EXPLORED (corpus 2,079, double/multiple method); skeleton form conditional on (b); formalization PENDING |
| a1b / "T3-new" kill (r4audA §5) | EXPLORED, **disputed** (r4audC/DIAG2 read same rows as legal); not integrated in any chain |
| (U)-mass-$\tau$-crowd test (r4audB §5.3, statement §7.5) | EXPLORED (kills 88.7% r04 / 84.8% r07 / 77.1% r00 of SYSA wall; 1 engine + dual assembly path); independent cross-audit + formalization PENDING |
| Exhaust corpus: 22,061 attempts, 6,523 L1-sound, 6,523/6,523 L2-killed (2 engines, 0 disagreements); +16 +279 = **6,818 witnesses, 0 L2-feasible**; C3 vacuous, sound chain passes 19–52%, spaces $10^{56.06}$–$10^{72.96}$, per type UNDECIDED-budget | EXPLORED (measured, reproducible; final_table.json v2 + chain_r*.json + wit_recheck.json) |
| Columns +NOSPLIT and spaces AUGA/AUGB of exhaust_p64 | **INVALIDATED AS EXCLUSIONS** (stale); RAW/SYSA/SYSB censuses valid; family (6)-A $\approx 16,780,800$ pending re-census; 6,818 verdicts unchanged |
| Residual class 688 ($b \in \mathrm{col}(A)$; kills only at system level) | EXPLORED (measured); terminal objective |
| Theorem $\forall$-skeletons of L2 infeasibility (by type) | PENDING |
| hZ2 (`NoInvolutionOneFixed`) | PENDING (unchanged) |

## 6. What remains (next wave)

1. **Transport to `Matrix99`** of Z2Assembly capstone ($ZV \simeq \mathrm{Fin}\,99$ or 84×84 rep/flip84 form; `ConwayAdj (block_A X)` from $\mathrm{Res} = 0$) — missing piece for complete $\impliedby$ of Thm 2 at repo precision.
2. **Skeleton bit-layer** (common prerequisite for any operational $c_1$: F-1, A-1, T3-new, (U)-mass). Until it exists, all skeleton kills remain conditional on (b).
3. **a1b / T3-new** (r4audA §5): sound kill measured at +1 witness over A-1 $\cup$ F-1, undetected by any wave chain; integrate into survivor resampling — after resolving §4.2 disagreement with r4audC/DIAG2 on a common formal interpretation.
4. **(U)-mass-$\tau$-crowd** (r4audB §5.3/§7.5, `pair_U_fixedmass`): actual mechanism behind the "2/4" box-violation counts of lift_p63 (the TWO partner columns $Q = 2$ plus a shared mate column force $f \ge 5 > 4$; 3–5 line certificates), kills 77–91% of SYSA candidates per family; requires cross-audit with second engine, then Lean.
5. **The 688 residual class** — terminal target of r4audC: flow/inequality certificates on the funnel system, type-constancy of the 42-dimensional annihilator, and role of identification (b).
6. **The $\forall$ theorem** (by type: every 7-anchor+$\tau$ skeleton yields an infeasible Layer-2 system) — the sole conversion of the 6,818/0 wall into real exclusions.
7. Prompt hygiene for next consultation: correct our own statement "each orbit has exactly 6 Kneser edges" (only $\alpha$; grid rows have 10 — r4audA §6).

## 7. Evidence

- Worktree W (read-only except this note): `Conway/Z2Assembly.lean` (2,007 lines, commit c4fbd99, unpushed); `docs/hz2_paths/64_external_cycle.md` and `24_lean_block_union.md` (style reference).
- `.worktrees/z2row/Conway/Z2RowIdentity.lean` (451 lines, commit 6a318f2, unpushed, no upstream).
- Session scratch directories (local to machine, per project convention):
  `~/conway_scratch/r3lean_p65/` (INFORME_LEAN_P4.md, LOG.md, checkpoints/AXIOMTABLE.txt, scratch/stem_{build1,final,fresh}.log),
  `~/conway_scratch/z2row/` (INFORME_Z2ROW.md, lean_audit.log, build.log),
  `~/conway_scratch/finalw_p65/` (INFORME_DIAG2.md, out/),
  `~/conway_scratch/r3audA_p65/` (INFORME_AUDIT_P1P3.md, out/),
  `~/conway_scratch/r3audB_p65/` (INFORME_AUDIT_P2.md, out/),
  `~/conway_scratch/r4audA_p66/`, `~/conway_scratch/r4audB_p66/`, `~/conway_scratch/r4audC_p66/` (three round-4 audit reports and their out/),
  `~/conway_scratch/exhaust_p64/` (INFORME_EXHAUST.md, out/final_table.json v2, out/chain_r*.json, out/wit_recheck.json, out/sizes.json, out/tau_r*.json),
  `~/conway_scratch/round_p61/` (CONSULTANT_ROUND3_P1P4.md, CONSULTANT_ROUND4_L2.md),
  `~/conway_scratch/lift_p63/` (INFORME_LIFT.md).
- Drafting log for this note: `~/conway_scratch/nota65_p66/LOG.md` (sources, literal verifications for every figure, §4 tensions).
