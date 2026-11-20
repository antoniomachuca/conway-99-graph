# Note 59: the even-block law at k = 14 (prompt 46)

No candidate passed §6 of prompt 46. hZ2 is **PENDING**. No type among r00–r07 is removed,
and no Lean file was written.

Session of 2026-11-06: Opus 5.5 (main) with Haiku 5.5 helpers H1 and H3. H2 was done in the
main session. Scripts are in `scripts/z2_even_block_laws/`, and results and the candidate
record are in `~/conway_scratch/even_block_p46/` (written "S/" below). Every candidate was
written into `S/candidates.md` before anything was computed for it. Every control figure
below names its output file and its two methods.

## Short answer

| Lead | Candidate | Stopped at §6 step | Why | State |
|---|---|---|---|---|
| 1 (E1) | C1: no mutual turn | 1 (linearity) | Every input of the proposed argument is a λ/μ row of the two anchors p = 2e and x ∈ E_s, plus `pairAt_unique`. The hand derivation reached the configuration (i)–(iv) of §2 below, and no contradiction followed from it. | PENDING |
| 2 (E2) | C2: closed star cycles have even length | 3 (odd block) | Steps (i) and (ii) hold at the 2,376 control star-cycle lines (length 4), and neither uses the length. Step (iii), the only one that could see ℓ = 5, has no content. | PENDING |
| 2 (E2) | C2′: antipode law | 2 (soundness) | It is false at 2,376 of 2,376 control star-cycle lines. | false on the controls |
| 3 (F0) | C3: σ_e and ζ_e are even under E1 and E2 | 2 (soundness) | Step (b), AP, fails at all 540 F0 control lines: the antipode always lands on a K line of e. | false on the controls (step b) |

Lead 4 was not taken, and lead 5 appears only as a proposal (§6). The stop rule of prompt 46 §9
applies: each of leads 1–3 has a candidate that failed a filter step.

## 1. Reproduction (H1, H2, H3)

- **H1** (helper; I read the files). `scripts/z2_even_block/star_twist.py` on `classes_n5c.json`
  produced `S/twist_n5c.json`. It matches the saved `twist_n5c.json` record by record: 318
  records and 0 mismatches (`S/h1_compare_twist.py`, `S/h1_compare_twist.out`). I also checked
  that the two files are identical. The Counter by (twisted, f, fix_tau) in
  `S/h1_compare_twist.out` is: untwisted (0, τ-closed) 185, (1) 84, (2) 24, (3) 5, (5, τ-closed)
  1; twisted (0) 12, (1) 6, (3) 1. `screen_pairing.py` on the pickle gave `S/screen_pairing.log`.
  Its diff against the saved log, ignoring the time and `[run_child]` lines, is empty
  (`S/h1_diff_screen_pairing.txt`, 0 bytes).
- **H2** (main session). `scripts/z2_even_block_laws/class_table.py` computes Fix twice, once
  from the lists and once from the diagonal of P_μ P_ν, and asserts that the two agree. It checks
  (twisted, f, fix_tau) against `twist_n5c.json`. Output: `S/class_table.jsonl`, and
  `S/class_table.out` (0 mismatches). By (twisted, f_e, D_e), as classes / stars:

  | twisted | f_e | D_e | classes | stars |
  |---|---|---|---|---|
  | no | 0 | 0 | 185 | 478,080 |
  | no | 1 | 2 | 84 | 232,320 |
  | no | 2 | 2 | 12 | 28,800 |
  | no | 2 | 4 | 12 | 28,800 |
  | no | 3 | 2 | 2 | 3,840 |
  | no | 3 | 4 | 3 | 5,760 |
  | no | 5 | 0 | 1 (class 245) | 384 |
  | yes | 0, 1, 3 | 0, 2, 2 | 12, 6, 1 | 28,800, 15,360, 1,920 |

  These agree with the table of prompt 46 §2: 113 = 84 + 24 + 5 classes with D_e > 0, class 245,
  and 185 classes with f_e = 0.
- **Runs on the class data** (main session, for lead 1). `scripts/z2_even_block_laws/class_runs.py`
  writes `S/class_runs.out`. Method 1 walks the τ-μ paths inside Fix. Method 2 checks the walk
  against D_e = 2·#open runs and f_e = Σ run lengths. Both agree on all 299 untwisted classes
  (0 failures). No Fix point lies on a line that is not labelled Z (0 failures; hand fact 1). By
  (f, D, open-run lengths, closed-run lengths):

  | f | D | open runs | closed runs | classes |
  |---|---|---|---|---|
  | 0 | 0 | none | none | 185 |
  | 1 | 2 | (1) | none | 84 |
  | 2 | 2 | (2) | none | 12 |
  | 2 | 4 | (1, 1) | none | 12 |
  | 3 | 2 | (3) | none | 2 |
  | 3 | 4 | (1, 2) | none | 3 |
  | 5 | 0 | none | (5) | 1 |

  So every one of the 113 classes has an open run, and its two ends are half-Fix lines. That is
  the turn of lead 1.
- **H3** (helper, audited). `scripts/z2_even_block_laws/control_lines.py` computes the partner
  twice: method A from the adjacency rebuilt from `NE` and `X`, method B from the cached `Q`. The
  steps are asserted equal, and there are 0 dictionary mismatches. Output: `S/control_lines.jsonl`
  (3,912 records) and `S/control_lines.out`. By (graph, κ_e, f_e, D_e, blocks, steps):

  | graph | κ | f | D | blocks | non-K steps | lines |
  |---|---|---|---|---|---|---|
  | BvLS | 10 | 0 | 0 | 1¹⁰ | none | 2,673 |
  | Γ′ | 10 | 0 | 0 | 1¹⁰ | none | 33 |
  | Γ₃ | 10 | 0 | 0 | 1¹⁰ | none | 27 |
  | Γ₄ | 10 | 0 | 0 | 1¹⁰ | none | 81 |
  | Paley(9) | 1 | 0 | 0 | (1) | none | 18 |
  | Γ₃ | 2 | 8 | 0 | (1,1,4,4) | 16 × e | 54 |
  | Γ₃ | 4 | 0 | 0 | (1⁴,6) | 8 × 0, 4 × s | 216 |
  | Γ₄ | 4 | 0 | 0 | (1⁴,6) | 12 × s | 324 |
  | Γ₄ | 6 | 4 | 0 | (1⁶,4) | 8 × e | 486 |

  N_W = 2(m − 1) − |Fix_e| and N_W ≡ 0 (mod 4) hold at all 3,912 lines. The steps at the 540 F0
  control lines differ by graph: Γ₃ has kind-0 steps and Γ₄ has none.

The helpers made one stray file, `.t0` (H3), which I deleted. Neither helper edited a note,
prompt, Lean file or existing script.

## 2. Hand lemmas (k-general; EXPLORED on the controls, not formalized)

These are recorded in `S/candidates.md` and were written before the screens. They hold at every
control line by two methods (`scripts/z2_even_block_laws/p46_screens.py`, output
`S/p46_screens.out`, `S/p46_c1.json`). Method A works from the adjacency rebuilt from `NE`/`X`,
and method B from the cached `mu`, `nu`, `phi`, `Q`.

- **L1** (F_e). The 24 far vertices that meet E_e induce a 2-regular graph whose components
  alternate μ-edges and cross edges. x ∈ Fix_e if and only if the component of {p, x} is a
  t-invariant 4-cycle, and that 4-cycle is the partner square of O_x. Controls: Fix(A, from the
  4-cycles) = Fix(B, μ = ν) at 3,912/3,912 lines, and 4-cycle = partner square at 71,436/71,436
  Fix points.
- **L2** (eight slots). At a base {e, s} with far vertices v₁…v₄, Σ_u C(d_u, 2) = 8, 6 and 4 for
  a Z, L and K base, with d_u = |N(u) ∩ {v₁…v₄}|. At a Z base d_u ≤ 3, and d_u = 3 only for a
  partner vertex (Type II); a vertex of a kind-1 partner orbit has d_u = 2. Controls, counted per
  ordered pair (e, s): 5,616 Z and 33,342 K pairs, all correct. No L base occurs. The maximum d at
  a Z base is 2 at all 5,616, so Type II never occurs on the controls. Partner d-values are (2, 2)
  for kind 0 (1,728) and for kind 1 (9,504).
- **L3** (line witness). If s is Z or B at e, the second common neighbour c_e(s) of {p, x} and
  {p, x′} avoids E_e and satisfies Φ_p(c_e(s)) = E_s. It meets E_s if and only if e is
  half-twisted at s. Controls: 5,616/5,616 by A and by B. The equivalence is tested only on its
  "no" side, because no half-twist occurs on the controls (5,616 × False). A line carrying a Fix
  point has no half-twist (2,376/2,376).

Weak evidence: L2 (Type II, L bases) and L3 (half-twists) are statements about configurations
that the controls do not contain (note 58, item 6).

## 3. Lead 1, C1 (E1): stopped at step 1

**Statement** (`S/candidates.md`). No non-K base {e, s} is a mutual turn, meaning a base where one
orbit steps at e and the other steps at s. With C1b (no base whose orbits step at e and kind 0
respectively), E1 follows, because a half-Fix base is a turn of one of these two shapes (prompt
46 §3).

**Hand derivation.** Suppose {e, s} is a mutual turn, with x ∈ Fix_e ∩ E_s, x′ ∉ Fix_e,
p′ ∈ Fix_x and p ∉ Fix_x. Then:

- (i) both ends are Z and neither is half-twisted (L3);
- (ii) F_e and F_s each contain a t-invariant 4-cycle through the base (L1);
- (iii) the base is Type I, and its eight slots hold the two partner orbits, c_e(s), c_s(e) and
  their t-images (L2);
- (iv) Φ_p(c_e(s)) = E_s and Φ_x(c_s(e)) = E_e.

Pressing λ = 1 at the four cross edges and `pairAt_unique` gave no contradiction.

**Filter.**

- **Step 1.** Every row used is a λ/μ row of the two anchors p and x, so C1 is a combination of
  two-anchor rows and records no argument. One caveat: the two-anchor systems on record pair a
  line with its K-neighbour, not with a half-Fix line (prompt 46 §3). This particular pair was
  therefore never tested. Testing it would be an exact search over a two-anchor option system,
  which prompt 46 §1 forbids. It goes in as proposal P1 (§6).
- **Step 2** (computed anyway, for the lemmas). L1–L3 pass (§2). The turn itself never occurs on
  the controls. Step pairs per ordered (e, s) from `S/p46_screens.out` (A = B asserted): Γ₃ 00:
  864, ee: 432, ss: 432; Γ₄ ee: 1,944, ss: 1,944. The controls contain no turn, so this is weak
  evidence.
- **The kind-0 case (C1b).** At a base whose orbits step at e and kind 0, only D_e sees the turn.
  The argument would need a statement at the W-orbit of the kind-0 partner, which has no anchor
  on E_s. Nothing was derived for it.

## 4. Lead 2, C2 and C2′ (E2): stopped at steps 3 and 2

Note 58 records PC2 as PENDING, so the lead went ahead.

**C2. Statement.** A closed star cycle at a line has even length. The proposed steps at its
lines s_i, where a_i ∈ E_{s_i} is the point with μ_p a_i ∈ E_{s_{i−1}}:

- (i) p, p′ ∉ Fix_{s_i};
- (ii) the partner of O^{a_i}_p is the W_{s_i}-orbit over {e, s_{i−1}}, and the partner of
  O^{a_i}_{p′} is the one over {e, s_{i+1}}, with Φ_{a_i}(w) ∩ Φ_{a_i}(tw) = {p} and {p′}
  respectively;
- (iii) a count over the ℓ lines that is ≡ 2 (mod 4) per line and ≡ 0 (mod 4) in total.

**Controls** (`S/p46_screens.out`, `S/p46_c2.json`). The star cycles are 108 in Γ₃ and 486 in Γ₄,
all of length 4, giving 2,376 (cycle, s_i) instances.

- (i) holds at 2,376/2,376: by A, from the partner bases, and by B, from μ/ν at a_i.
- (ii) Φ intersections hold at 4,752/4,752 by A and by B. Partner bases hold at 2,376/2,376 by A
  and by B.

**Filter.** Step 1 passes: (i) and (ii) are partner statements, not row combinations. Step 2
passes for (i) and (ii). Step 3 fails. Neither (i) nor (ii) depends on ℓ: both are local at s_i
and hold the same way on a 5-cycle. Step (iii) is where the odd length would have to enter, but I
found no count that is ≡ 2 (mod 4) per line. Note 58 §2 rules out a ±1 alternation along a
control 4-block, so the count cannot be a colouring.

**C2′. Statement.** For x ∈ E_{s_i}, μ_x(p) lies on the antipodal line s_{i+ℓ/2}.

**Filter.** It fails step 2 at 2,376/2,376. The offsets of μ_a(p), μ_a(p′), ν_a(p) and ν_a(p′)
are as follows (`S/p46_screens.out`, "c2 offsets"). In Γ₃ all four land on lines outside the
cycle and off the K lines of e (432 each). In Γ₄ all four land on a K line of e (1,944 each). No
image lands on the cycle.

## 5. Lead 3, C3 (F0): stopped at step 2

**Statement.** Assume E1 and E2. At a line with f_e = 0, every non-K base has step pair (s, s) or
(0, 0); call their numbers σ_e and ζ_e.

- (a) K0E: a kind-0 cycle has even degree at every line, so ζ_e is even.
- (b) AP: the antipode of e on the (even) star cycle C_s gives a fixed-point-free involution on
  the (s, s) lines, so σ_e is even.

Then σ_e + ζ_e = 5 is impossible. k = 14 enters through the evenness of C_s in (b).

**Controls** (`S/p46_screens.out`, `S/p46_c3.json`):

- (a) K0E holds on all 54 kind-0 cycles (Γ₃, length 8, degree multiset 2⁸).
- (b) AP fails at all 540 F0 control lines: Γ₃ 216/216 and Γ₄ 324/324. The antipode always lands
  on a K line of e, never on an (s, s) line.
- At the f = 0 lines, (σ, ζ) is (2, 4) in Γ₃ (216 lines) and (6, 0) in Γ₄ (324 lines). Both are
  even, and neither has a turn.

**Filter.** Step 2 fails, through (b). K0E passes on 54 cycles. That is weak evidence, because
the cycles are all of one shape.

**Observation S4Z4** (EXPLORED, controls only). S_e ≡ Z_e ≡ 0 (mod 4) at 3,912/3,912 lines, with
A = B. S_e and Z_e count the orbits through e that step at s and kind 0 respectively. This is not
a reduction: S_e + Z_e = N_W, so S4Z4 contains N_W ≡ 0 (mod 4). At (5,1), by hand fact 4, that is
the even-block law for f_e even, the target restated. Its content beyond N_W is the split into
S_e and Z_e, and I have no argument for that split. PENDING.

## 6. Proposals (not taken; for Antonio)

- **P1** (lead 1). Treat the half-Fix pair (e, s) as an anchor pair. It differs from the
  K-neighbour pairs of note 37 §7.6. Deciding it means solving a two-anchor option system, which
  prompt 46 §1 forbids. It needs a decision on whether this pair type may be searched.
- **P2** (lead 3). KI (hand, from `blockLaw` at a K singleton T = {k}, k = 14). Every far vertex
  over a base disjoint from {e, k} has exactly one neighbour in V_K, the four far vertices over
  {e, k}. Vertices over {k, s} have none. Each u ∈ V_K then has 10 neighbours over bases avoiding
  e and k, and with u they form 5 triangles, an odd number. This is where k = 14 and the size 5
  could meet. It is untested: the controls have k ≠ 14, where the identity has a different right
  side. It is recorded as an observation, not a candidate.
- **P3** (lead 5). The A_W rows (`aw.py`) at a (5,1) class, used in a hand count. Not started.

## 6b. Follow-up of 2026-11-06: P1 and P2, run on Antonio's instruction

Antonio's instruction: "do P1 and P2, you can use the omarchy for kissat". It lifts the bans of
prompt 46 §1 on solvers and omarchy for these two proposals only. The statements were appended to
`S/candidates.md` before any output existed. The mechanical work was done by Haiku helpers (one
encoder, one screen), and I read their figures from the files.

**P2 (stopped at step 2).** KI is not new: it is S1 (`Z2Q0Deg3.sB_oneK`, the k = 14 form of G3).
What is new is a W–W statement. At a K base {e, g}, for u = {p, y} ∈ V_K, the k − 4 far
neighbours of u off E_e ∪ E_g carry a perfect matching (λ = 1). Φ_y indexes them by the points
z of T: Φ_y(w_z) = {p, z}. This gives a fixed-point-free involution π_u of T, and ρ_u comes the
same way from Φ_p. The screen is `scripts/z2_even_block_laws/p2_screen.py`, with outputs
`S/p2/p2_screen.out` and `.json`. It uses two methods: Φ from the rebuilt adjacency and from the
cached `phi` (A = B), and the matching by Python loops and by numpy (agree).

- **The structure holds** at every control instance (involution, ordered K base, p, y): BvLS
  106,920, Γ′ 1,320, Γ₃ 4,968, Γ₄ 20,088. At Paley(9), T is empty (72 instances).
  - N(u) meets E_e ∪ E_g only in {p, y′} and {p′, y}.
  - |N(u) ∩ V_TT| = k − 4.
  - N(u) ∩ V_TT carries a perfect matching.
  - ι_y and ι_p are bijections onto T.
- **The hoped-for law fails.**
  - π_u commutes with τ at 0 of 4,968 Γ₃ instances and at 6,804 of 20,088 Γ₄ instances. (At
    BvLS, π_u = τ, since every base is K.)
  - The number of lines that π_u maps onto themselves is 1, 3, 4 or 5 on Γ₃. The value 4 occurs
    864 times, so even this number has no fixed parity. Γ₄ gives 3, 5 or 9.
  - The same holds for ρ_u.

So no law "π_u pairs the lines of T" exists, and P2 gives no parity at the 5-block. State: the
matching has a hand proof (λ = 1, k-general) but is not formalized, and the screen is EXPLORED; P2 as a route is closed on
the controls.

**P1 (closed, no verdict).** `scripts/z2_even_block_laws/p1_cnf.py` builds the local X-bit CNF of note 37
(`local_cnf.py`, imported without changes) with:

- m = 7 and anchors on lines 0 and 2;
- families PT, LM:0, LM:2, LMX:0:2, G:0:1, BLK:0, BLK:2;
- K units 0-1 and !0-2 … !0-6;
- HALF: 4 ∈ Fix_0 and 5 ∉ Fix_0.

The variants are H, Hm (adds 1 ∈ Fix_4, the turn at both ends) and Hn (adds 1 ∉ Fix_4, kind 0).
The kinds at line 2 are free. Up to the B₇ relabelling, H is the statement "some line of
K-degree 1 has D_e > 0". So UNSAT for H, or for both Hm and Hn, would give E1 at K-degree-1
lines, at CNF scope.

- The first build had an error in my spec: the Fix literal excluded y = x′. The self-test
  caught it, with 0 agreements on BvLS, where every point is in Fix through a K line.
  - After the fix, the Fix literal against μ = ν̃ from the pickle gives 0 disagreements at every
    (p, x) of all 363 controls, and 0 violated definition clauses (`S/p1/selftest.out`).
  - The first CNFs are kept in `S/p1/v1/`. They differ only in disjuncts that `!0-2` already
    rules out, and they were not run.
- **Run.** Kissat 4.0.4 on omarchy, `~/conway_kit/p46_p1_20261106/`, started 2026-11-06 01:17:54,
  `--time=21600`, nice 10, no proof (triage), with sha256 checked on both ends (`sha256.txt`,
  `provenance.txt`). The gate instance `gate_N` = `neg_deg3_T.cnf` of note 37 §2.2 is
  unsatisfiable by Theorem P′, and it runs with the same binary, flags and limit.
- **Reading rule (fixed before the results).**
  - A timeout on H, Hm or Hn says nothing.
  - An UNSAT counts only after a rerun with DRAT and drat-trim `s VERIFIED` with rc 0.
  - A SAT model is decoded and checked clause by clause.
  - If gate_N is not refuted, the gate has failed again, in a 6 h version of note 37 §2.2.

| CNF | vars / clauses | sha256 (16) | Kissat (omarchy `log/*.log`, `status.log`) |
|---|---|---|---|
| H | 104,364 / 478,918 | 05f8a7d36e53b2b5 | `s UNKNOWN`, rc 0, 21,493.8 s, 42,255,506 conflicts |
| Hm | 104,365 / 478,931 | 6f8a9e30360669dd | `s UNKNOWN`, rc 0, 21,482.8 s, 41,467,255 conflicts |
| Hn | 104,365 / 478,931 | 51cb0d424bb8263d | `s UNKNOWN`, rc 0, 21,473.7 s, 38,788,371 conflicts |
| gate_N | 30,157 / 38,967 | f3cac500ebf4ad92 | `s UNKNOWN`, rc 0, 21,491.1 s, 92,372,673 conflicts |

**P1 outcome (2026-11-06 07:17:55, all four ended at the limit).** Kissat did not refute gate_N,
which Theorem P′ makes unsatisfiable, in 6 h and 92 M conflicts. That is the gate failure of note
37 §2.2 again, now at 18 times the time limit. Under the reading rule fixed above, the three
`s UNKNOWN` results on H, Hm and Hn say nothing about E1. No proof was written, so there is
nothing to verify or delete. P1 is closed with no verdict. A further Kissat run of this encoding
would repeat the same failure. Any later attempt needs a method that refutes gate_N first
(note 56 §6: parity reasoning).

## 7. Class families and types

The class families, with what each candidate would exclude if it were a theorem:

| Family | classes | stars | C1 (+C1b) → E1 | C2 → E2 | C3 → F0 | State |
|---|---|---|---|---|---|---|
| D_e > 0 (f = 1, 2, 3) | 113 | 299,520 | yes | no | no | PENDING |
| class 245 (f = 5) | 1 | 384 | no | yes | no | PENDING |
| f = 0 | 185 | 478,080 | no | no | yes (under E1, E2) | PENDING |

The 19 twisted classes are excluded by `no_twist`, which is PROVED (choice-free), axioms
[propext, Quot.sound], per the docstring and the `#print axioms` line in `Conway/Z2Twist.lean`.

The eight types:

| Type | Removed by this note | Would EB remove it | State |
|---|---|---|---|
| r00 | no | no | PENDING |
| r01 | no | yes | PENDING |
| r02 | no | yes | PENDING |
| r03 | no | yes | PENDING |
| r04 | no | no | PENDING |
| r05 | no | yes | PENDING |
| r06 | no | yes | PENDING |
| r07 | no | yes | PENDING |

r08–r28 are PROVED at CNF scope (notes 31 and 54). This session did not touch them.

## 8. Status

| Item | State |
|---|---|
| EB (`noKDeg1`) | PENDING |
| E1, E2, F0 | PENDING |
| L1, L2, L3 | EXPLORED (hand, k-general; controls, two methods) |
| KI = S1 (`Z2Q0Deg3.sB_oneK`) | PROVED (choice-free), axioms [propext, Quot.sound] (docstring and `#print axioms` line in `Conway/Z2Q0Deg3.lean`); not new (§6b) |
| S4Z4 | EXPLORED (controls only) |
| C1, C2, C3 | PENDING (each failed a filter step) |
| C2′, AP | false on the controls |
| P2 matching π_u at K bases | EXPLORED (hand proof from λ = 1, not formalized; screened on the controls); the τ-commuting law is false on the controls |
| P1 local CNFs H, Hm, Hn | EXPLORED: Kissat `s UNKNOWN` at 6 h each; gate_N also `s UNKNOWN` (gate failed, §6b) |
| hZ2 | PENDING |
| Lean | none written |

## 9. Process

- Python ran through `run_child.py`, with two exceptions. One `python3 -I -c` command (under
  1 s) printed a Counter over `S/class_table.jsonl`; no figure in this note depends on it, and
  `S/class_table.out` covers the same counts. One heredoc `python3 -` ran outside `run_child`; it
  edited `p46_screens.py` (vectorization) and computed nothing. The same slip is recorded in
  note 58 §6.
- `pgrep` was checked before the screen runs. No Lean, lake, solver or drat-trim process belonged
  to this session. The single match was a macOS service whose name contains "lean".
- Until Antonio's follow-up instruction (§6b): no solver, ssh or omarchy. After it, Kissat ran on
  omarchy for P1 only (§6b). Throughout: no commit, and no edit of an existing file. New files: the four scripts in
  `scripts/z2_even_block_laws/` and this note.
- Run times: `p46_screens.py` 6.4 s, `control_lines.py` 4.6 s, the others under 1 s.
