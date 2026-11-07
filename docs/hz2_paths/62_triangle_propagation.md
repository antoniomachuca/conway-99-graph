# Note 62: an isolated line, seen from the triangles off a (prompt 48)

No candidate passed §6 of prompt 48. hZ2 is **PENDING**. No type among r00–r07 is removed, and no
Lean file was written (`scratch/p48_lean/` was not created).

Session of 2026-11-06: Opus 5.5 (main) with Haiku 5.5 helpers H1, H2 and H3 (at most two at a time).
Scripts are in `scripts/z2_triangle_prop/`. Results and the candidate record are in
`~/conway_scratch/triangle_prop_p48/`, written "S/" below. Each candidate was written into
`S/candidates.md` before anything was computed for it. Every figure below names its output file. All
Python ran under `scripts/z2_q0_parity/run_child.py 280`. No solver, no ssh, no commit, and no
existing file was edited.

Target (note 61, prompt 48 §2): `noIsoK X` for every `X` with `FlipConway X`, i.e. δ(e) ≥ 1 at all
seven anchors. With `KType.noInvolution_of_noIsoK` (`Conway/Z2KTypeNoIso.lean`, PROVED
(choice-free), [propext, Quot.sound], as recorded in note 61; not rebuilt here) it would give hZ2
conditional on the ten CNF certificates of rows 13, 15, 19, 20, 22, 23, 24, 26, 27, 28.

## Short answer

| Lead | Candidate | Stopped at §6 step | Why | State |
|---|---|---|---|---|
| (tool) | C0, Lemma T: at an anchor, μ_e = τ∘ν̃_p, fix(μ_e) = 2(κ_e + β_e), δ(e) = κ_e, b(e) = 2β_e | not an argument | An identity. 0 failures at 3,912 control anchors, but every control anchor has α = β = 0, so the β part is untested (§1). | hand: PENDING; screen: EXPLORED |
| 1 | C-L1a (P2): no anchor carries a B line, equivalently L = ∅ | 3 | No step using t was found. The reflections of Γ₃ and Γ₄ that pair the bare prisms satisfy every other t-property used (§2.1). Globally L = ∅ is the B0 branch of note 52, which ended `s UNKNOWN`. | PENDING |
| 1 | C-L1b (P1): κ_e = 0 ⟹ β_e ≥ 1 | 1 | At (6), the only k = 14 input at e is the block law, which is vacuous there (note 25 R1). At (4,2) and (2,2,2) it reduces to the anchor-row systems of notes 23 and 25 (§5 of the prompt). | PENDING |
| 2 | C-L2a: δ(e) = #{ℓ ∋ p, ℓ ≠ e : e lies in an s = 1 block at ℓ} | not an argument | An identity (hand, k-general). 0 failures: directly at the control anchors and the special triangles, and in the form [s_D(l) = 1] = [s_l(D) = 1] at every control triangle. It restates δ(e) = 0 without giving an exclusion. | hand: PENDING; screen: EXPLORED |
| 2 | C-L2b: s_ℓ(e) = s_e(ℓ) for concurrent lines | 2 | False on the controls, at anchors (Γ₃, Γ₄) and t-free (Γ′, Γ₃, Γ₄) (§3.2). | false on the controls |
| 2 | C-L2c: the line law at the lines through p | 1 | Reduces to note 25 §§3.2, 3.4. It is read on A_W edges and is vacuous where ℓ has pattern (6). | PENDING |
| 3 | C-L3: no seven-anchor block configuration with an isolated anchor survives the Lean constraints | fails as stated | Survivors exist in 164 of the 165 classes. The only empty class is K = ∅, all-(2,2,2) (`noAllPairs`). The all-(6) configuration survives (§4). | finite list: EXPLORED (two counts agree) |
| 3 | C-L3b: at most five anchors have pattern (2,2,2) | 4 (scope) | The hand argument from `no_mirror`, 2B-const and `noFullL` removes two more classes. 162 classes remain. It excludes no pattern at an isolated anchor and removes no type. | hand: PENDING |

The stop rule of prompt 48 §9 applies. Each of leads 1–3 has a candidate that failed a filter step,
and none passed. Lead 4 is written up as a proposal in §5. It was not run.

New in this session:

- **Lemma T** (C0) gives the Lemma R corollary that prompt 48 §3 asked to check, in a sharper form:
  b(e) = 2β_e, so b(e) is even at every anchor. Summed over the anchors it gives Σ_e b(e) = 2|L|.
  P2 at every anchor is therefore *equivalent* to L = ∅. That is why lead 1 meets the open B0 branch.
- **Lead 3 enumeration.** The block configuration space over the seven anchors has 28,264,325,764
  points. bp and `noAllPairs` leave 5,297,382,820. The survivors per type are tabulated in §4, and
  this list is the precise open statement for leads 1–2.

## 0. Reproduction and corrections (H1)

Script: `scripts/z2_triangle_prop/h1_triangle_table.py`. Outputs: `S/h1/triangles.jsonl` (3,570
records) and `S/h1/h1.out`. Two methods are used for each quantity:
- δ: `rook_count` vs the number of s = 1 blocks;
- fix(μ): `comp_A` vs a direct count of transversal triangles;
- pattern: numpy BFS vs union-find.

Result: A/B disagreements 0, and `bare_prisms.out agreement: True` (`S/h1/h1.out`). The table counts
triangles per graph; "anchor" means the triangle is a line through an involution-fixed vertex.

| graph | anchor | δ | b | pattern | triangles |
|---|---|---|---|---|---|
| BvLS | yes | 10 | 0 | 1¹⁰ | 891 |
| Γ′ | no | 1 | 0 | (1,9) | 240 |
| Γ′ | no | 2 | 0 | (1,1,8) | 540 |
| Γ′ | no | 10 | 0 | 1¹⁰ | 80 |
| Γ′ | yes | 10 | 0 | 1¹⁰ | 31 |
| Γ₃ | no | 2 | 0 | (1,1,4,4) | 108 |
| Γ₃ | no | 4 | 2 | (1⁴,6) | 432 |
| Γ₃ | no | 10 | 0 | 1¹⁰ | 72 |
| Γ₃ | yes | 2 | 0 | (1,1,4,4) | 54 |
| Γ₃ | yes | 4 | 0 | (1⁴,6) | 216 |
| Γ₃ | yes | 10 | 0 | 1¹⁰ | 9 |
| Γ₄ | no | 4 | 6 | (1⁴,6) | 216 |
| Γ₄ | no | 10 | 0 | 1¹⁰ | 54 |
| Γ₄ | yes | 4 | 0 | (1⁴,6) | 108 |
| Γ₄ | yes | 6 | 0 | (1⁶,4) | 486 |
| Γ₄ | yes | 10 | 0 | 1¹⁰ | 27 |
| Paley(9) | yes | 1 | 0 | (1) | 6 |

The per-triangle join (`S/h1/h1.out` §4) finds 0 triangles with b > 0 that meet an
involution-fixed vertex, on every graph. Prompt 48 §3 read this off two counters; it is now
confirmed triangle by triangle (EXPLORED).

Correction, confirmed: note 47 §4 says fix(μ) = 2δ on all 891 triangles of Γ₃. **The claim is false
according to the current state of the repository**: `S/h1/h1.out` §3 gives (δ, fix, b) = (4, 10, 2)
at 432 Γ₃ triangles, by two methods. This matches `S0/bare_prisms.out`.

The controls other than Paley(9) have k = 22, so they have 11 anchors per involution, not 7, and 30
link lines per triangle (10 per vertex; `S/h3/concurrent.out`: 26,730 = 891 · 30 entries), not 18. Every identity screened below is k-general or t-general, or it is reported as only
screened.

## 1. C0: Lemma T (hand, k-general; screen EXPLORED)

Statement (`S/candidates.md`, C0). At an anchor e = {a, p, p′}, X_a is the set of points off E_e.
The link maps are f_ap(z) = {p, z}, f_ap′(z) = {p′, z} and f_pp′({p, z}) = {p′, (ν̃_p z)′}.
Hence μ_e = τ ∘ ν̃_p on X_a, where τ is the twin map, and

  fix(μ_e) = #{z : ν̃_p(z) = z′} = 2(κ_e + β_e),  δ(e) = κ_e,  b(e) = 2β_e.

Corollaries:
- b(e) is even;
- Σ_e b(e) = 2|L|, since each L base carries exactly one B label at its two ends (`Q1_tA`);
- Σ_e fix(μ_e) = 2(|L| + 2|K|);
- at an isolated anchor (κ_e = 0), P1 ⟺ β_e ≥ 1 ⟺ ¬P2;
- P2 at every anchor ⟺ L = ∅.

t enters only through the definition of ν̃_p.

Screen. Script `scripts/z2_triangle_prop/h3_anchor_lines.py`; output `S/h3/h3.out` (per-graph logs
`S/h3/h3_<graph>.out`, run logs `S/h3/run_<graph>.log`). Labels are read from the star maps, fix(μ_e)
from the composite (`comp_A`) and from a transversal count, and δ(e) from `rook_count`. Both points p,
p′ of each anchor were checked.

| graph | (involution, anchor) pairs | (κ, α, β, ζ) → pairs | Lemma T failures (fix, δ, b) |
|---|---|---|---|
| Paley(9) | 18 | (1,0,0,0) → 18 | 0, 0, 0 |
| BvLS | 2,673 | (10,0,0,0) → 2,673 | 0, 0, 0 |
| Γ′ | 33 | (10,0,0,0) → 33 | 0, 0, 0 |
| Γ₃ | 297 | (2,0,0,8) → 54; (4,0,0,6) → 216; (10,0,0,0) → 27 | 0, 0, 0 |
| Γ₄ | 891 | (4,0,0,6) → 324; (6,0,0,4) → 486; (10,0,0,0) → 81 | 0, 0, 0 |

Total: 3,912 anchors. α = β = 0 at every control anchor, as prompt 46 also reports, so the
b(e) = 2β_e part is checked only in the form b(e) = 0 = 2β_e. A Lean proof of Lemma T would need the
link maps of note 47 §3, which are not in Lean.

## 2. Lead 1

### 2.1 C-L1a (P2): stopped at step 3

Candidate (`S/candidates.md`): no anchor carries a B line. By Lemma T this is L = ∅.

The bare prisms (H2). Script: `scripts/z2_triangle_prop/h2_bare_prisms.py`. Outputs:
`S/h2/bare.jsonl` (2,160 records) and `S/h2/h2.out`. Method A/B grid disagreements: 0.

| graph | triangles with b > 0 | bare T′ | (s, δ, b, pattern) of every bare T′ | K-degree triple | (\|Stab(D)\|, orbit sizes) | "some g fixes V and swaps the other two", over (D, V) |
|---|---|---|---|---|---|---|
| Γ₃ | 432 | 864 | (6, 4, 2, (1⁴,6)) | (2,2,2) | (2, (2,)) × 432 | True 432, False 864 |
| Γ₄ | 216 | 1,296 | (6, 4, 6, (1⁴,6)) | (6,6,6) | (18, (6,)) × 216 | True 648 |

On the controls every bare T′ has δ(T′) = 4 and b(T′) = b(D) (`S/h2/h2.out`).

Which t-property is missing. Script `scripts/z2_triangle_prop/reflect_check.py`; output
`S/h2/reflect_check.out` (`.json`). It takes every b > 0 triangle D, every vertex V of D (other
vertices U, W) and every automorphism g with g(V) = V and g swapping U and W. Fixed points on X_V and
the count of z ∈ X_U with z ~ gz are computed with sets and with numpy (disagreements 0).

| graph | (D, V, g) | involution | fix(g) on X_V | #z ∈ X_U, z ~ gz | g swaps two bare T′ | bare T′ fixed by g | b(D) | fixed vertices of g | #v with v ~ gv |
|---|---|---|---|---|---|---|---|---|---|
| Γ₃ | 432 | yes | 0 | 2 | yes | 0 | 2 | 9 | 54 |
| Γ₄ | 1,944 | yes | 0 | 2 | yes | 0 | 6 | 9 | 54 |

These reflections behave like t at the triangle in four ways: they are involutions, they fix V, they
swap U and W, and they are fixed-point-free on X_V, so they pair the fixed points of μ (Lemma R
applies with g). They pair the bare prisms instead of excluding them. They differ from t in that 2
points z ∈ X_U have z ~ gz; for t at an anchor there are none, since z ∈ X_p is not adjacent to a
(λ = 1). Globally they have 9 fixed vertices and 54 vertices with v ~ gv. At k = 14, t has 1 fixed
vertex and 14 (`alpha1_eq_14`).

So the step that uses t would have to come from `X_self_flip` / `alpha1_eq_14` or from "t fixes only
a", not from the pairing. No such step was found. The controls cannot screen one: no control anchor
has an L base. The t-free form of P2 is false at 648 triangles (432 + 216, `S/h1/h1.out`). The global
form L = ∅ is the B0 branch of note 52, whose CNFs ended `s UNKNOWN` for all eight types (prompt 40).
**PENDING.**

### 2.2 C-L1b (P1): stopped at step 1

Candidate: κ_e = 0 implies β_e ≥ 1, i.e. ν̃_p has a twin pair on some line. At an isolated anchor the
k = 14 inputs at e are `kdeg0_single` (pattern (6), (4,2) or (2,2,2)) and the block law.
- At (6) the block law is vacuous: n_C(w) = 6 for every w (note 25 R1).
- At (4,2) and (2,2,2) it gives the anchor-row systems of notes 23 and 25, which ended without an
  exclusion.

A count of β_e from these rows is a rational combination of the anchor rows, which is §6 step 1. The
quotient traces of note 46 do not help: by Lemma T, Σ_e fix(μ_e) = 2(|L| + 2|K|), and those traces
cancel in κ₁ + 2|K| (note 47 §5). The lead 3 enumeration (§4) shows the reason at the partition
layer: the configuration with pattern (6) at all seven anchors and K = ∅ satisfies every Lean
constraint listed there. **PENDING.**

## 3. Lead 2

### 3.1 C-L2a (identity; hand, k-general; screen EXPLORED)

Statement: for an anchor e and a point p of e,
δ(e) = #{lines ℓ through p, ℓ ≠ e : e lies in an s = 1 block of the structure at ℓ}.
The reason: two concurrent lines lie in at most one grid, and a grid through e contains exactly one
other line through p. Hence δ(e) = 0 iff e lies in a block with s ≥ 2 at each of the 12 lines through
p and p′.

| screen | script | output | failures |
|---|---|---|---|
| at control anchors, both p and p′ | `h3_anchor_lines.py` | `S/h3/h3.out` (L2a lines) | Paley(9) 0 of 36, BvLS 0 of 5,346, Γ′ 0 of 66, Γ₃ 0 of 594, Γ₄ 0 of 1,782 |
| t-free, every triangle, only the symmetric form [s_D(l) = 1] = [s_l(D) = 1] | `h3_concurrent.py` | `S/h3/concurrent.out` | 0 on every graph |
| special triangles (δ = 1; b > 0) | `special_tri.py` | `S/h3/special.out` | Γ′ δ=1 0 (240 triangles), Paley(9) δ=1 0 (6), Γ₃ b>0 0 (432), Γ₄ b>0 0 (216) |

It is a reformulation of δ(e) = 0, not an exclusion.

### 3.2 C-L2b (s_ℓ(e) = s_e(ℓ)): false on the controls, step 2

If it held at k = 14, pattern (6) at an isolated anchor e would force s = 6 at e in every structure at
the 12 lines through p and p′. It does not hold.

At control anchors (`h3_anchor_lines.py`, `S/h3/h3.out`), counts of (s_e(ℓ), s_ℓ(e)) over the link
lines ℓ:

| graph | (1,1) | (4,6) | (6,4) | (6,6) |
|---|---|---|---|---|
| Paley(9) | 36 | – | – | – |
| BvLS | 53,460 | – | – | – |
| Γ′ | 660 | – | – | – |
| Γ₃ | 2,484 | 864 | 864 | 1,728 |
| Γ₄ | 10,044 | 3,888 | 3,888 | – |

Over every triangle D, vertex V and link line l at V (t-free; `h3_concurrent.py`,
`S/h3/concurrent.out`, logs `S/h3/run_conc_<graph>.log`; the method A recheck agrees on the first 50
triangles, or all 6 for Paley(9)):

| graph | entries | counter (s_D(l), s_l(D)) | s_D(l) ≠ s_l(D) |
|---|---|---|---|
| Paley(9) | 18 | (1,1) 18 | 0 |
| BvLS | 26,730 | (1,1) 26,730 | 0 |
| Γ′ | 26,730 | (1,1) 7,290; (8,8) 8,640; (8,9) 4,320; (9,8) 4,320; (9,9) 2,160 | 8,640 |
| Γ₃ | 26,730 | (1,1) 11,178; (4,6) 3,888; (6,4) 3,888; (6,6) 7,776 | 7,776 |
| Γ₄ | 26,730 | (1,1) 15,066; (4,6) 5,832; (6,4) 5,832 | 11,664 |

On the special triangles (`special_tri.py`, `S/h3/special.out`; block_A/block_B disagreements 0),
the mismatches over (D, V, l) are:
- Γ′ δ = 1: 4,320;
- Γ₃ b > 0: 2,592;
- Γ₄ b > 0: 3,888;
- Paley(9) δ = 1: 0.

Under t, δ and pattern are the same at ℓ and tℓ at every control anchor (`S/h3/h3.out`, same_delta
and same_pattern False: 0 on every graph). The symmetry is t-given and adds nothing at e.

### 3.3 C-L2c: stopped at step 1

The remaining shape is the line law n_C(w) = s at each line ℓ through p, from note 57 §2. Read at e,
it constrains the A_W edges between the blocks of ℓ. It is vacuous for each ℓ with pattern (6), so it
gives nothing at an all-(6) configuration (§4). Where it is not vacuous it is note 25 §§3.2 and 3.4.
**PENDING.**

## 4. Lead 3: the seven-anchor block configurations

Configuration (`S/candidates.md`, C-L3): K (maximum degree ≤ 2), and for each anchor a partition of
the other six anchors into blocks. Constraints, each with its Lean name (all PROVED (choice-free) as
recorded in AGENTS.md §7 and the memory notes; not rebuilt in this session):
- `bl2`, `noKDeg3`, `noBlockUnion3` / `kdeg0_single`. An isolated anchor takes one of 31 partitions:
  - (6), 1 partition;
  - (4,2), 15, given by the 2-block;
  - (2,2,2), 15 perfect matchings.

  K-degree 1 forces (1,5) and K-degree 2 forces (1,1,4).
- `bp` in partition form: a 2-block {s, s′} at e forbids the 2-block {e, s′} at s and {e, s} at s′.
  So each 3-set of anchors is the 2-block triple of at most one of its points.
- `noAllPairs`: K = ∅ with all seven anchors (2,2,2) is impossible.

Two counts. The space size is counted directly over all 2^21 graphs in method A, and by the
7!/|Aut| formula in method B.

| | method A (`l3_enum_dp.py`, `S/l3/dp.out`, `dp.json`) | method B (`l3_enum_tensor.py`, `S/l3/tensor.out`, `tensor.json`) |
|---|---|---|
| K-types with an isolated vertex | 19 (8,884 labelled graphs) | 19 |
| space size | 28,264,325,764 | 28,264,325,764 |
| survivors of bp | 5,298,324,820 | 5,298,324,820 |
| survivors of bp and noAllPairs | 5,297,382,820 | 5,297,382,820 |

`l3_compare.py` (`S/l3/compare.out`) compares the two methods entry by entry: 0 disagreements.
Method A is a DP over the anchors whose state is the set of claimed triples. Method B uses binary
compatibility with explicit loops plus einsum, and S₇ multinomials for K = ∅.

The eight open types (survivors per labelled representative, `S/l3/dp.out`; type names as in note 47
§1). Columns:
- iso: isolated anchors;
- space: configurations per representative before bp;
- "survive bp + nAP": survivors of bp and `noAllPairs`, per representative;
- "C-L3b": whether C-L3b removes any configuration of this type.

| type | K | iso | space | survive bp + nAP | C-L3b | removed? |
|---|---|---|---|---|---|---|
| r00 | ∅ | 7 | 27,512,614,111 | 4,943,362,779 − 942,000 = 4,942,420,779 | removes classes (1,0,6), (0,1,6): 2,073,960 + 18,665,640 | no |
| r01 | P₂ | 5 | 28,629,151 | 12,401,139 | none | no |
| r02 | P₃ | 4 | 923,521 | 555,561 | none | no |
| r03 | 2P₂ | 3 | 29,791 | 23,031 | none | no |
| r04 | C₃ | 4 | 923,521 | 555,561 | none | no |
| r05 | P₄ | 3 | 29,791 | 23,031 | none | no |
| r06 | P₂+P₃ | 2 | 961 | 881 | none | no |
| r07 | 3P₂ | 1 | 31 | 31 | none | no |

The r00 entry "4,943,362,779" is the bp count in `S/l3/dp.out`; the 942,000 all-(2,2,2) bp
survivors are removed by `noAllPairs`. For r07 (one isolated anchor), bp removes nothing, and all 31
partitions survive.

Classes. A class is (K-type, n6, n42, n222), the numbers of isolated anchors with patterns (6),
(4,2) and (2,2,2). There are 165 classes, and only one is empty: K = ∅, (0,0,7), excluded by
`noAllPairs`; bp alone leaves 942,000 of 170,859,375 there (`S/l3/compare.out`). For K = ∅,
selected classes:
- (7,0,0): 1 of 1, the all-(6) configuration;
- (0,7,0): 102,868,200 of 170,859,375;
- (1,0,6): 2,073,960 of 79,734,375;
- (0,1,6): 18,665,640 of 1,196,015,625.

The full list is in `S/l3/compare.out`. Orbits under S₇ were not enumerated, so the survivors are
listed by class, not up to S₇ as prompt 48 §4 asked.

C-L3b (label layer; hand, PENDING; written into `S/candidates.md` before any check). Claim: at most
five anchors have pattern (2,2,2).
1. Six (2,2,2) anchors force K = ∅.
2. Two (2,2,2) anchors e, s each lie in a 2-block at the other. `no_mirror` gives Q(e, s) ≥ 1, so
   Q(e, s) = 1.
3. Let f be the seventh anchor and e a (2,2,2) anchor. At e, f lies in a 2-block {f, u} with u a
   (2,2,2) anchor, so Q(e, u) = 1 by step 2.
4. 2B-const (hand, elementary): on a 2-block {f, u} at e, μ_p and ν̃_p are fixed-point-free
   involutions that preserve E_f ∪ E_u. So μ_p is twin on E_f iff it is twin on E_u, and the same
   holds for ν̃_p. This gives Q(e, f) = Q(e, u) = 1.
5. Then Q = 1 on all 21 bases, which contradicts `noFullL`. Seven (2,2,2) anchors is `noAllPairs`.

It removes the classes K = ∅ (1,0,6) and (0,1,6), so 162 classes remain. Five (2,2,2) anchors were not
examined. It excludes no pattern at an isolated anchor and removes no type, so no Lean file was
written for it (§6 step 4).

Patterns at an isolated anchor, all candidates:

| pattern at an isolated anchor | C0 | C-L1a | C-L1b | C-L2a | C-L2b | C-L2c | C-L3 | C-L3b |
|---|---|---|---|---|---|---|---|---|
| (6) | – | not excluded | not excluded | – | (false) | not excluded | survives (all-(6) survives) | not excluded |
| (4,2) | – | not excluded | not excluded | – | (false) | not excluded | survives | not excluded |
| (2,2,2) | – | not excluded | not excluded | – | (false) | not excluded | survives except all-(2,2,2) | ≤ 5 such anchors; not excluded |

"–" marks an identity that excludes nothing by itself. "(false)" marks a candidate that is false on
the controls.

| type | excluded by any candidate | state |
|---|---|---|
| r00–r07 | none | PENDING |

## 5. Lead 4 and new leads (proposals, not run)

- **Lead 4 (t-free).** Every triangle of an srg(99, 14, 1, 2) lies in a grid, starting with (3,3) at
  an arbitrary triangle. Leads 1 and 2 point to it:
  - lead 1's missing step is either t-specific (`alpha1_eq_14`) or the open L = ∅;
  - lead 2's laws are t-free and, at an all-(6) configuration, vacuous at e and at its link lines.

  It is stronger than the target, and the controls cannot test it at k = 14. **PENDING**, proposal
  only.
- **Lemma T into Lean.** fix(μ_e) = 2(κ_e + β_e) needs the link maps of note 47 §3 in the block
  labelling. It would make "P2 everywhere ⟺ L = ∅" a kernel statement and tie P1 to the label counts
  already used by `Q1_tA` / `K2_tA`. It removes no type by itself.
- **Lead 3 with labels.** Add the label layer (`orient_closed`, `orient_even`, `no_mirror`,
  2B-const, Q1_tA/K2_tA) to the enumeration. It would be a finite check over (partition, Q,
  orientation) data, not over adjacencies. This session did it by hand only for ≥ 6 anchors of
  pattern (2,2,2). The all-(6) configuration carries no 2-block, so this layer cannot exclude it.
  Whatever excludes that configuration has to come from off a.

## 6. Status

| item | state |
|---|---|
| hZ2 | **PENDING** |
| r00–r07 | PENDING; none removed |
| r08–r28 | PROVED at CNF scope (notes 31, 54); not re-proved, no drat-trim run |
| `noIsoK` (target) | PENDING |
| Lemma T (C0) and its corollaries (b(e) even, Σ b = 2\|L\|, P2 ⟺ β = 0) | hand: PENDING; control screen: EXPLORED |
| C-L1a, C-L1b | PENDING |
| C-L2a | hand: PENDING; control screen: EXPLORED |
| C-L2b | false on the controls |
| C-L2c | PENDING |
| C-L3 enumeration (two counts, 0 disagreements) | EXPLORED (finite list, not in the kernel) |
| C-L3b (≤ 5 anchors of pattern (2,2,2)) | hand: PENDING |
| no b > 0 triangle meets an involution-fixed vertex (controls) | EXPLORED |
| note 47 §4 "fix(μ) = 2δ on Γ₃" | false (432 triangles with b = 2) |
| Lean | none written |

## 7. Files written

New scripts (`scripts/z2_triangle_prop/`):
- `h1_triangle_table.py` (H1);
- `h2_bare_prisms.py` (H2);
- `h3_anchor_lines.py`, `h3_concurrent.py` (H3);
- `reflect_check.py`, `special_tri.py`;
- `l3_enum_dp.py`, `l3_enum_tensor.py`, `l3_compare.py`;
- `check_note62.py`: the final figure check of prompt 48 §9.
  - It found 118 numbers ≥ 10 in this note; 32 do not occur verbatim in `S/*.out` or `candidates.md`.
  - Those 32 are note and row numbers, tuples such as (1,0,6) read without their commas, the derived
    sums 3,912 and 4,942,420,779, and the JSONL record counts 3,570 / 2,160 / 3,912, which `wc -l`
    confirmed.
  - The check ran before this entry was added.

Scratch (`~/conway_scratch/triangle_prop_p48/`):
- `candidates.md`;
- `h1/h1.out`, `h1/triangles.jsonl`;
- `h2/h2.out`, `h2/bare.jsonl`, `h2/reflect_check.out`, `h2/reflect_check.json`;
- `h3/h3.out`, `h3/h3_{Paley9,BvLS,Gamma',Gamma3,Gamma4}.out`, `h3/anchor_lines.jsonl`,
  `h3/concurrent.jsonl`, `h3/concurrent.out`, `h3/special.out`, and the run logs
  `h3/run_*.log`, `h3/run_conc_*.log`;
- `l3/dp.out`, `l3/dp.json`, `l3/tensor.out`, `l3/tensor.json`, `l3/compare.out`.

This note. No Lean file, no commit, no existing file edited.
