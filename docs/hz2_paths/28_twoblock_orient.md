# Path 28. 2-blocks in Lean, orientation of the Q = 1 bases, BP across anchors

Date: 2026-10-29. Branch feat/hz2-cube-and-conquer. Follows note 25 §4.2 and §6.

Notation as in notes 22 and 25.
- Anchor edge e, with points p ∈ E_e and p' its twin.
- Star maps μ_p and ν̃_p: μ_p(x) = y means {p, x} ~ {p, y}; ν̃_p(x) = y means {p, x} ~ {p', y'}.
- tA(e, s): μ_p is the twin map on E_s. tA(s, e): ν̃_p is the twin map on E_s, which is equivalent to μ_x being the twin map on E_e for x ∈ E_s.
- For the base c = {e, s}, Q(lo c, hi c) = [tA(e, s)] + [tA(s, e)]. Kind 2 means both hold.

## Short answer

1. **BP and Lemma 2B are now Lean theorems** (Conway/Z2TwoBlock.lean). Both are PROVED (choice-free), axioms [propext, Quot.sound].
   - The Lean form of Lemma 2B is local and needs no 2-block. At an anchor p, μ_p straight and ν̃_p crossed on one pair of edges is impossible (`lemma2B`), and so is the reverse (`lemma2B'`).
   - BP (`bp`, `bp_star`) holds for every closed pair {s, s'} at e: a 2-block, or two singleton blocks.
   - Not formalized: the step from the local form to note 25's statement "on a twin-free 2-block μ_p = ν̃_p", and the three-type classification. Both are short hand arguments (§1).
2. **Orientation lemma** (Conway/Z2Orient.lean), PROVED (choice-free), axioms [propext, Quot.sound].
   - Suppose every base at e has Q ≥ 1. Then O_e = {s : tA(e, s)} is a union of blocks at e (`orient_closed`, k-general).
   - If, in addition, no base at e is kind 2, then |O_e| is even (`orient_even`; k = 14, through `noBlockUnion3` and `bl2`).
   - Consequence: no residual has Q = 1 on all 21 bases (`noFullL`). This excludes L = K₇, one of the 1,044 L-graphs at K = ∅.
3. **The hand count "BP across anchors"** (note 25 §6.2) excludes no pattern at a single anchor. One forbidden link per anchor does not force a union of size 3 (§3).
4. **Exclusivity and the mirror lemma** (hand proof, k-general; not in Lean) couple the 2-block types at anchors e and s (§4). Together with `noFullL` they give: (2,2,2) cannot hold at all seven anchors when K = ∅. That is the only new exclusion of this round, and it is a hand proof.

None of this proves hZ2, which stays PENDING.

## 1. BP and Lemma 2B in Lean

`Conway/Z2TwoBlock.lean` (imports Conway.Z2BlockLaw):

| Theorem | Statement | Hypotheses | Axioms |
|---|---|---|---|
| `common3` | two distinct vertices have at most two common neighbours | ConwayAdj | [propext, Quot.sound] |
| `twoB_core` | two distinct far vertices through one point have no two distinct common far neighbours | ConwayAdj | [propext, Quot.sound] |
| `lemma2B` | ¬(μ_p x = y ∧ μ_p x' = y' ∧ ν̃_p x = y' ∧ ν̃_p x' = y) | FlipConway | [propext, Quot.sound] |
| `lemma2B'` | ¬(μ_p x = y' ∧ μ_p x' = y ∧ ν̃_p x = y ∧ ν̃_p x' = y') | FlipConway | [propext, Quot.sound] |
| `bp_gen`, `bp` | {s, s'} closed at i, v with one point on each of E_s, E_s' ⇒ v has no neighbour {q, z}, q ∈ E_i, z ∈ E_s ∪ E_s' | ConwayAdj, k = 14 via `blockLaw` | [propext, Quot.sound] |
| `bp_star` | x ∈ E_s, y ∈ E_s', q ∈ E_i: μ_x(q) ≠ y, and ν̃_x(y) ∉ E_i | as `bp` | [propext, Quot.sound] |

Proof of `lemma2B`. Under the four relations, {p, x} and {p', x} are distinct, non-adjacent far vertices with three common neighbours: the point x, {p, y} and {p', y}. The last two come from flipping μ_p x' = y' and ν̃_p x' = y. This contradicts μ = 2.

The local form is stronger than note 25's statement, because it does not mention blocks. To recover note 25's Lemma 2B, let {s, s'} be closed at p and twin-free. Then μ_p and ν̃_p each map E_s into E_s' (by closure, irreflexivity, X(v, flip v) = 0 and twin-freeness). Each is injective (λ = 1 at p, μ = 2 at p'), so each is the straight or the crossed matching. If they differ, `lemma2B` or `lemma2B'` applies. These steps are hand arguments; the injectivity and existence of the star maps are not yet in Lean.

These results were never screened against a control: no control has a 2-block (note 25 §4.2). The Lean proofs replace that screen.

## 2. Orientation of the bases (Conway/Z2Orient.lean)

All theorems listed are PROVED (choice-free), axioms [propext, Quot.sound], except the `shape*` tables ([propext]) and `off_diag` (no axioms).

- `twinAll`: tA(e, s) does not depend on the chosen points of E_e and E_s. Flip invariance moves it between the four point pairs.
- `Q_bidx`, `K2_tA`, `Q1_tA`: Q(lo c, hi c) = [tA(e, s)] + [tA(s, e)]. Kind 2 means both hold; Q = 1 means exactly one holds.
- `no_cross`, `orient_closed` (k-general). Assume every base at e has Q ≥ 1, and suppose y, z are adjacent, lie on e, and satisfy ot(y) ∈ O_e, ot(z) ∉ O_e. Then the triangle law at the adjacent pair (`adj2`: at most one common neighbour) fails. So O_e is closed at e.
- `orient_even` (k = 14). The complement of O_e is closed too (`blockClosed_compl`). If |O_e| is odd, then |O_e| or its complement has size 1, 3 or 5:
  - size 3 is excluded by `noBlockUnion3`;
  - size 1 or 5 gives a closed singleton, and `bl2` then makes that base kind 2, against the hypothesis.
- `noFullL`. If Q = 1 on all 21 bases, every out-degree |O_e| is even, but the out-degrees add up to 21.

What `noFullL` removes: L = K₇ at K = ∅. The other 1,043 L-graphs at K = ∅ (note 10) are untouched.

## 3. BP across anchors (note 25 §6.2): the hand count

The lead. A (2,2,2) anchor e with blocks {s, s'} forbids, at anchor s, the link e–s' (BP), and symmetrically e–s at s'. So every other anchor loses one link. Could enough lost links force a union of size 3 somewhere?

Result: not from BP alone. A single missing link at anchor s excludes none of the patterns allowed by `noBlockUnion3`:
- (6) stays connected without one link;
- in (4,2) and (2,2,2), e can sit in a block that does not contain s'.

With several (2,2,2) anchors, anchor s loses several links. I found no arrangement in which the lost links isolate a set of size 3 at some anchor, and I did not prove that none exists. The count did not reach an exclusion. What came out of it are §2 and §4.

## 4. Exclusivity and the mirror lemma (hand proof, k-general)

**Exclusivity.** Let v = {p, x}, with p ∈ E_e, x ∈ E_s, and let the base {e, s} not be kind 2. Then at most one of these holds:
- (A_p) μ_p(x) = ν̃_p(x);
- (A_x) μ_x(p) = ν̃_x(p).

Proof. Write y = μ_p(x) and w = μ_x(p).
- (A_p) says v ~ {p', y'}. Flipping v ~ {p, y} gives tv ~ {p', y'}, and flipping v ~ {p', y'} gives tv ~ {p, y}. So {p, y} and {p', y'} are common neighbours of v and tv.
- In the same way, (A_x) makes {x, w} and {x', w'} common neighbours.
- Now v and tv are not adjacent (`X_self_flip`), so they have exactly two common neighbours. The four vertices above are distinct unless y = x' and w = p', which is the kind-2 case.

**From closed pairs to agreement.** Let {s, s'} be closed at e and Q(e, s) = 0. Then μ_p and ν̃_p are twin-free on E_s, and twin-free on E_s' too, because a twin pair on one edge of a closed pair forces the twin map on both. By §1, μ_p = ν̃_p on E_s ∪ E_s', so (A_p) holds for every p ∈ E_e and x ∈ E_s.

**Mirror lemma.**
1. Suppose {s, s'} is a type-1 2-block at e (twin-free, μ_p = ν̃_p). Then e lies in no closed pair at s, and likewise at s'. If {e, u} were closed at s, then Q(e, s) = 0 would give (A_x) at s, and exclusivity rules out (A_p) and (A_x) together.
2. Suppose {s, s'} is of type 2 at e: μ_p is the twin map, and ν̃_p links s and s'. If e lies in a 2-block at s, that block is of type 3:
   - ν̃_x is the twin map on E_e, by tA(e, s);
   - μ_x is not, because ¬tA(s, e).
   Symmetrically, type 3 at e gives type 2 at s.

**Corollary (K = ∅).** Suppose every anchor has pattern (2,2,2). Then:
- by item 1, no 2-block is of type 1;
- so every base has Q = 1, since types 2 and 3 orient both of their bases one way;
- `noFullL` then gives a contradiction.

The same argument applies whenever every edge at every anchor lies in a closed pair.

**Status.** PENDING (hand proof). The Lean work this needs:
- existence and injectivity of μ_p(x) and ν̃_p(x), via `LineLaw.sq` at (p, v) and at (p', v);
- exclusivity, from `common3` and `X_self_flip`;
- the closed-pair step, from `lemma2B` and `lemma2B'`.

**What it does not do.** It excludes (2,2,2) only when the pattern holds at all seven anchors. A single (2,2,2) anchor, or a mix of (2,2,2) with (6) or (4,2), is not excluded.

## 5. Status

| Result | State | k-dependence | Where |
|---|---|---|---|
| `lemma2B`, `lemma2B'` (local Lemma 2B) | PROVED (choice-free), [propext, Quot.sound] | general | Z2TwoBlock |
| Lemma 2B as in note 25 (2-block form), the three types | PENDING (hand proof, §1) | general | — |
| `bp`, `bp_star` (BP) | PROVED (choice-free), [propext, Quot.sound] | k = 14 (block law) | Z2TwoBlock |
| `orient_closed` | PROVED (choice-free), [propext, Quot.sound] | general | Z2Orient |
| `orient_even` | PROVED (choice-free), [propext, Quot.sound] | k = 14 | Z2Orient |
| `noFullL` (L = K₇ excluded) | PROVED (choice-free), [propext, Quot.sound] | k = 14 | Z2Orient |
| Exclusivity, mirror lemma, all-(2,2,2) exclusion | PENDING (hand proof, §4) | general (+ `noFullL`) | — |
| BP across anchors: single-anchor pattern exclusion | none found | — | §3 |
| hZ2 | PENDING | — | — |

Verification:
- `lake env lean Conway/Z2TwoBlock.lean` and `lake build Conway.Z2TwoBlock` (stems twoblock_02, twoblock_build01);
- `lake env lean Conway/Z2Orient.lean` (stem orient_04, rc 0, peak RSS 464 MB) and `lake build Conway.Z2Orient` (stem orient_build01, rc 0, peak RSS 515 MB).

All were run under scratch/lead_bounded_long_20261011.py with a 4 GiB cap.
