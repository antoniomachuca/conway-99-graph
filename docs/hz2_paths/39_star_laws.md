# Path 39. Three star laws (E1, E2, E3)

Date: 2026-10-30. Branch `feat/hz2-cube-and-conquer` (worktree `.worktrees/hz2-cubes`).
Prompt 32. No solvers. No Lean module: no candidate passed its screen.
The screen below reads `classes_n5c.json` only. It does not search for a 0-1 point.

Status of hZ2: **PENDING**. Status of the even-block law: **PENDING**.

## Short answer

E1, E2 and E3 each fail at a named point. None of r00–r07 is removed.

E1 (τ-closure of Fix) is true at all 3,912 control anchors and false as a partner-map
claim on the 113 LP-feasible classes with f_e ∈ {1, 2, 3}. The partner of a point in Fix
is an anchor orbit, and the partner of its twin is a W-orbit with intersection of size 1.
The number of points outside Fix equals N_W, so those W-orbits are used once each.
`pairAt_unique` does not force a second point into the intersection.

E2 (class 245) is one 5-cycle of Z-edges with μ = ν, and μ does not commute with τ.
(Ue) at the anchor and the diagonal of (U) close on this star: every W-orbit meets the
anchor in total weight 4, which is |Φ(w)| + |Φ(tw)|, and each anchor orbit has exactly
one neighbour of weight 2, its partner. The odd length is not used.

E3 (N_W ≡ 0 mod 4) was tried with two quadratics. Σ |Φ(w) ∩ Φ(tw)|² equals N_W, because
the summands are 0 or 1. Σ_w |Φ(w) ∩ Fix|² equals |Fix|(|Fix| + 8), which is 0 mod 4 for
every |Fix|. The transversal count of note 37 §4 at b = 5 gives 2 ≡ 2 (mod 4). E3′ does
not appear in these identities.

## Checkpoint after E1

τ-closure does not follow from the partner map of one anchor. On class 2 (f_e = 1, orbit
1,920) the free Fix is {7, 9}, with μ(7) = ν(7) = 9, so the partner of O_7 is the anchor
orbit O_9. The twin 6 is outside Fix (μ(6) = 8, ν(6) = 3), so the partner of O_6 is a
W-orbit with Φ(w) ∩ Φ(tw) = {6}. That set has size 1. The same count holds for all 113
untwisted classes that are not τ-closed: the number of free points outside Fix equals
N_W = 10 − 2f_e, with 0 mismatches. A proof of E1 needs a constraint that is not item 3
of note 37 §9.1 and not the 379 one-anchor rows.

## E1. Where the partner argument stops

Notation as in note 37 §9.1. O_x is the t-orbit of {p, x}. Fix = {x : μ_p x = ν̃_p x}.
τ is x ↦ x′ on the points off E_e.

The following is the reading already in §9.1, from `Z2Partner.partner`, `pairAt_symm`
and `pairAt_unique`. It is not a new lemma.

1. If x ∈ Fix and y = μ_p x, the partner of O_x is O_y. Both edges are Z unless the pair
   is the K-edge, in which case the partner is the mate (`excl_mate`).
2. If x ∉ Fix, the partner of O_x is a W-orbit {w, tw} and Φ(w) ∩ Φ(tw) = {x}.
3. Partners are unique, so |Φ(w) ∩ Φ(tw)| ≤ 1, and the number of W-orbits with a
   nonempty intersection is N_W = 2(m − 1) − |Fix|.

Take x ∈ Fix with x′ ∉ Fix. Item 1 puts the partner of O_x on an anchor orbit. Item 2
puts the partner of O_{x′} on a W-orbit whose intersection has size 1. These are
different orbits, so uniqueness does not merge them. Item 3 is satisfied, not violated.

At a (5,1) anchor of k = 14 one has |Fix| = 2 + 2f_e and N_W = 10 − 2f_e. The two points
of the K-edge lie in Fix. The points outside Fix are exactly the free points outside Fix,
and there are 10 − 2f_e of them, one W-orbit each. The assignment is a bijection between
those points and the W-orbits that meet Φ(w) ∩ Φ(tw). No orbit is asked to carry two
points.

The same bijection was counted on the 113 untwisted classes with f_e ∈ {1, 2, 3}
(84 + 24 + 5), against `classes_n5c.json`. Mismatches: 0. Class 2 is the example above.
These 113 classes are LP-feasible at one anchor (note 37 §9.3), so the C4 rows, which are
the row form of items 2 and 3, do not cut them.

(U) and (Ue) do not cut them either. For an anchor orbit o, (Ue) at the anchor edge has
right-hand side 2. The partner contributes 2, so Q vanishes on every other anchor orbit,
including the mate O_{x′} when x′ ∉ Fix. The partner of o is not that mate, so the
partner also contributes 0 to the product sum below. On the mate pair, Mq = 2 and Q = 0,
so (U) says Σ_w Q(o, w) Q(w, mate) = 2. One W-orbit with weight 1 on o and weight 2 on
the mate meets the equation, and weight 2 on the mate is the partner given by item 2.
The equation does not ask for a second point of Fix inside that intersection.

The statement "Fix is τ-closed" holds at all 3,912 control anchors (note 37 §9.2). The
screen is not vacuous: the same test fails on 113 of the 299 untwisted (5,1) classes.
What fails is the proof, not the control check. No Lean module.

## E2. Class 245

Class 245 is the unique untwisted class with f_e = 5. Orbit size 384, type ZZZZZ,
μ = ν on the ten free points, Fix τ-closed, N_W = 0. The K-edge is the remaining pair
in Fix. μ does not commute with τ, so neither edge map ι_μ nor ι_ν̃ is defined.

The five μ-pairs, written as edges of the free graph, are

(0,1), (0,2), (1,3), (2,4), (3,4).

Every free edge has degree 2, and the component is the 5-cycle 0–1–3–4–2–0. The partner
of O_x is O_{μx}, which lies on the next edge of this cycle, not on the mate orbit over
the same edge.

What the W-vertices see, from the quotient equations already proved:

- `quotient_Ue` at the anchor edge: the sum of Q from an anchor orbit to the twelve
  orbits through that edge is 2. The partner contributes 2, so Q is 0 from that orbit
  to the other eleven anchor orbits.
- On a W-orbit the same sum is 4. No W-orbit is a partner of an anchor orbit (N_W = 0,
  and Q is symmetric), so the four units are four anchor orbits of weight 1.
- `incidence` gives |Φ(w)| = 2 for every w that avoids the anchor. Summing
  [x ∈ Φ(w)] + [x ∈ Φ(tw)] over the twelve points x recovers the same 4. (Ue) is
  saturated by the incidence count. It does not see the cycle.
- `Q_row` is 12 and `Q_sq_row` is 14. `Q_two_unique` (PROVED (choice-free), axioms
  [propext, Quot.sound]) says each orbit has exactly one neighbour of weight 2. For an
  anchor orbit that neighbour is its partner. The 14 is the diagonal of (U). It is
  spent on uniqueness of the partner, before the 5-cycle enters.

The odd length would matter if μ commuted with τ: ι_μ would then be a fixed-point-free
involution on five edges. It does not commute. The controls do not test this case.
Their μ = ν anchors have f_e ∈ {0, 4, 8} (note 37 §9.2), even non-K parts. A screen of
E2 on the 363 involutions is vacuous. No Lean module.

## E3. One quadratic attempt

Two counts, each stated k-generally and then specialised. Both are silent at a (5,1)
anchor.

**Intersection square.** By §9.1 item 3, δ(w) = |Φ(w) ∩ Φ(tw)| is 0 or 1, and the sum
over the t-orbits of W equals N_W. Then Σ δ(w)² = Σ δ(w) = N_W. The square is the same
integer as the linear count. It is not a second evaluation, and it is not a congruence.

**Fix Gram.** Let W be the far vertices that avoid E_e, and let d(x) be the number of
w ∈ W with x ∈ Φ(w). `row12` gives {p, x} twelve far neighbours. `incidence` at p and at
p′ gives one neighbour through p and one through p′. Those two are distinct, so d(x) = 10.
This 10 is the Conway far-degree, not a free parameter.

Fix is closed under μ_p. For x ≠ y in Fix, the number of w with {x, y} ⊂ Φ(w) is 0 when
y = μ_p x and 1 otherwise. The adjacent case is λ = 1 (`common_sum_adj`): the unique
common neighbour of {p, x} and {p, μ_p x} is the point p (`fv_pts`), so no far w
contains both. The non-adjacent case is μ = 2 (`common_sum_nonadj`): p is one common
neighbour and the other is far, and |Φ(w)| = 2 forces Φ(w) = {x, y}. Each x ∈ Fix has
|Fix| − 2 ordered partners y ∈ Fix other than itself and μ_p x, and each such pair
contributes 1. The diagonal contributes 10|Fix|. Therefore

Σ_{w ∈ W} |Φ(w) ∩ Fix|² = 10|Fix| + |Fix|(|Fix| − 2) = |Fix|(|Fix| + 8).

The right-hand side depends on the star only through |Fix|. Mod 4, |Fix| = 2(κ_e + f_e)
is 0 or 2, and in both cases the product is 0. The identity is 0 ≡ 0. It does not
constrain N_W.

At k = 14 and (5,1), |Fix| = 2 + 2f_e, and the same arithmetic applies. The identity is
a consequence of the one-anchor coincidence counts (Step A in the notes). Note 38 already
found those rows consistent mod 4 on class 245. A quadratic built from them cannot be the
missing obstruction.

**The model count, note 37 §4.** The prompt asks for the analogue of §4.1–4.2. That count
is already at one anchor. K-generally,

Σ_{w ∈ W} n_w² = 3(k − 2)b + 13b² − 19b,

with n_w = |w ∩ D| + |Φ(w) ∩ P_T|. At k = 14 the right-hand side is 13b² + 17b ≡ b(b + 1)
(mod 4). For b odd the left-hand side, summed over t-orbits, is ≡ 2 (mod 4). These agree
at b = 5 (both sides ≡ 2) and disagree at b = 3, which is `noBlockUnion3`. The (5,1)
anchor is the silent case. Nothing new came out of repeating it.

The statement N_W ≡ 0 (mod 4) holds at all 3,912 control anchors (note 37 §9.2), together
with τ-closure and the formula for N_W. The screen of the statement is not a screen of
these identities: the identities hold whether or not the congruence is the law. No Lean
module.

## E3′

E3′ asks for a_s ≡ 0 (mod 4) when κ_s = z_s = 0. The two quadratics above are functions of
|Fix| and of the block size b. The oriented count a_s of note 37 §10 does not occur in
them. Note 37 §10 already records that the handshake count is silent on C₃, because |K| = 3.
No separate quadratic was found. The controls carry no A or B label, so a screen would be
vacuous. No Lean module.

## Screen

| check | result |
| --- | --- |
| Fix τ-closed on 3,912 control anchors | holds (note 37 §9.2, not re-run) |
| N_W ≡ 0 (mod 4) on those anchors | holds (same screen) |
| partner slots on the 113 non-closed classes | 0 mismatches |
| class 245 shape | μ = ν, 5-cycle, μ does not commute with τ |
| E2 on the 363 controls | vacuous: no f_e = 5 anchor |
| E3′ on the 363 controls | vacuous: no A/B label |

## Status

| item | state |
| --- | --- |
| hZ2 | PENDING |
| even-block law | PENDING |
| E1, τ-closure of Fix | PENDING; true on the controls; the partner proof stops as above |
| E2, class 245 | PENDING; (U) and (Ue) saturate |
| E3, N_W ≡ 0 (mod 4) | PENDING; both quadratics silent |
| E3′, a_s ≡ 0 (mod 4) | PENDING; no identity found |
| r00–r07 | none removed |

No build. No `#print axioms` line. The open (5,1) stars are still the 299 untwisted
classes of note 37 §9.3.
