# Path 9. Two twin edges at k = 14: a hand reduction, not a proof

Date: 2026-10-22. Status: **hand-derived** for every step; nothing here is formalized. The steps were tested on all 363 control involutions with an involution fixing one vertex: Paley(9) 9, BvLS 243, Γ′ 3, Γ₃ 27, Γ₄ 81. The test script is in the appendix, and its status is EXPLORED. hZ2 stays **PENDING**.

## Result in short

- **Not obtained:** a hand proof that no involution has two twin edges at k = 14. Also not obtained: the k-general dichotomy "two twin edges force all edges twin".
- **Obtained (hand-derived):**
  1. Four k-general steps, which hold on every control.
  2. One k = 14 saturation step (Step 5). It fails at k = 22 on every control, as it must.
  3. A reduction of the two-twin-edge case to the 20 orbits over bases inside the other five edges. Each of those orbits has a forced row shape and obeys a colouring rule (Steps 6–9).
- **Remaining step:** exclude inside orbits of kind 1 and 0b. If every inside orbit has kind 2, all edges are twin and `noTwin` finishes. Steps 6–9 do not exclude kinds 1 and 0b, and no counting identity I derived from them is violated.
- The CNF-scope result (no two twin edges, drat-trim `s VERIFIED`, core 201688 clauses; 01_twin.md) stands independently of this note.

## Notation

k = 14, m = 7, edges 0..6 of N(a). An orbit o of the 42 has a base base(o), the set of its two edge indices, and a mate mo (the other orbit over the same base). Q and Mq are as in `Conway/Z2Quotient.lean`. The equations used, by name:

- **(U)** for o ≠ o′: (Q²)[o, o′] + Q[o, o′] + Mq[o, o′] = 4 (`quotient_U`).
- **(Ue)**: Σ_{o′ : v ∈ base(o′)} Q[o, o′] = 4 − 2·[v ∈ base(o)] (`quotient_Ue`).
- **row**: Σ_{o′} Q[o, o′] = 12, with exactly one entry 2, the partner p(o) (`Q_row` and the (U) diagonal).
- **(U) as a count** (02_census.md): for o ≠ o′, the number c(o, o′) of common B-neighbours (Q = 1 on both sides) is 4 − Q[o, o′] − Mq[o, o′] − 2u − 2v, where u = [Q(o′, p(o)) = 1] and v = [Q(o, p(o′)) = 1].
- **star maps** (docs/hZ2_twin.md §2): μ_p and ν̃_p, the cross identity ν̃_p(u) = u′ ⟺ μ_u(p) = p′, and the partner-type formula.
- **kinds** (08_literature.md, Controls §3a): kind 2, 1, 0a or 0b, with B-signatures (k−4,0,0), (k−6,2,0), (k−8,4,0), (k−7,2,1) by Mq = 0, 1, 2.

The twin bit is a(i→j) = [μ_p(u) = u′] for p ∈ E_i and u ∈ E_j. Edge i is twin when μ_p = ν̃_p = t for both p ∈ E_i.

## Steps

**Step 1 (k-general; star maps, cross identity).** Q(o, mo) = a(i→j) + a(j→i) for o over {i, j}. Hence edge i is twin iff every orbit over a base through i has kind 2.

Proof. Let y = {p, u}, with p ∈ E_i and u ∈ E_j, be the representative of o. Its neighbours in the mate orbit {p, u′}, {p′, u} are:
- {p, u′} iff μ_p(u) = u′, which is a(i→j);
- {p′, u} iff β_p(u) = u, iff ν̃_p(u) = u′, iff μ_u(p) = p′ (cross identity), which is a(j→i).

Kind 2 means Q(o, mo) = 2. By the twin equivalences of hZ2_twin.md §2, μ_p = t on N_p ⟺ a(i→j) = 1 for all j, and ν̃_p = t ⟺ a(j→i) = 1 for all j.

Test: the identity held on every row of every control (2970, 8910, 26730 and 18 rows; Γ′ by construction). The equivalence held for every edge of every involution: T1, 4 + 297 + 891 + 33 + 2673 (edge, involution) instances, no failure.

**Step 2 (k-general; (U) at (o, mo), row).** If o has kind 2, then every orbit w ∉ {o, mo} has Q(w, o) + Q(w, mo) ≤ 1.

Proof. (U) at (o, mo) gives (Q²)[o, mo] = 4 − 2 − 2 = 0, so no w has Q(w, o) and Q(w, mo) both positive. The partner of o is mo, so Q(o, w) ≤ 1 for w ≠ mo, and Q is symmetric. This is the content of `Z2NoTwin.Q_prod0` and `Q_le1`, there under the twin hypothesis and here only for the kind-2 pair.

Test: T3, 134136 + 542376 + 35640 + 2886840 instances, no failure.

**Step 3 (k-general; star maps).** If edge i is twin and w lies over a base c ∌ i, then Q(w, o) = 0 for every orbit o over {i, y} with y ∈ c.

Proof. Let W = {v_y, v_z} be a vertex of w. A far vertex over {i, y} meets W only through edge y, so it contains v_y or v_y′.
- The far neighbour of W that contains v_y is {v_y, μ_{v_y}(v_z)}. Since a(y→i) = 1, μ_{v_y} swaps the two points of E_i, so μ_{v_y}(v_z) ∉ E_i.
- The far neighbour of W through v_y′ is {v_y′, t ν̃_{v_y}(v_z)}. By the cross identity and a(i→y) = 1, ν̃_{v_y} swaps the two points of E_i, so ν̃_{v_y}(v_z) ∉ E_i.

Test: T2, 4860 + 14580 + 5940 + 481140 instances, no failure.

**Step 4 (k-general; (Ue) at edge i).** If w lies over c ∌ i, then Σ_{o : i ∈ base(o)} Q(w, o) = 4.

Test: T5, 2430 + 7290 + 2970 + 240570 instances, all equal to 4.

**Step 5 (k = 14; Steps 1–4).** Let edge i be twin and w over c ∌ i. The bases through i are {i, s} for the m − 1 = 6 values s ≠ i.
- The two with s ∈ c carry mass 0 (Step 3).
- The other **m − 3 = 4** bases carry at most 1 each (Steps 1 and 2) and 4 in total (Step 4).

So w has Q-mass exactly 1 on each of the 4 bases {i, s} with s ∉ c ∪ {i}, all of it as B-entries. In particular p(w) is not over a base through i.

Here 14 enters: m − 3 = 4 equals the (Ue) total 4. At k = 22 there are m − 3 = 8 such bases for the same total 4. T4: in every control with a twin edge, on every orbit concerned, the 8 masses are four 1s and four 0s (2430, 7290, 2970 and 240570 orbits). So the step is false at k = 22, as a k = 14 step must be.

From here on, edges 0 and 1 are both twin. Let X = {2, …, 6}. Ω is the set of the 22 orbits over bases meeting {0, 1}, all of kind 2 by Step 1. I is the set of the 20 "inside" orbits over the 10 bases inside X.

**Step 6 (k = 14; Step 5 for i = 0 and i = 1, Step 3).** Every w ∈ I over c has Q-mass exactly 1 on each of the 7 bases {0,1}, {0,x}, {1,x} with x ∈ X∖c, and 0 on {0,y}, {1,y} with y ∈ c. Its partner is in I. Its B-signature has n₀ ≥ 7, so the kind table rules out kind 0a, which needs n₀ = 6. Inside orbits have kind 2, 1 or 0b.

**Step 7 (k = 14; (Ue) at v ∈ X for w ∈ I, Steps 3 and 6).** The inside part of the row of w has mass exactly 2 on the inside bases through v, for every v ∈ X. Its total is 12 − 7 = 5.
- For v ∈ c: the (Ue) total is 2, and the outside bases through v carry 0 (Step 3).
- For v ∉ c: the total is 4, and {0, v}, {1, v} carry 1 each (Step 6).

**Step 8 (k = 14; Step 7, row).** Let D(w) = base(p(w)). The inside row of w is forced:
- mass 2 on D(w), carried by the partner alone (the other orbit over D(w) gets 0);
- mass 1 on each of the 3 bases of the triangle on X∖D(w);
- mass 0 on the other 6 bases.

Proof. The partner contributes degree 2 at both ends of D(w). The rest is a weighting of K₅ with degree 0 at the ends of D(w) and degree 2 at the other three vertices. On a triangle, degrees (2, 2, 2) force the weights (1, 1, 1).

The kind is read off D(w):
- kind 2 iff D(w) = c;
- kind 1 iff |D(w) ∩ c| = 1, and then Q(w, mw) = 0;
- kind 0b iff D(w) ∩ c = ∅, and then c lies in the triangle, so Q(w, mw) = 1.

This agrees with the census table. Every inside orbit has exactly 3 inside B-neighbours, one over each base of its triangle.

**Step 9 (k = 14; (U) as a count at (x, w), x over {0, 1}).** Let x₀, x̄₀ be the two orbits over {0, 1}. By Step 6 every w ∈ I has Q(w, x₀) + Q(w, x̄₀) = 1. Write χ(w) for the one it meets. The B-neighbours of x₀ are exactly the 10 inside orbits with χ = x₀, because x₀ has kind 2 and (Ue) at edges 0 and 1 kills the other outside orbits (`sB_meet`). In (U) at (χ(w), w): Q = 1, Mq = 0, u = 0, and v = [χ(p(w)) = χ(w)], so c = 3 − 2v. The common B-neighbours lie among the 3 inside B-neighbours of w (Step 8). Hence the **colouring rule**:

- if χ(p(w)) ≠ χ(w), all 3 inside B-neighbours of w have colour χ(w);
- if χ(p(w)) = χ(w), exactly 1 of them has colour χ(w).

(U) at (the other orbit, w) gives c = 2 − 2v with u = 1, which is the same rule. The same argument applies to each kind-2 pair over {0, x} or {1, x}, restricted to the 12 inside orbits over bases inside X∖{x}.

## Update 2026-10-22: the gap is closed in the quotient

10_twin_count.md gives a different route that avoids (R). It uses (U) at disjoint kind-2 pairs x over {0, a}, y over {1, b}, and at x over {0, a}, x′ over {0, a′}. It is formalized as `Matrix99.Z2TwoTwin.noTwoTwin` (Conway/Z2TwoTwin.lean), PROVED (choice-free), axioms [propext, Quot.sound], for edges 0 and 1. Statement (R) itself was not proved; the result no longer needs it.

## Where the argument stops

If every inside orbit has kind 2, then Step 1, applied to the bases inside X, makes all bits among the edges of X equal to 1. Together with edges 0 and 1, every edge is twin, and `noTwin` gives the contradiction. So the lemma "no two twin edges at k = 14" is equivalent to the following statement, which I did not prove:

> **(R)** Under Steps 6–9, no inside orbit has kind 1 or kind 0b.

What I checked and found consistent:
- **Colouring counts.** Let A be the set of inside orbits whose partner has the other colour. Summing the rule over a colour class gives 3a + b even with a + b = 10, which always holds. The partner matching pairs A across the two colours, so the A-count is the same in both classes and even. No contradiction.
- **(U) at (w, p(w)) for w ∈ I.** Kind 2: c = 0. Kind 1: c = 1, where the common B-neighbours can lie only over the 5 common outside bases and the one base of X outside base(w) ∪ D(w). Kind 0b: c = 2 over the 3 common outside bases {0,1}, {0,r}, {1,r}. Each of these is a condition on the "same orbit or not" choices over outside bases, which Steps 6–9 leave free. No contradiction found.
- **The `noTwin` step 6 pattern** (x₀ over {0,1}, y₀ over {0,2}, c = 3 over the bases inside {3,…,6}). Each of the 12 inside orbits there contributes to exactly one of the four counts c(x₀,y₀), c(x₀,ȳ₀), c(x̄₀,y₀), c(x̄₀,ȳ₀). Each count is 3, which sums to 12 and is consistent. The parity of `noTwin` comes from closure, which needs every orbit over a base to carry mass ≤ 1. That is exactly kind 2 for the inside orbits, the case (R) has to exclude.

Why the k-general dichotomy (ii) is out of reach by this route: every step after Step 4 uses Step 5, and Step 5 is false at k = 22 (T4). A k-general proof of (ii) would need a different mechanism. The controls cannot test (ii) except vacuously, because none has between 2 and m − 1 twin edges at an involution: Paley(9) has 2 = m, BvLS and Γ′ have 11 = m, Γ₃ and Γ₄ have 1.

## Use for the omarchy runs, and next steps

- Steps 1–5 apply to the T1 branch (edge 0 twin, edges 1–6 not) with one twin edge. Every orbit not over a base through 0 has exactly one B-neighbour orbit over each of the 4 bases {0, s} disjoint from it, and no partner there. These are cuts on the quotient variables. They are sound only as far as Steps 1–5 are, which is hand-derived; adding them to a certified run needs a Lean proof first.
- For a kernel proof of the two-twin-edge lemma, the cheapest route seems to be to formalize Steps 1–9 on top of `Conway/Z2Quotient.lean`. They are local consequences of (U), (Ue) and the row, of the same kind as `sB_meet`, `Q_prod0` and `sB_one` in `Conway/Z2NoTwin.lean`. Then (R) would be decided as a finite statement about the inside system: 20 orbits, the partner bases D(w), the three triangle choices per orbit and the colourings. That system is far smaller than the residual CNF whose core had 201688 clauses. I have not estimated whether `decide +kernel` can do it.

## Appendix: test script

`/private/tmp/.../scratchpad/lit/twin_lemmas.py` is temporary. It imports `scripts/z2_nontwin_controls.py`; the core is:

```python
for i in range(m):                                    # T1
    allk2 = all(kinds[o][0] == "2" for o in range(no) if i in base[o])
    assert (i in twin_edges) == allk2
for o with kind 2, w not in (o, mate o):              # T3
    assert Q[w][o] + Q[w][mate o] <= 1
for i in twin_edges, w with i not in base[w]:
    for y in base[w]: assert mass(w, {i, y}) == 0     # T2
    assert sum(Q[w][o] for o with i in base[o]) == 4  # T5
    record sorted(mass(w, {i, s}) for s not in base[w] | {i})   # T4
```

Output on 2026-10-22: T1, T2, T3 and T5 hold everywhere. T4 is {0: 4, 1: 4} on every orbit concerned, in every control with a twin edge.
