# Local-type census for the 42-orbit quotient

Status of this calculation: **EXPLORED**. It is a finite integer count. The
two constant points below were checked by substitution. A Lean formalization
is a later pass.

hZ2 stays **PENDING**. The census leaves case 1 and case 0 in the feasible set.

The equations are those of `QuotientSystem` in `Conway/Z2Quotient.lean`:
(U), (Ue), (S), (So), together with one partner per row and ten ordinary
neighbours. The orbit tables are the same `NE_PAIRS` and `REP_TAB` as
`scripts/z2_quotient_cnf.py`. Paley(9) and BvLS(243) are all-twin. The count
uses the k = 14 row, 42 orbits and ten `B`-neighbours, and does not appeal to
those controls. No SAT solver was run.

## Row kinds forced by (U) and (Ue)

There are 42 orbits and 21 bases. The mate of an orbit is the other orbit on
the same base. `Mq` is the number of shared matching edges, so it is 2 for the
mate, 1 for 20 orbits, and 0 for 20 orbits. Each row of `Q` has one entry 2
and ten entries 1. Write `B` for the 0/1 matrix of the entries 1, and write
`p(o)` for the partner.

(Ue) fixes the `B`-count on each matching edge `v`:

```
tB(o, v) = 4 - 2 E(v, o) - 2 [p(o) meets v].
```

The right-hand side is even for every partner, so (So) asks for an integer
half-count on each edge.

(U) at a pair `a ≠ b` is the common-neighbour count

```
c(a, b) = 4 - Q(a, b) - Mq(a, b) - 2 u - 2 v,
```

where `c(a, b)` is the number of common `B`-neighbours, `u = 1` when `b` is
`B`-adjacent to `p(a)`, and `v = 1` when `a` is `B`-adjacent to `p(b)`. The
count `c` has to be nonnegative, so many flag pairs `(u, v)` are impossible.
On the partner itself `u = v = 0` and `Q = 2`, which leaves

```
c(o, p(o)) = 2 - Mq(o, p(o)).
```

That is 0, 1, or 2 according as the partner is the mate, a meeting orbit, or
a disjoint orbit. The same identity says that exactly `2 - Mq(o, p(o))`
members of the `B`-star are adjacent to the partner.

These constraints leave four row kinds.

| Kind | Partner | `Q` to the mate | `B`-counts by `Mq` `(0, 1, 2)` | Neighbours of the partner inside the star |
|---|---|---|---|---|
| 2 | the mate | 2 | `(10, 0, 0)` | 0 |
| 1 | `Mq = 1` | 0 | `(8, 2, 0)` | 1 |
| 0a | `Mq = 0` | 0 | `(6, 4, 0)` | 2 |
| 0b | `Mq = 0` | 1 | `(7, 2, 1)` | 2 |

The split of kind 0 is the mate entry. If the mate is not a `B`-neighbour,
each edge of `o` has `B`-count 2, all of it on meeting bases, so four meeting
neighbours and six disjoint ones. If the mate is a `B`-neighbour, it takes one
slot on each edge of `o` and leaves two meeting neighbours. (U) at that mate
pair forces `u = v = 0` and `c = 1`. The mate of a 0b orbit is another 0b
orbit, because a kind-2 mate would have `Q = 2` there, and kinds 1 and 0a have
`Q = 0` there. Kind 2 is paired with kind 2 by the mate matching, and kind 1
is paired with kind 1 by the partner matching. A kind-1 mate is a kind-1 or
kind-0a orbit.

There are 27 classes with `c ≥ 0` and with `u = v = 0` whenever `Q = 2`.
Each admits a sign `S` for which `c + S + G` is even and lies between 0 and
`2c`. Here `G` is 0 off the meeting pairs and `±1` on them, and `S` is 0
when `Q ≠ 1`.

## What (So) does to a single star

For the normalized orbit 0, base `{0, 1}`, representative `(0, 2)`, the three
partner positions were enumerated by backtrack.

Kind 1, partner orbit 2, base `{0, 2}`, representative `(0, 4)`. The edge
masses are `(0, 2, 2, 4, 4, 4, 4)`. There are 36175 supports of size 10.
Of those, 18048 admit a signing with signed edge sum 0. One of them is the
neighbour list below, with signs `+ - - + + + - - - -`. The `Mq` counts are
8 disjoint and 2 meeting, and the mate is absent. The signed sums on the seven
edges are all 0, and the raw edge counts are the masses above.

| Orbit | Representative | Base | Sign |
|---|---|---|---|
| 12 | `(2, 4)` | `{1, 2}` | `+` |
| 14 | `(2, 6)` | `{1, 3}` | `-` |
| 22 | `(4, 6)` | `{2, 3}` | `-` |
| 30 | `(6, 8)` | `{3, 4}` | `+` |
| 32 | `(6, 10)` | `{3, 5}` | `+` |
| 36 | `(8, 10)` | `{4, 5}` | `+` |
| 38 | `(8, 12)` | `{4, 6}` | `-` |
| 39 | `(8, 13)` | `{4, 6}` | `-` |
| 40 | `(10, 12)` | `{5, 6}` | `-` |
| 41 | `(10, 13)` | `{5, 6}` | `-` |

Kind 0, same root, partner orbit 22, base `{2, 3}`, representative `(4, 6)`.
Masses `(2, 2, 2, 2, 4, 4, 4)`. A signable support of kind 0b, signs
`+ - + + - + - - + +`, has `Mq` counts `(7, 2, 1)` and includes the mate
(orbit 1) at sign `+`. The signed edge sums are 0.

Kind 2 also has signable supports. The first one found uses orbits
`22, 23, 24, 25, 32, 34, 36, 39, 40, 41` with signs
`+ + - - + - + - - -`.

Kind 0a, same root and the same partner orbit 22, has a signable support on
orbits `2, 4, 12, 16, 32, 36, 38, 39, 40, 41` with signs
`+ - - + + + - - - -`. The mate is absent, the `Mq` counts are `(6, 4, 0)`,
and the signed edge sums are 0.

So (So) cuts the supports and leaves all four kinds nonempty.

## Frequency equations

Let `n_κ` be the number of orbits of kind `κ`. The variables are the ordered
pair counts `x(κ, λ, j, u, v, q)`: first orbit of kind `κ`, second of kind
`λ`, `Mq = j`, `Q = q`, and flags `u, v` as above. A class is omitted when
`c < 0`, when it disagrees with the `B`-count vector of either end, or when
it disagrees with the mate or partner rules above. That leaves 206 classes.

The equations are:

1. Symmetry, `x(κ, λ, j, u, v, q) = x(λ, κ, j, v, u, q)`.
2. The pairs between two kinds total `n_κ n_λ`, or `n_κ(n_κ - 1)` on a
   diagonal.
3. Each orbit sees 20 others at `Mq = 0`, 20 at `Mq = 1`, and one mate.
4. The ten `B`-neighbours are distributed by `Mq` as in the table.
5. Each orbit has one partner, of the allowed kind and `Mq`, with `u = v = 0`.
6. Exactly ten indices `w` have `u = 1`. They are the `B`-neighbours of the
   partner, and the partner is not among the `B`-neighbours of `o`.
7. Exactly `2 - Mq(o, p(o))` of those ten lie in the `B`-star.
8. The sum of `c(o, w)` over `w ≠ o` equals 90. The graph-theoretic reason is
   that each of the ten `B`-neighbours has nine further `B`-neighbours.

There are 146 equations. Over the reals the rank is 129. Kind vectors were
restricted to even coordinates summing to 42, because partners and the 0b and
kind-2 mate pairs come in couples. There are 2024 such vectors.

HiGHS, through SciPy 1.18.1, reports 1971 of them feasible as real linear programs.
The two constant vectors below are integer points of the full system. Direct
substitution of either profile leaves residual 0 on every equation, and the
MILP solver returned the same points.

## A constant type for case 1

Take `n_1 = 42` and the other kind counts 0. Every ordered pair is between
two kind-1 orbits. The profile per orbit, which multiplies by 42 to give the
global `x` values, is:

| `Mq` | `Q` | `u` | `v` | `c` | Orbits seen |
|---|---|---|---|---|---|
| 0 | 0 | 0 | 0 | 4 | 3 |
| 0 | 0 | 1 | 1 | 0 | 9 |
| 0 | 1 | 0 | 0 | 3 | 6 |
| 0 | 1 | 0 | 1 | 1 | 1 |
| 0 | 1 | 1 | 0 | 1 | 1 |
| 1 | 0 | 0 | 0 | 3 | 17 |
| 1 | 1 | 0 | 0 | 2 | 2 |
| 1 | 2 | 0 | 0 | 1 | 1 |
| 2 | 0 | 0 | 0 | 2 | 1 |

The row sums are 41 orbits, ten `B`-neighbours, `Mq` masses `(20, 20, 1)`,
one partner, ten flags `u = 1` of which one lies in the star, and common
neighbour sum 90. The cell `(u, v) = (0, 1)` has the same count as
`(1, 0)`. Every `B`-neighbour is kind 1. The partner is the unique `Mq = 1`
entry with `Q = 2`, and the mate is the unique `Mq = 2` entry, with `Q = 0`.

This is an integer point in which every orbit is kind 1. Case 1 asks only
that the normalized orbit be kind 1. The census does not delete case 1.

## A constant type for case 0

Take `n_{0b} = 42`. The profile per orbit is:

| `Mq` | `Q` | `u` | `v` | `c` | Orbits seen |
|---|---|---|---|---|---|
| 0 | 0 | 0 | 1 | 2 | 6 |
| 0 | 0 | 1 | 0 | 2 | 6 |
| 0 | 1 | 0 | 0 | 3 | 5 |
| 0 | 1 | 0 | 1 | 1 | 1 |
| 0 | 1 | 1 | 0 | 1 | 1 |
| 0 | 2 | 0 | 0 | 2 | 1 |
| 1 | 0 | 0 | 0 | 3 | 14 |
| 1 | 0 | 0 | 1 | 1 | 2 |
| 1 | 0 | 1 | 0 | 1 | 2 |
| 1 | 1 | 0 | 1 | 0 | 1 |
| 1 | 1 | 1 | 0 | 0 | 1 |
| 2 | 1 | 0 | 0 | 1 | 1 |

Again the local margins hold, the opposing flags match, and the common
neighbour sum is 90. Every orbit is kind 0b, so the normalized orbit is a
disjoint-partner orbit. The census does not delete case 0.

The constant kind-0a vector `n_{0a} = 42` is also feasible for the real
program. The integer point that was substituted and checked is the kind-0b
point above. Kind 2 with `n_2 = 42` is feasible for these equations as well.
The all-twin profile is 10 disjoint `B`-neighbours at `(u, v) = (0, 0)`,
10 disjoint non-neighbours at `(u, v) = (1, 1)`, 20 meeting non-neighbours
at `(u, v) = (0, 0)`, and the mate as partner. Substitution residual 0.
On the twin vector the present equations hold as identities. The
complementary-pair parity of `noTwin` sits outside this linear system.

## A collision the equations do see

If `n_1 = 2` and `n_{0a} = 0`, the two kind-1 orbits are each other's only
legal mates and each other's only legal partners. The mate has `Mq = 2` and
the partner has `Mq = 1`, so those two roles are different orbits.
This vector is empty for a reason that does not need the solver. The same
clash kills any kind that has only two orbits and must use that pair both as
its mate matching and as its partner matching.

HiGHS reports 53 other even vectors infeasible. They are mixed, and the list
includes the size-2 clashes. The constant vectors `(0, 42, 0, 0)` and
`(0, 0, 0, 42)` are integer points. The remaining mixed infeasibilities are
solver output. Case 1 and case 0 both have constant integer points.

## Scope of the frequency point

A feasible frequency vector records pair counts. Exhibiting matrices `Q` and
`S` would be a search for a `QuotientSystem`. This pass stops at the counts.
The sign pattern is carried as the single-star signings and the per-class sign
condition for (S). Path agreement of those signs is the quadratic part of (S).
The linear system stops before that quadratic part.

Both constant points meet every listed equation with residual 0.

## Status of hZ2

**PENDING.** This count yields neither `NoInvolutionOneFixed` nor the
nonexistence of a `QuotientSystem`.
