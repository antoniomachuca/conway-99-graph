# Candidate obstruction to an all-twin residual

Status: PENDING formal proof. This is a lead derivation for independent scrutiny,
not a claimed repository result. It uses k=14 essentially. Do not claim that it
refutes the universal twin statement without a Conway graph witness.

Use the quotient Q on42 flip orbits from Track D. Index its vertices as two
parities over each unordered pair of the seven matching edges of N(a).
The two vertices above one edge-pair are mates under an involution P.
The all-twin hypothesis from Track C should imply Q(x,Px)=2 for every x.
Other inputs are precisely U, Ue, symmetry, diagonal0, entries in{0,1,2},
row sum12 and square-row sum14.

1. Ue at either edge of e(x) has total2. The mate Px already contributes2.
   Nonnegativity therefore makes Q(x,z)=0 whenever e(z) meets e(x),
   except for z=Px. In particular the remaining row sum is10, supported
   on the ten disjoint edge-pairs, with two quotient vertices above each.

2. No other entry can be2, by the row-square/row-sum uniqueness result.
   Also U at (z,Pz), with M=2 and Q=2, gives (Q²)(z,Pz)=0.
   Thus x cannot be adjacent with positive weight to both z and Pz.
   Each disjoint edge-pair contributes at most1 to the remaining row.
   There are exactly10 possible pairs and the row sum is10, so each
   contributes exactly1. Symmetry then makes each nonzero 2x2 block
   a permutation matrix. Therefore Q=H+2P, where H is a 2-lift of KG(7,2),
   and HP=PH.

3. For disjoint base edge-pairs a,b, U reads
   (H²)(x,y)+4H(x,Py)+H(x,y)=4.
   Since H(x,Py)=1-H(x,y), this gives (H²)(x,y)=3H(x,y).
   KG(7,2) has exactly3 common base neighbours for disjoint a,b.
   Therefore every base triangle lifts to two triangles: the product
   of the three edge signs is+1.

4. Choose intersecting base edge-pairs a={0,1}, b={0,2}, and arbitrary
   parity representatives x,y. U gives (H²)(x,y)=3, because M=1
   and H(x,y)=H(x,Py)=0.
   Their common base neighbours are the six 2-subsets of{3,4,5,6}.
   Partition them into three complementary pairs:
   ({3,4},{5,6}), ({3,5},{4,6}), ({3,6},{4,5}).
   Within each complementary pair z,w, both (a,z,w) and(b,z,w)
   are triangles of KG(7,2).
   Their balanced-sign equations imply
       sign(a,z)*sign(b,z) = sign(a,w)*sign(b,w).
   Consequently x,y have either0 or2 common lifted neighbours above
   {z,w}. The total (H²)(x,y) is even. It cannot equal3.

If correct, this proves that no flip-invariant Conway residual can be all-twin.
Combined with C's proposed global split into case1, case0, and all-twin,
it would reduce hZ2 to cases1 and0. It would NOT exclude every normalized
case2 configuration directly: a mixed residual can normalize to case2 at one
vertex and to case1 or0 at another.

Positive controls: m=2 for Paley(9), m=11 for BvLS(243). In general, after
removing the mate the row sum is 2(m-2), while the number of disjoint
base pairs is choose(m-2,2). The equality 10=choose(5,2) in step2 is
specific to m=7 (apart from the empty m=2 case). BvLS has18 versus36
and cannot use the saturation step. Verify the generic support and
at-most-one facts on both controls; this derivation must not contradict them.

Possible Lean plan: prove a generic finite quotient obstruction assuming
the displayed Q properties and the fixed mate pattern, in a separate file.
Use the existing rep/orb data plus a kernel-checked 21x2 indexing table.
The final parity contradiction needs only Nat arithmetic and six terms.
A tiny signed-Kneser encoding could check the last two steps, but must
not substitute for a graph-to-encoding bridge. No local SAT.
