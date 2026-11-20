# Path 40. Schoenberg positivity on projected edge stars (prompt 33)

Date: 2026-10-31. Branch `feat/hz2-cube-and-conquer` (worktree `.worktrees/hz2-cubes`).
No SAT solvers, no MILP. Python runs through `scripts/z2_q0_parity/run_child.py`.
Scratch: `~/conway_scratch/schoenberg_20261031/`.

Tasks 1–5 were run. Antonio approved the Lean module of prompt 33 §3 on
2026-10-31, before the screen existed. That module checks rational
certificates of failing classes. **No class fails at one edge, and the
repeat at the K-neighbour does not fail either, so prompt 33 §3, third
bullet, applies: this closes note 08 §(b)3.** The certificate module was
not written (§6). hZ2 stays **PENDING**. None of r00–r07 is removed.

## Short answer

1. The prompt's cosine table for srg(99, 14, 1, 2) is correct in both
   eigenspaces (task 1, §1).
2. **The 15 root vectors are not independent.** In each eigenspace
   $\sum_{u\in N(a)} v_u = \theta\, v_a$, so their rank is 14, not 15.
   The projected points of $E_3$ live in the 40-dimensional orthogonal
   complement of the root span, those of $E_{-4}$ in the 30-dimensional
   one. The sphere dimensions for Schoenberg at $k=14$ are therefore
   $n'=40$ ($E_3$) and $n'=30$ ($E_{-4}$), not 39 and 29. At the controls
   ($k=22$): rank 22 of 23, $n'=110$ ($E_4$) and $n'=88$ ($E_{-5}$).
3. **Dependence of $G_S$ (the refinement the prompt asks to be reported).**
   As a bare statement about a strongly regular graph, $G_S$ depends on
   $(\mu_p,\ \mu_{p'},\ \beta_p)$, where $\beta_p$ is the cross bijection
   of §2. It depends only on $(\mu_p,\tilde\nu_p)$ once the involution
   $\tau$ of the hZ2 setting (a twin involution at $a$ in the controls) is
   present, because then $\mu_{p'} = t\mu_p t$ and $\tilde\nu_p=t\beta_p$
   is a fixed-point-free involution. This is the setting of note 08 §(b)3,
   so its claim stands there; read without $\tau$ it is false, with
   counterexamples on $\Gamma_3$ and $\Gamma_4$ (§3).
4. Task 2 passes on all three controls: at every control root and every
   matching edge (3,861 stars), the rational formula of §2, fed only
   $(\mu_p,\tilde\nu_p)$, agrees with the Gram matrix obtained from an
   actual eigendecomposition to at most $2.3\times10^{-15}$ per entry,
   and $G_t^{(n')}(G_S)\succeq0$ for $t=1,\dots,10$ in both eigenspaces
   (the $t=1$ minimum is numerical zero, $-1.6\times10^{-15}$; see §3).
5. On the 318 (5,1) classes, $G_t^{(n')}(G_S)$ and $G_t^{(54)}$ or
   $G_t^{(44)}(G_S)$ stay positive semidefinite for $t=1,\dots,10$ in both
   eigenspaces (§4). The 19 twisted classes, already excluded by
   `Z2Twist.no_twist`, pass as well, so the test does not see the twist.
   The worst float margin is $0.5116$, at $t=2$ in $E_{-4}$ with the safe
   dimension 44. $t=1$ is numerical zero, as path 5 found.
6. The same test at the K-neighbour $f$, on the 598 sampled stars of note
   37 §7.6, also passes (§5). The 44-vertex Gram of the union of the two
   stars is not determined by the two star maps, so it was not run.

## Checkpoint after task 2

Tasks 1 and 2 are done, with two corrections to the prompt's set-up that
any continuation must use: the root rank is $k$ rather than $k+1$, so at
$k=14$ the sharp Schoenberg dimensions are $n'=40$ for $E_3$ and $n'=30$
for $E_{-4}$ (the safe dimensions 54 and 44 of the prompt remain valid,
being larger); and the formula for $G_S$ consumes only
$(\mu_p,\tilde\nu_p)$ under the involution $\tau$, while a bare graph
also needs $\mu_{p'}$ and the cross bijection $\beta_p$ — on the
318 classes of task 3 the classes do carry the involution-side data
($\mu_{p'}$ is the conjugate star, and $\tilde\nu_p$ is given as an
involution), so the reduction needed there is the reduced one checked
here, but the class files should be re-read with this distinction in
mind before any class is declared failing. The control check found no
failure and no bug: 3,861 control stars, star-map and derived-adjacency
mismatches 0, largest formula-versus-eigenvector Gram discrepancy
$2.3\times10^{-15}$, and no $G_t^{(n')}$ eigenvalue below
$-1.6\times10^{-15}$ for $t\le10$; tasks 3, 4 and 5 are **PENDING** and
were not started, no Lean module was written, and hZ2 and the
even-block law remain **PENDING** with r00–r07 untouched.

The paragraph above is the checkpoint as it stood. The continuation is
§4–§6, and the current state is §7.

## 1. Task 1: cosines, by hand

For srg$(n,k,1,2)$, $A^2=(k-2)I-A+2J$. The nontrivial eigenvalues are the
roots of $x^2+x-(k-2)=0$; at $k=14$, $\theta\in\{3,-4\}$ with
multiplicities $54,44$ (from $f+g=98$, $14+3f-4g=0$). Write the spectral
idempotent as $E_\theta=aI+bJ+cA$. The conditions $a+\theta c=1$,
$a+\theta'c=0$ (the other eigenvalue), and $a+nb+kc=0$ (killed on
$\mathbf 1$) give $c=1/(\theta-\theta')$, $a=-\theta'/(\theta-\theta')$,
$b=-(a+kc)/n$. The vertex vectors are the columns of $E_\theta$,
normalised by the diagonal $a+b$; the cosines are $(b+c)/(a+b)$
(adjacent) and $b/(a+b)$ (distance 2):

| | $E_\theta$ | own | adjacent | distance 2 |
|---|---|---|---|---|
| $E_3$ | $\frac47I-\frac{2}{77}J+\frac17A$ | 1 | $3/14$ | $-1/21$ |
| $E_{-4}$ | $\frac37I+\frac1{63}J-\frac17A$ | 1 | $-2/7$ | $1/28$ |

This is the prompt's table. Two instances of $AE_\theta=\theta E_\theta$
check it (the cosine recurrence at distance 1 and 2):
$k\alpha_\theta=\theta$ and $2\alpha_\theta+(k-2)\beta_\theta
=\theta\beta_\theta$; both hold in both rows
($14\cdot\frac3{14}=3$, $\frac37-\frac{12}{21}=-\frac17
=3\cdot(-\frac1{21})$; $14\cdot(-\frac27)=-4$,
$-\frac47+\frac{12}{28}=-\frac17=-4\cdot\frac1{28}$).

The same formulas at $(243,22)$ give $E_4$: $\alpha=2/11$, $\beta=-1/44$;
$E_{-5}$: $\alpha=-5/22$, $\beta=1/55$ (multiplicities 132, 110). They are
what the control check of §3 uses.

## 2. Task 1: the projected Gram matrix

Notation. $a$ is the root, $N(a)$ its $k$ neighbours, $t$ the matching
mate inside $N(a)$ (written $u'$), $e=\{p,p'\}$ one matching edge, and
$D=N(a)\setminus\{p,p'\}$. A far vertex is named by its two neighbours in
$N(a)$; $\{p,u\}$ is the far vertex on $p$ and $u$. Let
$S=\mathrm{star}(p)\cup\mathrm{star}(p')$, the $2(k-2)$ far vertices
$\{p,u\},\{p',u\}$ for $u\in D$; index them $w=(\varepsilon,u)$,
$\varepsilon\in\{0,1\}$. $\Phi(w)$ is the pair of $N(a)$-neighbours of
$w$: $\Phi((\varepsilon,u))=\{p_\varepsilon,u\}$ with $p_0=p$, $p_1=p'$.
$\Phi(w)$ is never a matching pair ($\lambda=1$ on $e$).

Star maps. Inside one star, $\{p,u\}$ has exactly one neighbour in
star$(p)$ (common neighbours of the adjacent pair $\{p,u\}$-vertex and
$p$): $\mu_p(u)$. In star$(p')$ the same argument with $p'$ in place of
$p$ gives $\mu_{p'}$. Across the two stars, $\{p,u\}$ has exactly one
neighbour in star$(p')$ (the pair is non-adjacent to $p'$ in the
appropriate sense; this is $c(p')=1$ of note 08): write the cross
bijection as $\beta_p$, $\{p,u\}\sim\{p',\beta_p(u)\}$, and
$\tilde\nu_p=t\beta_p$, i.e. the neighbour is $\{p',\tilde\nu_p(u)'\}$.
Adjacency inside $S$ is therefore:

- same side: $(\varepsilon,u)\sim(\varepsilon,v)\iff v=\mu_{p_\varepsilon}(u)$;
- cross, $\varepsilon=0$: $(0,u)\sim(1,v)\iff v=\tilde\nu_p(u)'$
  (equivalently $v=\beta_p(u)$).

Under the involution $\tau$ of the hZ2 setting (twin on $N(a)$, swapping
$p\leftrightarrow p'$ and $\{p,u\}\leftrightarrow\{p',u'\}$), applying
$\tau$ to the two adjacencies gives $\mu_{p'}=t\mu_p t$ and
$\tilde\nu_p$ a fixed-point-free involution, so the triple
$(\mu_p,\mu_{p'},\beta_p)$ collapses to $(\mu_p,\tilde\nu_p)$.

Projection. $AE_\theta=\theta E_\theta$ gives
$\sum_{u\in N(a)}v_u=\theta v_a$ for the vertex vectors in $E_\theta$,
so $v_a$ is already in the span of the $N(a)$ vectors. Let $C_N$ be the
$N(a)$ cosine matrix and $y_w$ the vector of cosines of a far vertex $w$
against $N(a)$: $y_w=\beta\mathbf 1+(\alpha-\beta)\mathbf
1_{\Phi(w)}$ (two entries $\alpha$, the rest $\beta$). The projected
Gram, before renormalisation, is
$\gamma_{wz}-y_w^{\mathsf T}C_N^{-1}y_z$, where $\gamma_{wz}\in
\{1,\alpha,\beta\}$ is the unprojected cosine.

$C_N=(1-\beta)I+(\alpha-\beta)P+\beta J$, with $P$ the permutation of
$t$. On the twin-antisymmetric subspace its eigenvalue is $1-\alpha$
(mult. $m=k/2$); on the twin-symmetric subspace orthogonal to
$\mathbf 1$ it is $1+\alpha-2\beta$ (mult. $m-1$); on $\mathbf 1$ it is
$\lambda_u=1+\alpha+\beta(k-2)$. Hence
$C_N^{-1}=AI+BP+CJ$ with
$A\pm B=1/(1-\alpha),\,1/(1+\alpha-2\beta)$ accordingly and
$C=(1/\lambda_u-(A+B))/k$. Expanding the quadratic form with
$i=|\Phi(w)\cap\Phi(z)|$ and $i_t=|\Phi(w)\cap t\Phi(z)|$:

$$y_w^{\mathsf T}C_N^{-1}y_z
=\frac{k\beta^2+4\beta\delta}{\lambda_u}
+\delta^2\bigl(Ai+Bi_t+4C\bigr),\qquad \delta=\alpha-\beta,$$

and every far vertex has the same projected squared norm
$D=1-y_w^{\mathsf T}C_N^{-1}y_w$ (the case $i=2$, $i_t=0$:
$\Phi(w)\cap t\Phi(w)=\varnothing$). The renormalised projected Gram is

$$G_S(w,z)=\bigl(\gamma_{wz}-y_w^{\mathsf T}C_N^{-1}y_z\bigr)/D.$$

Both $i$ and $i_t$ are fixed incidences of the pair $(w,z)$ (equality and
$t$-equality of the indices $u,v$, and whether the sides agree), and
$\gamma_{wz}$ is given by the star maps through the adjacency rules
above. So, under $\tau$, $G_S$ is a function of $(\mu_p,\tilde\nu_p)$
and fixed incidences only, as note 08 §(b)3 claims; without $\tau$ it is
a function of $(\mu_p,\mu_{p'},\beta_p)$ and fixed incidences. At
$k=14$:

| | $A$ | $B$ | $C$ | $D$ |
|---|---|---|---|---|
| $E_3$ | $56/55$ | $-14/55$ | $28/495$ | $55/63$ |
| $E_{-4}$ | $7/6$ | $7/18$ | $-7/144$ | $45/56$ |

Rank of the roots. The cosine matrix $C_R$ of $\{a\}\cup N(a)$ splits
the same way: eigenvalue $1-\alpha$ (mult. $m$, twin-antisymmetric),
$1+\alpha-2\beta$ (mult. $m-1$), and a $2\times2$ block
$\begin{pmatrix}1&\alpha\sqrt k\\ \alpha\sqrt k&1+\alpha+2\beta(m-1)
\end{pmatrix}$ whose determinant is
$1+\alpha+2\beta(m-1)-k\alpha^2=0$ — the relation
$\sum_{u\in N(a)}v_u=\theta v_a$ — with the other eigenvalue positive
($23/14$ for $E_3$, $15/7$ for $E_{-4}$). All eigenvalues:

| | $1-\alpha$ ($\times7$) | $1+\alpha-2\beta$ ($\times6$) | $2\times2$ block |
|---|---|---|---|
| $E_3$ | $11/14$ | $55/42$ | $0,\ 23/14$ |
| $E_{-4}$ | $9/7$ | $9/14$ | $0,\ 15/7$ |

Rank $14$ of $15$ in both eigenspaces; $n'=54-14=40$ and $n'=44-14=30$.

Two further exact relations are visible after projection (they hold at
every root of every srg$(n,k,1,2)$): the sum of the projected vectors
over star$(p)$ is zero, and likewise over star$(p')$, because
$\sum_{u}\{p,u\}$-vectors $=\theta v_p-v_a-v_{p'}$ lies in the root span.
So $G_S$ at $t=1$ always has at least two zero eigenvalues. This does
not change the prompt's $n'$ (the ambient complement dimension), but it
means a future sharper test could use the span of $S$ itself; not
pursued here.

## 3. Task 2: control check

Scripts: `scripts/z2_schoenberg/schoenberg.py` (exact rational core,
fractions only) and `scripts/z2_schoenberg/control_check.py`. Graphs
loaded with the sha256 checks of `scripts/z2_nontwin_controls.py`;
control roots are the distinct fixed vertices $a$ in
`data/controls/controls_compact.pkl.gz` (BvLS 243, $\Gamma_4$ 81,
$\Gamma_3$ 27). At each such root and each of its 11 matching edges:
extract $(\mu_p,\tilde\nu_p)$ from the graph; build $G_S$ from the
rational formula with $\mu_{p'}$ replaced by $t\mu_p t$ (the reduced
data); build the actual $G_S$ from a float eigendecomposition
($\theta=4$, mult. 132; $\theta=-5$, mult. 110) by projecting the far
vectors off the root rows and renormalising; compare; then the
smallest eigenvalue of $G_t^{(n')}(G_S)$, $t=1,\dots,10$, with
$n'=110$ and $88$, Gegenbauer $C_t^{((n'-2)/2)}$ normalised to 1 at 1.

| graph | roots | stars | map checks fail | derived-adj. mismatches | max $\lvert G_S^{\rm formula}-G_S^{\rm actual}\rvert$ | root rank | wall |
|---|---|---|---|---|---|---|---|
| BvLS | 243 | 2,673 | 0 | 0 | $2.3\times10^{-15}$ | 22 | 46.1 s |
| $\Gamma_3$ | 27 | 297 | 0 | 0 | $1.4\times10^{-15}$ | 22 | 5.1 s |
| $\Gamma_4$ | 81 | 891 | 0 | 0 | $1.3\times10^{-15}$ | 22 | 16.6 s |

The projected squared norm before renormalisation also matched $D$ to
$2.9\times10^{-15}$ everywhere. The exact rational formula (Fraction
entries, first star of a sample at each graph) matched the eigenvector
Gram to at most $1.0\times10^{-15}$ — the float eigendecomposition is
the only inexact step, and no failure is claimed, so no exact-rational
failure certificate is needed. Smallest $G_t^{(n')}$ eigenvalues over
all 3,861 stars:

| $t$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| $E_4$, $n'=110$ | $-1.6\!\times\!10^{-15}$ | 0.7761 | 0.9919 | 0.9958 | 0.9985 | 0.9998 | 1.0000 | 1.0000 | 1.0000 | 1.0000 |
| $E_{-5}$, $n'=88$ | $-1.6\!\times\!10^{-15}$ | 0.7651 | 0.9452 | 0.9887 | 0.9978 | 0.9992 | 0.9999 | 1.0000 | 1.0000 | 1.0000 |

(rounded; per-graph tables in `~/conway_scratch/schoenberg_20261031/control_*.json`.)
The $t=1$ row is the projected Gram itself, singular by the two side-sum
relations of §2 ("PSD" up to float noise $10^{-15}$). For $t\ge2$ every
minimum is $\ge0.765$. Nothing failed; the code is consistent with the
hand formula at the involution anchors.

Bare-graph dependence (the caveat of the short answer), counted with
`control_check.py bare` over all 2,673 stars of all roots of each graph,
not only control roots: $\mu_{p'}=t\mu_p t$ fails on 2,160 of 2,673
$\Gamma_3$ stars and 972 of 2,673 $\Gamma_4$ stars ($\tilde\nu_p$ not an
involution: 2,052 and 648); BvLS, where every vertex carries a twin
involution, fails nowhere. So the extra data are really needed without
$\tau$, and exactly the control roots are the places where the reduced
formula is entitled to run.

## 4. Tasks 3 and 4: the 318 classes

`scripts/z2_schoenberg/class_check.py screen` reads
`~/conway_scratch/even_block_20261030/intstep/classes_n5c.json` (318
classes). For each class, `intstep.global_star` puts the class on the
free edges $\{2,\dots,6\}$ and the twin map on the K-edge $1$, at the
anchor edge $0=\{0,1\}$. $G_S$ is the $24\times24$ matrix of §2 from
$(\mu_p,\tilde\nu_p)$ alone, with $\mu_{p'}=t\mu_p t$. Each class was
tested at $t=1,\dots,10$ in $E_3$ ($n'=40$ and the safe dimension $54$)
and in $E_{-4}$ ($n'=30$ and $44$). Twisted classes are those with some
$x$ satisfying $\tilde\nu(x)=\mu(x')$ and $\tilde\nu(x')=\mu(x)$, the
hypothesis of `Z2Twist.no_twist`; there are 19, as in note 37 §7.5.

Result, from `classes_summary.json` (rc 0, 1.9 s): 0 entries with a
float eigenvalue below $-10^{-9}$, on all 318 classes, both eigenspaces,
both dimensions, all ten degrees. The smallest $t=1$ eigenvalue is
$-1.78\times10^{-15}$ on the 299 untwisted classes and
$-1.08\times10^{-15}$ on the 19 twisted ones. `class_check.py certify`
therefore had an empty failure list (rc 0, 0.1 s) and wrote no
certificate. Task 4 does not apply.

Smallest float eigenvalue over the 318 classes, by degree:

| $t$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| $E_3$, $n'=40$ | $0$ | 0.6338 | 0.9684 | 0.9794 | 0.9899 | 0.9991 | 0.9996 | 0.9993 | 0.9998 | 1.0000 |
| $E_3$, $54$ | $0$ | 0.7881 | 0.9760 | 0.9854 | 0.9948 | 0.9996 | 0.9999 | 0.9998 | 1.0000 | 1.0000 |
| $E_{-4}$, $n'=30$ | $0$ | 0.5172 | 0.8276 | 0.9522 | 0.9802 | 0.9880 | 0.9966 | 0.9986 | 0.9990 | 0.9997 |
| $E_{-4}$, $44$ | $0$ | 0.5116 | 0.8023 | 0.9271 | 0.9767 | 0.9949 | 0.9992 | 0.9992 | 0.9996 | 0.9999 |

The zero in the $t=1$ column is the float image of the two exact zero
eigenvalues of §2. The worst positive margin is $0.5116$. Split by $f_e$
on the 299 untwisted classes, the $n'$ margins at $t=2$ (the worst degree
in every row) are:

| $f_e$ | classes | $E_3$, $n'=40$ | $E_{-4}$, $n'=30$ |
|---|---|---|---|
| 0 | 185 | 0.6338 | 0.5172 |
| 1 | 84 | 0.6491 | 0.5172 |
| 2 | 24 | 0.6572 | 0.5172 |
| 3 | 5 | 0.6656 | 0.5172 |
| 5 | 1 | 0.6744 | 0.5172 |

The $E_{-4}$ figure $0.5172$ is the same on every $f_e$ row. These are
float eigenvalues of a float matrix. No exact value is claimed for them,
because nothing was negative and task 4 asks for an exact vector only on
a failure.

A generic check of the class formula against the graph formula: on three
control stars of $\Gamma_3$, `formula_gram_maps` and `formula_gram`
return the same exact matrix in both eigenspaces.

## 5. Task 5: the K-neighbour

Prompt 33 §2.5 asks to repeat the test with $S$ on two edges, the anchor
$e$ and its K-neighbour $f$, "which have known cross incidences (note 22
§3)", and then stop.

The cross incidences of note 22 §3 are the letter-class identities, and
they reduce to rows already present in the one-anchor system (§3.2
there). They do not assign the adjacency between a far vertex of
$\mathrm{star}(e)$ and a far vertex of $\mathrm{star}(f)$. Those two stars
have $24+24-4=44$ vertices: the four shared vertices are the far vertices
$\{p,q\}$ with one end on $e$ and one end on $f$. Of the remaining
$20\times20=400$ pairs, a pair whose four endpoints in $N(a)$ are
distinct is one of the edge-disjoint pairs that the star maps leave free
(note 01), and a pair that shares a third point of $N(a)$ is fixed only
by the star at that third point, which is not part of the data. The link
rows of `optsys.add_links` constrain some of those bits as linear
equations on option variables. They do not evaluate them. The $44\times44$
union Gram is therefore not a function of the two stars, and it was not
built. Building it would need a 0-1 point of the two-anchor system, which
note 37 §7.7 did not find.

What does repeat is the one-edge test at $f$. Note 37 §7.6 already drew,
for each of the 299 untwisted classes, one admissible star at $f=1$ in
each of two subcases (seeds 31001 and 31002, files
`intstep/star2/s{i,ii}_*.json`): (i) pattern (5,1) with the same free
edges, (ii) pattern (4,1,1) with a second K-edge. `two_edge_check.py`
runs the §4 test on all 598 of those stars (rc 0, 3.6 s). Failures: 0.
Smallest float eigenvalues:

| $t$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| $E_3$, $n'=40$ | $0$ | 0.6491 | 0.9686 | 0.9797 | 0.9900 | 0.9991 | 0.9996 | 0.9993 | 0.9998 | 1.0000 |
| $E_3$, $54$ | $0$ | 0.8026 | 0.9756 | 0.9854 | 0.9949 | 0.9996 | 0.9999 | 0.9998 | 1.0000 | 1.0000 |
| $E_{-4}$, $n'=30$ | $0$ | 0.5172 | 0.8276 | 0.9522 | 0.9808 | 0.9885 | 0.9966 | 0.9985 | 0.9991 | 0.9997 |
| $E_{-4}$, $44$ | $0$ | 0.5116 | 0.8023 | 0.9271 | 0.9767 | 0.9949 | 0.9991 | 0.9992 | 0.9996 | 0.9999 |

These 598 stars are samples, one per class per subcase, the same sample
note 37 used for its LP. A pass says the drawn star survives. It does not
speak for the other stars at $f$.

## 6. The Lean module

Prompt 33 §3, first bullet, describes `Conway/Z2Schoenberg.lean` as a
`decide +kernel` check of one rational certificate per failing untwisted
class, plus a lemma that $G_S$ is the Gram matrix of the real graph.
Antonio approved that module. The screen of §4 produced no failing class
and no certificate, so the module has no input. The third bullet of §3
says to record the sizes and the margins and stop. `Conway/Z2Schoenberg.lean`
was not created. No `lake build` was run.

A module that only restates the cosine table and the rank count of §1–§2
would be a different piece of work from the one that was approved, and
this note does not start it.

## 7. Status

| item | state |
|---|---|
| cosine table, projected Gram, root rank $k$ of $k+1$ (task 1) | hand-derived; **EXPLORED** |
| control check, 3,861 stars (task 2) | **EXPLORED** (float eigenvectors; exact formula for $G_S$) |
| 318 classes, $t=1..10$, both eigenspaces, $n'$ and the safe dimensions (task 3) | **EXPLORED**; 0 failures. $t=1$ minimum $-1.78\times10^{-15}$ |
| rational certificates (task 4) | not produced: the failure list is empty |
| 598 stars at the K-neighbour (task 5) | **EXPLORED**; 0 failures. The 44-vertex union Gram was not determined by the two stars |
| `Conway/Z2Schoenberg.lean` | not written. The approved module needs certificates this screen did not find |
| hZ2, even-block law, r00–r07 | **PENDING**; none removed |

Files: this note; `scripts/z2_schoenberg/{schoenberg.py, control_check.py,
class_check.py, two_edge_check.py}`. Every run went through
`python3 -I scripts/z2_q0_parity/run_child.py`, rc 0. Wall times:
$\Gamma_3$ 5.1 s, $\Gamma_4$ 16.6 s, BvLS 46.1 s (task 2); class screen
1.9 s; certify 0.1 s; two-edge repeat 3.6 s. JSON in
`~/conway_scratch/schoenberg_20261031/` (`control_*.json`,
`classes_screen.json`, `classes_summary.json`, `classes_certs.json`,
`two_edge_summary.json`). No solver, no Lean build, no commit.
