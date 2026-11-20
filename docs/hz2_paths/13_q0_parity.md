# Path 13. q0 parity search: the Theorem P method on the vertex-level equations

Date: 2026-10-23. Status of hZ2: **PENDING**. Status of case q0: **PENDING**.
Scope: a parity obstruction (an inconsistency modulo 2) in the vertex-level equations of
case q0, by the method that found Theorem P (11_sparse_cubes.md §1, "How it was found").
Hand derivation is the goal; computation only finds and checks certificates. Everything
below is **hand-derived** or **EXPLORED**; nothing is PROVED. No SAT solver was started, no
process was signalled, omarchy and `/Volumes/Untitled` were not touched, nothing was
committed. All computations ran on this Mac in children of
`scripts/z2_q0_parity/run_child.py` (`nice 19`, hard kill of the child's process group at
280 s). New scripts are in the session scratchpad; the copy list is at the end.

## Short answer

1. **No parity obstruction was found.** Every linear system I could close at one point is
   consistent: GF(2) rank 789 (5,808 variables, 894 rows) without K-rows, and consistent
   with the kind-2 units of each of the 20 open cubes of `10_open_cubes.txt` (rank
   789 + 2|K|). The LP relaxations over [0,1] are feasible for all 20, so there is no
   Farkas certificate over ℚ in these rows. The integer MILP (HiGHS) reached its 200 s
   limit without a verdict on K = ∅ and on the no-K relaxation. hZ2 stays **PENDING**.
2. The method does transfer *halfway*, and the halfway point is now explicit. Two
   hand-derived statements replace Steps 2 and 3 of Theorem P without a twin edge, both
   screened on all 363 control involutions with zero failures:
   - the map `v ↦ Φ(v)` is a bijection from the 60 far vertices avoiding `E_0` onto the
     two-element subsets of the 12 points of `Y` that are **not** a `μ_0`-pair (Theorem P
     had a bijection onto the non-twin pairs; q0 replaces "twin pair" by "`μ_0`-pair");
   - the Step 3 count 2 acquires two correction bits,
     `#{v : a ∈ v, x ∈ Φ(v)} = 2 − [μ_0(x) = a] − [ν̃_0(x) = a']`, and the two terms that
     Theorem P's disjointness removed come back as two more rows (overlap and twin-side).
   These are complete, checked identities (2,803,680 Step 3 instances on the controls).
3. With them the Theorem P total is computable in q0, and it is `39 + (#{orbits} − 3) + Δ`
   with Δ a sum of seven explicit 0/1 defect terms (`Δ = −3` in the twin case, recovering
   `S = 63` at `m = 7`). Δ has no fixed parity: on the 354 controls with
   `m ≥ 4`, `S` is odd in 336 and even in 18. What fails is not the odd total but the
   per-orbit evenness of Step 7: it rests on `e_T(v) + k(v) + k(tv) = 3`, which is the
   `m − 3 = 4` saturation of Step 4, which needs a quotient-twin edge (`sB_oneG`). In q0
   no edge is twin, so no orbit carries a forced parity. On the controls at `k = 22` the
   count of odd `f(o)` per involution is between 51 and 63 out of 90 orbits: the argument
   stops exactly there, as a `k = 14` argument must.
4. The system cannot even re-prove Theorem P: with the units `μ_0 = ν̃_0 = t` (the
   star-twin case `noTwinEdge` excludes) the GF(2) rows are still consistent. This is the
   cleanest statement of the obstacle: **the `k = 14` input of Theorem P lived in the
   support of the option variables (the 1-factor of Step 4), and q0 has no replacement
   support restriction.** Everything expressible in the one-point option system is
   `k`-general and is therefore witnessed by the controls at `k = 22`.
5. No cube family is excluded. Deliverable (c) is empty.

## 1. Reproduction of the Theorem P certificate

Command (under a minute, `run_child.py` 120 s):

```
python3 -I scripts/z2_sparse_gf2_854.py C1,C4,BAL 2 show
```

Output: `rows 690, rank so far 132, INCONSISTENT; certificate uses 45 rows`
(27 orbit rows, 12 C1, 6 BAL), `re-check: nonzero coefficients mod 2: 0 rhs mod 2: 1`.
This matches 11_sparse_cubes.md §1 ("How it was found"). Status of the rerun: EXPLORED
(a reproduction; the theorem itself is `Matrix99.Z2NoTwinEdge.noTwinEdge`, PROVED
(choice-free), axioms [propext, Quot.sound], 12_theoremP_lean.md).

## 2. Setting and variable families

As in the brief: `srg(99, 14, 1, 2)`, involution `t` fixing `a`, matching edges
`E_i = {2i, 2i+1}` of `N(a)` (`x' = x XOR 1`), 84 far vertices = pairs of points in
different edges, `t` = `flip84`. Fix the point `p = 0` of edge 0 and write `Y` for the 12
points outside `E_0`, `W` for the 60 far vertices avoiding `E_0`. Star maps at `p`:
`μ_p` and `ν̃_p` = `t ∘ β_p`, fixed-point-free involutions of the 12 points of `Y`;
cross identity `ν̃_p(u) = u' ⟺ μ_u(p) = p'` (09_twin_edges.md). Kind-2 pair `{i,j}`:
`Q(lo c, hi c) = 2` = `b0(i→j) + b0(j→i) = 2` with `b0(i→j) = [μ_{2i}(2j) = 2j+1]`.
Checked on the controls: `Q(o, mate o) = b0(i→j) + b0(j→i)` and
`b0(i→j) + b0(j→i) = b1(i→j) + b1(j→i)` for all 38,958 rows (EXPLORED), so the two mate
entries over a pair agree and the convention is unambiguous.

**Variables** (all 0/1; the system is written for `m = 7`, `k = 14`):

| family | size | meaning |
|---|---|---|
| `x(v, S)` | 60 × 66 | `Φ_0(v) = S`, `v ∈ W`, `S` a 2-subset of `Y` |
| `m_q(a, b)` | 14 × 66 | `[μ_q(a) = b]`, every point `q`, `{a,b}` outside `E_q` |
| `n_q(a, b)` | 14 × 66 | `[ν̃_q(a) = b]` |
| `aa(v, e)` | 60 × 15 | aggregated `A_W`-mass of `v` on the `Y`-pair `e` (System B only) |

**Row families**, each an integer identity, each screened on all 363 control involutions
(Paley(9) 9, BvLS 243, Γ′ 3, Γ₃ 27, Γ₄ 81) by `q0_screen.py`, with `x = Φ` and the star
bits read off the actual graph (`q0_audit.py` replays the *encoding* row by row on the
same data). Counts below are instances/failures: the R families from `q0_screen.py`
(evaluated at every point of every control), M/X/L/K from `q0_audit.py` (the `m = 11`
row system per control):

| row | identity | screen (instances / failures) |
|---|---|---|
| EX1 | `Σ_S x(v,S) = 1` (incidence `|Φ| = 2`) | 7,824 / 0 |
| EX2 | `Σ_v x(v,S) + m_0(S) = 1` (Φ bijection) | 7,788 / 0 (three directions) |
| M | `Σ_b m_q(a,b) = 1`, same for `n_q` (fpf involution) | 311,520 / 0 |
| X | `n_q(u,u') = m_u(q,q')` (cross identity) | 155,760 / 0 |
| ST3 | `Σ_{v∋a} Σ_{S∋x} x + m_0(x,a) + n_0(x,a') = 2` | 2,803,680 / 0 |
| R5 | `Σ_{v∋a} Σ_{S∋a} x + m_a(0,1) = 1` (overlap term) | 155,760 / 0 |
| R6 | `Σ_{v∋a} Σ_{S∋a'} x + m_0(a,a') = 1` (twin-side term) | 155,760 / 0 |
| L | `Σ_{S∋x} x(v,S) = m_x(0,y)` for `v = {x,y}` (star link) | 127,440 / 0 |
| K+/K- | kind-2 units / `≤ 1` (exact K graph) | 33,324 + 2,808 / 0 |
| UeY, Deg | System B: aggregated (Ue) masses, `Σ_e aa(v,e) = 8` (**k = 14**) | encoded only |

The two `k = 14` claims used (`Deg = 8` on `W`, star degree `k − 4 = 10`) fail on every
control at `k = 22` (`deg(W) = 16`, star degree 18): 354 and 7,080 failures, as a `k = 14`
claim must. Everything else is `k`-general.

**Census** (needed to state what cannot be screened): the kind-2 graphs of the controls are
BvLS/Γ′ `|K| = 55` with 11 twin edges (all-twin), Γ₃ `|K| = 23` and Γ₄ `|K| = 31` with
exactly one twin edge each. No control has K empty, none has all edges non-twin. Therefore
**no claim that assumes q0 can be screened on the controls**; only the `k`-general
identities and their encodings are screened. The q0 rows themselves are screened
negatively only in the sense that the census shows the hypotheses are never met.

**Forensic note on the encoding.** The first MILP run reported K = ∅ infeasible in 0.1 s.
The claim is false according to the current state of the encoding: `q0_audit.py` found two
row families (X, L) written as XOR sums `u + v = 0`, which are correct modulo 2 but over
ℤ force `u = v = 0` instead of `u = v`. 133,296 + 1,128 audit failures located the bug;
the rows are now signed (`u − v = 0`) and the audit reports 0 failures on all 363 controls.
The earlier infeasibility verdicts and their Farkas support were artifacts. After the fix,
HiGHS reaches its time limit with no verdict. Any later session that sees an infeasibility
from these rows must rerun `q0_audit.py` first.

## 3. The Theorem P count in q0 (hand derivation)

The statements below are hand-derived and screened; they are identities of every
flip84-invariant Conway residual, with or without q0. Fix `p = 0` and a triangle
`T = {1,2,3}` of matching edges inside `Y`; `P_T` = the 6 points of `T`. For `v ∈ W`:

- `k(v) = |base(Φ(v)) ∩ T|` (edges of `T` met by `Φ(v)`), `κ(v) = |Φ(v) ∩ P_T|`;
- `m(v) = #{s ∈ T : 2s ∈ v}`, `e_T(v) = |base(v) ∩ T|`;
- `τ(v) = [Φ(v) = {2s, 2s+1} for some s ∈ T]` (Φ is a twin pair inside `T`);
- orbits `o = {v, tv}`; `E3` = the 3 orbits over the bases of `T` with same-parity points.

**Step A (k-general; incidence, λ = 1). `Φ_0` is a bijection `W →` {2-subsets of `Y` not
a `μ_0`-pair}.** Incidence at `p` gives `|Φ(v)| = 2`. If `Φ(v) = {z, x}` with
`μ_0(z) = x`, then `v` and `p` are two common neighbours of `{p,z}` and `{p,x}`, which are
adjacent — contradicting λ = 1. Conversely a 2-set `{z,x}` with `μ_0(z) ≠ x` has exactly
two common neighbours, `p` and one far vertex. That far vertex avoids `E_0`: a neighbour
`{p,w}` would need `w = μ_0(z) = μ_0(x)`, a neighbour `{p',w}` would need
`w = β_0(z) = β_0(x)`; both are impossible as `z ≠ x` and `μ_0`, `β_0` are bijections.
So `v` is unique and lies in `W`. Both sides have size
`C(12,2) − 6 = 60`. Screen: R2, 7,788 instances, 0 failures. This replaces Step 2 of
Theorem P; in q0 `Φ(v)` **can** be a twin pair `{z,z'}` exactly when `μ_0(z) ≠ z'`, and
`base(Φ(v))` can meet `base(v)`.

**Step B (k-general; incidence at `a`, star maps). Corrected Step 3.** For points
`a, x` of `Y` in different edges,

`#{v ∈ W : a ∈ v, x ∈ Φ(v)} = 2 − [μ_0(x) = a] − [ν̃_0(x) = a']`.

Proof: incidence at `a` for `y = {p,x}` gives exactly 2 far neighbours of `{p,x}` through
`a`; they are `{p,a}` (present iff `μ_0(x) = a`), `{p',a}` (present iff `ν̃_0(x) = a'`),
and the `v ∈ W`. At a twin point both corrections vanish and this is Theorem P's count 2.
Screen: R4, 2,803,680 instances, 0 failures. Two more terms that Theorem P killed by
disjointness:

**Step B′ (k-general).** `#{v : a ∈ v, a ∈ Φ(v)} = [μ_a(0) ∉ {0,1}]` (R5: `v = {a, μ_a(p)}`
must avoid `E_0`) and `#{v : a ∈ v, a' ∈ Φ(v)} = 1 − [μ_0(a) = a']` (R6; the candidate
`{p',a}` is `flip{p,a'}` and `Z2Block.X_self_flip` forbids it). Screens R5/R6:
155,760 each, 0 failures.

**Step C (the count).** With `f(o) = [o ∉ E3] + Σ_{u ∈ o}([k(u) = 2] + k(u)m(u))` and
`S = Σ_o f(o)`, expanding as in Steps 5–6 of Theorem P but with Steps A, B, B′:

`S = (#{orbits} − 3) + (12 − c_T) + Σ_v κ(v)m(v) − Σ_v τ(v)m(v)`

where `c_T` = number of `μ_0`-pairs with the two points in different edges of `T`.
Expanding `Σ_v κ(v)m(v) = Σ_{s∈T} Σ_{z∈P_T} #{v : 2s ∈ v, z ∈ Φ(v)}` with Step B and B′
(the same-edge terms use B′), and cancelling the `μ_0` preserved-pair terms,

**`S = (#{orbits} − 3) + 39 + Δ`,**
**`Δ = −c_T + Σ_{s∈T} δ_{2s} + Σ_{s∈T} [ν̃_0 preserves E_s] − Σ_{s∈T} [μ_0(2s) ∈ P_T] − Σ_{s∈T} [ν̃_0(2s+1) ∈ P_T] − Σ_v τ(v)m(v)`,**
with `δ_a = [μ_a(0) ∉ {0,1}]`.

At `m = 7` this is `S = 66 + Δ`. In Theorem P's twin case (`μ_0 = ν̃_0 = t`) the defects
are `c_T = 0`, `δ = 0`, preserved = 3, `μ_0(2s) ∈ P_T` and `ν̃_0(2s+1) ∈ P_T` for all
three `s`, `τm = 0`, so `Δ = −3` and `S = 63` as in Step 6 there. Every identity in Step C
is `k`-general; the screen checks the three written forms against the direct computation
of `S` on all 354 controls with `m ≥ 4` (1,062 checks, 0 failures). Sample values
(EXPLORED): Γ₃ `a = 18`: `S = 125`, `Δ = −1` (`c_T = 0, δ = 2, ν̃-pres = 1, μ-in = 1,
ν̃-in = 1, τm = 2`); BvLS `a = 0` (all-twin): `S = 123`, `Δ = −3` (the twin values at
`m = 11`); Γ₄ `a = 3`: `S = 125`, `Δ = −1`. Over all 354 controls `S` is odd in 336 and
even in 18, so `Δ` has no fixed parity even where the hypothesis of q0 fails.

**Step D (where the parity dies).** Theorem P's evenness is per-orbit: `f(o)` is even
because `e_T(v) + k(v) + k(tv) = 3` (Step 4, the `m − 3 = 4` saturation of (Ue) at a
quotient-twin edge; `sB_oneG`, `sB_zero_K2`). In q0 no edge is quotient-twin, so
`k(v) + k(tv)` is free, `Φ(v)` and `Φ(tv)` are unrelated 2-sets, and nothing forces `f(o)`
even. On the controls at `k = 22` (where Step 4 fails, screen TP3 of 11_sparse_cubes.md)
the number of odd `f(o)` per involution is 51–63 out of 90; the odd total `S` is therefore
never contradicted. The method needs a *new* per-orbit evenness under q0; I found none.

## 4. Consistency per K

System = all rows of §2 except UeY/Deg (unless marked), `m = 7`. GF(2) reduces the integer
rows mod 2 (signed rows reduce to the XOR form). LP is the same rows over [0,1]
(Farkas = counting certificate). MILP is HiGHS with integrality, 200 s. All EXPLORED.

| K (cube) | \|K\| | rows | GF(2) rank | GF(2) | LP | MILP |
|---|---|---|---|---|---|---|
| ∅ (0) | 0 | 915 | 789 | consistent | feasible | no verdict (200 s) |
| {01} (1009) | 1 | 916 | 791 | consistent | feasible | — |
| {01,23} (1002) | 2 | 917 | 793 | consistent | feasible | — |
| {01,02} (1008) | 2 | 917 | 793 | consistent | feasible | — |
| {01,02,12} (1007) | 3 | 918 | 795 | consistent | feasible | — |
| {01,02,03} (1006) | 3 | 918 | 795 | consistent | feasible | — |
| {01,23,45} (897) | 3 | 918 | 795 | consistent | feasible | — |
| {01,02,13} (1004) | 3 | 918 | 795 | consistent | feasible | — |
| {03,04,12} (985) | 3 | 918 | 795 | consistent | feasible | — |
| 4-edge K (278, 899, 901, 951, 989, 994, 999, 1005) | 4 | 919 | 797 | consistent | feasible | — |
| 5-edge K (958, 993, 998) | 5 | 920 | 799 | consistent | feasible | — |

Certificate size: **none**. The rank grows by exactly 2 per kind-2 edge (the two units are
independent); no combination of rows has even coefficients and odd right-hand side.
Variants (GF(2), all consistent): `μ_0 = t` (units `m_0(a,a') = 1`), `ν̃_0 = t`, both
preservations forbidden, `μ_0 = ν̃_0 = t` (= the star-twin case Theorem P excludes!), and
each with System B (`UeY` + `Deg = 8`, the only `k = 14` rows I can close): ranks
795–801 without B, 1,149–1,161 with B. Spot checks with kind-2 units plus System B:
`{01}` and `{01,02,12}`: consistent (ranks 1,151 and 1,155).

## 5. Deliverable (c): statements excluding cubes

None. No family of the 20 open cubes is excluded, not even cube 0. The identity of Step C
is valid in q0 and is the sharpest statement obtained; it excludes nothing because the
per-orbit parity is gone.

## 6. Obstacles (where the method stops)

1. **The `k = 14` input has no local expression in q0.** The one-point option system is
   `k`-general: the constants of EX1/EX2/ST3 are combinatorial (60 = `C(12,2) − 6`,
   10 = `k − 4` falls out of the bijection), and the only `k = 14` facts at the vertex
   level are degrees inside `W` (`deg_W = 8`) and the λ/μ equations, which live in the
   far–far adjacency `A_W`. The aggregates `aa(v,e)` carry (Ue) and the degree 8 but not
   λ/μ; λ/μ is quadratic in `A_W`, and the linearisation that would see it is the residual
   CNF that CaDiCaL and Kissat resist. Theorem P avoided `A_W` only because Step 4 put the
   `k = 14` saturation into the *support* of the options (the 1-factor). q0 has no such
   support restriction: `Φ(v)` may meet `base(v)`, may be a twin pair, and `Φ(v), Φ(tv)`
   are unrelated.
2. **The odd total is not contradicted.** `S = (#{orbits} − 3) + 39 + Δ` (Step C) and `Δ`
   has free parity; per-orbit evenness needs `e_T + k(v) + k(tv) = 3`, i.e. a quotient-twin
   edge.
3. **The star maps alone are too weak.** `μ_q`, `ν̃_q` with the cross identity admit K = ∅
   (all matchings without preserved twin pairs), so no parity obstruction lives in the star
   tensors without the far graph. Demonstrated by MILP: star rows + exact K = ∅ is feasible
   in 0.1 s.
4. **LP feasible everywhere** ⇒ no counting (Farkas) certificate over ℚ in these rows,
   for any of the 20 K. Any parity certificate must use integrality (like Theorem P's mod 2
   certificate, which is invisible to the LP: the LP relaxation of the 854 system was also
   feasible).
5. **The controls cannot screen q0.** Every control has a twin edge. The two non-all-twin
   families (Γ₃, Γ₄) have `|K| = 23` and `31` of 55 pairs, so even "sparse K" is unscreened.
   The rows are screened; the hypotheses are not.

## 7. What a Lean formalization would need

No complete hand argument for q0 exists, so no Lean file was created (the brief allows one
only for a complete argument that the audit does not reject; `13_q0_parity_audit.md` has
no verdict yet either). If a later session completes the argument, the module template is
`Conway/Z2NoTwinEdge.lean` (12_theoremP_lean.md). The complete identities of §3 are worth
formalizing on their own, in this order:

1. Step A as `Phi_bij`: `Φ` from `X` (`Z2Quotient.incidence` for `|Φ| = 2`,
   `Z2Quotient.sq_eq` + `Z2Block.X_self_flip` for the two directions), with the μ-pair
   support; the finite check is the `m = 7` table of 2-subsets.
2. Step B as `step3_corr` and B′ as `overlap_eq`, `twin_side_eq`, all from `incidence` and
   the star lemmas; the right-hand sides are the star bits, which a `Conway/Z2StarMap.lean`
   would have to define (`μ_p`, `ν̃_p` are not in `Conway/*.lean`; `13_q0_parity_lean_interface.md`
   lists the ingredients).
3. Step C as `fo_sum_q0` with the defect terms; kernel tables for `c_T`, `δ`, the
   preserved-pair counts and `τm`, in the style of `par_data`.
4. What is missing for hZ2 is the statement that would replace `fo_even`: a per-orbit
   parity under q0. It is not in this note, so `noInvolution_iff_q0` (PROVED, choice-free)
   still has an open right-hand side.

## 8. Scripts (scratchpad; copy list for `scripts/`)

All are in `/private/var/folders/.../opencode/q0_parity/` (session scratchpad), run with
`python3 -I`, status EXPLORED. `scripts/z2_q0_parity/run_child.py` (the bounded child
runner) already exists in the repo.

| script | purpose | copy to |
|---|---|---|
| `q0_inv.py` | involutions of one control graph (chunked, resumable by graph) | `scripts/z2_q0_parity/q0_inv.py` |
| `q0_build.py` | cache of 363 controls with `Φ/Ψ`, star maps, K (`q0_ctl.pkl`) | `scripts/z2_q0_parity/q0_build.py` |
| `q0_screen.py` | R1–R6, R9 screens + `k = 14` negative screens + K census | `scripts/z2_q0_parity/q0_screen.py` |
| `q0_bits.py` | kind-2 bit convention check + R9 defect samples | `scripts/z2_q0_parity/q0_bits.py` |
| `q0_rows.py` | shared integer row builder (EX1/EX2/M/X/ST3/R5/R6/L/K) | `scripts/z2_q0_parity/q0_rows.py` |
| `q0_audit.py` | encoding audit of `q0_rows` on all 363 controls | `scripts/z2_q0_parity/q0_audit.py` |
| `q0_gf2.py` | GF(2) elimination with unit families (t1/t2/z1/z2/K-pairs/m7) | `scripts/z2_q0_parity/q0_gf2.py` |
| `q0_milp.py` | HiGHS feasibility + Farkas extraction (full/star/lp modes) | `scripts/z2_q0_parity/q0_milp.py` |
| `q0_perK.py` | per-K GF(2)+LP table for the 20 open cubes | `scripts/z2_q0_parity/q0_perK.py` |
| `q0_parity_census.py` | parity census of `S`, `Δ` and odd `f(o)` on the controls | `scripts/z2_q0_parity/q0_parity_census.py` |

Not copied: `q0_prof.py` (timing probe). The cache `q0_ctl.pkl` is rebuilt by
`q0_inv.py` + `q0_build.py` (about 6 minutes total in bounded children).

hZ2 stays **PENDING**. Case q0 is not excluded; no parity obstruction was found; the
certificate of Theorem P does not extend, for the reason in §6.1.
