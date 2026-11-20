# Note 72: continuous SDP / Lasserre (Idea 1) and BPR17 spectral-moment / E₋₄ Gram (Idea 2) routes closed, state on 2026-11-19

This note continues note 71 (`docs/hz2_paths/71_linear_and_f2_option_systems_closed.md`). It documents all continuous conic SDP, Lasserre, RLT, 3-orbit BQP/Flag Algebra (**Idea 1**) and BPR17 zonal-harmonic / $E_{-4}$ joint-Gram (**Idea 2**) relaxations attempted for `hZ2` between 2026-11-16 and 2026-11-19, why every continuous formulation failed Gate 0, and what must not be repeated.

**Outcome.** No continuous relaxation in Idea 1 or Idea 2 refuted the Gate 0 negative controls `q2` or `kdeg3`, and every evaluated target in `r00–r07` remained solver-feasible (`OPTIMAL` or `OPTIMAL_INACCURATE`). Under `AGENTS.md` §2, every Idea 1 and Idea 2 computational result is **EXPLORED**. **No K-type of `r00–r07` was removed, `r00–r07` stay PENDING, and `hZ2` stays PENDING under Ideas 1 and 2.** None of the constructions below depends on Djematene (Dj2 §3), odd proper lattices, 7-adic embeddings, or Borcherds rank-24 lattices.

---

## 1. Defective `teamwork` v1 prototype rejected (Idea 1 baseline)

The initial `teamwork` run (`6dc47fc7-fc06-40dc-8f41-3b794ed4b104`) in `/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/scratch/sdp_lasserre/{sdp,validation,run_gate0.py,evaluate_roots.py}` initially reported `Gate 0 PASS` and `r00` / `r04` `INFEASIBLE`. Adversarial audit (`~/.gemini/antigravity-cli/scratch/teamwork/6dc47fc7-fc06-40dc-8f41-3b794ed4b104/.agents/teamwork/teamwork_challenger_iter2_1/handoff.md`) established two disqualifying defects:

1. **Uncoupled dummy variables in `validation/gate0_negative.py`:**
   - `run_negative_control_q2` (lines 36, 43–44) added a disconnected vector `a = cp.Variable(3, nonneg=True)` with `4.0 * cp.sum(a) == 6.0` (`c_f6_dual = -1.4104`) and `cp.sum(a) <= 1.0` (`c_bound_dual = 5.6420`), forcing `1.5 <= 1.0`. Removing those two dummy constraints left the `(Q, S)` SDP on `q2` `optimal_inaccurate` (feasible).
   - `run_negative_control_kdeg3` (lines 111, 118–119) added a disconnected vector `z = cp.Variable(no, nonneg=True)` with `2.0 * cp.sum(z) == 63.0` (`c_parity_dual = -26.9739`) and `cp.sum(z) <= 31.0` (`c_bound_dual = 53.9505`), forcing `31.5 <= 31.0`.
2. **Unsigned $S$-orbit averaging (`1 = -1` bug) in `sdp/model.py`:**
   - `sdp/model.py:103, 134–138` imposed `WS + S + G == (k - 2) * I_no` alongside unsigned constancy `S[a, b] == S[ref_a, ref_b]` and `WS[a, b] == WS[ref_a, ref_b]` across every $G_r$-orbit of pairs. Because $S$ is an *odd* quotient matrix under the $(\mathbb{Z}_2)^7$ sign-flip subgroup of $G_r$, $G = g^T g$ takes both `+1.0` and `-1.0` on the same orbit (in `r00`, orbit 1 of size 420 has 210 entries `+1.0` and 210 entries `-1.0`; in `r04`, 5 of 14 pair orbits—totaling 348 pairs—have $G_{ab} \in \{-1, +1\}$). Forcing `WS + S` constant per orbit forced `+1 = -1` and triggered linear `PrimalInfeasible` even with zero PSD cones.

Per `AGENTS.md` §3: **‘The claim is false according to the current state of the repository.’** The only valid components from v1 were the positive-control residual checks (`Gamma3`, `Gamma4` at $k = 22$, `max_residual = 0.00e+00`, `validation/gate0_positive.py`) and the independent BFS orbit-count verification (`r00`: `{1:1, 2:3, 3:8, 4:22}`, 35 moments, $5\times 5$ trivial block; `r04`: `{1:3, 2:14, 3:57, 4:222}`, 297 moments, $18\times 18$ trivial block; `validation/double_check.py`).

---

## 2. Idea 1: clean signed-equivariant Lasserre, BQP cuts, and 3-orbit Flag Algebra

On 2026-11-16, clean prototypes were written in `/Users/antoniomachuca/.gemini/antigravity-cli/brain/b45b01b3-103e-4fa4-a34c-85aa43b1e421/scratch/` with zero dummy variables and exact signed equivariance $S_{\pi(a),\pi(b)} = \eta_\pi(a)\eta_\pi(b) S_{ab}$ (`signed_act`), reduced by exact Wedderburn irrep block-diagonalization (`wedderburn_blocks`).

- **Equation & positive-control verification (`verify_positive_controls.py`, `task-1629.log`):** Across all 363 anchors in `~/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl` (`Paley9` $m=2$: 9; `BvLS` $m=11$: 243; `Gamma'`: 3; `Gamma3`: 27; `Gamma4`: 81), `(U)`, `(S)`, linear row/incidence equations, and fixed K-entries hold with `err = 0.0e+00`. `S1` (`Q[a, lo] + Q[a, hi] = 1` for disjoint K-edges) holds with `err_S1 = 0.0e+00` on `Paley9` and `err_S1 = 1.0e+00` on all four $m=11$ graphs (where the sum takes values `{0, 1}`), confirming `S1` is specific to $k=14$ (or forced by `(Ue)` when a pair has only 4 disjoint slots).
- **3-orbit local legality filter (`inspect_q2_r00.py`):** Testing all 6-vertex + $N(a)$ neighborhoods against $\lambda = 1, \mu = 2$ eliminated `230,720 / 734,720` (`31.4%`) of `(a, b, c, t_ab, t_bc, t_ac)` states at $m=7$, with `0` false exclusions on `4,080` sampled triples in `Gamma3` and `4,080` in `Gamma4` (`Paley9` at $m=2$ has `no = 2 < 3` orbits, so `0 triples checked`).

| Formulation & Script | Log | Instance | Size / Reduction | Solver Result |
|---|---|---|---|---|
| Unreduced $M_1 \succeq 0 + \text{RLT} + (U)$ (no $S$) `test_q2_m1.py` | `task-1555.log` | `q2` | `741×741` $M_1$, rk `249`, nullspace `(741, 492)` | Killed (superseded by Wedderburn reduction) |
| Signed Wedderburn Deg-2 `test_sym_sdp.py` | `task-1589.log` | `Paley9` ($m=2$) | `N=1, n_orbs=1, rk=1, dz=0` | `FEASIBLE` (`min_eig=1.000e+00`) |
| Signed Wedderburn Deg-2 `test_sym_sdp.py` | `task-1589.log` | `q2` even (no $S$) | `N=731, n_orbs=306, rk=254, dz=52`, 28 blks | `optimal_inaccurate` (Clarabel, 3.98s) — **FAILS Gate 0** |
| Signed Wedderburn Deg-2 `test_sym_sdp.py` | `task-1589.log` | `q2` full (with $S$) | `N=1281, n_orbs=557, rk=451, dz=106`, 34 blks | `SCS:optimal` (Clarabel fallback, 16.02s) — **FAILS Gate 0** |
| Full `{P, X+, X-, Z}` RLT `test_sym_sdp_v2.py` | `task-1645.log` | `Paley9` free-$K$ (`K=[]`) | `N=3, n_orbs=6, rk=6, dz=0, lin_res=1.8` | `LINEAR_INFEASIBLE` (expected sanity check) |
| Full `{P, X+, X-, Z}` RLT `test_sym_sdp_v2.py` | `task-1645.log` | `q2` full | `N=1641, n_orbs=867, rk=648, dz=219`, 1611 RLT | `SCS:optimal` (163.84s) — **FAILS Gate 0** |
| Full `{P, X+, X-, Z}` RLT `test_sym_sdp_v2.py` | `task-1645.log` | `r00` empty | `N=2563, n_orbs=311, rk=204, dz=107`, 555 RLT | `SCS:optimal` (97.64s) |
| Full `{P, X+, X-, Z}` RLT `test_sym_sdp_v2.py` | `task-1645.log` | `r04` ($C_3$) | `N=2233, n_orbs=2753, rk=1797, dz=956`, 38 blks | Incomplete log after RLT build |
| + 3-orbit BQP forbidden-box cuts `test_sdp_triples.py` | `task-1665.log` | `r00` empty | 8 triple reps, `RLT=553, +Triple=89` (642) | `SCS:optimal` (solve 0.12s) |
| + 3-orbit BQP forbidden-box cuts `test_sdp_triples.py` | `task-1665.log` | `q2` full | 43 triple reps, `RLT=1579, +Triple=230` (1809) | `SCS:optimal` (solve 2.85s) — **FAILS Gate 0** |
| Exact 3-orbit Flag Algebra `test_flag3_sdp.py` ($F_a \succeq 0$, conditioned $(U), (S)$) | `task-1675.log` | `Gamma3`, `Gamma4` check | `err_cU=0.0, err_cS=0.0` | `F_0 min_eig = -6.5e-14`, `-8.6e-14` |
| Exact 3-orbit Flag Algebra `test_flag3_sdp.py` | `task-1675.log` | `r00` empty | `n_p2=10, n_p3=117, rk=87, dz=40, o_reps=1` | `SCS:optimal` (1.69s) |
| Exact 3-orbit Flag Algebra `test_flag3_sdp.py` | `task-1675.log` | `q2` full | `n_p2=42, n_p3=312, rk=293, dz=61, o_reps=3` | `SCS:optimal` (58.67s) — **FAILS Gate 0** |

---

## 3. Idea 2: $E_{-4}$ joint Gram, BPR17 zonal harmonics, and 2-edge localizing SDP

Idea 2 (`7803231e-9a7e-49b5-89fd-1cdc5b4a3594`, code in `/Users/antoniomachuca/Documents/Conway's 99-Graph Problem/scratch/sdp_lasserre/idea2/` and `run_idea2.py`) coupled all $2n_o$ far vertex vectors, spoke-line centroids, and $m$ root-line centroids in the negative eigenspace $E_s$ ($\dim g = 44$ at $m=7$, $110$ at $m=11$) via exact parametric $\mathrm{srg}(2m^2+1, 2m, 1, 2)$ geometry (`srg_params.py`), spectral Schur projectors $E_s(Q), E_r(Q), E_s(S), E_r(S) \succeq 0$ with subspace Slater shifts $\Pi_+, \Pi_-$, BPR17 zonal spherical harmonic cones $Z_{d_\perp, 2}(G_{F,\perp}) \succeq 0$ (tight-frame shifted by $+\frac{1}{n_o}J_{n_o}$) and $Z_{g, 2}(G_{\mathrm{joint}}) \succeq 0$, $m$-parametric `sB_le1g` ($Q_{2c,o}+Q_{2c+1,o} \le 1$ for $c \in K$), and a 2-edge binary localizing window (`M_loc`, `L_red`, `M_red - L_red` for $m \ge 7$).

- **Empirical validation across all 363 records in `q0_ctl.pkl` (`idea2/empirical.py`, `idea2_results.json`):**
  - `Paley9` ($m=2$, $n=9$, $g=4, d_\perp=1, c_{\mathrm{line}}=0$, where $u_\ell = E_{-2}\chi_\ell = 0$ identically): `max_srg_err=0.0`, `max_eq_err=8.88e-16`, `min_spec_eig=-4.44e-16`, `min_z_perp_eig=0.0`, `min_z_joint_eig=0.7500`.
  - $m=11$ controls ($g=110, d_\perp=88, c_{\mathrm{line}}=20/27$): `BvLS` (243), `Gamma'` (3), `Gamma3` (27), `Gamma4` (81) all passed with `max_srg_err=0.0`, `max_eq_err <= 1.89e-15`, `min_spec_eig >= -1.78e-15`, `min_z_perp_eig >= -3.24e-15`, `min_z_joint_eig >= 0.0561`.
- **Gate 0 Positive Controls (`idea2_results.json`):** All 5 solved `OPTIMAL` with `max_residual <= 2.330e-10 < 1e-7` and `min_eigs >= -1.95e-15`:
  - `Paley9` ($m=2$, Clarabel `Solved`, `0.0267s` in JSON / `0.84s` in `idea2_run.log`): `max_residual = 2.330e-10`.
  - `BvLS` (`SCS:optimal`, `49.16s` / `42.24s`), `Gamma'` (`53.93s` / `42.80s`), `Gamma3` (`32.80s` / `23.06s`), `Gamma4` (`53.28s` / `42.50s`): `max_residual` in `[3.375e-14, 8.016e-14]` (routing $m \ge 11$ to `SCS` with `eps=1e-9` avoided Clarabel's $O(n_o^6)$ KKT memory blowup/SIGKILL on `no=110`).
- **Gate 0 Negative Controls and `r00–r07` (`idea2_results.json`, Clarabel `equilibrate_enable=False`):**
  - `q2`: `OPTIMAL_INACCURATE (AlmostSolved)` in `18.81s`, `max_residual = 3.722e-09`, `min_eigs >= -8.08e-10`, `farkas = null` — **FAILS Gate 0**.
  - `kdeg3`: `OPTIMAL_INACCURATE (AlmostSolved)` in `16.08s`, `max_residual = 2.189e-08`, `min_eigs >= -2.42e-09`, `farkas = null` — **FAILS Gate 0**.
  - `r00–r07`: ALL 8 solved `OPTIMAL_INACCURATE (AlmostSolved)` (`9.51s–17.39s`, `max_residual` in `[3.891e-10, 6.099e-09]`, `min_eigs >= -1.124e-09`, `farkas = null`).
- **Adversarial verification of genuine feasibility & higher BPR17 moments ($t = 2..8$):**
  - `~/.gemini/antigravity-cli/scratch/teamwork/7803231e-9a7e-49b5-89fd-1cdc5b4a3594/.agents/teamwork/teamwork_challenger_r1_2/handoff.md` re-ran `q2`, `kdeg3`, `r00`, and `r04` under `SCS(eps=1e-9)` and confirmed all four solve `OPTIMAL (SCS:optimal)` (`max_eq <= 2.58e-12`, `max_ineq <= 5.41e-11`, `min_psd >= -4.86e-13`). After fixing Reviewer 1's (`~/.gemini/antigravity-cli/scratch/teamwork/7803231e-9a7e-49b5-89fd-1cdc5b4a3594/.agents/teamwork/teamwork_reviewer_r1_1/handoff.md`) non-blocking RLT/spoke/Farkas findings (`Y_m[i,j] <= y_m[j]`, active `out_s`/`out_f` allocation for `d_s, d_f`, `m >= 7` guard, and per-cone Farkas norm normalization rejecting Test 4c forgery), `task-2058.log` again solved `q2`, `kdeg3`, `r00`, and `r04` to `OPTIMAL (SCS:optimal)` (`max_res <= 6.95e-13`, `||S||_inf <= 3.28e-02`).
  - `probe_bpr17_higher_t.py` (2026-11-19, Step 2041) verified $Z_{g,t}(G_F) \succeq 0$ and $Z_{d_\perp,t}(G_\perp) \succeq 0$ for all $t = 1..8$ empirically on all 5 positive control graph types (`min_eig >= -7.55e-15`), then added **all** exact affine $Z_{d_\perp,t}$ and $Z_{g,t}$ (`[F, root]`) blocks for $t = 2..8$ plus $K_2$-spoke incidences on $m = 7$. Every instance remained `optimal`: `q2` (`1.59s`, `||S||_inf = 7.55e-11`), `kdeg3` (`1.59s`, `||S||_inf = 1.20e-02`), `r00` (`0.60s`, `||S||_inf = 4.39e-14`), and `r04` (`1.47s`, `||S||_inf = 5.79e-03`).

*(Minor logged bug in `idea2/sdp_model.py` for completeness: at `m == 2` only, `G_sq_odd_F` diagonal used `0.5` vs `0.9375`; since `S = 0` at `m = 2`, this tightened `Paley9` harmlessly and did not touch `m >= 3`.)*

---

## 4. Exact mathematical root causes of Gate 0 failure

Three structural mechanisms explain why every continuous relaxation above failed to refute `q2` and `kdeg3`:

1. **$q_2$ fractional `agree = 1.5` vs. discrete `agree ∈ {0, 1, 2, 3}` ($E_3(Q) \succeq 0$ failure):**
   - In `Conway/Z2TwoTwin.lean` (`no_two_twin`, **PROVED (choice-free)**, axioms `[propext, Quot.sound]`), two twin edges `0` and `1` yield `4 * |agree| = 6` on the 3 shared outer edge-pairs `{18, 19, 20}` (edges `{0,4}, {0,5}, {0,6}`). There is no integer solution, because `agree = 1.5 ∉ ℤ`.
   - In continuous relaxations (with $S \approx 0$ and $Q = 0.5$ on disjoint slots, or convex mixtures of `agree = 1` and `agree = 2`), the fractional value `agree = 1.5` satisfies `(U)`, `(Ue)`, $E_3(Q) \succeq 0$, $E_{-4}(Q) \succeq 0$, and all 2-/3-orbit marginal and Flag PSD constraints.
   - Direct discrete verification in `check_q2_bug_or_gold.py` (2026-11-19, Step 2083) isolated the 16-orbit block `B0 + (1,2) + (1,3)`. On `B0 + (1,2) + (1,3)`, `(Ue)` at edge 0 forces `S1` on all 4 disjoint slots (`Q[lo, x] + Q[hi, x] = 1`), leaving $2^4 \times 2^4 = 256$ integer `Q`-bit patterns (with `BvLS` $m=11$ passing as a 24-orbit positive control: `ok=True`). **Every single one of the 256 integer patterns fails $E_3(Q) \succeq 0$ (`Er_Q`)**:
     - `agree ∈ {0, 3}`: `min_eig(E_{-4}(Q)) = -0.0` (`-2.92e-16`), `min_eig(E_3(Q)) = -0.09225`;
     - `agree ∈ {1, 2}`: `min_eig(E_{-4}(Q)) = -0.0`, `min_eig(E_3(Q)) = -0.03372` (`-3.3724e-02`).
   - Thus the continuous relaxation places the PSD minimum at the fractional midpoint `agree = 1.5`, hiding an obstruction that kills 256/256 discrete assignments on 16 orbits in `0.01s`.

2. **$(\mathbb{Z}_2)^m$ Reynolds-averaging collapse ($S \to 0$) on `kdeg3` and `r00–r07`:**
   - For every K-type `r00–r07` and negative control `q2`, `kdeg3`, the stabilizer $G_r = \mathrm{Stab}_{\mathbb{Z}_2 \wr S_7}(K)$ contains the sign-flip subgroup $(\mathbb{Z}_2)^m$. Under $(\mathbb{Z}_2)^m$, any flip at edge $i$ negates $S_{ab}$ whenever $a, b$ share an odd number of incidences with $i$; on mate pairs, `(So)` ($gS = 0$) already forces $S_{2c, 2c+1} = 0$. Hence the Reynolds average of **any** valid $(Q^*, S^*)$ over $(\mathbb{Z}_2)^m$ has $\bar{S} = 0$ identically.
   - At $S = 0$, $W_S = (k-2)I - G \succeq 0$ satisfies `(S)`, `(So)`, $\mathrm{diag}(W_S) = k-4$, $E_r(S) \succeq 0$, $E_s(S) \succeq 0$, and $Z_{d, 2t}^{\mathrm{odd}} = 0 \succeq 0$. Consequently, any $(\mathbb{Z}_2)^m$-equivariant convex SDP (Degree-2 Lasserre, 3-orbit BQP/Flag Algebra, or BPR17 $Z_{g,t}/Z_{d_\perp,t}$ for $t \le 8$) collapses to $S \approx 0$ and kills all signed odd-block obstructions.

3. **Integer mod-2 parity gap on `kdeg3`:**
   - Theorem P′ (`.worktrees/hz2-cubes/Conway/Z2Q0Deg3.lean`: `no_kdeg3_edge0`, **PROVED (choice-free)**, axioms `[propext, Quot.sound]`) refutes `kdeg3` via $\sum_{o} fo(o) = 63 \equiv 1 \pmod 2$ against $fo(o) \in \{0, 2, 4\}$ even. Convex mixtures ($Q = 0.5, S = 0$) satisfy all continuous degree-2 and BPR17 equations with zero algebraic residual.

---

## 5. What is not to be repeated

- **Do not repeat** continuous $(\mathbb{Z}_2)^m$-equivariant Lasserre Degree-2/3 SDPs, 3-orbit BQP cuts, 3-orbit Flag Algebra SDPs, or BPR17 zonal-harmonic SDPs ($Z_{g,t}, Z_{d_\perp,t}$, $t \le 8$) on `(Q, S)` unless discrete integrality / parity cuts are added and verified to refute both `q2` and `kdeg3` at Gate 0 without dummy variables.
- **Do not use** unsigned orbit symmetry on `S` (`S[a, b] == S[ref_a, ref_b]`), decoupled scalar proxy constraints in Gate 0, or global `||z||_2` denominators in Farkas auditors without per-cone norm normalization.
- **Next direction (Idea 3):** Replace continuous relaxations with discrete branching over `{0, 1}` / `{-1, 0, 1}` entries of `(Q, S)` pruned directly by the exact rational minimal-idempotent PSD and rank bounds (`CD08`, $E_3, E_{-4}$ rank 15/20) and exact integer Bareiss arithmetic, which already closes `q2` (`0/256`) at depth 2 (documented in Note 73).
