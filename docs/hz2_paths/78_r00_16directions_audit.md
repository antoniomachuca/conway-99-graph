# Note 78 — Forensic Audit of 16 Pen-and-Paper & Lattice Directions on `r00` ($K = \emptyset$) and `hZ2` (2026-11-27 / 2026-11-28)

- **Branch / HEAD:** `feat/aut-trivial-reduction` (base `91bebaf`)
- **Status of `hZ2` (`NoInvolutionOneFixed`):** **PENDING**
- **Status of `r00` ($K = \emptyset$):** **PENDING**
- **Status of `NoKEdge` ($K \ne \emptyset$, `r01–r28`):** **COMPUTATIONALLY VERIFIED** (Note 77; not formal PROVED)
- **Status of Order 11 (`no_rowZeroSorted`):** **PROVED (choice-free)**; `conway_aut_trivial_of_hZ2`: **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`)

---

## 1. Executive Summary

Four consecutive 4-direction research batches (**16 independent directions**, all supervised in Orca and continuously audited by a dedicated Gemini 4 Neon forensic auditor) tested whether `r00` ($K = \emptyset$) or all of `hZ2` could be closed by a pen-and-paper / Lean 4 argument:

- **Batches 1–3 (Dirs 1–12, §8 excluded):** Exhaustively tested spectral, continuous LMI/SDP, Schur/Hadamard, Krein/Terwilliger, degree-4 trace, $\mathbb{F}_2$/$\mathbb{F}_3$ cohomology, $\mathbb{F}_2$ Sylvester block-diagonalization, exact integer/mod-4 quadratic support lift, switching invariants, non-anchor triangle frames (all 231 triangles) + $m=7$ TTS, 21-square Apex Graph & odd partner cycles (Target T1), $t$-refined Reimbayev & extremal bounds, and the $T_{\text{mate}}$ base-level decomposition $(U_B, V_B, W_B)$ on $J(7,2)$.
  - **Outcome:** All 12 directions passed forensic audit (0 tracked repo files touched during exploration, 0 §8 violations) and converged on the exact same structural wall: every non-§8 method tested becomes consistent or vacuous in the **connected all-`(6)` / all-Kneser core** of `r00`.
- **Batch 4 (Dirs 13–16, §8 explicitly unlocked by user):** Independently rebuilt and audited the rank-22 odd eigenlattice $N$, 2-adic/7-adic/11-adic discriminant & Conway-Sloane genus theory, rank-24 unimodular gluing (Theorem R), root-system filtering on Borcherds' 156 rank-24 odd unimodular lattices, and rank-24/22 theta series + Rains-Sloane shadow + degree $\le 4$ harmonic LP bounds.
  - **Outcome:** All 4 directions passed forensic audit with zero reliance on the discredited `proofs/borcherds_lattices/audit_report.md` (which falsely claimed $\dim E(-4)_- = 24$; true rank is **22**).
  - **Key structural discovery (Pass #1 Neon + independently verified in Dirs 13, 15, 16):** the vector $w = M' v_0 \in N$ ($v_0 = (0^7, 1^{42})$) is characteristic with $B(w, w) = 126 - \mathbf{1}^\top S \mathbf{1} \equiv 2 \pmod 8$ from `(S)` alone. Together with van der Blij's lemma and the Conway-Sloane oddity formula (cited), this forces $k_N \in \{2, 4, \dots, 14\}$ **even** and anisotropic dimension **$d = 2$ uniquely** (excluding $d=0$ and $d=1$), so Theorem R glues uniquely to **$K_2 = \sqrt{7}\mathbb{Z}^2$** (two orthogonal norm-7 vectors $u_1, u_2 \perp \{n_i, p_O\}$).
  - **Key negative verdict:** No 2-adic, 3-adic, 7-adic, 11-adic, Hasse-Witt, oddity, root-bound (F1), theta, shadow, or degree $\le 4$ harmonic obstruction closes `hZ2` or `r00` without an explicit lattice/frame search over Borcherds' 156 lattices. Furthermore, $N$ and $L_{24}$ depend only on $S$ (locally $K$-blind), so $K = \emptyset$ provides no extra lattice lever on $N$.

---

## 2. Integrated Lean 4 Modules (Verified in Repository)

Four high-value structural results were promoted from scratch drafts into tracked repository modules with direct bridges to `Matrix99.ConwayAdj` and `Matrix99.Z2Quotient.QuotientSystem`:

| Module | Source | Key Bridged Theorems | Verification & Exact Axioms |
|---|---|---|---|
| `Conway/Z2TTSGrid.lean` | Batch 2 Dir 6 | `conway_grid_perfect` (every vertex outside any 3×3 grid in `ConwayAdj A` has **exactly 1** neighbour in it), `grid_nonadj_diag`, `grid_outside_le_one`, `conway_deg_14`, `var_zero`, `tts_m7`, `grid_perfect`, `grid_var_zero_only_m7` | `lake build Conway.Z2TTSGrid && lake env lean -M1536 -j1 Conway/Z2TTSGrid.lean`: RC 0, 0 `sorry`. 9 theorems **PROVED (choice-free)** (`[propext, Quot.sound]` or none); `conway_grid_perfect` **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`). |
| `Conway/Z2ApexCycle.lean` | Batch 3 Dir 11 | `conway_apex_partner_avoids` (A3 on `ConwayAdj`: closes Dir 6 §2.3, $W^* \subset N_0(C)$), `conway_index_exclusive` (A2 on `ConwayAdj`), `mate_U_eq_two`, `mate_not_apex_sys` (M1 on `QuotientSystem`), `t7_m7`, `c8_m7`, `c8_m7_odd`, `colour_closes_iff_even` | `lake build Conway.Z2ApexCycle && lake env lean -M1536 -j1 Conway/Z2ApexCycle.lean`: RC 0, 0 `sorry`. All 16 theorems **PROVED (choice-free)** (none, `[propext]`, or `[propext, Quot.sound]`). |
| `Conway/Z2MateBase.lean` | Batch 3 Dir 12 | `X_B`, `Z_B`, `Y_B` (`2 U_B, 2 V_B, 2 W_B`) on `QuotientSystem`, `X_B_diag`, `Z_B_diag`, `Y_B_diag`, `X_B_diag_mod4` ($K$-blindness mod 4), `Z_B_partner_bounds`, `cycSign_eq`, `cycSign_odd` (`(-1)^ℓ`), `m7_d3_ge`, `m7_d4_ge` | `lake build Conway.Z2MateBase && lake env lean -M1536 -j1 Conway/Z2MateBase.lean`: RC 0, 0 `sorry`. All 16 theorems **PROVED (choice-free)** (`[propext, Quot.sound]`). |
| `ConwayLattice/ConwayLattice/Order2Frame.lean` | Batch 4 Dirs 14 & 15 | `Mp_sys_sq` ($M'^2 = 7 M'$ on `QuotientSystem`), `frame_gram_sys` ($M'^\top M' = 7 M'$), `dual_eq_eig_sys` (exact duality $N^* = L = \ker_{\mathbb{Z}}(C+4I)$), `char_norm_sys_mod8` ($126 - \sum S \equiv 2 \pmod 8$ directly on `QuotientSystem`), `no_polarity_le_one` (tight $t=7$ core of Theorem B $\min N^* \ge 8/7$), plus 8 Theorem-R mod-7 / gluing / `d_eq_two` kernels | `cd ConwayLattice && lake env lean -M2560 -j1 ConwayLattice/Order2Frame.lean`: RC 0, 0 `sorry`. 5 bridged/Mathlib theorems **PROVED (classical)** (`[propext, Classical.choice, Quot.sound]`); 8 finite kernels **PROVED (choice-free)** (4 none, 4 `[propext, Quot.sound]`). |

---

## 3. Master Audit Table of All 16 Directions (Do Not Repeat Closed Dead Ends)

| Batch / Dir | Topic | Audited Outcome | Why It Does Not Close `r00` / `hZ2` | Scratch Ledger |
|---|---|---|---|---|
| **B1 Dir 1** | $G_+ = 14 P_+^W E_{-4} P_+^W$ | PASS (5 choice-free draft thms) | $\sum |\mathcal{P}_v| - \beta(H) \le 18$; vacuous when all anchor $R_v$ are connected (all-`(6)` core). | `scratch/r00_pipeline_20261127/audit/AUDIT_LEDGER.md` |
| **B1 Dir 2** | $Q_{\text{loc}}, S_{\text{loc}}$, $5I+Q-Q_{\text{loc}} \succeq 0$ | PASS (7 choice-free draft thms) | LMIs implied by `QuotientSystem`, fail Gate 0 ($W(B_7)$-invariant point); twist parity restates $|K|$ odd. | same |
| **B1 Dir 3** | Round-6 lifted to $\Delta$, deg-4 traces | PASS (3 classical draft thms) | Identities (6)/(7) are $Q$-only (`(U)+(Ue)`); $\operatorname{tr}(S^k M)$ collapses for all $k$. | same |
| **B1 Dir 4** | $\mathbb{F}_2$ cohomology & $N$-codes | PASS (3 choice-free draft thms) | $H_1(X;\mathbb{F}_2)$ free over $\mathbb{F}_2[t]$; sign cohomology = `(S) mod 4`, no $Q$-independent kernel vector; $\operatorname{rank}_{\mathbb{F}_3}(NN^\top)=55$ blind to $K$. | same |
| **B2 Dir 5** | $\mathbb{F}_2$ block-diag of Sylvester sign system | PASS (20 choice-free draft thms) | Unconstrained Sylvester always solvable at odd $m$; `(So) mod 4` = `row_type_parity`; remaining content is support $(J+A_1)\circ S_- = 0$ (no uniform obstruction). | `scratch/r00_batch2_20261127/audit/AUDIT_LEDGER.md` |
| **B2 Dir 6** | Non-anchor Frame A (triangles) & Frame B (squares) | PASS (8 choice-free draft thms) | Proved $m=7$ TTS & grid perfection (integrated in `Conway/Z2TTSGrid.lean`), vacuous when $G=0$ and all triangles connected; Frame B `α=0` on controls is $K$-density artefact. | same |
| **B2 Dir 7** | Schur/Hadamard idempotents & Krein/Terwilliger | PASS (1 choice-free draft thm) | Lemma A kills discrete gain; `row_SG_zero` pins $S\circ G$ to 0; all 109 invariant Schur products PSD at `all-twin` (Gate 0 fails); no zero Krein parameter. | same |
| **B2 Dir 8** | $t$-refined Reimbayev & extremal $H, \Delta$ | PASS (7 choice-free draft thms) | Exact counts (`P^t=2|K|+E`, `G3^t=2Kn+E`, `tri(H)=126+4|K|+2E`, `α(Δ)≤21`, `α(H)≤15`) consistent for all $(|K|,E,\mathrm{Kn})$ summing to 21; mod-36 restates `#grids` even. | same |
| **B3 Dir 9** | 224 non-anchor triangles + $m=7$ TTS | PASS (19 choice-free draft thms) | Nothing forces a disconnected triangle; for $t\in\{2,3\}$ TTS deficiency cover has no local obstruction (15 $t=2$ classes + $t=3$ witness certified). | `scratch/r00_batch3_20261128/audit/AUDIT_LEDGER.md` |
| **B3 Dir 10** | Exact integer/mod-4 quadratic lift `(U)-(S)` & switching | PASS (13 choice-free draft thms) | Every quadratic contraction mod 4 vanishes automatically (`qf_diag_mod4`); switching invariants & $\mathbb{Z}/4$ refinement on $\ker A_1$ collapse to $Q$+labels; `(PV)` slack ($\le 6$ vs avg $\le 2$). | same |
| **B3 Dir 11** | 21-square Apex Graph & odd partner cycles (T1) | PASS (12 choice-free draft thms) | Proved A3, T7, C8 (integrated in `Conway/Z2ApexCycle.lean`); abstract 21-cycle apex digraph exists; pinning $N_{\text{odd}} \bmod 4$ pointed to 2-adic $E_3$ (later closed by Dir 13). | same |
| **B3 Dir 12** | $T_{\text{mate}}$ base decomp $(U_B, V_B, W_B)$ on $J(7,2)$ | PASS (21 choice-free draft thms) | Equivalent to `(U)`, $K$-blind mod 4, cycle sign $(-1)^\ell$ identically; proved $d_3\ge 6, d_{-4}\ge 1$ & twin digraph $\Theta$ (integrated in `Conway/Z2MateBase.lean`). | same |
| **B4 Dir 13** | 2-adic / mod-8 discriminant, genus & $E_3$ (§8) | PASS (9 choice-free draft thms) | All 2/3/11-adic symbols of all 6 saturated eigenlattices depend on $m$ alone; all 56 $(k_+,k_-)$ pairs locally realizable; `e3_cancel` kills Dir 11's $E_3$ lead mod 8. | `scratch/r00_batch4_lattice_20261128/audit/AUDIT_LEDGER.md` |
| **B4 Dir 14** | Rank-22 frame $N$, duality $N^*=L$, $\min N^* \ge 8/7$ (§8) | PASS (10 classical draft thms) | Proved $N^*=L$, $k = 15 - \operatorname{rank}_{\mathbb{F}_7}(S(S-3I)) \in [0,15]$, Theorem B ($\|w\|^2 \ge 8$, integrated in `Order2Frame.lean`); $h\in\{8,9,10\}$ & roots of $N$ remain PENDING. | same |
| **B4 Dir 15** | Rank-24 gluing (Thm R, $d=2$) & 156 Borcherds filter (§8) | PASS (24 choice-free draft thms) | Confirmed $d=2, K_2=\sqrt{7}\mathbb{Z}^2$ (integrated in `Order2Frame.lean`); F1 + frame identity eliminate 0/156 (`D12+ + D12+` passes 28/60); odd lattice is locally $K$-blind. | same |
| **B4 Dir 16** | Rank-24/22 theta, shadow & deg $\le 4$ harmonic LP (§8) | PASS (10 choice-free draft thms) | Rank-24 moment LP with $K_2 = \sqrt{7}\mathbb{Z}^2$ feasible for every even $a_2 \in [0, 4072]$ (incl. $a_2 = 0$). | same |

---

## 4. Discredited Artifact Note

`proofs/borcherds_lattices/audit_report.md` (uncommitted/older artifact) claims that $\dim E(-4)_- = 24$ and labels the 156-lattice exclusion "PROVED". That claim is **false according to the current state of the repository**: $\dim E(-4)_- = 22$ (`docs/hz2_paths/08_literature.md` §Side findings; `Order2Frame.lean`), and rank 24 is reached only after gluing $K_2 = \sqrt{7}\mathbb{Z}^2$ onto an anisotropic overlattice $\tilde N \supseteq N$ ($d = 2$). No theorem in `Order2Frame.lean` relies on that file.
