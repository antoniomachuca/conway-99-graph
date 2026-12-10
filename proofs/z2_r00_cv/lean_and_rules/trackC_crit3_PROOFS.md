# Track C (Wave 7): Criterion 3 for the Run 2 rules: proofs and code correspondence

Search: `engine2_d1_v5b --msS-exact-sq --hasse-w15-full --no-w15-corank2`. Source:
`scratch/r00_wave6_20261205/omarchy_deploy/engine2_d1_v5b.cpp` (7043 lines, sha256 82d28914…; the
full hash is in `sha256_manifest.txt`). Line numbers below refer to that file. Input:
`scratch/r00_wave7_20261205/trackB_crit3/REPORT.md` (rows 8, 11, 16–26).

The labels follow AGENTS.md §2.
- **PROVED (choice-free / classical)** applies to Lean theorems only. Their axiom sets are in REPORT.md and
  in the `logs/lean_*.log` files.
- **Auditable proof** marks a written argument in this file. It is **not PROVED**.
- **Code correspondence** is a reading of the C++ source. No code correspondence is formalized. Every
  "code correspondence" paragraph below is a written argument, even when the mathematics it uses is a
  Lean theorem.

None of these results excludes a `QuotientSystem`. r00 and hZ2 stay PENDING. The search itself stays
EXPLORED until all five criteria of COMPUTATIONALLY VERIFIED hold. This file addresses Criterion 3 only.

Common notation.
- `QuotientSystem Q S` is defined in Conway/Z2Quotient.lean.
- `M_sS = 12 I − G − 4 S`. In Lean it appears as `R13Bridge.MsSMat` = `Matrix.of (Z2CD08.MsS S)` and
  as `Corank0SqBridge.M_sS`. Both unfold entrywise to `12 δ − G − 4 S` (`Z2Mod7Frame.MsS_entry`).
- In the code, M_sS is projection `kProjSS = 1`: kind 0, coeff −4, so `C(ps, a, b) + coeff · S(a, b)`
  (`Geom::setp`, 1010). The orbit labelling is the Lean labelling (`Z2R00CombCuts.g_eq_gT`, Track B).
- For a pivot list `P` and an orbit `x`: `c_x(i) = M_sS(P i, x)`. The code's column of a new orbit `x`
  at placed index `a` is `Cx_raw[a] + coeff · row.s[a]`, which is `M_sS(o_a, x)`.

---

## §1. A3 at quotient level (rule 8, Track B row 8)

**Statement.** Let `QuotientSystem Q S`. If `Q o p = 2`, `Q w o = Q w p = 1` and `Q w wp = 2`, then
`Q wp o = 0` and `Q wp p = 0`.

**Proof.** Lean `Matrix99.R00CVQuotient.a3_quot` (Conway/R00CVQuotient.lean), from `a3_half`. (U) at
`(w, o)` with `w ≠ o` gives `Σ_u Q w u · Q u o + Q w o + Mq w o = 4`. The two terms `u = wp` and
`u = p` are distinct, because `wp = p` would give `Q w p = 2`. They contribute `2 Q wp o + 1·2`. With
`Q w o = 1` this forces `Q wp o = 0`. Swap `o` and `p` for the second claim.

**Code correspondence.** `laws_ok`, 2333–2345. `partner[o]` is the placed orbit `p` with `Q o p = 2`,
or `x` if `row.q` says so (2300–2312). It is unique by `two_unique` (Track B row 1). The code rejects
when `q_at(w,o) = q_at(w,p) = 1`, `wp = partner[w] ≥ 0` and `q_at(wp,o) ≠ 0 ∨ q_at(wp,p) ≠ 0`. Every
orbit involved is placed or is `x`, so `q_at` is the value of the completion. The hypotheses of
`a3_quot` hold, and the rejected condition contradicts its conclusion.

**Status.** Mathematics PROVED (choice-free), [propext, Quot.sound]. Code correspondence: auditable
proof.

## §2. Odd Q = 1 cycle on a completed line (rule 11, Track B row 11)

**Statement.** Let `QuotientSystem Q S` and a line `v`. A periodic sequence `c : ℕ → Fin 42` of
period `n` with `E v (c i) = 1`, `Q (c i) (c (i+1)) = 1` and `c i ≠ c (i+2)` for every `i` has `n`
even.

**Proof.** Lean `R00CVQuotient.line_cycle_even` and its contrapositive `no_odd_line_cycle`.
- The line mass is 2 (`line_mass`), so `c i` has no further Q-entry on line `v` (`off_line`), and
  `b1_alt` applies at `c (i+1)`: `g v a · S o a + g v b · S o b = 0` (`line_step`).
- The sign `τ i = g v (c i) · g v (c (i+1)) · S (c i) (c (i+1)) ∈ {±1}` alternates.
- `b1_chain_even` closes the argument.

**Code correspondence.** `laws_ok`, 2357–2423. The test runs for a line `e` of `x` that completes with
`x` (`ecount + 1 == PER`). `line` lists the PER orbits of `e`; all of them are placed or are `x`.
`nc[o]` counts the Q = 1 neighbours of `o` on the line, and `nb0`, `nb1` are its first two such
neighbours (distinct orbits). The walk starts at `o` with `nc[o] = 2` and goes to `nb0[o]`. It always
steps to the neighbour other than `prev` and abandons the cycle if it revisits an orbit or meets
`nc ≠ 2` (`good = false`). It rejects iff it returns to `o` after an odd number `clen` of steps.

Set `c i = walk[i mod clen]`. Then:
- `E e (c i) = 1` holds because `g.on[e]` is the list of orbits of line `e`.
- `Q (c i) (c (i+1)) = 1` holds at every step, the closing step included, because `prev` is always a
  Q = 1 neighbour.
- `c i ≠ c (i+2)` holds at interior steps because the walk takes `nxt ≠ prev`.
- At the wrap-around:
  - `c (n−2) ≠ c 0`, because the walk has no revisits.
  - `c (n−1) ≠ c 1`: otherwise `n − 1 = 1` (no revisits), and the walk cannot return from `nb0[o]` to
    `o` in one step, since it then takes `nxt ≠ prev = o`.
  - So `n ≥ 3`. An odd `clen` contradicts `line_cycle_even`.

**Status.** Mathematics PROVED (choice-free), [propext, Quot.sound]. Code correspondence: auditable
proof.

## §3. Rank-11 border identity and the other R13 border rules (rule 17, Track B row 17)

**Statements (Lean, ConwayLattice/ConwayLattice/R00CVArith.lean and R00CVSchurBridge.lean).**
- `det_border`: over a field, `det [[A, B], [Bᵀ, D]] = det A · det (D − Bᵀ A⁻¹ B)` for `det A ≠ 0`.
- `det_border2_isotropic`: if the 2 × 2 Schur block is `[[0, u], [u, w]]`, then
  `det = −u² · det A`.
- `neg_sq_mul_qr_nonsquare` over ZMod 7: `u ≠ 0` and `d ∈ {1, 2, 4}` give `−u² d ∈ {3, 5, 6}`. Here
  −1 is a non-square mod 7.
- `border_blocks` identifies the principal submatrix of `M_sS` mod 7 on `Sum.elim P extra` with
  `fromBlocks (M_P) B Bᵀ D`. `det_bordM` identifies its determinant with that of the principal minor
  on the pivot `Fin (r + t) → Fin 42`.
- `r11_border_reject`: a nonsingular 11-pivot `P` with `det M_P ∈ {1,2,4}`, and a free orbit `f` and
  new orbit `x` whose Schur block is `[[0, u], [u, w]]` with `u ≠ 0`, is impossible in a
  `QuotientSystem`.
  - The 13-minor on `P ∪ {f, x}` is `−u² det M_P`, a non-square, hence nonzero.
  - `rankMod7_eq_13_of_pivot13` and `r13_leg_pivot_qr7` force `chi7 = 1`.
  - The non-square gives `chi7 = −1`. Contradiction.
- `kernel_reject` (r ≥ 12): the same Schur block over a nonsingular `r`-pivot gives a nonsingular
  principal minor of size `r + 2 ≥ 14`, contradicting `no_nonsingular_principal`. That theorem is
  proved from `r13_principal_submatrix_rank_le`.
- `r12_border_reject_nonsq`: a 12-pivot and a Schur entry `s` with `det M_P · s ∈ {3,5,6}`. The 13-minor
  is `det M_P · s` (`det_border1`), a non-square, contradicting `r13_leg_pivot_qr7`.
- `r13_schur_nonzero_reject`: a 13-pivot and a Schur entry `s ≠ 0` give a nonsingular 14-minor.
- `r13_parent_nonsq_reject`: a 13-pivot with non-square determinant contradicts `r13_leg_pivot_qr7`.

**Code correspondence.** `r13_border_fast`, 1977–2024, with `build_f7`, 1786–1838.
- `f.A` is `M_sS` mod 7 on the placed orbits. `ge_mod7` gives its F₇ rank `f.rank`, pivot columns
  `f.piv` and free columns `f.free_idx`. For each free column the kernel vector is
  `k = e_f + Σ_a kerP[f][a] e_{P a}` with `kerP = −R[a][f]` from the RREF. So `A k ≡ 0`.
- For a symmetric matrix the pivot columns form a column basis, so `M_P` is nonsingular. Moreover
  `kerP[f] = −M_P⁻¹ a_f`, where `a_f` is column `f` on `P`, so `Schur(f, f) = A_ff − a_fᵀ M_P⁻¹ a_f = 0`
  (rank = |P|). Also `acc = kᵀ c = c_f − a_fᵀ M_P⁻¹ c_P = Schur(f, x) =: u`. This uses `M_P⁻¹`
  symmetric.
- Case by case:
  - `rank ≤ 10`: accept. This only weakens the cut.
  - `rank ≥ 14`: reject. The parent block's F₇ rank is at most 13 (`r13_principal_submatrix_rank_le`).
  - `rank 11`:
    - `det7 == 0`: falls back to `r13_border_ref` / `r13_accept`. That reference path is outside this
      item; Track B row 17 covers it by replay.
    - `!qr7(det7)` or `nfree == 0`: accept. This weakens the cut.
    - Otherwise `det7 = det M_P ∈ {1,2,4}`, and the code rejects iff some free `f` has
      `acc ≢ 0 (mod 7)`. That is exactly `r11_border_reject` with `u = acc`.
  - `rank 12/13` (`inv_ok`): `f.inv ≡ M_P⁻¹ (mod 7)`. A left inverse mod 7 is the inverse in F₇, and it
    is symmetric.
    - `r == 13 && !qr7(det7)` rejects: `r13_parent_nonsq_reject`.
    - A free `f` with `acc ≢ 0` rejects ("rank jumps by +2"): `kernel_reject` with `r ∈ {12, 13}`.
    - `schur = diag − cᵀ inv c` is the 1 × 1 Schur entry over F₇. At `r == 13`, the code rejects iff
      `schur ≠ 0`: `r13_schur_nonzero_reject`.
    - At `r == 12`, the code rejects iff `schur ≠ 0 ∧ ¬qr7(det7 · schur)`: `r12_border_reject_nonsq`.

**Status.** Rank-11 identity and all border rejections PROVED (classical),
[propext, Classical.choice, Quot.sound]. Code correspondence (RREF kernel vector = Schur entry,
pivot block nonsingular for a symmetric matrix): auditable proof.

## §4. Schur-complement normalisation: Leg49, Rank2_49, Val7_Odd (Track B rows 18, 19)

**Statements (Lean).** Write `codeSchur S P X x y = M_sS(x,y) − c_xᵀ X c_y`
(`R00CVSchurBridge.codeSchur`).
- `R00CVArith.schur_congr` and `R00CVSchurBridge.schurEntry_congr` / `schurEntry12_congr`: if
  `M_P X = 1 + 7^k E`, then `7^k ∣ schurEntry − det M_P · codeSchur`. This follows from
  `adjugate_congr`: `adj M_P = det M_P · X − 7^k adj(M_P) E`.
- `dvd_pow_iff_of_congr`: with `7 ∤ det M_P`, `7^j ∣ codeSchur ↔ 7^j ∣ schurEntry` for `j ≤ k`.
  `div7_congr`: `J49 ≡ det M_P · (codeSchur / 7) (mod 7)`.
- Rank 13, `X` inverting `M_P` mod 49, and `det M_P ≢ 0 (mod 7)`:
  - `code_r13_entry`: every code Schur entry is ≡ 0 mod 7.
  - `code_leg49_r13`: the 2 × 2 minor of `codeSchur/7` lies in {0,1,2,4} mod 7. This comes from
    `leg49_schur_det_qr7` and `qr_scale_zmod7`; scaling by `det²` keeps the class.
  - `code_rank2_49_r13`: every 3 × 3 minor of `codeSchur/7` vanishes mod 7. This comes from
    `r13_rank2_49_minor3_zero_mod7` and `det3_scale`.
- Rank 13, `X` inverting `M_P` mod 343:
  - `code_val7_diag_r13`: `49 ∣ codeSchur(o,o) ⇒ 343 ∣ codeSchur(o,o)`.
  - `code_val7_pair_r13`: the same for `a² s₁₁ + 2ab s₁₂ + b² s₂₂`, for any integers `a, b`.
- Rank 12: `code_leg49_r12` and `code_rank2_49_r12`, for entries the code has checked to be ≡ 0 mod 7.
  Divisibility transfers to `schurEntry12` by `dvd_pow_iff_of_congr`, which discharges the hypotheses
  of `r12_leg49_schur_det_qr7` and `r12_rank2_49_minor3_zero_mod7`.

**Code correspondence.** `build_f7`, 1840–1932, and `hensel_border`, 2043–2160.
- `X2` (rank 13) and `X1` (rank 12) satisfy `M_P X = 1 + 343 E` and `M_P X = 1 + 49 E` (§5).
- The code's quantities are `codeSchur`, reduced mod 343 (or mod 49) to nonnegative residues
  (`mod343`, 71–87):
  - `d343 = diag_raw − cPᵀ X2 cP = codeSchur(x,x)`.
  - `r343[i] = cF[i] − W343[i]·cP = codeSchur(f_i, x)`, because `W343 = Bfp·X2` and
    `Bfp[i][t] = M_sS(f_i, P t)`.
  - `S343[i][j] = Braw[f_i][f_j] − W343[i]·Bfp[j] = codeSchur(f_i, f_j)`.
  - `SF = (S mod 49)/7`, `s_xf = (r mod 49)/7` and `s_xx = (d mod 49)/7`. When 7 divides the value,
    these equal `codeSchur/7 mod 7`.
- Divisibility by 7 and 49 and non-divisibility by 343 are invariant under reduction mod 343.
- Rank 13 (`has343`):
  - `d343 % 7 ≠ 0` and `r343[i] % 7 ≠ 0` give accept. By `code_r13_entry` neither can happen, so
    accepting only weakens the cut.
  - The diagonal Val7 rejection `49 ∣ d343 ≠ 0` contradicts `code_val7_diag_r13`.
  - The Leg49 rejection `SF[i][i]·s_xx − s_xf[i]² ∈ {3,5,6}` is `code_leg49_r13` with
    `(o₁, o₂) = (f_i, x)`.
  - Rank2_49 (`rank2_49_fast_ok`, 1933–1955) rejects only when the symmetric (k+1)×(k+1) matrix
    `[[SF, s_xf], [s_xfᵀ, s_xx]]` has F₇ rank ≥ 3, so some 3 × 3 minor is nonzero. That contradicts
    `code_rank2_49_r13` on index lists drawn from `F ∪ {x}`.
    - `r_SF > 2`: some 3 × 3 minor of `SF` itself is nonzero.
    - `r_SF = 1`: `SF = λvvᵀ` and `SF[p0][p0] ≠ 0`, so `c1` is well defined. If `s_xf ∉ col(SF)`,
      the bordered rank is 3, because for a symmetric matrix a border outside the column space raises
      the rank by 2.
    - `r_SF = 2`: `[[a,b],[b,d]]` on the pivot columns `p0, p1` is nonsingular (pivot columns of a
      symmetric matrix), and `(a2, b2)` are the coordinates of column `i` in that basis. If
      `s_xf ∉ col(SF)` the rank is 4. Otherwise the rank is `2 + [s_xx ≠ s_xfᵀ SF⁺ s_xf]`, and `pred`
      is that quadratic form.
  - Degenerate 2 × 2 Val7: `q343 = a² S343[i][i] + 2ab r343[i] + b² d343` with `a, b < 7`. The
    rejection `49 ∣ q343 ≠ 0` contradicts `code_val7_pair_r13` for `(o₁, o₂) = (f_i, x)`. The Lean
    theorem holds for every `(a, b)`, so the choice of `(a, b)` does not matter for soundness.
- Rank 12: the same with `X1` and mod 49, without Val7.
  - The code accepts unless `7 ∣ d49` and `7 ∣ rv` for every `i`.
  - The parent entries `S49` are ≡ 0 mod 7, or the program aborts (1909–1913). That is a loud failure,
    not a silent skip.
  - So the divisibility hypotheses of `code_leg49_r12` and `code_rank2_49_r12` hold for every entry
    used.

**Status.** Normalisation and all code-value statements PROVED (classical),
[propext, Classical.choice, Quot.sound]. Identification of the code arrays with `codeSchur`, and the
rank argument inside `rank2_49_fast_ok`: auditable proof.

## §5. Hensel inversion (Track B row 20)

**Statements (Lean, R00CVArith).**
- `newton_ring`: in any ring, `B X = 1 + d ⇒ B (X (2 − B X)) = 1 − d²`.
- `newton_step_reduced`: if `B X = 1 + m E` and `k ∣ m²`, then
  `B (X ((2 − B X) + k F) + k F') = 1 + k E'` for every `F, F'`.
- `right_inv_of_left_inv_mod`: `X B = 1 + N E ⇒ B X = 1 + N E'`. This goes through ZMod N and
  `mul_eq_one_comm`.

**Code correspondence.**
- `invert_pp_det`, 704–743, is Gauss–Jordan on `[A | I]` mod 7. The right half is the product `R` of
  the row operations, so `R A ≡ I (mod 7)`: a left inverse. `right_inv_of_left_inv_mod` turns it into
  `A X0 = 1 + 7 E`.
- `hensel_lift_inv`, 750–781, works with `Bpp = Braw mod 343` (`Bpp = A + 343 G`, so still
  `Bpp X0 = 1 + 7 E'`).
  - `BX = (2I − Bpp X0) mod 49` and `X1 = (X0 · BX) mod 49` have the form
    `X0 ((2 − Bpp X0) + 49 F) + 49 F'`. Applying `newton_step_reduced` with `(m, k) = (7, 49)` gives
    `Bpp X1 = 1 + 49 E''`.
  - The second step uses `(m, k) = (49, 343)` (343 ∣ 49²) and gives `Bpp X2 = 1 + 343 E'''`.
  - Then `A X2 = 1 + 343 (E''' − G X2)`, and similarly `A X1 = 1 + 49 (…)`. These are the hypotheses
    `hX` of §4.
- Integer ranges: all entries are below 343 and `r ≤ 13`, so every sum is below 2·10⁶ and int64 has
  ample room.

**Status.** Algebra PROVED (classical), [propext, Classical.choice, Quot.sound]; `newton_ring`:
[propext]. Code correspondence: auditable proof.

## §6. Bareiss decision ⇒ CD08 certificate; corank-0 square; M_sS exact square (Track B rows 21–23)

**Statements.**
- Lean `R00CVCert` (ConwayLattice/ConwayLattice/R00CVCert.lean), with `M = bord A c δ = [[A, c], [cᵀ, δ]]`:
  - `quad_border_adj`: for `v = (−adj(A) c, det A)`, `vᵀ M v = det A · dx`, where
    `dx = det A · δ − cᵀ adj(A) c`.
  - `quad_border_adj_neg`: `det A > 0 ∧ dx < 0 ⇒ vᵀ M v < 0`.
  - `quad_border_ker`: `A k = 0 ⇒ (t k, 1)ᵀ M (t k, 1) = 2 t (k⬝c) + δ`.
  - `quad_border_ker_neg`: for `k⬝c ≠ 0`, `t = −(k⬝c)(|δ|+1)` makes it negative.
- Existing Lean:
  - `Corank0SqBridge.border1_det`: `det [[A, c], [cᵀ, δ]] = det A · δ − cᵀ adj(A) c = dx`.
  - `Z2CD08.no_sys_of_psd_*`: a negative `quad` on a principal submatrix of `M_t` refutes the system.
  - `Z2CD08.no_sys_of_rank_*` with `W = adj`, `D = det`: a nonsingular principal block of size
    rmax + 1 refutes it.
  - `Corank0SqBridge.corank0_sq_M_{sQ,sS,rS,rQ}` and `prime_to_lam_part_is_sq`.
  - `MsSExactSquare.msS_minor_isSquare`.
  - `Corank0SqBridge.sylvester_border2_submatrix`: `det A · det(P ∪ {x, y}) = Δx Δy − β²`.

**Proof.** The code's rejections, in order (`check_child_proj_r4`, 5446–5628; `ParentProj`, 255ff;
`Bareiss::psd_rank`, 191–244).
1. **Parent PSD/rank.** `psd_rank` is Bareiss elimination without row exchange.
   - It rejects on a negative diagonal pivot. The current Bareiss entry is the leading principal
     minor ratio, so a principal minor of the pivots-so-far ∪ {k} is negative. That gives a
     principal submatrix whose determinant is negative, hence a vector with negative form value.
     Concretely, this is `quad_border_adj_neg` applied to the pivot block and the column `k`; the
     pivot block has positive determinant by induction.
   - It rejects on a zero pivot with a nonzero entry in its row. The pivot row `k` is then a kernel
     direction of the pivots-so-far ∪ {k} with a nonzero coupling to `j`. In exact terms, the 2 × 2
     principal block on {k, j} of the current Schur complement is `[[0, β], [β, γ]]` with `β ≠ 0`. That
     principal block has determinant `−β² < 0` after scaling, so `quad_border_adj_neg` applies to the
     block P ∪ {k, j}.
   - It rejects when `rank > rmax`: a nonsingular principal block of size rmax + 1, refuted by
     `no_sys_of_rank_*` with `W = adj`.
2. **Child, kernel test** (`acc ≠ 0`). `ker_f`, `ker_P` form an exact integer kernel vector `k` of the
   parent block on the placed set: `k_f e_f + Σ_a k_P[a] e_{P a}`, built from the adjugate. For a
   PSD parent of rank `rP`, the pivot-row equations imply all rows. Then `acc = k ⬝ c ≠ 0`, and
   `quad_border_ker_neg` gives an integer vector on placed ∪ {x} with negative form value, so
   `no_sys_of_psd_*`.
3. **Child, `dx < 0`.** `D128 = det M_PP > 0`, the product of positive Bareiss pivots, and
   `dx = D·δ − cPᵀ adj cP`. `quad_border_adj_neg` gives a negative certificate on `P ∪ {x}`.
4. **Child, `dx > 0` and `r + 1 > rmax`.** `border1_det`: the principal block on `P ∪ {x}` has
   determinant `dx > 0` and size rmax + 1, so `no_sys_of_rank_*` refutes it, with `W` its adjugate
   (`A adj A = det A · I`, `adj` symmetric).
5. **Corank-0 square** (`need_sq`, `rP + 1 = rmax`, `dx > 0`). `dx` is a corank-0 principal minor of
   `M_t` (`border1_det`). `corank0_sq_M_t` gives `dx = d u²` with `d ∣ λ^{rmax}`, and
   `prime_to_lam_part_is_sq` makes the λ-free part of `dx` a square. `is_prime_to_lam_sq_u128_fast`
   (4064–4108) strips the primes of λ, then applies necessary conditions for a square (residues mod
   8, 7, 45, 11, 13) and finally the exact `isqrt` test. A rejection means the λ-free part is not a
   square.
6. **M_sS exact square** (`need_msS_sq`, `t = kProjSS`, `rP + 1 = 15`). `dx` is a 15 × 15 principal
   minor of `M_sS`, hence a square by `msS_minor_isSquare`. `is_exact_sq_u128` (4038–4061, Newton
   `isqrt`, exact) rejects only non-squares.
7. **Mate path, two-row Sylvester** (`filter_mate_sylvester_r4`, `sylv_check_proj`, 5949–6035).
   - `dx`, `dmx` are the child border minors of `x` and `mx` from `check_child_proj_r4`.
   - `β = D·μ − cmxᵀ adj cx` with `μ = M_t(x, mx) = mu_base + coeff · (q_xm or s_xm)`. This is
     exactly the `β` of `sylvester_border2_submatrix`.
   - So `num = dx·dmx − β² = D · det(P ∪ {x, mx})`, and `d15 = num / D` is that determinant. The
     division is exact; the GMP path aborts on a remainder.
   - `num < 0` rejects: `det < 0`, a negative principal minor, so a negative certificate as in step 1.
   - `num = 0 ∧ (dx > 0 ∨ dmx > 0) ∧ r + 1 > rmax` rejects: step 4 on `P ∪ {x}` or `P ∪ {mx}`.
   - `num > 0 ∧ r + 2 > rmax` rejects: nonsingular block of size `r + 2 ≥ rmax + 1`, refuted by
     `no_sys_of_rank_*` on a size-(rmax + 1) principal subblock.
     - When `r + 2 = rmax + 1`, that block is `P ∪ {x, mx}` itself.
     - When `r + 2 > rmax + 1` (r = rmax), the parent already has rank rmax, and the step-4 argument
       applies to `P ∪ {x}` once `dx ≠ 0`. If `dx = 0`, then `num = −β² ≤ 0`, so this case is
       `num > 0 ⇒ dx > 0`.
   - `r + 2 = rmax`: `d15` is a corank-0 minor, so steps 5 and 6 apply to `d15` (`msS_exact` only for
     `M_sS`).

**C2 addition 1: reindexing into `Z2CD08.quad` (Lean).** Module
`ConwayLattice/ConwayLattice/R00CVQuadIndex.lean` (imports `Conway.Z2CD08` and `R00CVCert`).
- `sumI_eq_sum`: `Z2Quotient.sumI f = ∑ i, f i`.
- `quad_eq_dot`: `quad M I v = v ⬝ᵥ (M_I *ᵥ v)`, where `M_I a b = M (I a) (I b)` (`sub M I`).
- `quad_eq_bord`: for symmetric `M` and `I : Fin (r+1) → Fin n`, `quad M I v` equals the bordered form
  `R00CVCert.bord (parA M I) (parC M I) (parD M I)` at `Sum.elim (v ∘ castSucc) (v last)`.
  - `parA`: the parent block on `I ∘ castSucc`.
  - `parC a = M (I a.castSucc) (I last)`: the border column.
  - `parD = M (I last) (I last)`: the corner.
- `exists_quad_neg_of_dx`, `exists_quad_neg_of_ker`: an explicit `v : Fin (r+1) → ℤ` with
  `quad M I v < 0`, built with `Fin.snoc`.
  - From `det A > 0 ∧ dx < 0`.
  - From `A k = 0 ∧ k ⬝ c ≠ 0`.
- `adj_cert`, `adj_symm`: `W = adj(M_I)` and `D = det(M_I)` satisfy the two hypotheses of
  `no_sys_of_rank_*`.
- `no_sys_of_{dx,ker}_{sS,rS,sQ,rQ}` and `no_sys_of_det_{sS,sQ,rS,rQ}`: the composition with
  `Z2CD08.no_sys_of_psd_*` and `no_sys_of_rank_*` for a `QuotientSystem Q S`.

Code ↔ Lean index map. Steps 2–4 of `check_border` / `check_child_proj_r4` use
`I a.castSucc = placed[P[a]]` for `a < rP` and `I last = x`. The kernel test uses all placed
indices instead: `I a.castSucc = placed[a]` for `a < n`, `k = (ker_f at F[fi], ker_P at P[·], 0
elsewhere)` and `I last = x`. With these maps the code's `M`, `c`, `δ` are `parA`, `parC`, `parD`
of `M_t`: `M[i·n+j] = C(t, placed_i, placed_j) + coeff · X_t(placed_i, placed_j)`,
`c[j] = C(t, x, placed_j) + coeff · X_t(x, placed_j)`, `δ = C(t, x, x)`. That `C + coeff · X` is the
`lc α_t (X_t)` entry of `Z2CD08.MsS` etc. is the code-array identification already recorded in the
§6 statements (open item 5 of the Track C report). It is not re-proved here.

**C2 addition 2: the Bareiss invariants (written proof).** Notation: `M` is the integer symmetric
`n × n` input, and `M[U, V]` is the submatrix on rows `U` and columns `V`. During `Bareiss::psd_rank`
(191–244), `ParentProj::prepare_matrix` step 1 (393–424) and `prepare_i128_impl` (3059–3099),
`P_k` is the list of pivots accepted before step `k`, `F_k` the skipped indices, and
`d_k = det M[P_k, P_k]` (`d = 1` for `P_k = ∅`). The three loops are the same algorithm: identical
branch structure, with `mpz` versus `__int128` and overflow detection that hands over to GMP
(`PREP_OVERFLOW`). The proof covers all three.

(B1) *Invariant.* At the start of step `k`: `prev = d_k`, and for all `i, j ≥ k`,
`work[i][j] = det M[P_k ∪ {i}, P_k ∪ {j}]`.
- Base case `k = 0`: `P_0 = ∅`, `prev = 1`, `work = M`.
- Step `k`, pivot accepted (`work[k][k] > 0`). The code sets `work[i][j] ← (work[k][k] · work[i][j] −
  work[i][k] · work[k][j]) / prev` for `i, j > k`. By Sylvester's determinant identity (the
  Desnanot–Jacobi identity for the bordered matrix `M[P_k ∪ {k, i}, P_k ∪ {k, j}]`):
  `d_k · det M[P_k∪{k,i}, P_k∪{k,j}] = det M[P_k∪k, P_k∪k] · det M[P_k∪i, P_k∪j] −
  det M[P_k∪i, P_k∪k] · det M[P_k∪k, P_k∪j]`. The right-hand side is the numerator. So the
  quotient is exactly `det M[P_{k+1} ∪ {i}, P_{k+1} ∪ {j}]`, and the division is exact. The GMP
  path aborts on a nonzero remainder, so a violated invariant cannot pass silently. Then
  `prev ← work[k][k] = det M[P_{k+1}, P_{k+1}] = d_{k+1}`. Only `j ≥ i` is computed. The mirror
  entry is set equal, which is correct because `M[P∪i, P∪j] = M[P∪j, P∪i]ᵀ` for symmetric `M`.
- Step `k`, skipped (`work[k][k] = 0` and `work[k][j] = 0` for all `j > k`). Then `P_{k+1} = P_k`,
  nothing is updated, and the invariant holds for `i, j ≥ k+1`.
- Corollary: the accepted pivots are `D_a = d_{a+1}`, the leading principal minors of `M[P, P]` in
  pivot order. These are `minors128[a]` / `minors[a]` (`D_1, …, D_rP`, all `> 0`). The final `prev` is
  `D = det M[P, P]`.

(B2) *Schur form.* Write `S^{(U)} = M − M[·, U] M[U, U]⁻¹ M[U, ·]` for the Schur complement of the
nonsingular block `U` (over ℚ). By the Schur determinant formula,
`det M[U∪i, U∪j] = det M[U, U] · S^{(U)}_{ij}`. So by (B1), `work[i][j] = d_k · S^{(P_k)}_{ij}`.
- Skipped index `f` (`f = k` at the step where it was skipped): `S^{(P_k)}_{f j} = 0` for all `j ≥ f`.
- Later pivots `P' = P_final \ P_k`, all `> f`. The quotient formula (Crabtree–Haynsworth) gives
  `S^{(P_final)}_{f j} = S^{(P_k)}_{f j} − S^{(P_k)}_{f, P'} (S^{(P_k)}_{P'P'})⁻¹ S^{(P_k)}_{P', j}`.
  Here `S^{(P_k)}_{f, P'} = 0`, because `P' > f`. So `S^{(P_final)}_{f j} = 0` for `j ≥ f`, and by
  symmetry `S^{(P_final)}[F, F] = 0`.
- Hence `M = Lᵀ diag(M[P,P], 0) L` with `L` unipotent (block form after reordering to `P ++ F`), so
  `rank M = |P|`.
- `M[P, P]` is positive definite: its leading minors `D_a` are positive (Sylvester's criterion). So
  `M` is PSD of rank `rP` when the loop finishes without rejecting.
- Rejections:
  - (i) A negative pivot: `det M[P_k∪k] < 0` with `d_k > 0`. `exists_quad_neg_of_dx` applies with
    `I = P_k ++ [k]`, since `dx = det M[P_k∪k] = work[k][k]` by `border1_det`.
  - (ii) A zero pivot with `work[k][j] = β ≠ 0`, `j > k`. On `U = P_k ∪ {k, j}` the Schur complement
    over `P_k` is `[[0, β/d], [β/d, γ/d]]`. For integers `(u_k, u_j)`, the integer lift
    `v = d·(u_k e_k + u_j e_j) − adj(M[P_k]) (M[P_k, k] u_k + M[P_k, j] u_j)` has
    `vᵀ M v = d · (2β u_k u_j + γ u_j²)` (the two-column version of the identity behind
    `quad_border_adj`). With `u_j = 1`, `u_k = −sign(β)(|γ| + 1)`, this is
    `d · (−2|β|(|γ|+1) + γ) < 0`. This two-column case is written, not Lean.
  - (iii) `rank > rmax` (`rP + 1 > rmax` on accepting a pivot): `M[P_{k+1}, P_{k+1}]` has size
    `rmax + 1` and determinant `d_{k+1} > 0`. `no_sys_of_det_*` applies to that index map.

(B3) *Kernel vectors* (`prepare_matrix` step 3, 486–523; i128: 3159–3200). For `f ∈ F`, the code
builds `k_f = D e_f − Σ_{a} (adj(M[P,P]) M[P, f])_a e_{P a}`.
- Rows `P`: `(M k_f)_P = D M[P, f] − M[P,P] adj(M[P,P]) M[P, f] = 0`, since
  `M[P,P] adj = D · I`.
- Rows `g ∈ F`: `(M k_f)_g = D · (M_{gf} − M[g,P] M[P,P]⁻¹ M[P,f]) = D · S^{(P)}_{gf} = 0` by (B2).
- So `M k_f = 0` exactly. Dividing by the positive gcd `g` keeps it in the kernel and keeps the sign
  of the `f` entry. `exists_quad_neg_of_ker` therefore applies, with `k` the restriction of `k_f`
  and `A = M` on the placed set (index map `placed`, `I last = x`).

(B4) *Adjugate* (`prepare_matrix` step 2, 431–484; i128: 3108–3147). The input is `A = M[P, P]`,
which is positive definite by (B2). The code runs fraction-free Gauss–Jordan on `[A | I]`.
- Let `A_k` be the leading `(k+1)`-block, `Δ_k = det A_k` (`Δ_{-1} = 1`), and
  `G_k = [[A_k⁻¹, 0], [−A_{21} A_k⁻¹, I]]`. Claim: after step `k`, the mathematical array
  `T_k = Δ_k · G_k · [A | I]` is integral, and the code holds `T_k` on every entry it later reads.
- Integrality: `Δ_k A_k⁻¹ = adj(A_k)`.
- Step: `G_k = E_k G_{k−1}`, with `E_k` the elementary Gauss–Jordan matrix for pivot `(k, k)` of
  `G_{k−1} A`. That pivot is `T_{k−1}[k][k] / Δ_{k−1} = Δ_k / Δ_{k−1} > 0`. Expanding
  `T_k = (Δ_k / Δ_{k−1}) · E_k T_{k−1}`:
  - row `k` is unchanged;
  - row `i ≠ k` becomes `(T_{k−1}[k][k] T_{k−1}[i][·] − T_{k−1}[i][k] T_{k−1}[k][·]) / Δ_{k−1}`.
  This is the code's update with `prev = Δ_{k−1}` and `pivot = T_{k−1}[k][k] = Δ_k`. Exactness
  follows from integrality of `T_k`.
- Lazy entries:
  - Left-half columns `≤ k` are not updated. Their true values are `Δ_k δ_ij`, and they are never
    read again: step `k' > k` reads only columns `k'` and `j > k'`.
  - Right-half columns `r + j` with `j > k` have true value `Δ_k δ_ij`, since `G_k` is the identity
    there. Off the diagonal the code keeps the initial 0. On the diagonal it writes
    `aug[i][r+i] = pivot = Δ_k` for every `i > k` at step `k`, and step `k+1` reads that value as
    `T_k[k+1][r+k+1]`.
  - The code updates right-half columns `r..r+k` only. These are the only right-half columns where
    `T_k` differs from `Δ_k I`.
- At `k = r − 1`: `T = [D I | adj A]`, where `D = Δ_{r−1} = det A`. The code checks `prev == D`
  against the Bareiss `D` of (B1) and aborts otherwise. `adj` is symmetric because `A` is symmetric
  (`adj_symm` in Lean). `check_border` reads only `adj[i][j]` with `j ≥ i` and doubles the
  off-diagonal terms, so `quad = cPᵀ adj cP` exactly.

(B5) *Consequence for the child checks* (`check_border`, 527ff; narrow/wide i128, 3205ff).
- `acc = k_f ⬝ c` for each `f` (the kernel test).
- `dx = D·δ − cPᵀ adj cP`.
- The i128 paths compute the same integers, or return −1 on overflow. The caller then recomputes in
  i256 or GMP. This is a guard and not part of the mathematics. Track B row 21 covers agreement
  between the paths by `proj_match`.
- Rejection map:
  - `acc ≠ 0` → `no_sys_of_ker_t`;
  - `dx < 0` → `no_sys_of_dx_t` (`D > 0` by B1/B2);
  - `dx > 0 ∧ rP + 1 > rmax` → the principal block on `P ∪ {x}` has determinant `dx > 0`
    (`border1_det`) and size `rP + 1 = rmax + 1`, since `rP ≤ rmax` after a successful prepare →
    `no_sys_of_det_t`.
  - The `rP = 0` branch (`M = 0`, kernel `= I_n`): `c ≠ 0` is the kernel test with `k = e_i`;
    `δ < 0` is a negative diagonal (`exists_quad_neg_of_dx` with `r = 0`, `det` of the empty matrix
    `= 1`).

**Status.**
- `R00CVCert` identities PROVED (classical), [propext, Classical.choice, Quot.sound].
- The cited existing theorems are PROVED: `Z2CD08` (choice-free) and `Corank0SqBridge` /
  `MsSExactSquare` (classical).
- These parts are auditable proof only:
  - the Bareiss invariants (current entry = minor ratio; skipped indices have zero rows);
  - that `ker_f` / `ker_P` and `adj128` are the exact kernel vector and adjugate;
  - the step from `v ⬝ᵥ (M *ᵥ v)` to `Z2CD08.quad` (a `sumI` over the index list);
  - the square-sieve tables `kQR*`, which Track B tests by selftest.
- Open: the GMP / i128 dual paths are not shown to agree here. Track B row 21 covers them by
  `proj_match` and the selftests.

## §7. W15 call sites (Track B row 24)

**Statement.** If `QuotientSystem Q S` holds and `P : Fin r → Fin 42` (r = 15 or 14) is a pivot with
`det (M_sS|_{P,P}) ≠ 0`, then:
- all leading minors `D_1, …, D_r` of `M_sS|_{P,P}` in the order of `P` are nonzero; and
- for every prime `p`, `Π_{k=1}^{r−1} (D_k, −D_{k+1})_p · [(D_r, −1)_p if r = 14] = w15c p`, where
  `w15c p = −1` for `p ∈ {2, 7}` and `1` otherwise.

Lean: `HilbertWitt.pivot15_leadingMinors_hasse`, `pivot14_leadingMinors_hasse`
(HilbertReciprocityW15.lean), PROVED (classical). `hilbertSym` is defined by Serre's explicit formula
(BareissTelescoping.lean). Every 15 × 15 principal minor is a square (`msS_minor_isSquare`).

**Which minors the code feeds.** `w15_verdict` (4856–4914) reads `HW.c128[k]` / `HW.cz[k] = D_k`,
`k = 1..r`. The call sites are:
- **(a) Parent gate** (`expand_node_r4` 5670–5681, `expand_from_carried` 5802–5812,
  `w15_parent_ok` 4936–4953): `D_k = pp.minors[k−1]`, `k = 1..rP`.
  - These are the Bareiss pivots of `psd_rank` / `prepare`: `minors[rP] = work[k][k]` when `k` becomes
    the `(rP+1)`-th pivot. By the Bareiss identity, with skipped indices having zero rows, this is
    `det M_sS|_{P_{≤ rP+1}}`, the leading principal minor of the pivot order `P`.
  - The parent block is a principal submatrix of `M_sS` of every completion, so the Lean hypotheses
    hold with this `P`, and a failed verdict kills every child correctly.
- **(b) Child gate** (`check_child_proj_r4` 5523–5531 and 5545–5563; `w15_child_ok` 4955–4968): parent
  minors plus `D_{r+1} = dx > 0`.
  - `border1_det` gives `dx = det M_sS|_{P ∪ {x}}`, so this is the leading-minor chain of the pivot
    `(P, x)`, which is nonsingular since `dx > 0`.
  - The gate fires only for `t = kProjSS`, `rmax = 15`, `r + 1 ∈ {13, 14, 15}`.
- **(c) Pair gate** (`sylv_check_proj` 5949–6035; `w15_pair_ok` 4970–4984):
  - With `num > 0`: the chain `D_1..D_r, dx, d15`. `num > 0` forces `dx > 0` (§6.7), and `d15` is
    `det M_sS|_{P ∪ {x, mx}}`, so this is the leading-minor chain of the pivot `(P, x, mx)`.
  - With `num = 0` and `dx > 0` or `dmx > 0`: `w15_child_ok` with `dx` (or `dmx`), the chain of
    `(P, x)` (or `(P, mx)`).

**Why the verdict is sound.**
- The positivity guard accepts whenever some `D_k ≤ 0`. That only weakens the cut. In a true
  completion every `D_k > 0` (PosQ in the Lean proof).
- **r = 15.**
  - A non-square `D_15` is killed: `msS_minor_isSquare`.
  - `w15_chain2() ≠ −1` is killed, and so is `w15_chain7() ≠ −1`. These are the products at p = 2 and
    p = 7.
  - In full mode, for each odd prime `p ≠ 7` dividing `√D_15`, `w15_chain_odd(p) ≠ 1` is killed.
- **r = 14.** The same with the extra factor `w15_last_m1(p) = (D_14, −1)_p`, matching
  `pivot14_leadingMinors_hasse`.
- **r = 13.** Corank 2 is off in Run 2 (`--no-w15-corank2`, `g_w15_corank2 = false`), so the verdict
  accepts.
- **Hilbert symbols.** `hil2_i128`/`hil2_mpz` compute `(−1)^{ε(u)ε(v) + α ω(v) + β ω(u)}` on
  `a = 2^α u`, `b = 2^β v`. `hil7_*`/`hil_p_mpz` compute
  `(−1)^{αβ ε(p)} (u/p)^β (v/p)^α`. Both are Serre's formula, as Lean `serreSym` / `hilInt` use it.
  - `w15_chain7` and `w15_chain_odd` skip factors where neither argument is divisible by `p`. For odd
    `p` and `α = β = 0`, Serre's formula gives 1.
- **Fewer primes only weaken the cut.** The Lean conclusion is an equality at every prime. The code
  kills iff the equality fails at one of the primes it examines. Examining a subset of the primes
  (2, 7 and the odd primes of `D_r` it factored, possibly incompletely) can only reduce the set of
  killed nodes.
  - At an odd prime `p ∤ D_1 ⋯ D_r`, every factor is 1 and `w15c p = 1`, so those primes carry no
    information anyway.
  - In the Bareiss chain, `p ∤ D_r` does not imply `p ∤ D_k`, so primes of intermediate minors are
    not all examined. That is again a subset.

**Status.** Mathematics PROVED (classical). The call-site identification of the minors (Bareiss
identity, `border1_det`, Sylvester) and the Serre-formula reading of the C++ Hilbert symbol:
auditable proof. Factorisation completeness is not needed for soundness.

## §8. Mate Sylvester filter (row 25) and carry-mate path (row 16)

**Claim.** Let `st` be a node, `x` the next orbit and `mx = x ^ 1` its mate, and let `(Q, S)` be a
completion of `st` (a `Good` target extending the placed block). Then the true row of `x`, the true
row of `mx` and the true entry `(Q, S)(x, mx)` pass `filter_mate_sylvester_r4` together, so the true
`x`-row is kept. With `out_carry`, the true `mx`-row extended by `(Q, S)(x, mx)` is in its carry list.

**Proof (auditable).** `filter_mate_sylvester_r4`, 5863–6200.
1. `accepted_x` contains the true x-row: the soundness of `expand_node_r4` (items 3–7, Track B rows
   1–5, 6–12, 17–24).
2. `cand_mx` contains the true mx-row: the same expansion on the same `st`, with possibly fewer filters
   (`MODE_I` when `g_mate_sylv_mode == 1`; `n_proj = 2` if lazy). Fewer filters only enlarge the set.
   If `cand_mx` is empty, no completion exists, so clearing `accepted_x` is sound.
3. The true entry is in the table `(q_xm, s_xm) ∈ {(0,0), (1,1), (1,−1)}`. Here
   `Q(x, mx) ≤ 1` (mates, `two_unique`; Track B row 1), and `S ≠ 0 ⟺ Q = 1`. At `tier ≥ 2`, only
   `(0, 0)` is listed, and `Q(x, mx) = 0` there (`hier_consequences_of_min`, Track B row 5).
4. The local pair checks are necessary conditions from Track B rules 1–4, evaluated on the node with
   both `x` and `mx` placed:
   - `qx = qm = 2` at one `w` rejects: `w` would have two Q = 2 entries (`two_unique`).
   - `dot_q > 2` rejects, and so does `dq = 2 − q_xm − dot_q` failing `dq ≥ |rs|` with
     `dq ≡ |rs| (mod 2)`, where `rs = −s_xm − dot_s`. These are (U)/(S) at `(x, mx)` with `Mq = 2` and
     `G = 0` for mates. Every unplaced `w` contributes `Q x w Q w mx ≥ |S x w S w mx|` with equal parity
     (`pair_bounds_US`, Track B row 3).
   - `rowsum + 1`, `esum + 1 ≤ 2`, and `|ssum + g·s_xm| ≤ 2 − (esum + 1)` when `q_xm = 1`: row sum 12,
     (Ue) and L3 (partial (So)) with the pair entry included (rules 2, 4).
   - `unpl = 0` forces `esum = 2` and `ssum = 0`: the completed-line equations (rule 2).
     `rem_unpl_all = 0` forces the row total (rule 1).
   - The per-placed-`w` loop (6071–6089) is the w-line block of `laws_ok` L3 + L4 (2209–2224) with
     `q` replaced by `qsum = q_x(w) + q_mx(w)`. `x` and `mx` lie on the same two lines, so
     `unpl = PER − ecount − 2`. That is `l3_w` / `l4_w` (Track B row 4) on the node with both placed.
     The skip `qsum = 0 ∧ unpl0, unpl1 ≥ 4` only omits checks.
5. Sylvester checks: §6.7 and §7(c).
6. `check_rsrq_row` applies projectors 2 and 3 (`check_child_proj_r4`, §6) to the x-row and the mx-row
   on `st`.
7. The x-row is kept iff some `(mx-row, k)` passes 4–6. The true triple passes, so the true x-row is
   kept.
   - Without `out_carry` the loop stops at the first match; only the existence matters.
   - With `out_carry`, every passing `(rm, k)` is appended as `ext = rm` with `ext.q[n] = q_xm` and
     `ext.s[n] = s_xm`, the true one included.
   - `sort_rows` and the permutation `idx` reorder `kept` and `carry` together, so the pairing is kept.

**Carry-mate path** (`expand_from_carried`, 5791–5861; used by `dfs_fixed_r4` after `x` is placed,
when the next orbit is `mx`).
- The candidate rows of `mx` are the carry list of the chosen `x`-row.
- By the claim, the true `mx`-row extended by the true `(Q, S)(x, mx)` is in that list. The list
  covers every completion that extends `st` with this `x`-row, because the filter was evaluated on the
  same `st` with only `x` added.
- The function re-applies these necessary conditions on the new node:
  - parent W15 gate;
  - partial (U)/(S) lower-bound/parity checks for pairs touching `x`;
  - R13 border, Hensel border, the four projectors, and `laws_ok`.
- Each is a necessary condition (items 1–7), so no completion is lost.
- What it omits (Track B row 16: not all of rule 3 for every placed pair) only enlarges the kept set.
  It changes node counts, not completeness.

**Status.** Auditable proof. Its ingredients are Lean theorems:
- PROVED (choice-free): `Z2R00CombCuts`, `Z2KNonEmptyReduction.pair_bounds_US`,
  `Z2D1Reduction.hier_consequences_of_min`.
- PROVED (classical): `sylvester_border2_submatrix`, `msS_minor_isSquare`, `corank0_sq_*`,
  `pivot1{4,5}_leadingMinors_hasse`.

The composition itself is not a Lean theorem. The reading of the mate-pair `(U)/(S)` constants
(`Mq(x, mx) = 2`, `G(x, mx) = 0`) is from the geometry tables and is not re-derived here.

## §9. hcov and hch (Track B row 26)

**hcov.** Lean `Matrix99.R00CVReduce` (Conway/R00CVReduce.lean), PROVED (choice-free).
- `dedupKeep` models `seen.insert(best).second`; `bestOf` models the `best` loop; `reduceBy` adds the
  early return.
- `codeKey σ I x q s` models the 84-entry key: position `σ.sig w` receives `q w`, and `42 + σ.sig w`
  receives `η x · η w · s w`, for placed `w`. Every other position is 0.
- `reduceBy_cover`: every child has a kept child and `g1, g2 ∈ Ms` with equal keys.
  - The kept child is the first child with the same best key.
  - The best key is the key of some list element; minimality is never used.
- `keyEq_of_codeKey`: equal code keys of elements mapping `I` onto itself give `KeyEq`.
- `hcov_of_reduceBy`: the `hcov` of `Z2R00CombCuts.reduce_cover` holds with `Ch q s` = "agrees on I
  with a child" and `Kept` = "is a kept child", provided every element of `Ms` satisfies `M` and
  preserves `I`, and `Ms ≠ []`. `presI_of_inStab` obtains preservation from the `hM` hypothesis.

**Code correspondence (auditable proof).**
- `reduce_by` (2634–2662) matches the model line by line: `placed[0..n)` is `I`, `ch.q[i]`, `ch.s[i]`
  are the row on `I`, and `g.o` is `σ.sig`. `make_group_elem` = `Z2R00CombCuts.mkSym`, checked by
  inspection in the earlier phase; the values fit `int8_t`.
- `dfs_d1_r4` (6326–6440):
  - At depth 0, `I = L0` (orbits < 12) and `M0 = {ge ∈ build_stab_r0 : ge.o[x] = x}`.
    `build_stab_r0` (2593–2632) enumerates `π` with `π 0 = 0` and the 128 flips, and keeps the
    elements passing the fast block test. `stab_filter_agree` shows that test equals `InStab` on
    line 0, so `hM` of `d0_reduce` holds.
  - At depth 1, `I = ins L0 x0` and `M1 = {ge ∈ stab0 : fixes x0, x1, H1}`. That is the `hM` of
    `d1_reduce`.
  - The identity (`π = id`, no flips) is in `M0` and in `M1`, so `Ms ≠ []`. When `|M| ≤ 1` the code
    returns all children, which covers trivially.
- The choice of `x0` among `cand_x` (largest stabiliser, smallest reduced set) does not matter.
  `d0_reduce` holds for every `x0` with `L0 x0 = false`.
- An empty reduced set means no child, so no completion (by `hch`). Breaking there is sound.

**hch (auditable reduction, partly open).** `hch` says: every `Good` completion `(Q, S)` gives a row
`(Q x, S x)` that agrees on `I` with a child produced by the composite generator. The generator is
`enumerate_rows_r4`, then the filters of `expand_node_r4`, plus at depth 1 the mate filter. So `hch`
follows from:
- **(E)** completeness of `enumerate_rows_r4` (5020–5440): every row satisfying the domain conditions
  is enumerated; and
- **(F)** soundness of each filter on the true row.

(F) is items 1–8 together with Track B rows 1–12, 17–25.

**(E): completeness of `enumerate_rows_r4` (C2, written proof).** Source:
`engine2_d1_v5b.cpp` (sha256 `82d28914…1f49`), 5020–5441, with `build_f7` (1786–1880).

*Claim (E).* Let `(Q, S)` be `Good` and extend the current state: `Q, S` agree with
`st.Q, st.S` on `I × I`, where `I = placed[0..n)`. Let `x ∉ I`. Then
`row = (Q(x, placed_i), S(x, placed_i))_{i<n}` is in the output of
`enumerate_rows_r4(st, x, parity = true, use_l3 = true, f7 = build_f7(st, x, true), hier, nullptr, nullptr)`.
This is the call in `expand_node_r4` for Run 2:
- mode D1 ≥ III, so `use_l3` holds;
- `inline-zker` is off (4011), so `ppQ = ppS = nullptr`;
- `g_use_r11_rref = true` (126).

*Structure of the proof.*
- Domain. The enumerator walks a product of per-position domains in the order `gord`. Every value
  of the true row lies in `{0,1,2} × {−1,0,1}` with `Q = 1 ↔ S ≠ 0` (`QuotientSystem`). These are
  the four options `(0,0), (1,1), (1,−1), (2,0)` of 5072–5074.
- Pruning. An option or branch is dropped only by one of the tests below. The true row passes each
  of them, so every prefix of the true row survives, and `rec(n)` pushes it (5299–5302).
- No truncation can drop it:
  - `ndom ≤ 4 < 8` (5085);
  - each position lies on two lines, so `close_n ≤ 2 < 8` (5248);
  - `n ≤ 41 < 64` arrays;
  - `MAX_KEQ` is used only with `inline-zker`.
- `gord` (5094–5100) is a permutation of positions. It changes only the order, and the output is
  indexed by `pi`, the original position (5300).

Notation for the justifications:
- `cap_e(o) = 4 − 2E[e][o]`.
- (Ue) for row `o`, line `e`: `Σ_{u} E[e][u] Q(o,u) = cap_e(o)`.
- (So): `Σ_u g[e][u] S(o,u) = 0`.
- `lines[x] = {e : E[e][x] = 1}`. Each line holds 12 orbits (`PER = 12`).
- `esum[w][e]`, `ssum[w][e]`, `rows[w]`, `has2[w]`, `ecount[e]`: the sums over placed orbits that
  `State::apply_pos` maintains.

| Lines | Branch (what is dropped) | Necessary condition on a `Good` completion |
|-------|--------------------------|---------------------------------------------|
| 5030 | `n == 0` pushes the empty row | (nothing dropped) |
| 5035–5038 | `line_complete[e]` for `e ∈ lines[x]`: `ecount[e] + 1 == PER` | definition: after `x` every orbit of `e` is placed |
| 5042–5043 | `ub = 1` if `x/2 == w/2` (mate) or `has2[w]` | `KEmptyQ`: mate ⇒ `Q ≤ 1`; `two_unique`: at most one `Q = 2` per row |
| 5044–5047 | hier, `x ≥ 12`: tier ≥ 1 and `Mq(x,w) = 1` ⇒ `ub ≤ 1`; tier ≥ 2 and `w = x^1` ⇒ `ub = 0` | `Good`: line 0 has minimal tier. `hier_consequences_of_min`: tier ≥ 1 ⇒ no star (no `Q = 2` between non-mates on a common line, i.e. `Mq = 1`); tier ≥ 2 ⇒ no `Q(o, mate o) = 1` (mate `Q ≤ 1` by `KEmptyQ`, so `Q = 0`). `hier` is computed on the root, where line 0 is complete and `Q` on it is final. The restriction to `x ≥ 12` only drops checks. |
| 5048 | `ub ≤ ROWTOT − rows[w]` | row sum of `Q` is 12 |
| 5051–5054 | `ub ≤ rem = cap_e(w) − esum[w][e]` for `e ∈ lines[x]` | (Ue) for row `w`, line `e`: `x` lies on `e` and the other terms are ≥ 0 |
| 5055–5058, 5061–5063 | `line_complete[e]` ⇒ `q = rem`; two complete lines with different `rem` ⇒ no option | (Ue) for row `w` on a complete line is an equation in `Q(w,x)` alone |
| 5060 | `ub < 0` ⇒ no option | as the bounds above |
| 5067 | `q < 0 ∨ q > ub ∨ q > 2` | the bounds above; `Q ≤ 2` |
| 5069 | `q = 2 ∧ (has2[w] ∨ same)` | `two_unique`, `KEmptyQ` (row `w`) |
| 5070 | `4 − Mq(x,w) − q < 0` | (U) off the diagonal: `Σ_u Q Q + Q(x,w) + Mq(x,w) = 4`, `Σ Q Q ≥ 0` |
| 5071–5074 | `s = 0` iff `q ≠ 1`, else `s = ±1` | `S ∈ {−1,0,1}`, `Q = 1 ↔ S ≠ 0` |
| 5077–5084 | complete line: `ssum[w][e] + g[e][x] s ≠ 0`; otherwise (`use_l3`): `|nss| > cap_e(w) − esum[w][e] − q` | (So) for row `w`. For an incomplete line, the unplaced terms satisfy `|g S| ≤ E·Q` (since `|S| ≤ Q`), so `|nss| = |Σ_rest g S| ≤ Σ_rest E Q = cap − esum − q` by (Ue) (`l3_partialSo`) |
| 5092–5093 | some `ndom[i] = 0` ⇒ no rows | the true value of position `i` passed every test above |
| 5102–5172 | `add_proj_keqs` (exact ℤ kernel equations of `ParentProj` sQ/sS) | **not executed in Run 2** (`g_inline_zker = false`). For completeness: with `k` an exact kernel vector of the parent `M_t` on `I`, `k·c = 0` is necessary (`no_sys_of_ker_t`, §6 B3/B5); `c = Cbase + coeff·(row)` gives `coeff·k·row = −k·Cbase`, so `d ∣ num` and `rhs ∈ [suf_min, suf_max]` are necessary |
| 5181–5184 | pins active iff `nfree ≥ 1` and (`rank_7 ∈ {12, 13}` or (`r11_rref`, `rank_7 = 11`, `det7 ≠ 0`, `qr7(det7)`)) | case selection only |
| 5185–5229 | ℱ₇ pins `kerN[e]·s ≡ 2·kerN[e]·Cx (mod 7)`, reduced right to left; inconsistent ⇒ no rows (5212) | see *ℱ₇ pins* below |
| 5231–5248 | `complete_x[e]` (`ecount[e] = PER − E[e][x]`); close at `last_on[e]`; `last_on[e] < 0 ∧ cap ≠ 0` ⇒ no rows | (Ue) and (So) for row `x` on a line all of whose other orbits are placed: `Σ_{w∈e} Q(x,w) = cap_e(x)` and `Σ g S = 0` |
| 5310–5319 | equation at `pos`: `need7 ∈ {2..5}` ⇒ return; else `s` pinned to `need7` (6 ↦ −1) | the pin equation has coefficient 1 on `s_{gord[pos]}` and involves only earlier positions (below); `s ∈ {−1,0,1}` ↦ `{6,0,1}` mod 7 |
| 5340 | `has_req_s ∧ s ≠ req_s` | the pin |
| 5341 | `q = 2 ∧ two` | `two_unique` (row `x`) |
| 5342 | `tot + q > 12` | row sum of row `x` |
| 5345–5355 | kernel interval test | inactive (`n_keq = 0`) |
| 5357–5365 | row-`x` partial (Ue) `nes ≤ cap`; (`use_l3`) `|nss| ≤ cap − nes` | (Ue)/(So) for row `x`, as in 5077–5084 |
| 5366–5378 | `viol(Bx, Ax)` on pair `(x, w)` and on pairs `(x, u)` for placed neighbours `u` of `w` | `pair_bounds_US`. `Bx[i]` starts at `4 − Mq(x,w)`, `Ax[i]` at `−G(x,w)`, and each assigned term is subtracted. So `Bx` and `Ax` are the remaining (U), (S) sums over unassigned `u`. Each term has `Q Q ≥ |S S|` and `Q Q ≡ S S (mod 2)`, so `B ≥ |A|` and `B ≡ A (mod 2)` |
| 5379–5387 | pairs `(w, w2)` with `w2` an earlier position with `q ≠ 0`: `dQ[w][w2] − q q'` vs `rS[w][w2] − s s'` | the same bound for the (U)/(S) remainder of the placed pair `(w, w2)` after the term `u = x` (`dQ`, `rS` are the remainders over unplaced `u`). Pairs with `q = 0` or `q' = 0` are unchanged and need no recheck |
| 5394–5397 | close: `esx[e] ≠ cap ∨ ssx[e] ≠ 0` | (Ue)/(So) for row `x` on a complete line (from 5231–5248) |
| 5298–5302 | leaf: push | no test at `pos = n` (no final check only means fewer checks) |

The initial `Bx = 4 − Mq`, `Ax = −G` passes the test, because `|G| ≤ Mq ≤ 2` and `G ≡ Mq (mod 2)`.
So nothing is lost before the first assignment.

*ℱ₇ pins (5174–5229, 5308–5319, `build_f7` 1786–1838).*
- Inputs:
  - `f7->A` = `M_sS` on `I` mod 7: entries `C(sS, a, b) + coeff · S(a, b)`, `coeff = −4 ≡ 3`.
  - `rank`, `piv` from `ge_mod7`, the RREF `R`.
  - `kerN[fi]` has a 1 at the free column `fc` and `−R[a][fc]` at `piv[a]`. This is the standard
    RREF kernel basis, so `A · kerN[fi] ≡ 0`, and `kerN` spans `ker_{𝔽₇}(A)`.
  - `Cx[j] = C(sS, x, placed_j) mod 7`.
- The true child column is `c = Cx + 3 s` (mod 7), where `s` is the true row's `S(x, ·)`.
- Necessity. If `rank ∈ {12, 13}`, `kernel_reject` (R00CVSchurBridge, PROVED classical; §3) makes
  `k·c ≡ 0` necessary for every `k ∈ ker_𝔽₇(A)`. Otherwise the child has `rank_7 ≥ rank + 2 ≥ 14`,
  which R13 forbids. If `rank = 11` with square `det7 ≠ 0`, `r11_border_reject` (§3) gives the same
  condition.
  - `k·(Cx + 3s) ≡ 0` is equivalent to `k·s ≡ −3⁻¹ k·Cx = −5 k·Cx ≡ 2 k·Cx`. This is `E[e][n]`
    (5190).
  - Each equation is a linear condition on `s`. Any basis of the kernel gives the same solution set.
- Elimination.
  - Columns are positions in `gord` order. A pivot row at `pos` is scaled by `kInv7` and subtracted
    from every other row. These are invertible row operations, so the solution set is unchanged.
  - The loops touch only columns `≤ pos`. By induction, every row at index `≥ nrows` is already 0
    in each column `> pos`: earlier pivot columns are eliminated from all rows, and a non-pivot
    column `> pos` was 0 in all rows `≥ nrows` when it was scanned, and those rows are combined only
    with each other. So skipping columns `> pos` is exact.
  - A zero row with nonzero right-hand side is inconsistent, so returning no rows is correct
    (5212).
  - Every remaining equation has the form `s_{gord[pos]} + Σ_{j<pos} coef_j s_{gord[j]} ≡ rhs`.
    `rec` evaluates it when the earlier positions hold the true values, so the pin equals the true
    `s mod 7`.
- `rank > 16` gives `nfree = 0` (1813), so there are no pins. That only weakens pruning.

*Calls after the enumerator.* `expand_node_r4` (5658–5779) applies further filters to the
enumerated rows. Those are (F). `lazy-rsrq` (6296: `first_nproj = 2`, rS/rQ moved to the mate
filter) only postpones or omits checks, so it can only enlarge the output.

*Status.* Auditable written proof; not PROVED. Each "necessary condition" cites a Lean theorem
where one exists (`two_unique`, `pair_bounds_US`, `hier_consequences_of_min`, `l3_partialSo`,
`kernel_reject`, `r11_border_reject`, `no_sys_of_ker_t`). (Ue), (So), (U), row sums and `KEmptyQ`
are fields of `QuotientSystem` / `Good`. The code ↔ formula reading is by inspection.

__E_DIFF__

**Status.** hcov model PROVED (choice-free); axiom sets in REPORT.md. Code ↔ model and the `hM`
inputs: auditable proof. hch: reduction to (E) + (F) is an auditable proof; (E) is open.
