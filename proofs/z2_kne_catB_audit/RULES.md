# K≠∅ rule inventory (2026-11-22, Claude)

Scope: catalog B generator (indep_cat_B/step3_enum_catB.cpp) and Engines A/B (22×22 arrays, U22).
"Lean" = choice-free unless noted; all modules compile with `lake env lean`, no sorry.

| Rule (code) | Lean source | Status |
|---|---|---|
| WLOG K-edge on lines (0,1), orbits o0,o1 | Glue `WLOG_K_edge_to_01` | PROVED |
| 9 (A,η) cases cover every K≠∅ residual | Glue `exists_canonical_case9` (cases = catB cases9.json) | PROVED |
| case input file = cases9.json = Lean `cases9Data`/`canA9`; geometry = Lean E,g,Mq,G | python byte compare (cases9_input.txt fully consumed); Stab `stabData_eq` | checked |
| Stab(A,η) min-key cut (generator stores min over listed actions) | Stab `stab_ok_c0..8` (46 actions realised by piOf p f f0 f0, kernel) + `stab_transform` (image is a FlipConway residual in the same case, block = Q(perm i,perm j), εᵢεⱼS(perm i,perm j)) | PROVED |
| deg_A = 3 (Q row sum on A) | `row_sum_A_Q` | PROVED |
| B row sum rem_q = 3 | Rules `row_sum_B_Q` | PROVED (new) |
| Q=2 inside B ⇒ Mq ≤ 1 | Rules `Q_two_B_Mq` | PROVED (new) |
| one Q=2 per row | `Z2Quotient.Q_two_unique` (X-level; glue is X-level) | PROVED |
| max_q_edge, (U) bound, (S) bound + parity | `pair_bounds_US`, `diag_counts_US`, `QS_pointwise` | PROVED |
| η rule on A: Σ_{v∈A} η_v S(u,v) = −η_u (from (S), G(o0,u)=0) | `row_sum_A_S` | PROVED |
| line rows / point bound | `line_rows_and_pt_bound` | PROVED |
| CD08 PSD (12×12 generator, ≤22×22 engines) | Z2CD08 `psd_contra`/`quad_nonneg`; matrices built with the same αsS, αrS, αsQ, αrQ | PROVED (math); code test = gap 5 |
| CD08 rank ≤ r_max = {15,15,20,20} | `tr_sS`=28·15, `tr_sQ`=14·15, `tr_rS`=21·20, `tr_rQ`=105·20, `rank_contra` | PROVED (math); code test = gap 5 |
| b1 gauge S(o1,B_ord[0]) = +1 | `b1_gauge_U22`, `b1_gauge_U22_complete` | PROVED at U22 level; code review: only (o1,B) row flipped |
| Stage 2 second-line / B(4) ordering | code review: permutes branches only | not in Lean |

Still open for COMPUTATIONALLY VERIFIED:
- Criterion 2: Engine A and Engine B Stage 2 share the rule design (not the code). Generator
  enumeration completeness (step3 DFS emits every block satisfying the rules) is code-reviewed only.
- Gap 5: exactness of the Bareiss PSD/rank routines is code review + Gate 0 controls only.
- Criterion 4: no positive control at target; rules above are covered by Lean instead.
- Criterion 5: generators archived in provenance_20261122 (done 14:10); final run manifests pending.
- Runs: catB Engine B Stage 2 running (3400/19216 at 13:51); Engine A on catB queued (PID 297417).
