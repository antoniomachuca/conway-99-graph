# Note 70: the isolated-line law (IL), state on 2026-11-14

**IL** says that every line through the anchor a has K-degree ≥ 1. Together with `noInvolution_of_noIsoK` and the 10 VERIFIED CNFs, it would remove r00–r07.

On 2026-11-14 six independent attempts at IL failed. **IL stays PENDING. No K-type was removed.** This note records what each attempt showed, so that none of them is repeated.

## 1. The common wall

None of the methods below re-derives the parity gate **kdeg6**, which is Theorem P (`Z2NoTwinEdge.noTwinEdge`) encoded at one line. The proof of Theorem P is quadratic in S: it sums Σ_w S(o,w)S(w,o') over blocks (`sB_oneG`, `sB_zero_K2`, `par_data`). In a CNF each product becomes an independent Tseitin variable. CDCL does not find the cancellation, and neither does Gauss–Jordan elimination over GF(2).

## 2. Attempts

| Attempt | Directory (scratch/) | Result |
|---|---|---|
| Lead 1: even one-line and vertex row systems | il_20261113 | The vertex-level Gate 0 fails. 31 even isolated models exist. `row_type_parity` is PROVED (choice-free). |
| Signed one-line quotient | il_signed_20261114 | Gate 0 fails at levels 1 and 2: 8 runs, all `s UNKNOWN` at 1800 s. The signed system is the vertex row system written in the bits x ± y (hand derivation, EXPLORED). All 32 even models have no GF(2) sign lift. `mate_law` is PROVED (choice-free). |
| Lift-obstruction laws | il_lift_20261114 | `nbr_law` and `triple_law` are PROVED (choice-free). With even + parity + LM + LN, (2,2,2) and (4,2) are still SAT at level 1. The GF(2) shadow is `s UNKNOWN` at 7200 s, and (6) is undecided. The 31 non-lifts are PROVED at CNF scope. |
| Lead 2 (external model) | il_lead2_20261114 | Lean classification of 2-blocks: 0A or 1, since 0B is excluded via `Z2Mirror.cp_agree`. Uncommitted. kdeg6 is `s UNKNOWN`. Every 0A, 1 and (6) target is UNKNOWN, but these ran only 15–30 s and say nothing. |
| CryptoMiniSat 5.16 with Gauss–Jordan and XLRUP | cms_kdeg6_gate0_20261114 | Controls pass. kdeg6 is `s INDETERMINATE` in all 12 runs, with up to 1182 XORs injected and 0 units learnt by Gauss–Jordan. The runs were short (60–90 s), but the diagnosis is structural (§1). |
| Grid parity law GPL (brainstorm, route R2) | hz2_brainstorm_20261114, gpl_research_20261114 | GPL (g(v) odd) holds at all 981 control vertices, which come from only 5 graphs. Route R2 does not work. The S-4-cycle lemma and L-b are not local: their local configurations embed in infinite λ = 1, μ = 2 graphs. Even with (a)+(b)+(c) one gets only \|K\| ≡ 1 + n₁(a). GPL stays PENDING, with no route. |

## 3. Modules committed with this note (all PROVED (choice-free), axioms [propext, Quot.sound])

- `Conway/Z2RowTypeParity.lean`: `ILRowParity.row_type_parity`
- `Conway/Z2MateLaw.lean`: `ILMateLaw.mate_law`, `mate_law_residual`
- `Conway/Z2NeighbourLaw.lean`: `ILNeighbourLaw.nbr_law`, `nbr_law_residual`, `triple_law`

These are correct laws about the quotient. None of them excludes an isolated-line pattern.

## 4. What is not to be repeated

- IL target CNFs in any of the current encodings, with Kissat, CaDiCaL or CMS, unless a new encoding first passes kdeg6.
- Full signed K = ∅ searches by CDCL. The signed system is the same as the vertex row system.
- Local closure arguments for GPL, the S-4-cycle lemma or L-b.

## 5. Open directions

A proof has to be global and has to use k = 14, as Theorem P does through `sB_oneG`. The candidates are:

- the block-sum method of Theorem P applied to K-degree 0 at a line;
- the F-law of note 64;
- the parity of n₁(a) for GPL.
