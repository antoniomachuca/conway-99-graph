# Reproduction Report: `#print axioms` for Conway/Z2OrientParity.lean

## 1. Execution Commands and Exit Codes

### Run 1: Test file (`Conway/TestZ2OrientParity.lean`)

```bash
CONWAY_LONG_RSS_GIB=4 CONWAY_LONG_SECONDS=1800 python3 -I -B \
  scratch/lead_bounded_long_20261011.py scratch/a3_orient/H_ax_test \
  lake env lean Conway/TestZ2OrientParity.lean \
  > scripts/z2_orient_parity/logs/H_axioms_test.out 2>&1; echo "rc=$?"
```

- Exit code: 0

- Wrapper JSON: returncode=0, peak_rss_bytes=69520000, elapsed_seconds=4.066788750002161

### Run 2: Module file (`Conway/Z2OrientParity.lean`)

```bash
CONWAY_LONG_RSS_GIB=4 CONWAY_LONG_SECONDS=1800 python3 -I -B \
  scratch/lead_bounded_long_20261011.py scratch/a3_orient/H_ax_mod \
  lake env lean Conway/Z2OrientParity.lean \
  > scripts/z2_orient_parity/logs/H_axioms_mod.out 2>&1; echo "rc=$?"
```

- Exit code: 0

- Wrapper JSON: returncode=0, peak_rss_bytes=1146755392, elapsed_seconds=6.109674667008221

## 2. Commit and File Hashes

```
Git commit: 3ba9f918863b4e76dcf48474299302c47712452b
720491c756ed66a64532d2355e85b4ad62d39f89456879852ec036d11eaeb618  Conway/Z2OrientParity.lean
587f571a48d452ef328a6879eda711d730159c5f18008547306cf4430fb66179  Conway/TestZ2OrientParity.lean
```

## 3. Tallies

### Test Output (`H_axioms_test.out`)

- Number of axiom lines: 82

- Axiom bracket Counter: {'[Quot.sound]': 1, '[propext, Quot.sound]': 70, '[propext]': 4, 'none': 7}

- Substring check (sorryAx, Classical.choice, error, warning, axiom ): none

### Module Output (`H_axioms_mod.out`)

- Number of axiom lines: 71

- Axiom bracket Counter: {'[Quot.sound]': 1, '[propext, Quot.sound]': 59, '[propext]': 4, 'none': 7}

- Substring check (sorryAx, Classical.choice, error, warning, axiom ): none

## 4. Full Verbatim Output: `H_axioms_test.out`

```
'Matrix99.TestZ2OrientParity.stmt_no_cross'' depends on axioms: [propext, Quot.sound]
'Matrix99.TestZ2OrientParity.stmt_orient_closed_on' depends on axioms: [propext, Quot.sound]
'Matrix99.TestZ2OrientParity.stmt_g3_out' depends on axioms: [propext, Quot.sound]
'Matrix99.TestZ2OrientParity.stmt_g3_in' depends on axioms: [propext, Quot.sound]
'Matrix99.TestZ2OrientParity.stmt_p1' depends on axioms: [propext, Quot.sound]
'Matrix99.TestZ2OrientParity.stmt_p0_k0' depends on axioms: [propext, Quot.sound]
'Matrix99.TestZ2OrientParity.stmt_p0_src_sink' depends on axioms: [propext, Quot.sound]
'Matrix99.TestZ2OrientParity.stmt_lawO' depends on axioms: [propext, Quot.sound]
'Matrix99.TestZ2OrientParity.stmt_vtx_law' depends on axioms: [propext, Quot.sound]
'Matrix99.TestZ2OrientParity.stmt_noEvenHandshake' depends on axioms: [propext, Quot.sound]
'Matrix99.TestZ2OrientParity.stmt_noInvolution_iff_vtx' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.card_zero' depends on axioms: [propext]
'Matrix99.Z2OrientParity.card_or1' depends on axioms: [propext]
'Matrix99.Z2OrientParity.card_five' depends on axioms: [propext]
'Matrix99.Z2OrientParity.card_two' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.card_three' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.card_single' does not depend on any axioms
'Matrix99.Z2OrientParity.card_all' does not depend on any axioms
'Matrix99.Z2OrientParity.card_none' does not depend on any axioms
'Matrix99.Z2OrientParity.fib2' depends on axioms: [propext]
'Matrix99.Z2OrientParity.cardT_congr' depends on axioms: [Quot.sound]
'Matrix99.Z2OrientParity.blockClosed_and' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.allT_closed' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.oT_self' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.oT_true' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.oT_of' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.iT_self' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.iT_true' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.iT_false' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.kS_self' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.kS_true' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.kS_of' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.kS_false' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.zS_self' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.zS_not_out' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.zS_cov' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cov_of_Q' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.K2_of_tA' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.zS_empty' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cov_of_zS' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.le5_cases' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.le4_cases' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.le2_cases' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cz' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cor1' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cfive' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.ctwo' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cthree' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cone' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cle6' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.no_cross'' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.orient_closed_on' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.g3_out' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.g3_in' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p1_out' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p1_in' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cl_one' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cl_three' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cl_five' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cl_add' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.drop_closed' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.drop_eq' does not depend on any axioms
'Matrix99.Z2OrientParity.drop_self' does not depend on any axioms
'Matrix99.Z2OrientParity.add_eq' does not depend on any axioms
'Matrix99.Z2OrientParity.add_self' does not depend on any axioms
'Matrix99.Z2OrientParity.kappa_cases' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.orient_k0' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.orient_k1' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.orient_k2' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p0_k0' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p0_k1' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p0_k2' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p0_src_sink' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p0_bip' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.lawO' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.vtx_law' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.kS_tb' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.dcount' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.sum_kdeg' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.handshake' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.noEvenHandshake' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.noInvolution_iff_vtx' depends on axioms: [propext, Quot.sound]

{
  "classification": "EXPLORED",
  "command": [
    "lake",
    "env",
    "lean",
    "Conway/TestZ2OrientParity.lean"
  ],
  "started_at": "2026-10-29T06:11:52.538017+00:00",
  "max_seconds": 1800,
  "max_rss_bytes": 4294967296,
  "peak_rss_bytes": 69520000,
  "stop_reason": null,
  "state": "finished",
  "pid": 58060,
  "returncode": 0,
  "elapsed_seconds": 4.066788750002161,
  "finished_at": "2026-10-29T06:11:56.604768+00:00"
}
```

## 5. Full Verbatim Output: `H_axioms_mod.out`

```
'Matrix99.Z2OrientParity.card_zero' depends on axioms: [propext]
'Matrix99.Z2OrientParity.card_or1' depends on axioms: [propext]
'Matrix99.Z2OrientParity.card_five' depends on axioms: [propext]
'Matrix99.Z2OrientParity.card_two' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.card_three' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.card_single' does not depend on any axioms
'Matrix99.Z2OrientParity.card_all' does not depend on any axioms
'Matrix99.Z2OrientParity.card_none' does not depend on any axioms
'Matrix99.Z2OrientParity.fib2' depends on axioms: [propext]
'Matrix99.Z2OrientParity.cardT_congr' depends on axioms: [Quot.sound]
'Matrix99.Z2OrientParity.blockClosed_and' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.allT_closed' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.oT_self' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.oT_true' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.oT_of' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.iT_self' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.iT_true' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.iT_false' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.kS_self' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.kS_true' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.kS_of' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.kS_false' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.zS_self' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.zS_not_out' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.zS_cov' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cov_of_Q' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.K2_of_tA' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.zS_empty' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cov_of_zS' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cz' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cor1' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cfive' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.ctwo' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cthree' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cone' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cle6' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.le5_cases' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.le4_cases' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.le2_cases' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.no_cross'' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.orient_closed_on' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.g3_out' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.g3_in' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p1_out' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p1_in' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cl_one' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cl_three' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cl_five' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.cl_add' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.drop_closed' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.drop_eq' does not depend on any axioms
'Matrix99.Z2OrientParity.drop_self' does not depend on any axioms
'Matrix99.Z2OrientParity.add_eq' does not depend on any axioms
'Matrix99.Z2OrientParity.add_self' does not depend on any axioms
'Matrix99.Z2OrientParity.kappa_cases' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.orient_k0' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.orient_k1' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.orient_k2' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p0_k0' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p0_k1' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p0_k2' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p0_src_sink' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.p0_bip' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.lawO' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.vtx_law' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.kS_tb' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.dcount' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.sum_kdeg' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.handshake' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.noEvenHandshake' depends on axioms: [propext, Quot.sound]
'Matrix99.Z2OrientParity.noInvolution_iff_vtx' depends on axioms: [propext, Quot.sound]

{
  "classification": "EXPLORED",
  "command": [
    "lake",
    "env",
    "lean",
    "Conway/Z2OrientParity.lean"
  ],
  "started_at": "2026-10-29T06:11:56.682049+00:00",
  "max_seconds": 1800,
  "max_rss_bytes": 4294967296,
  "peak_rss_bytes": 1146755392,
  "stop_reason": null,
  "state": "finished",
  "pid": 58101,
  "returncode": 0,
  "elapsed_seconds": 6.109674667008221,
  "finished_at": "2026-10-29T06:12:02.791613+00:00"
}
```
