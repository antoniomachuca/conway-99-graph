import Conway.Z3FpfT6NRow

/-!
# DIMACS exporter for the N-row unit t = 6 CNFs

Writes `T6N_n{n}_b{b}.cnf` for the cases `(n, b)` of `CnfT6S.casesT6S` other than
`(2, 0)` and `(0, 0)`. `(2, 0)` is `T6P.no_case_2_0`. `(0, 0)` has an empty
`offUnits` block, so `cnfT6N 0 0` is `cnfT6C 0 0`. The other ten formulas are
`cnfT6C n b` plus the negative units of `CnfT6N.offUnits`.
-/

open Matrix99.Z3FpfGroupRing.CnfT6S Matrix99.Z3FpfGroupRing.CnfT6N ConwayCNF

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  for (n, b) in casesT6S do
    if (n, b) != (2, 0) && n != 0 then
      let ⟨nvars, F⟩ := cnfT6N n b
      let path := dir ++ s!"/T6N_n{n}_b{b}.cnf"
      IO.FS.writeFile path (toDimacs nvars F)
      IO.println s!"wrote {path}  p cnf {nvars} {F.length}  units {(offUnits n).length}"
