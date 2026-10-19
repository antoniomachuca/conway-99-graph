import Conway.Z3FpfT6Cover

/-!
# DIMACS exporter for the T-T cover t = 6 CNFs

Writes `T6C_n{n}_b{b}.cnf` for the cases `(n, b)` of `CnfT6S.casesT6S` other than (2, 0),
serialized exactly from `CnfT6C.cnfT6C n b` via `ConwayCNF.toDimacs`.
`conway_no_z3_fpf_t6_of_cnfC` takes the unsatisfiability of exactly these 11 formulas as
hypotheses. Cases without a T-T pair coincide with `cnfT6S n b`.
-/

open Matrix99.Z3FpfGroupRing.CnfT6S Matrix99.Z3FpfGroupRing.CnfT6C ConwayCNF

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  for (n, b) in casesT6S do
    if (n, b) != (2, 0) then
      let ⟨nvars, F⟩ := cnfT6C n b
      let path := dir ++ s!"/T6C_n{n}_b{b}.cnf"
      IO.FS.writeFile path (toDimacs nvars F)
      IO.println s!"wrote {path}  p cnf {nvars} {F.length}  added {(coverClauses n b).length}"
