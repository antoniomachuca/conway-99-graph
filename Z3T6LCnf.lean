import Conway.Z3FpfCNFT6L

/-!
# DIMACS exporter for the strengthened t = 6 CNFs

Writes `T6L_n0.cnf … T6L_n5.cnf` to the directory given as the first
command-line argument, serialized exactly from `CnfT6L.cnfT6L n` via
`ConwayCNF.toDimacs`.  `conway_no_z3_fpf_t6_of_cnfL` takes the
unsatisfiability of exactly these six formulas as hypotheses.
-/

open Matrix99.Z3FpfGroupRing.CnfT6L ConwayCNF

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  for n in [0, 1, 2, 3, 4, 5] do
    let ⟨nvars, F⟩ := cnfT6L n
    let path := dir ++ s!"/T6L_n{n}.cnf"
    IO.FS.writeFile path (toDimacs nvars F)
    IO.println s!"wrote {path}  p cnf {nvars} {F.length}"
