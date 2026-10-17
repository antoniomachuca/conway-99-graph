import Conway.Z3FpfCNFT6S

/-!
# DIMACS exporter for the σ-normalized t = 6 CNFs

Writes `T6S_n{n}_b{b}.cnf` for the 12 cases `(n, b)` of `CnfT6S.casesT6S` to the
directory given as the first command-line argument, serialized exactly from
`CnfT6S.cnfT6S n b` via `ConwayCNF.toDimacs`.  `conway_no_z3_fpf_t6_of_cnfS`
takes the unsatisfiability of exactly these 12 formulas as hypotheses.
-/

open Matrix99.Z3FpfGroupRing.CnfT6S ConwayCNF

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  for (n, b) in casesT6S do
    let ⟨nvars, F⟩ := cnfT6S n b
    let path := dir ++ s!"/T6S_n{n}_b{b}.cnf"
    IO.FS.writeFile path (toDimacs nvars F)
    IO.println s!"wrote {path}  p cnf {nvars} {F.length}"
