import Conway.Z3Fixed3CNFCases

/-!
# DIMACS exporter for the 24 fixed-3 case CNFs (hF3)

Writes `fixed3_case<r>.cnf` for every representative `r ∈ Cases.reps` to the
directory given as the first argument, serialized exactly from
`Matrix99.Z3Fixed3OrbitMatrix.Cnf.cnfCase r` via `ConwayCNF.toDimacs`.
By `Matrix99.conway_no_z3_fixed3_of_cases`, certified refutations of all 24
files exclude every order-3 automorphism with three fixed points.
-/

open Matrix99.Z3Fixed3OrbitMatrix.Cnf Matrix99.Z3Fixed3OrbitMatrix.Cases ConwayCNF

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  for r in reps do
    let (nvars, F) := cnfCase r
    let path := dir ++ s!"/fixed3_case{r}.cnf"
    IO.FS.writeFile path (toDimacs nvars F)
    IO.println s!"wrote {path}  p cnf {nvars} {F.length}"
