import Conway.Z3Fixed3WSort

/-!
# DIMACS exporter for the 24 W-sorted fixed-3 case CNFs (hF3, route 4)

`z3fixed3casesw <dir>` writes `fixed3_caseW<r>.cnf` for every `r ∈ Cases.reps`, serialized
exactly from `Matrix99.Z3Fixed3OrbitMatrix.cnfCaseW r` via `ConwayCNF.toDimacs`, and
`wtail.txt`: the DIMACS lines of `wClauses` (shared by all 24 files), so that each file can
be rebuilt as `fixed3_case<r>.cnf` + `wtail.txt` with an updated header.
-/

open Matrix99.Z3Fixed3OrbitMatrix Matrix99.Z3Fixed3OrbitMatrix.Cases ConwayCNF

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  IO.FS.writeFile (dir ++ "/wtail.txt")
    (String.join (wClauses.map fun c => clauseToDimacs c ++ "\n"))
  IO.println s!"wrote {dir}/wtail.txt  {wClauses.length} clauses"
  for r in reps do
    let (nvars, F) := cnfCaseW r
    let path := dir ++ s!"/fixed3_caseW{r}.cnf"
    IO.FS.writeFile path (toDimacs nvars F)
    IO.println s!"wrote {path}  p cnf {nvars} {F.length}"
