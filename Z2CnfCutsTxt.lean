import Conway.Z2CnfCuts

/-!
# DIMACS exporter for the Theorem P′ and S1 cuts

Writes `cut_tail.cnf` (the 3080 clause lines of `Z2Block.Cuts.cutClauses`, no header)
and, for every `c` in `Z2Block.remainingSubcases10`, the file
`Z2_c{t}_s{s}_cut.cnf` = `toDimacs` of `Z2Block.Cuts.cnfZ2bc c.1 c.2.1 c.2.2`.
`t` is the case name of `Z2Cnf2.lean`. No solver is run.
-/

open Matrix99.Z2Block Matrix99.Z2Block.Cuts ConwayCNF

def caseName (n : Fin 84) : String :=
  if n = cn2 then "2" else if n = cn1 then "1" else "0"

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  let tail := String.intercalate "\n" (cutClauses.map clauseToDimacs) ++ "\n"
  IO.FS.writeFile (dir ++ "/cut_tail.cnf") tail
  IO.println s!"wrote {dir}/cut_tail.cnf  clauses {cutClauses.length}"
  for (n, y1, s) in remainingSubcases10 do
    let ⟨nvars, F⟩ := cnfZ2bc n y1 s
    let path := dir ++ s!"/Z2_c{caseName n}_s{s.val}_cut.cnf"
    IO.FS.writeFile path (toDimacs nvars F)
    IO.println s!"wrote {path}  p cnf {nvars} {F.length}"
