import Conway.Z2CNF

/-!
# DIMACS exporter for the three normalized hZ2 cases

Writes `Z2_case2.cnf`, `Z2_case1.cnf`, `Z2_case0.cnf` (partner orbit of the far vertex {0, 2}
equal to the orbit of {0, 3}, {0, 4}, {4, 6}) to the directory given as the first
command-line argument, serialized exactly from `Z2Block.Cnf.cnfZ2 n` via
`ConwayCNF.toDimacs`.  `Z2Block.noInvolution_of_cnf` takes the unsatisfiability of exactly
these three formulas as hypotheses.
-/

open Matrix99.Z2Block Matrix99.Z2Block.Cnf ConwayCNF

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  for (name, n) in [("Z2_case2", cn2), ("Z2_case1", cn1), ("Z2_case0", cn0)] do
    let ⟨nvars, F⟩ := cnfZ2 n
    let path := dir ++ s!"/{name}.cnf"
    IO.FS.writeFile path (toDimacs nvars F)
    IO.println s!"wrote {path}  p cnf {nvars} {F.length}"
