import Conway.Z2R06CertLevels

/-!
`lake env lean --run Z2R06CertTxt.lean OUT` writes the cubes of `R06Cert.r06Cubes`, one per line.
Each cube CNF is `(cnfZ2K2 6).2 ++ units c` = Z2K_base.cnf + cut_tail_v2.cnf +
Z2K2_r06_units.cnf followed by the unit clauses of c.
-/

open Matrix99.Z2Block.R06Cert

def main (args : List String) : IO Unit := do
  let out := args.head?.getD "r06_cubes.txt"
  let s := String.join (r06Cubes.map fun c => String.intercalate " " (c.map toString) ++ "\n")
  IO.FS.writeFile out s
  IO.println s!"wrote {out}  cubes {r06Cubes.length}"
