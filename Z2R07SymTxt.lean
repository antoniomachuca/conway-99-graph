import Conway.Z2R07Sym

/-!
`lake env lean --run Z2R07SymTxt.lean OUT` writes the cubes of `R07Sym.r07Cubes`, one per line
(DIMACS literals separated by spaces), in stage order.  Each cube CNF is
`(cnfZ2K2 7).2 ++ units c`, i.e. Z2K_base.cnf + cut_tail_v2.cnf + Z2K2_r07_units.cnf followed
by the unit clauses of c.
-/

open Matrix99.Z2Block.R07Sym

def main (args : List String) : IO Unit := do
  let out := args.head?.getD "r07_cubes.txt"
  let s := String.join (r07Cubes.map fun c => String.intercalate " " (c.map toString) ++ "\n")
  IO.FS.writeFile out s
  IO.println s!"wrote {out}  cubes {r07Cubes.length}"
