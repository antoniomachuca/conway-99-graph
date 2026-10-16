import Conway.Z11CNF

/-!
# DIMACS exporter for the order-11 orbit-matrix CNF (hLit `no_order11_fpf`)

Writes `z11_orbit9_sorted.cnf` to the directory given as the first command-line
argument, serialized exactly from `Matrix99.Z11OrbitMatrix.Cnf.cnfZ11` via
`ConwayCNF.toDimacs`.  By `Matrix99.no_order11_fpf_of_cnf`, a certified refutation of
this file excludes fixed-point-free automorphisms of order 11 of a Conway 99-graph.
-/

open Matrix99.Z11OrbitMatrix.Cnf ConwayCNF

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  let path := dir ++ "/z11_orbit9_sorted.cnf"
  let (nvars, F) := cnfZ11
  IO.FS.writeFile path (toDimacs nvars F)
  IO.println s!"wrote {path}  p cnf {nvars} {F.length}"
