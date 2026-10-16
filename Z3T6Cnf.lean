import Conway.Z3FpfCNFT6

/-!
# DIMACS exporter for the t = 6 group-ring CNFs

Writes `T6_n0.cnf … T6_n5.cnf` to the directory given as the first
command-line argument, serialized exactly from `CnfT6.cnfT6 n` via
`ConwayCNF.toDimacs`.  `conway_no_z3_fpf_t6_of_cnf` takes the
unsatisfiability of exactly these six formulas as hypotheses.
SHA-256 hashes are computed outside Lean (`shasum -a 256`).
-/

open Matrix99.Z3FpfGroupRing.CnfT6 ConwayCNF

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  for n in [0, 1, 2, 3, 4, 5] do
    let ⟨nvars, F⟩ := cnfT6 n
    let path := dir ++ s!"/T6_n{n}.cnf"
    IO.FS.writeFile path (toDimacs nvars F)
    IO.println s!"wrote {path}  p cnf {nvars} {F.length}"
