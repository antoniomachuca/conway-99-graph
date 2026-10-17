import Conway.Z3Fixed3CNF
import Conway.Z3Fixed3CNFNF

/-!
# DIMACS exporter for the Z3 fixed-3 orbit-matrix CNFs (hF3)

Writes `fixed3_tr04.cnf` and `fixed3_tr18.cnf` to the directory given as the
first command-line argument, serialized exactly from
`Matrix99.Z3Fixed3OrbitMatrix.Cnf.cnfFixed3 4` / `cnfFixed3 18` via
`ConwayCNF.toDimacs`.  By `no_fixed3_orbit_matrix_of_cnf`, certified
refutations of both files exclude every 35 x 35 fixed-3 orbit matrix.
For hF3 only `fixed3_tr04.cnf` is needed: `Z3Fixed3Mod3.induced_trace_four`
shows that an order-3 automorphism with three fixed points induces a matrix
of trace 4 (`Z3Fixed3Mod3.conway_no_z3_fixed3_of_cnf4`).
`fixed3_nf.cnf` is `cnfFixed3 4` plus the normal-form unit clauses
(`Conway/Z3Fixed3CNFNF.lean`); its refutation alone also suffices
(`conway_no_z3_fixed3_of_cnfNF`).
-/

open Matrix99.Z3Fixed3OrbitMatrix.Cnf ConwayCNF

def outFiles : List (String × (Nat × CNF)) :=
  [("fixed3_tr04.cnf", cnfFixed3 4), ("fixed3_tr18.cnf", cnfFixed3 18),
   ("fixed3_nf.cnf", cnfFixed3NF)]

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  for (name, ⟨nvars, F⟩) in outFiles do
    let path := dir ++ "/" ++ name
    IO.FS.writeFile path (toDimacs nvars F)
    IO.println s!"wrote {path}  p cnf {nvars} {F.length}"
