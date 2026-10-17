import Conway.Z2Cases2

/-!
# DIMACS exporter for the 23 second-level hZ2 subcases

Writes `Z2_c{t}_s{s}.cnf` for every `(cn_t, y1_t, s)` in `Z2Block.subcases` (t = 2, 1, 0 the
case of `Conway/Z2Cases.lean`, s the index of the normalized partner of y1_t), serialized
exactly from `Z2Block.cnfZ2b` via `ConwayCNF.toDimacs`.  `Z2Block.noInvolution_of_cnf2` takes
the unsatisfiability of exactly these formulas as hypotheses.
-/

open Matrix99.Z2Block ConwayCNF

def caseName (n : Fin 84) : String :=
  if n = cn2 then "2" else if n = cn1 then "1" else "0"

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  for (n, y1, s) in subcases do
    let ⟨nvars, F⟩ := cnfZ2b n y1 s
    let path := dir ++ s!"/Z2_c{caseName n}_s{s.val}.cnf"
    IO.FS.writeFile path (toDimacs nvars F)
    IO.println s!"wrote {path}  p cnf {nvars} {F.length}"
