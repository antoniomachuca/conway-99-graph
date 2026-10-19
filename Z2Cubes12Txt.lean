import Conway.Z2Cubes12

/-!
# Cube exporter for the 12 hZ2 subcases of `Conway/Z2Cubes12.lean`

Writes `Z2_c{t}_s{s}.cubes` = `(Cube.treeFor c).cubesText` for every `c ∈ remainingSubcases10`.
`Cube.noInvolution_of_cubes12` takes refutations of `cnfZ2b c ++ units p` for exactly these
cubes `p`; cube CNFs are rebuilt as the `lake exe z2cnf2` base file plus these unit lines.
-/

open Matrix99.Z2Block ConwayCNF

def caseName (n : Fin 84) : String :=
  if n = cn2 then "2" else if n = cn1 then "1" else "0"

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  for c in remainingSubcases10 do
    let T := Cube.treeFor c
    let path := dir ++ s!"/Z2_c{caseName c.1}_s{c.2.2.val}.cubes"
    IO.FS.writeFile path T.cubesText
    IO.println s!"wrote {path}  cubes {T.cubes.length}"
