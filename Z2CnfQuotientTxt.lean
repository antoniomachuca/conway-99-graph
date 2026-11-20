import Conway.Z2CnfQuotient

/-!
# Standalone DIMACS Exporter for the 42-Orbit Even Quotient CNF

Writes `z2_even_quotient_base.cnf` and `qall_even.cnf` to the target directory.
Optionally injects 21 unit clauses for a given K-cube (e.g. `z2_even_quotient_k{id}.cnf`).

Usage:
  lake exe z2cnfquotient [out_dir]
  lake exe z2cnfquotient [out_dir] [cube_id_or_edges]
  lake exe z2cnfquotient [out_dir] [cube_id] [edges]
-/

open Matrix99.Z2CnfQuotient ConwayCNF

def matePVar (c : Nat) : Nat :=
  if h : c < 21 then
    pvar ⟨2 * c, by omega⟩ ⟨2 * c + 1, by omega⟩
  else 1

def kCubeUnits (kEdges : List Nat) : List Clause :=
  (List.range 21).map fun c =>
    let v := matePVar c
    if c ∈ kEdges then [v] else [-v]

def parseNatList (s : String) : List Nat :=
  (s.splitOn ",").filterMap fun p => p.trimAscii.toString.toNat?

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  let ⟨nvars, F⟩ := cnfEvenQuotient

  -- 2. Check if K-cube unit clause injection is requested
  match args with
  | _ :: arg1 :: arg2 :: _ =>
    let cubeId := arg1
    let edges := parseNatList arg2
    let units := kCubeUnits edges
    let cubeF := F ++ units
    let cubePath := dir ++ s!"/z2_even_quotient_k{cubeId}.cnf"
    IO.FS.writeFile cubePath (toDimacs nvars cubeF)
    IO.println s!"wrote {cubePath}  p cnf {nvars} {cubeF.length} (K={edges})"
  | _ :: arg1 :: [] =>
    if arg1.contains ',' then
      let edges := parseNatList arg1
      let units := kCubeUnits edges
      let cubeF := F ++ units
      let cubePath := dir ++ "/z2_even_quotient_kcustom.cnf"
      IO.FS.writeFile cubePath (toDimacs nvars cubeF)
      IO.println s!"wrote {cubePath}  p cnf {nvars} {cubeF.length} (K={edges})"
    else
      let cubeId := arg1
      let edges : List Nat :=
        if cubeId == "2" || cubeId == "k2" || cubeId == "q2" then [0, 1]
        else []
      let units := kCubeUnits edges
      let cubeF := F ++ units
      let cubePath := dir ++ s!"/z2_even_quotient_k{cubeId}.cnf"
      IO.FS.writeFile cubePath (toDimacs nvars cubeF)
      IO.println s!"wrote {cubePath}  p cnf {nvars} {cubeF.length} (K={edges})"
  | _ =>
    -- 1. Base export mode: export canonical base DIMACS files and sample K-cube file
    let baseClauses := String.intercalate "\n" (F.map clauseToDimacs) ++ "\n"
    let baseHeader := s!"p cnf {nvars} {F.length}\n"
    let baseContent := baseHeader ++ baseClauses
    let basePath1 := dir ++ "/z2_even_quotient_base.cnf"
    IO.FS.writeFile basePath1 baseContent
    IO.println s!"wrote {basePath1}  p cnf {nvars} {F.length}"

    let basePath2 := dir ++ "/qall_even.cnf"
    IO.FS.writeFile basePath2 baseContent
    IO.println s!"wrote {basePath2}  p cnf {nvars} {F.length}"

    -- Also emit canonical K-cube instance in the same pass (K=[0, 1, 2])
    let sampleUnits := kCubeUnits [0, 1, 2]
    let cubeHeader := s!"p cnf {nvars} {F.length + sampleUnits.length}\n"
    let unitClauses := String.intercalate "\n" (sampleUnits.map clauseToDimacs) ++ "\n"
    let cubeContent := cubeHeader ++ baseClauses ++ unitClauses
    let cubePath := dir ++ "/z2_even_quotient_k76.cnf"
    IO.FS.writeFile cubePath cubeContent
    IO.println s!"wrote {cubePath}  p cnf {nvars} {F.length + sampleUnits.length} (K=[0, 1, 2])"

