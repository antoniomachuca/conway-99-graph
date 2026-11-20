import Conway.Z2KEmptyCubes

/-!
# DIMACS part exporter for the K = ∅ level-2 cubes of the v2 family

`lake exe z2cnfkemptycubes DIR` writes into DIR, parts only (no full files):
* `Z2K_base.cnf`: the clause lines of `KType.baseNP` (no header; the same file as v1 and v2);
* `cut_tail_v2.cnf`: the clause lines of `KTypeV2.cutV2` (no header; the same file as v2);
* `Z2KEC_cT_sS_kNN_units.cnf` for the 12 subcases (n, y1, s) of `remainingSubcases10`
  (T = 1 for n = cn1, T = 0 for n = cn0, S = s) and the cubes p of `Cube.treeFor (n, y1, s)`
  (NN = 00..37, the index of p in `cubes`): the clause lines of `KEmptyCubes.cubeUnits c p`;
* `MANIFEST.tsv`: one row per units file with the subcase, y2, the cube index and literals, the
  units clause count and the header line of the full cube CNF.
The full cube CNF is that header line followed by base, tail and units, in that order; by
`KEmptyCubes.kemptyCube_parts` it is `toDimacs` of `(cnfKE tailKE c).2 ++ units p`.  No solver
is run.
-/

open Matrix99 Matrix99.Z2Block Matrix99.Z2Block.KType Matrix99.Z2Block.KEmpty
  Matrix99.Z2Block.KTypeV2 Matrix99.Z2Block.KEmptyCubes ConwayCNF

def clauseLines (F : CNF) : String :=
  String.intercalate "\n" (F.map clauseToDimacs) ++ "\n"

def pad2 (r : Nat) : String := if r < 10 then s!"0{r}" else s!"{r}"

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  let nb := baseNP.length
  let nt := cutV2.length
  IO.FS.writeFile (dir ++ "/Z2K_base.cnf") (clauseLines baseNP)
  IO.println s!"wrote {dir}/Z2K_base.cnf  clauses {nb}"
  IO.FS.writeFile (dir ++ "/cut_tail_v2.cnf") (clauseLines cutV2)
  IO.println s!"wrote {dir}/cut_tail_v2.cnf  clauses {nt}"
  let mut manifest :=
    "file\tsubcase\tn\ty1\ts\ty2\tcube\tcube_lits\tunits_clauses\theader\n"
  let mut total := 0
  for c in remainingSubcases10 do
    let t := if c.1 == Z2Block.cn1 then 1 else 0
    let sub := s!"c{t}_s{c.2.2.val}"
    let y2 := Cube.y2For c
    let cubes := (Cube.treeFor c).cubes
    for (p, k) in cubes.zip (List.range cubes.length) do
      let u := cubeUnits c p
      let file := s!"Z2KEC_{sub}_k{pad2 k}_units.cnf"
      IO.FS.writeFile (dir ++ "/" ++ file) (clauseLines u)
      let header := s!"p cnf {nvarsK} {nb + nt + u.length}"
      let lits := String.intercalate " " (p.map toString)
      manifest := manifest ++
        s!"{file}\t{sub}\t{c.1.val}\t{c.2.1.val}\t{c.2.2.val}\t{y2.val}\t{k}\t{lits}\t{u.length}\t{header}\n"
      total := total + 1
    IO.println s!"Z2KEC_{sub}  n {c.1.val} y1 {c.2.1.val} s {c.2.2.val} y2 {y2.val}  cubes {cubes.length}"
  IO.FS.writeFile (dir ++ "/MANIFEST.tsv") manifest
  IO.println s!"wrote {dir}/MANIFEST.tsv  cube files {total}"
