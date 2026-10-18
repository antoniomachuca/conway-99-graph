import Conway.Z2Cube

/-!
# Audit exporter for the Z2_c2_s2 cube certificates (Track A, 2026-10-18)

Run (interpreted, no lakefile target):

    lake env lean --run proofs/z2_cubes/audit_export.lean <dir> [TAG:TREE:LINE ...]

Writes, from the Lean definitions only:
* `treeA1.cubes`, `treeA2.cubes`: `CubeTree.cubesText` of `Cube.treeA1` / `Cube.treeA2`
  (line L is `cubes[L-1]`);
* `TAG.cnf` for each `TAG:TREE:LINE` (TREE = A1 or A2): `toDimacs nv (F ++ units p)` with
  `(nv, F) = cnfZ2b cn2 y1c2 Cube.s2` and `p` the cube on line LINE.  This is exactly the formula
  in the hypothesis of `Cube.z2_c2_s2_of_cubes1/2`, so its sha256 can be compared with the cube
  CNF given to the solver;
* `far.tsv`: far vertex y, `nePair y`, `flip84 y`;
* `specs.tsv`: every counter block of `cnfZ2`, in clause order: index, kind (deg y / K i j /
  NF a j), base variable, bound b, number of literals, number of `eqEncode` clauses, the
  literals (for decoding DRAT cores);
* `blocks.txt`: clause counts of `andClauses`, `flipClauses`, `unitClauses cn2`;
* `meta.txt`: `y2a`, `y3a`, `freeReps U22`, tree sizes.

Nothing here is a theorem; it only serializes Lean terms.
-/

open Matrix99 Matrix99.Z2Block ConwayCNF

def treeOf (s : String) : CubeTree :=
  if s = "A1" then Cube.treeA1 else Cube.treeA2

def fv (y : Fin 84) : String :=
  s!"{y.val}\t{(nePair y).1}\t{(nePair y).2}\t{(flip84 y).val}"

def specLabel : Nat → String
  | i =>
    if i < 84 then s!"deg\t{i}\t-"
    else if i < 84 + Cnf.pairs.length then
      let pr := Cnf.pairs.getD (i - 84) (cy0, cy0)
      s!"K\t{pr.1.val}\t{pr.2.val}"
    else
      let r := i - 84 - Cnf.pairs.length
      s!"NF\t{r / 84}\t{r % 84}"

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  IO.FS.writeFile (dir ++ "/treeA1.cubes") Cube.treeA1.cubesText
  IO.FS.writeFile (dir ++ "/treeA2.cubes") Cube.treeA2.cubesText
  IO.FS.writeFile (dir ++ "/far.tsv")
    (String.join ((List.finRange 84).map fun y => fv y ++ "\n"))
  let sps := allocSpecs Cnf.specs Cnf.baseVars
  let rows := (List.range sps.length).map fun i =>
    let sp := sps.getD i ⟨0, 0, []⟩
    s!"{i}\t{specLabel i}\t{sp.base}\t{sp.b}\t{sp.lits.length}\t" ++
      s!"{(eqEncode sp.base sp.lits sp.b).length}\t" ++
      String.intercalate " " (sp.lits.map toString) ++ "\n"
  IO.FS.writeFile (dir ++ "/specs.tsv") (String.join rows)
  IO.FS.writeFile (dir ++ "/blocks.txt")
    s!"and {Cnf.andClauses.length}\nflip {Cnf.flipClauses.length}\nunit {(Cnf.unitClauses cn2).length}\n"
  let info := s!"cy0={cy0.val} cn2={cn2.val} y1c2={y1c2.val} s2={Cube.s2.val}\n" ++
    s!"y2a={Cube.y2a.val} nePair={(nePair Cube.y2a)} flip={(flip84 Cube.y2a).val}\n" ++
    s!"y3a={Cube.y3a.val} nePair={(nePair Cube.y3a)} flip={(flip84 Cube.y3a).val}\n" ++
    s!"freeReps U22={(Cube.freeReps Cube.U22).map (·.val)}\n" ++
    s!"treeA1.size={Cube.treeA1.size} cubes={Cube.treeA1.cubes.length}\n" ++
    s!"treeA2.size={Cube.treeA2.size} cubes={Cube.treeA2.cubes.length}\n" ++
    s!"pairs={Cnf.pairs.length} specs={sps.length} baseVars={Cnf.baseVars}\n"
  IO.FS.writeFile (dir ++ "/meta.txt") info
  IO.print info
  let base := cnfZ2b cn2 y1c2 Cube.s2
  for a in args.drop 1 do
    match a.splitOn ":" with
    | [tag, t, l] =>
      let p := (treeOf t).cubes.getD (l.toNat! - 1) []
      IO.FS.writeFile (dir ++ s!"/{tag}.cnf") (toDimacs base.1 (base.2 ++ units p))
      IO.println s!"wrote {tag}.cnf  units={p.length}  p cnf {base.1} {base.2.length + p.length}"
    | _ => IO.println s!"bad argument {a}"
