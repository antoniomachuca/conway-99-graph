import Conway.Z2KTypeCubes

/-!
# Level-1 cube units for the v2 K-types r = 1..7

`lake exe z2ktcubes DIR` writes into DIR, parts only:

* `KT_r{rr}_c{iii}_units.cnf` (rr = 01..07, iii = 000..): the clause lines of
  `typeTail (repTab.getD r []) ++ units p`, p the iii-th cube of `ktTree1`, no header;
* `KT_r{rr}_cubes1.txt`: `ktTree1.cubesText` (the same tree for every r);
* `export_stdout.txt`: one line per file with its clause count (line count for the cube text).

`Z2K_base.cnf` and `cut_tail_v2.cnf` are not written.  No solver is run.
-/

open Matrix99 Matrix99.Z2Block Matrix99.Z2Block.KType Matrix99.Z2Block.KTypeV2
  Matrix99.Z2Block.KTypeCubes ConwayCNF

def clauseLines (F : CNF) : String :=
  String.intercalate "\n" (F.map clauseToDimacs) ++ "\n"

def pad2 (r : Nat) : String := if r < 10 then s!"0{r}" else s!"{r}"

def pad3 (k : Nat) : String :=
  if k < 10 then s!"00{k}" else if k < 100 then s!"0{k}" else s!"{k}"

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  let cubes := ktTree1.cubes
  let mut out := ""
  for r in (List.range 8).filter (· ≠ 0) do
    let rr := pad2 r
    let tail := typeTail (KType.repTab.getD r [])
    let cubeFile := s!"KT_r{rr}_cubes1.txt"
    IO.FS.writeFile (dir ++ "/" ++ cubeFile) ktTree1.cubesText
    out := out ++ s!"{cubeFile}  lines {cubes.length}\n"
    for (p, k) in cubes.zip (List.range cubes.length) do
      let u := tail ++ units p
      let file := s!"KT_r{rr}_c{pad3 k}_units.cnf"
      IO.FS.writeFile (dir ++ "/" ++ file) (clauseLines u)
      out := out ++ s!"{file}  clauses {u.length}\n"
  IO.FS.writeFile (dir ++ "/export_stdout.txt") out
  IO.print out
