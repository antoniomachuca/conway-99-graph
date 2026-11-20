import Conway.Z2KTypeNFData

/-!
# Normal-form case units for the v2 K-types r = 1..7

`lake exe z2ktnf DIR` writes into DIR, parts only:

* `KN_r{rr}_s{ii}_units.cnf`: level-1 case ii of type r, the clause lines of
  `typeTail (repTab.getD r []) ++ pairUnits [(y1, s1)]`, no header;
* `KN_r{rr}_s{ii}_t{jj}_units.cnf`: level-2 child jj of that case, the clause lines of
  `typeTail (repTab.getD r []) ++ pairUnits [(y1, s1), (y2, s2)]`, no header;
* `export_stdout.txt`: one line per file with its clause count and the fixed pairs.

Each case CNF is `cnfZ2KN r ss` = base + v2 cut tail + units file (`cnfZ2KN_parts`).
`Z2K_base.cnf` and `cut_tail_v2.cnf` are not written.  No solver is run.
-/

open Matrix99 Matrix99.Z2Block Matrix99.Z2Block.KType Matrix99.Z2Block.KTypeV2
  Matrix99.Z2Block.KTypeNF ConwayCNF

def clauseLines (F : CNF) : String :=
  String.intercalate "\n" (F.map clauseToDimacs) ++ "\n"

def pad2 (k : Nat) : String := if k < 10 then s!"0{k}" else s!"{k}"

def pairsText (ss : List (Fin 84 × Fin 84)) : String :=
  " ".intercalate (ss.map fun p => s!"({p.1.val},{p.2.val})")

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  let mut out := ""
  for r in [1, 2, 3, 4, 5, 6, 7] do
    let T := nfT r
    let tail := typeTail (KType.repTab.getD r [])
    for (c, i) in T.cases.zip (List.range T.cases.length) do
      let ss1 := [(T.y1, c.s1)]
      let u1 := tail ++ pairUnits ss1
      let f1 := s!"KN_r{pad2 r}_s{pad2 i}_units.cnf"
      IO.FS.writeFile (dir ++ "/" ++ f1) (clauseLines u1)
      out := out ++ s!"{f1}  clauses {u1.length}  pairs {pairsText ss1}\n"
      for (s, j) in c.reps2.zip (List.range c.reps2.length) do
        let ss2 := [(T.y1, c.s1), (c.y2, s)]
        let u2 := tail ++ pairUnits ss2
        let f2 := s!"KN_r{pad2 r}_s{pad2 i}_t{pad2 j}_units.cnf"
        IO.FS.writeFile (dir ++ "/" ++ f2) (clauseLines u2)
        out := out ++ s!"{f2}  clauses {u2.length}  pairs {pairsText ss2}\n"
  IO.FS.writeFile (dir ++ "/export_stdout.txt") out
  IO.print out
