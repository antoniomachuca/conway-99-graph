import Conway.Z2KType

/-!
# DIMACS exporter for the 29 K-type CNFs

Writes into DIR:
* `Z2K_base.cnf`: the clause lines of `KType.baseNP` (no header);
* `cut_tail.cnf`: the clause lines of `Cuts2.cutAll` (no header);
* `Z2K_rNN_units.cnf`: the clause lines of `KType.kUnits (repTab[NN])` (no header);
* `Z2K_rNN.cnf`: `toDimacs` of `KType.cnfZ2K NN`, NN = 00..28.
Each `Z2K_rNN.cnf` is the header line followed by base, tail and units, in that order.
No solver is run.
-/

open Matrix99.Z2Block Matrix99.Z2Block.KType Matrix99.Z2Block.Cuts2 ConwayCNF

def clauseLines (F : CNF) : String :=
  String.intercalate "\n" (F.map clauseToDimacs) ++ "\n"

def pad2 (r : Nat) : String := if r < 10 then s!"0{r}" else s!"{r}"

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  IO.FS.writeFile (dir ++ "/Z2K_base.cnf") (clauseLines baseNP)
  IO.println s!"wrote {dir}/Z2K_base.cnf  clauses {baseNP.length}"
  IO.FS.writeFile (dir ++ "/cut_tail.cnf") (clauseLines cutAll)
  IO.println s!"wrote {dir}/cut_tail.cnf  clauses {cutAll.length}"
  for r in List.range 29 do
    let g := repTab.getD r []
    let edges := (List.range 21).filter fun c => nth g c
    let u := kUnits g
    IO.FS.writeFile (dir ++ s!"/Z2K_r{pad2 r}_units.cnf") (clauseLines u)
    let ⟨nvars, F⟩ := cnfZ2K r
    let path := dir ++ s!"/Z2K_r{pad2 r}.cnf"
    IO.FS.writeFile path (toDimacs nvars F)
    IO.println s!"wrote {path}  p cnf {nvars} {F.length}  K {edges}  units {u.length}"
