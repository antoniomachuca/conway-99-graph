import Conway.Z2KTypeV2

/-!
# DIMACS exporter for the v2 K-type family

`lake exe z2cnfktype2 DIR [full]` writes into DIR:
* `Z2K_base.cnf`: the clause lines of `KType.baseNP` (no header; the same file as v1);
* `cut_tail_v2.cnf`: the clause lines of `KTypeV2.cutV2` (no header);
* `Z2K2_rNN_units.cnf`, NN = 01..28: the clause lines of `typeTail repTab[NN]` (no header);
* `Z2KE_cT_sS_units.cnf` for the 12 subcases (n, y1, s) of `remainingSubcases10`
  (T = 1 for n = cn1, T = 0 for n = cn0, S = s): the clause lines of
  `typeTail repTab[0] ++ partUnits (n, y1, s)` (no header);
* with `full`: `Z2K2_rNN.cnf` = `toDimacs` of `cnfZ2K2 NN` and `Z2KE_cT_sS.cnf` = `toDimacs`
  of `cnfKE tailKE c`.
Each full file is the header line followed by base, tail and units, in that order.  Without
`full`, the header line of each full file is printed instead.  No solver is run.
-/

open Matrix99 Matrix99.Z2Block Matrix99.Z2Block.KType Matrix99.Z2Block.KEmpty
  Matrix99.Z2Block.KTypeV2 ConwayCNF

def clauseLines (F : CNF) : String :=
  String.intercalate "\n" (F.map clauseToDimacs) ++ "\n"

def pad2 (r : Nat) : String := if r < 10 then s!"0{r}" else s!"{r}"

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  let full := args.contains "full"
  IO.FS.writeFile (dir ++ "/Z2K_base.cnf") (clauseLines baseNP)
  IO.println s!"wrote {dir}/Z2K_base.cnf  clauses {baseNP.length}"
  IO.FS.writeFile (dir ++ "/cut_tail_v2.cnf") (clauseLines cutV2)
  IO.println s!"wrote {dir}/cut_tail_v2.cnf  clauses {cutV2.length}"
  for r in (List.range 29).filter (· ≠ 0) do
    let g := KType.repTab.getD r []
    let edges := (List.range 21).filter fun c => nth g c
    let u := typeTail g
    IO.FS.writeFile (dir ++ s!"/Z2K2_r{pad2 r}_units.cnf") (clauseLines u)
    let ⟨nvars, F⟩ := cnfZ2K2 r
    let stem := s!"Z2K2_r{pad2 r}"
    if full then
      IO.FS.writeFile (dir ++ s!"/{stem}.cnf") (toDimacs nvars F)
    IO.println s!"{stem}  p cnf {nvars} {F.length}  K {edges}  units {u.length}"
  for c in remainingSubcases10 do
    let t := if c.1 == Z2Block.cn1 then 1 else 0
    let stem := s!"Z2KE_c{t}_s{c.2.2.val}"
    let u := typeTail (KType.repTab.getD 0 []) ++ partUnits c
    IO.FS.writeFile (dir ++ s!"/{stem}_units.cnf") (clauseLines u)
    let ⟨nvars, F⟩ := cnfKE tailKE c
    if full then
      IO.FS.writeFile (dir ++ s!"/{stem}.cnf") (toDimacs nvars F)
    IO.println s!"{stem}  n {c.1.val} y1 {c.2.1.val} s {c.2.2.val}  p cnf {nvars} {F.length}  units {u.length}"
