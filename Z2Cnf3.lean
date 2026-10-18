import Conway.Z2Cases3

/-!
# DIMACS exporter for the 32 third-level hZ2 subcases

Writes `Z2_c2_s{s}_y{y2}_r{r}.cnf` for every `(cn2, y1c2, s, y2, r)` in `Z2Block.subcases3`
(s the second-level subcase, y2 the third distinguished vertex, r the normalized partner of
y2), serialized exactly from `Z2Block.cnfZ2c` via `ConwayCNF.toDimacs`.
`Z2Block.noInvolution_of_cnf3` takes the unsatisfiability of exactly these formulas (and of
the 20 second-level CNFs outside `Z2Block.hard3`) as hypotheses.

Usage: `lake exe z2cnf3 <dir> [s]`; with `s` (2, 6 or 45) only that subcase is written.
-/

open Matrix99.Z2Block ConwayCNF

def main (args : List String) : IO Unit := do
  let dir := args.head?.getD "."
  let only := args[1]?
  for (n, y1, s, y2, r) in subcases3 do
    if only.all (· == toString s.val) then
      let ⟨nvars, F⟩ := cnfZ2c n y1 s y2 r
      let path := dir ++ s!"/Z2_c2_s{s.val}_y{y2.val}_r{r.val}.cnf"
      IO.FS.writeFile path (toDimacs nvars F)
      IO.println s!"wrote {path}  p cnf {nvars} {F.length}"
