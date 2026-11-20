/-
  Conway/TestZ2TwoTwin.lean

  Axiom lines for two lemmas of Conway/Z2TwoTwin.lean that later notes cite by name (note 59
  §6b, prompt 47): F1 `sB_meetg` (a kind-2 orbit has no neighbour over the other edge-pairs
  meeting its own) and `sB_zero_K2` (no orbit has a neighbour over a kind-2 edge-pair c ≠ e(o)
  that meets e(o)).  With `Z2Q0Deg3.sB_oneK` (S1) they give the letter classes at a kind-2
  edge-pair.

  The lines live here and not in Z2TwoTwin.lean: editing that file would invalidate the build of
  every module downstream of it.  Conway.lean does not import this file, so check it with
  `lake env lean Conway/TestZ2TwoTwin.lean`.

  Status: `sB_meetg` and `sB_zero_K2` are PROVED (choice-free) only while the two lines below
  print a subset of [propext, Quot.sound]; on 2026-11-06 both printed [propext, Quot.sound].
-/
import Conway.Z2TwoTwin

#print axioms Matrix99.Z2TwoTwin.sB_meetg
#print axioms Matrix99.Z2TwoTwin.sB_zero_K2
