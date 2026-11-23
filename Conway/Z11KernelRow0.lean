import Conway.Z11Kernel

/-
  Positive control for the order-11 search.  With `goal = 1` the same procedure
  that the emptiness certificate runs at `goal = 9` returns the seven sorted
  row-0 codes.  A constantly-empty search would fail this theorem.
-/

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem row0_enum :
    search 200 [] 0 0 14 34 5 1 [] =
      [112014, 337734, 345264, 2015844, 57584, 336194, 2015584] := by
  decide +kernel

#print axioms row0_enum

end Matrix99.Z11Kernel
