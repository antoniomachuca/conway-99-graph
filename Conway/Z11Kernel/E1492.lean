import Conway.Z11Kernel
import Conway.Z11Kernel.L1493
import Conway.Z11Kernel.E1494

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1492 : rowOpen [] 5 1860 4 4 [] = true := by
  decide +kernel

theorem step_1492_0 : step 0 [] 5 1860 4 4 1 [] = some (6, 1860, 4, 4, 0, []) := by
  decide +kernel

theorem step_1492_1 : step 1 [] 5 1860 4 4 1 [] = some (6, 9636, 3, 3, 1, []) := by
  decide +kernel

theorem step_1492_2 : step 2 [] 5 1860 4 4 1 [] = none := by
  decide +kernel

theorem step_1492_3 : step 3 [] 5 1860 4 4 1 [] = none := by
  decide +kernel

theorem step_1492_4 : step 4 [] 5 1860 4 4 1 [] = none := by
  decide +kernel

theorem step_1492_5 : step 5 [] 5 1860 4 4 1 [] = none := by
  decide +kernel

theorem shape_1492 : search 195 [] 5 1860 4 4 1 9 [] =
    (((((search 194 [] 6 1860 4 4 0 9 [] ++ search 194 [] 6 9636 3 3 1 9 []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1492]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1492_0, step_1492_1, step_1492_2, step_1492_3, step_1492_4, step_1492_5]

theorem empty_1492 : search 195 [] 5 1860 4 4 1 9 [] = [] := by
  rw [shape_1492]
  rw [leaf_1493, empty_1494]
  rfl
