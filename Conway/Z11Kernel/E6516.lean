import Conway.Z11Kernel
import Conway.Z11Kernel.L6517
import Conway.Z11Kernel.L6518
import Conway.Z11Kernel.L6519
import Conway.Z11Kernel.L6520
import Conway.Z11Kernel.L6521

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6516 : rowOpen [2015584, 3519074] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_6516_0 : step 0 [2015584, 3519074] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_6516_1 : step 1 [2015584, 3519074] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 16]) := by
  decide +kernel

theorem step_6516_2 : step 2 [2015584, 3519074] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 14]) := by
  decide +kernel

theorem step_6516_3 : step 3 [2015584, 3519074] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 12]) := by
  decide +kernel

theorem step_6516_4 : step 4 [2015584, 3519074] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 10]) := by
  decide +kernel

theorem step_6516_5 : step 5 [2015584, 3519074] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_6516 : search 180 [2015584, 3519074] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 3519074] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 3519074] 4 290 9 23 5 9 [7, 16]) ++ search 179 [2015584, 3519074] 4 506 8 20 5 9 [6, 14]) ++ search 179 [2015584, 3519074] 4 722 7 15 5 9 [5, 12]) ++ search 179 [2015584, 3519074] 4 938 6 8 5 9 [4, 10]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6516]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6516_0, step_6516_1, step_6516_2, step_6516_3, step_6516_4, step_6516_5]

theorem empty_6516 : search 180 [2015584, 3519074] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_6516]
  rw [leaf_6517, leaf_6518, leaf_6519, leaf_6520, leaf_6521]
  rfl
