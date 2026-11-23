import Conway.Z11Kernel
import Conway.Z11Kernel.L4985
import Conway.Z11Kernel.L4986
import Conway.Z11Kernel.L4987
import Conway.Z11Kernel.L4988
import Conway.Z11Kernel.L4989

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4984 : rowOpen [2015584, 3765314] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_4984_0 : step 0 [2015584, 3765314] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_4984_1 : step 1 [2015584, 3765314] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 16]) := by
  decide +kernel

theorem step_4984_2 : step 2 [2015584, 3765314] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 14]) := by
  decide +kernel

theorem step_4984_3 : step 3 [2015584, 3765314] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 12]) := by
  decide +kernel

theorem step_4984_4 : step 4 [2015584, 3765314] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 10]) := by
  decide +kernel

theorem step_4984_5 : step 5 [2015584, 3765314] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_4984 : search 180 [2015584, 3765314] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 3765314] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 3765314] 4 290 9 23 5 9 [7, 16]) ++ search 179 [2015584, 3765314] 4 506 8 20 5 9 [6, 14]) ++ search 179 [2015584, 3765314] 4 722 7 15 5 9 [5, 12]) ++ search 179 [2015584, 3765314] 4 938 6 8 5 9 [4, 10]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4984]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4984_0, step_4984_1, step_4984_2, step_4984_3, step_4984_4, step_4984_5]

theorem empty_4984 : search 180 [2015584, 3765314] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_4984]
  rw [leaf_4985, leaf_4986, leaf_4987, leaf_4988, leaf_4989]
  rfl
