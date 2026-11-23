import Conway.Z11Kernel
import Conway.Z11Kernel.L8153
import Conway.Z11Kernel.E8154
import Conway.Z11Kernel.L8180
import Conway.Z11Kernel.L8181
import Conway.Z11Kernel.L8182
import Conway.Z11Kernel.L8183

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8152 : rowOpen [2015584, 4016954] 4 218 11 29 [11, 15] = true := by
  decide +kernel

theorem step_8152_0 : step 0 [2015584, 4016954] 4 218 11 29 5 [11, 15] = some (5, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_8152_1 : step 1 [2015584, 4016954] 4 218 11 29 5 [11, 15] = some (5, 1514, 10, 28, 5, [10, 12]) := by
  decide +kernel

theorem step_8152_2 : step 2 [2015584, 4016954] 4 218 11 29 5 [11, 15] = some (5, 2810, 9, 25, 5, [9, 9]) := by
  decide +kernel

theorem step_8152_3 : step 3 [2015584, 4016954] 4 218 11 29 5 [11, 15] = some (5, 4106, 8, 20, 5, [8, 6]) := by
  decide +kernel

theorem step_8152_4 : step 4 [2015584, 4016954] 4 218 11 29 5 [11, 15] = some (5, 5402, 7, 13, 5, [7, 3]) := by
  decide +kernel

theorem step_8152_5 : step 5 [2015584, 4016954] 4 218 11 29 5 [11, 15] = some (5, 6698, 6, 4, 5, [6, 0]) := by
  decide +kernel

theorem shape_8152 : search 179 [2015584, 4016954] 4 218 11 29 5 9 [11, 15] =
    (((((search 178 [2015584, 4016954] 5 218 11 29 5 9 [11, 15] ++ search 178 [2015584, 4016954] 5 1514 10 28 5 9 [10, 12]) ++ search 178 [2015584, 4016954] 5 2810 9 25 5 9 [9, 9]) ++ search 178 [2015584, 4016954] 5 4106 8 20 5 9 [8, 6]) ++ search 178 [2015584, 4016954] 5 5402 7 13 5 9 [7, 3]) ++ search 178 [2015584, 4016954] 5 6698 6 4 5 9 [6, 0]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8152]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8152_0, step_8152_1, step_8152_2, step_8152_3, step_8152_4, step_8152_5]

theorem empty_8152 : search 179 [2015584, 4016954] 4 218 11 29 5 9 [11, 15] = [] := by
  rw [shape_8152]
  rw [leaf_8153, empty_8154, leaf_8180, leaf_8181, leaf_8182, leaf_8183]
  rfl
