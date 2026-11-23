import Conway.Z11Kernel
import Conway.Z11Kernel.L137
import Conway.Z11Kernel.E138
import Conway.Z11Kernel.L167
import Conway.Z11Kernel.E168
import Conway.Z11Kernel.E173

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_136 : rowOpen [112014] 4 471 8 20 [12] = true := by
  decide +kernel

theorem step_136_0 : step 0 [112014] 4 471 8 20 5 [12] = some (5, 471, 8, 20, 5, [12]) := by
  decide +kernel

theorem step_136_1 : step 1 [112014] 4 471 8 20 5 [12] = some (5, 1767, 7, 19, 5, [10]) := by
  decide +kernel

theorem step_136_2 : step 2 [112014] 4 471 8 20 5 [12] = some (5, 3063, 6, 16, 5, [8]) := by
  decide +kernel

theorem step_136_3 : step 3 [112014] 4 471 8 20 5 [12] = some (5, 4359, 5, 11, 5, [6]) := by
  decide +kernel

theorem step_136_4 : step 4 [112014] 4 471 8 20 5 [12] = some (5, 5655, 4, 4, 5, [4]) := by
  decide +kernel

theorem step_136_5 : step 5 [112014] 4 471 8 20 5 [12] = none := by
  decide +kernel

theorem shape_136 : search 187 [112014] 4 471 8 20 5 9 [12] =
    (((((search 186 [112014] 5 471 8 20 5 9 [12] ++ search 186 [112014] 5 1767 7 19 5 9 [10]) ++ search 186 [112014] 5 3063 6 16 5 9 [8]) ++ search 186 [112014] 5 4359 5 11 5 9 [6]) ++ search 186 [112014] 5 5655 4 4 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_136]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_136_0, step_136_1, step_136_2, step_136_3, step_136_4, step_136_5]

theorem empty_136 : search 187 [112014] 4 471 8 20 5 9 [12] = [] := by
  rw [shape_136]
  rw [leaf_137, empty_138, leaf_167, empty_168, empty_173]
  rfl
