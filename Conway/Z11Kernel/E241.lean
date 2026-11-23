import Conway.Z11Kernel
import Conway.Z11Kernel.L242
import Conway.Z11Kernel.E243
import Conway.Z11Kernel.L254

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_241 : rowOpen [112014] 5 3495 4 4 [4] = true := by
  decide +kernel

theorem step_241_0 : step 0 [112014] 5 3495 4 4 5 [4] = some (6, 3495, 4, 4, 5, [4]) := by
  decide +kernel

theorem step_241_1 : step 1 [112014] 5 3495 4 4 5 [4] = some (6, 11271, 3, 3, 5, [2]) := by
  decide +kernel

theorem step_241_2 : step 2 [112014] 5 3495 4 4 5 [4] = some (6, 19047, 2, 0, 5, [0]) := by
  decide +kernel

theorem step_241_3 : step 3 [112014] 5 3495 4 4 5 [4] = none := by
  decide +kernel

theorem step_241_4 : step 4 [112014] 5 3495 4 4 5 [4] = none := by
  decide +kernel

theorem step_241_5 : step 5 [112014] 5 3495 4 4 5 [4] = none := by
  decide +kernel

theorem shape_241 : search 186 [112014] 5 3495 4 4 5 9 [4] =
    (((((search 185 [112014] 6 3495 4 4 5 9 [4] ++ search 185 [112014] 6 11271 3 3 5 9 [2]) ++ search 185 [112014] 6 19047 2 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_241]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_241_0, step_241_1, step_241_2, step_241_3, step_241_4, step_241_5]

theorem empty_241 : search 186 [112014] 5 3495 4 4 5 9 [4] = [] := by
  rw [shape_241]
  rw [leaf_242, empty_243, leaf_254]
  rfl
