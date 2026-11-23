import Conway.Z11Kernel
import Conway.Z11Kernel.L211
import Conway.Z11Kernel.L212
import Conway.Z11Kernel.L213

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_210 : rowOpen [112014] 5 4575 4 6 [4] = true := by
  decide +kernel

theorem step_210_0 : step 0 [112014] 5 4575 4 6 5 [4] = some (6, 4575, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_210_1 : step 1 [112014] 5 4575 4 6 5 [4] = some (6, 12351, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_210_2 : step 2 [112014] 5 4575 4 6 5 [4] = some (6, 20127, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_210_3 : step 3 [112014] 5 4575 4 6 5 [4] = none := by
  decide +kernel

theorem step_210_4 : step 4 [112014] 5 4575 4 6 5 [4] = none := by
  decide +kernel

theorem step_210_5 : step 5 [112014] 5 4575 4 6 5 [4] = none := by
  decide +kernel

theorem shape_210 : search 186 [112014] 5 4575 4 6 5 9 [4] =
    (((((search 185 [112014] 6 4575 4 6 5 9 [4] ++ search 185 [112014] 6 12351 3 5 5 9 [2]) ++ search 185 [112014] 6 20127 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_210]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_210_0, step_210_1, step_210_2, step_210_3, step_210_4, step_210_5]

theorem empty_210 : search 186 [112014] 5 4575 4 6 5 9 [4] = [] := by
  rw [shape_210]
  rw [leaf_211, leaf_212, leaf_213]
  rfl
