import Conway.Z11Kernel
import Conway.Z11Kernel.L235
import Conway.Z11Kernel.E236

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_234 : rowOpen [112014] 8 344343 1 1 [0] = true := by
  decide +kernel

theorem step_234_0 : step 0 [112014] 8 344343 1 1 5 [0] = some (9, 344343, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_234_1 : step 1 [112014] 8 344343 1 1 5 [0] = some (9, 2023959, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_234_2 : step 2 [112014] 8 344343 1 1 5 [0] = none := by
  decide +kernel

theorem step_234_3 : step 3 [112014] 8 344343 1 1 5 [0] = none := by
  decide +kernel

theorem step_234_4 : step 4 [112014] 8 344343 1 1 5 [0] = none := by
  decide +kernel

theorem step_234_5 : step 5 [112014] 8 344343 1 1 5 [0] = none := by
  decide +kernel

theorem shape_234 : search 183 [112014] 8 344343 1 1 5 9 [0] =
    (((((search 182 [112014] 9 344343 1 1 5 9 [0] ++ search 182 [112014] 9 2023959 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_234]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_234_0, step_234_1, step_234_2, step_234_3, step_234_4, step_234_5]

theorem empty_234 : search 183 [112014] 8 344343 1 1 5 9 [0] = [] := by
  rw [shape_234]
  rw [leaf_235, empty_236]
  rfl
