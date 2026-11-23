import Conway.Z11Kernel
import Conway.Z11Kernel.L1544
import Conway.Z11Kernel.L1545
import Conway.Z11Kernel.E1546

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1543 : rowOpen [2015844] 8 615652 2 4 [2] = true := by
  decide +kernel

theorem step_1543_0 : step 0 [2015844] 8 615652 2 4 5 [2] = some (9, 615652, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_1543_1 : step 1 [2015844] 8 615652 2 4 5 [2] = some (9, 2295268, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_1543_2 : step 2 [2015844] 8 615652 2 4 5 [2] = some (9, 3974884, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1543_3 : step 3 [2015844] 8 615652 2 4 5 [2] = none := by
  decide +kernel

theorem step_1543_4 : step 4 [2015844] 8 615652 2 4 5 [2] = none := by
  decide +kernel

theorem step_1543_5 : step 5 [2015844] 8 615652 2 4 5 [2] = none := by
  decide +kernel

theorem shape_1543 : search 183 [2015844] 8 615652 2 4 5 9 [2] =
    (((((search 182 [2015844] 9 615652 2 4 5 9 [2] ++ search 182 [2015844] 9 2295268 1 3 5 9 [1]) ++ search 182 [2015844] 9 3974884 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1543]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1543_0, step_1543_1, step_1543_2, step_1543_3, step_1543_4, step_1543_5]

theorem empty_1543 : search 183 [2015844] 8 615652 2 4 5 9 [2] = [] := by
  rw [shape_1543]
  rw [leaf_1544, leaf_1545, empty_1546]
  rfl
