import Conway.Z11Kernel
import Conway.Z11Kernel.L4962
import Conway.Z11Kernel.L4963
import Conway.Z11Kernel.E4964

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4961 : rowOpen [2015584, 3765314] 8 937442 2 4 [2, 4] = true := by
  decide +kernel

theorem step_4961_0 : step 0 [2015584, 3765314] 8 937442 2 4 5 [2, 4] = some (9, 937442, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4961_1 : step 1 [2015584, 3765314] 8 937442 2 4 5 [2, 4] = some (9, 2617058, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_4961_2 : step 2 [2015584, 3765314] 8 937442 2 4 5 [2, 4] = some (9, 4296674, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_4961_3 : step 3 [2015584, 3765314] 8 937442 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4961_4 : step 4 [2015584, 3765314] 8 937442 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4961_5 : step 5 [2015584, 3765314] 8 937442 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_4961 : search 175 [2015584, 3765314] 8 937442 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3765314] 9 937442 2 4 5 9 [2, 4] ++ search 174 [2015584, 3765314] 9 2617058 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3765314] 9 4296674 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4961]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4961_0, step_4961_1, step_4961_2, step_4961_3, step_4961_4, step_4961_5]

theorem empty_4961 : search 175 [2015584, 3765314] 8 937442 2 4 5 9 [2, 4] = [] := by
  rw [shape_4961]
  rw [leaf_4962, leaf_4963, empty_4964]
  rfl
