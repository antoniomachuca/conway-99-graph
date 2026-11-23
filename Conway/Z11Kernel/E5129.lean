import Conway.Z11Kernel
import Conway.Z11Kernel.L5130
import Conway.Z11Kernel.L5131
import Conway.Z11Kernel.E5132

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5129 : rowOpen [2015584] 8 982802 2 4 [2] = true := by
  decide +kernel

theorem step_5129_0 : step 0 [2015584] 8 982802 2 4 5 [2] = some (9, 982802, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_5129_1 : step 1 [2015584] 8 982802 2 4 5 [2] = some (9, 2662418, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_5129_2 : step 2 [2015584] 8 982802 2 4 5 [2] = some (9, 4342034, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5129_3 : step 3 [2015584] 8 982802 2 4 5 [2] = none := by
  decide +kernel

theorem step_5129_4 : step 4 [2015584] 8 982802 2 4 5 [2] = none := by
  decide +kernel

theorem step_5129_5 : step 5 [2015584] 8 982802 2 4 5 [2] = none := by
  decide +kernel

theorem shape_5129 : search 183 [2015584] 8 982802 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 982802 2 4 5 9 [2] ++ search 182 [2015584] 9 2662418 1 3 5 9 [1]) ++ search 182 [2015584] 9 4342034 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5129]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5129_0, step_5129_1, step_5129_2, step_5129_3, step_5129_4, step_5129_5]

theorem empty_5129 : search 183 [2015584] 8 982802 2 4 5 9 [2] = [] := by
  rw [shape_5129]
  rw [leaf_5130, leaf_5131, empty_5132]
  rfl
