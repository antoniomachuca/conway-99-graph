import Conway.Z11Kernel
import Conway.Z11Kernel.L3657
import Conway.Z11Kernel.E3658

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3656 : rowOpen [2015584, 5937194] 8 445178 1 1 [1, 3] = true := by
  decide +kernel

theorem step_3656_0 : step 0 [2015584, 5937194] 8 445178 1 1 5 [1, 3] = some (9, 445178, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_3656_1 : step 1 [2015584, 5937194] 8 445178 1 1 5 [1, 3] = some (9, 2124794, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3656_2 : step 2 [2015584, 5937194] 8 445178 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_3656_3 : step 3 [2015584, 5937194] 8 445178 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_3656_4 : step 4 [2015584, 5937194] 8 445178 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_3656_5 : step 5 [2015584, 5937194] 8 445178 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_3656 : search 175 [2015584, 5937194] 8 445178 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5937194] 9 445178 1 1 5 9 [1, 3] ++ search 174 [2015584, 5937194] 9 2124794 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3656]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3656_0, step_3656_1, step_3656_2, step_3656_3, step_3656_4, step_3656_5]

theorem empty_3656 : search 175 [2015584, 5937194] 8 445178 1 1 5 9 [1, 3] = [] := by
  rw [shape_3656]
  rw [leaf_3657, empty_3658]
  rfl
