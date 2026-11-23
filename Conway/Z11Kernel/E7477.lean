import Conway.Z11Kernel
import Conway.Z11Kernel.L7478
import Conway.Z11Kernel.E7479

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7477 : rowOpen [2015584] 7 165242 2 2 [2] = true := by
  decide +kernel

theorem step_7477_0 : step 0 [2015584] 7 165242 2 2 5 [2] = some (8, 165242, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_7477_1 : step 1 [2015584] 7 165242 2 2 5 [2] = some (8, 445178, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_7477_2 : step 2 [2015584] 7 165242 2 2 5 [2] = none := by
  decide +kernel

theorem step_7477_3 : step 3 [2015584] 7 165242 2 2 5 [2] = none := by
  decide +kernel

theorem step_7477_4 : step 4 [2015584] 7 165242 2 2 5 [2] = none := by
  decide +kernel

theorem step_7477_5 : step 5 [2015584] 7 165242 2 2 5 [2] = none := by
  decide +kernel

theorem shape_7477 : search 184 [2015584] 7 165242 2 2 5 9 [2] =
    (((((search 183 [2015584] 8 165242 2 2 5 9 [2] ++ search 183 [2015584] 8 445178 1 1 5 9 [1]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7477]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7477_0, step_7477_1, step_7477_2, step_7477_3, step_7477_4, step_7477_5]

theorem empty_7477 : search 184 [2015584] 7 165242 2 2 5 9 [2] = [] := by
  rw [shape_7477]
  rw [leaf_7478, empty_7479]
  rfl
