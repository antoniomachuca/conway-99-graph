import Conway.Z11Kernel
import Conway.Z11Kernel.E3546
import Conway.Z11Kernel.L3568
import Conway.Z11Kernel.L3569

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3545 : rowOpen [2015584, 3766394] 5 3242 7 17 [7, 11] = true := by
  decide +kernel

theorem step_3545_0 : step 0 [2015584, 3766394] 5 3242 7 17 5 [7, 11] = some (6, 3242, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_3545_1 : step 1 [2015584, 3766394] 5 3242 7 17 5 [7, 11] = some (6, 11018, 6, 16, 5, [6, 7]) := by
  decide +kernel

theorem step_3545_2 : step 2 [2015584, 3766394] 5 3242 7 17 5 [7, 11] = some (6, 18794, 5, 13, 5, [5, 3]) := by
  decide +kernel

theorem step_3545_3 : step 3 [2015584, 3766394] 5 3242 7 17 5 [7, 11] = none := by
  decide +kernel

theorem step_3545_4 : step 4 [2015584, 3766394] 5 3242 7 17 5 [7, 11] = none := by
  decide +kernel

theorem step_3545_5 : step 5 [2015584, 3766394] 5 3242 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_3545 : search 178 [2015584, 3766394] 5 3242 7 17 5 9 [7, 11] =
    (((((search 177 [2015584, 3766394] 6 3242 7 17 5 9 [7, 11] ++ search 177 [2015584, 3766394] 6 11018 6 16 5 9 [6, 7]) ++ search 177 [2015584, 3766394] 6 18794 5 13 5 9 [5, 3]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3545]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3545_0, step_3545_1, step_3545_2, step_3545_3, step_3545_4, step_3545_5]

theorem empty_3545 : search 178 [2015584, 3766394] 5 3242 7 17 5 9 [7, 11] = [] := by
  rw [shape_3545]
  rw [empty_3546, leaf_3568, leaf_3569]
  rfl
