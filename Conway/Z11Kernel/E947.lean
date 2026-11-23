import Conway.Z11Kernel
import Conway.Z11Kernel.L948
import Conway.Z11Kernel.E949
import Conway.Z11Kernel.L958
import Conway.Z11Kernel.L959

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_947 : rowOpen [337734] 4 87 7 15 [7] = true := by
  decide +kernel

theorem step_947_0 : step 0 [337734] 4 87 7 15 5 [7] = some (5, 87, 7, 15, 5, [7]) := by
  decide +kernel

theorem step_947_1 : step 1 [337734] 4 87 7 15 5 [7] = some (5, 1383, 6, 14, 5, [5]) := by
  decide +kernel

theorem step_947_2 : step 2 [337734] 4 87 7 15 5 [7] = some (5, 2679, 5, 11, 5, [3]) := by
  decide +kernel

theorem step_947_3 : step 3 [337734] 4 87 7 15 5 [7] = some (5, 3975, 4, 6, 5, [1]) := by
  decide +kernel

theorem step_947_4 : step 4 [337734] 4 87 7 15 5 [7] = none := by
  decide +kernel

theorem step_947_5 : step 5 [337734] 4 87 7 15 5 [7] = none := by
  decide +kernel

theorem shape_947 : search 187 [337734] 4 87 7 15 5 9 [7] =
    (((((search 186 [337734] 5 87 7 15 5 9 [7] ++ search 186 [337734] 5 1383 6 14 5 9 [5]) ++ search 186 [337734] 5 2679 5 11 5 9 [3]) ++ search 186 [337734] 5 3975 4 6 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_947]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_947_0, step_947_1, step_947_2, step_947_3, step_947_4, step_947_5]

theorem empty_947 : search 187 [337734] 4 87 7 15 5 9 [7] = [] := by
  rw [shape_947]
  rw [leaf_948, empty_949, leaf_958, leaf_959]
  rfl
