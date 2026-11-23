import Conway.Z11Kernel
import Conway.Z11Kernel.L781
import Conway.Z11Kernel.E782
import Conway.Z11Kernel.E810
import Conway.Z11Kernel.E830
import Conway.Z11Kernel.L842

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_780 : rowOpen [337734] 3 15 9 19 [13] = true := by
  decide +kernel

theorem step_780_0 : step 0 [337734] 3 15 9 19 5 [13] = some (4, 15, 9, 19, 5, [13]) := by
  decide +kernel

theorem step_780_1 : step 1 [337734] 3 15 9 19 5 [13] = some (4, 231, 8, 18, 5, [10]) := by
  decide +kernel

theorem step_780_2 : step 2 [337734] 3 15 9 19 5 [13] = some (4, 447, 7, 15, 5, [7]) := by
  decide +kernel

theorem step_780_3 : step 3 [337734] 3 15 9 19 5 [13] = some (4, 663, 6, 10, 5, [4]) := by
  decide +kernel

theorem step_780_4 : step 4 [337734] 3 15 9 19 5 [13] = some (4, 879, 5, 3, 5, [1]) := by
  decide +kernel

theorem step_780_5 : step 5 [337734] 3 15 9 19 5 [13] = none := by
  decide +kernel

theorem shape_780 : search 188 [337734] 3 15 9 19 5 9 [13] =
    (((((search 187 [337734] 4 15 9 19 5 9 [13] ++ search 187 [337734] 4 231 8 18 5 9 [10]) ++ search 187 [337734] 4 447 7 15 5 9 [7]) ++ search 187 [337734] 4 663 6 10 5 9 [4]) ++ search 187 [337734] 4 879 5 3 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_780]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_780_0, step_780_1, step_780_2, step_780_3, step_780_4, step_780_5]

theorem empty_780 : search 188 [337734] 3 15 9 19 5 9 [13] = [] := by
  rw [shape_780]
  rw [leaf_781, empty_782, empty_810, empty_830, leaf_842]
  rfl
