import Conway.Z11Kernel
import Conway.Z11Kernel.E831
import Conway.Z11Kernel.L840
import Conway.Z11Kernel.L841

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_830 : rowOpen [337734] 4 663 6 10 [4] = true := by
  decide +kernel

theorem step_830_0 : step 0 [337734] 4 663 6 10 5 [4] = some (5, 663, 6, 10, 5, [4]) := by
  decide +kernel

theorem step_830_1 : step 1 [337734] 4 663 6 10 5 [4] = some (5, 1959, 5, 9, 5, [2]) := by
  decide +kernel

theorem step_830_2 : step 2 [337734] 4 663 6 10 5 [4] = some (5, 3255, 4, 6, 5, [0]) := by
  decide +kernel

theorem step_830_3 : step 3 [337734] 4 663 6 10 5 [4] = none := by
  decide +kernel

theorem step_830_4 : step 4 [337734] 4 663 6 10 5 [4] = none := by
  decide +kernel

theorem step_830_5 : step 5 [337734] 4 663 6 10 5 [4] = none := by
  decide +kernel

theorem shape_830 : search 187 [337734] 4 663 6 10 5 9 [4] =
    (((((search 186 [337734] 5 663 6 10 5 9 [4] ++ search 186 [337734] 5 1959 5 9 5 9 [2]) ++ search 186 [337734] 5 3255 4 6 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_830]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_830_0, step_830_1, step_830_2, step_830_3, step_830_4, step_830_5]

theorem empty_830 : search 187 [337734] 4 663 6 10 5 9 [4] = [] := by
  rw [shape_830]
  rw [empty_831, leaf_840, leaf_841]
  rfl
