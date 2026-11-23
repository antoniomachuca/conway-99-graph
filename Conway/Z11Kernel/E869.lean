import Conway.Z11Kernel
import Conway.Z11Kernel.E870
import Conway.Z11Kernel.L880
import Conway.Z11Kernel.E881
import Conway.Z11Kernel.L890

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_869 : rowOpen [337734] 4 267 7 17 [7] = true := by
  decide +kernel

theorem step_869_0 : step 0 [337734] 4 267 7 17 5 [7] = some (5, 267, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_869_1 : step 1 [337734] 4 267 7 17 5 [7] = some (5, 1563, 6, 16, 5, [5]) := by
  decide +kernel

theorem step_869_2 : step 2 [337734] 4 267 7 17 5 [7] = some (5, 2859, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_869_3 : step 3 [337734] 4 267 7 17 5 [7] = some (5, 4155, 4, 8, 5, [1]) := by
  decide +kernel

theorem step_869_4 : step 4 [337734] 4 267 7 17 5 [7] = none := by
  decide +kernel

theorem step_869_5 : step 5 [337734] 4 267 7 17 5 [7] = none := by
  decide +kernel

theorem shape_869 : search 187 [337734] 4 267 7 17 5 9 [7] =
    (((((search 186 [337734] 5 267 7 17 5 9 [7] ++ search 186 [337734] 5 1563 6 16 5 9 [5]) ++ search 186 [337734] 5 2859 5 13 5 9 [3]) ++ search 186 [337734] 5 4155 4 8 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_869]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_869_0, step_869_1, step_869_2, step_869_3, step_869_4, step_869_5]

theorem empty_869 : search 187 [337734] 4 267 7 17 5 9 [7] = [] := by
  rw [shape_869]
  rw [empty_870, leaf_880, empty_881, leaf_890]
  rfl
