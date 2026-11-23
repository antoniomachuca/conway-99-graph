import Conway.Z11Kernel
import Conway.Z11Kernel.L871
import Conway.Z11Kernel.L872
import Conway.Z11Kernel.E873
import Conway.Z11Kernel.L878
import Conway.Z11Kernel.L879

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_870 : rowOpen [337734] 5 267 7 17 [7] = true := by
  decide +kernel

theorem step_870_0 : step 0 [337734] 5 267 7 17 5 [7] = some (6, 267, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_870_1 : step 1 [337734] 5 267 7 17 5 [7] = some (6, 8043, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_870_2 : step 2 [337734] 5 267 7 17 5 [7] = some (6, 15819, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_870_3 : step 3 [337734] 5 267 7 17 5 [7] = some (6, 23595, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_870_4 : step 4 [337734] 5 267 7 17 5 [7] = some (6, 31371, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_870_5 : step 5 [337734] 5 267 7 17 5 [7] = none := by
  decide +kernel

theorem shape_870 : search 186 [337734] 5 267 7 17 5 9 [7] =
    (((((search 185 [337734] 6 267 7 17 5 9 [7] ++ search 185 [337734] 6 8043 6 16 5 9 [6]) ++ search 185 [337734] 6 15819 5 13 5 9 [5]) ++ search 185 [337734] 6 23595 4 8 5 9 [4]) ++ search 185 [337734] 6 31371 3 1 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_870]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_870_0, step_870_1, step_870_2, step_870_3, step_870_4, step_870_5]

theorem empty_870 : search 186 [337734] 5 267 7 17 5 9 [7] = [] := by
  rw [shape_870]
  rw [leaf_871, leaf_872, empty_873, leaf_878, leaf_879]
  rfl
