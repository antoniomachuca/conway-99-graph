import Conway.Z11Kernel
import Conway.Z11Kernel.L751
import Conway.Z11Kernel.L752
import Conway.Z11Kernel.L753
import Conway.Z11Kernel.L754
import Conway.Z11Kernel.L755

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_750 : rowOpen [337734] 4 111 8 16 [10] = true := by
  decide +kernel

theorem step_750_0 : step 0 [337734] 4 111 8 16 5 [10] = some (5, 111, 8, 16, 5, [10]) := by
  decide +kernel

theorem step_750_1 : step 1 [337734] 4 111 8 16 5 [10] = some (5, 1407, 7, 15, 5, [8]) := by
  decide +kernel

theorem step_750_2 : step 2 [337734] 4 111 8 16 5 [10] = some (5, 2703, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_750_3 : step 3 [337734] 4 111 8 16 5 [10] = some (5, 3999, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_750_4 : step 4 [337734] 4 111 8 16 5 [10] = some (5, 5295, 4, 0, 5, [2]) := by
  decide +kernel

theorem step_750_5 : step 5 [337734] 4 111 8 16 5 [10] = none := by
  decide +kernel

theorem shape_750 : search 187 [337734] 4 111 8 16 5 9 [10] =
    (((((search 186 [337734] 5 111 8 16 5 9 [10] ++ search 186 [337734] 5 1407 7 15 5 9 [8]) ++ search 186 [337734] 5 2703 6 12 5 9 [6]) ++ search 186 [337734] 5 3999 5 7 5 9 [4]) ++ search 186 [337734] 5 5295 4 0 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_750]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_750_0, step_750_1, step_750_2, step_750_3, step_750_4, step_750_5]

theorem empty_750 : search 187 [337734] 4 111 8 16 5 9 [10] = [] := by
  rw [shape_750]
  rw [leaf_751, leaf_752, leaf_753, leaf_754, leaf_755]
  rfl
