import Conway.Z11Kernel
import Conway.Z11Kernel.L645
import Conway.Z11Kernel.L646
import Conway.Z11Kernel.L647
import Conway.Z11Kernel.L648
import Conway.Z11Kernel.L649

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_644 : rowOpen [337734] 4 651 8 16 [10] = true := by
  decide +kernel

theorem step_644_0 : step 0 [337734] 4 651 8 16 5 [10] = some (5, 651, 8, 16, 5, [10]) := by
  decide +kernel

theorem step_644_1 : step 1 [337734] 4 651 8 16 5 [10] = some (5, 1947, 7, 15, 5, [8]) := by
  decide +kernel

theorem step_644_2 : step 2 [337734] 4 651 8 16 5 [10] = some (5, 3243, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_644_3 : step 3 [337734] 4 651 8 16 5 [10] = some (5, 4539, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_644_4 : step 4 [337734] 4 651 8 16 5 [10] = some (5, 5835, 4, 0, 5, [2]) := by
  decide +kernel

theorem step_644_5 : step 5 [337734] 4 651 8 16 5 [10] = none := by
  decide +kernel

theorem shape_644 : search 187 [337734] 4 651 8 16 5 9 [10] =
    (((((search 186 [337734] 5 651 8 16 5 9 [10] ++ search 186 [337734] 5 1947 7 15 5 9 [8]) ++ search 186 [337734] 5 3243 6 12 5 9 [6]) ++ search 186 [337734] 5 4539 5 7 5 9 [4]) ++ search 186 [337734] 5 5835 4 0 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_644]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_644_0, step_644_1, step_644_2, step_644_3, step_644_4, step_644_5]

theorem empty_644 : search 187 [337734] 4 651 8 16 5 9 [10] = [] := by
  rw [shape_644]
  rw [leaf_645, leaf_646, leaf_647, leaf_648, leaf_649]
  rfl
