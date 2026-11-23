import Conway.Z11Kernel
import Conway.Z11Kernel.L8380
import Conway.Z11Kernel.L8381
import Conway.Z11Kernel.E8382
import Conway.Z11Kernel.L8403
import Conway.Z11Kernel.L8404
import Conway.Z11Kernel.L8405

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8379 : rowOpen [2015584, 3939194] 5 1514 10 28 [10, 12] = true := by
  decide +kernel

theorem step_8379_0 : step 0 [2015584, 3939194] 5 1514 10 28 5 [10, 12] = some (6, 1514, 10, 28, 5, [10, 12]) := by
  decide +kernel

theorem step_8379_1 : step 1 [2015584, 3939194] 5 1514 10 28 5 [10, 12] = some (6, 9290, 9, 27, 5, [9, 10]) := by
  decide +kernel

theorem step_8379_2 : step 2 [2015584, 3939194] 5 1514 10 28 5 [10, 12] = some (6, 17066, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_8379_3 : step 3 [2015584, 3939194] 5 1514 10 28 5 [10, 12] = some (6, 24842, 7, 19, 5, [7, 6]) := by
  decide +kernel

theorem step_8379_4 : step 4 [2015584, 3939194] 5 1514 10 28 5 [10, 12] = some (6, 32618, 6, 12, 5, [6, 4]) := by
  decide +kernel

theorem step_8379_5 : step 5 [2015584, 3939194] 5 1514 10 28 5 [10, 12] = some (6, 40394, 5, 3, 5, [5, 2]) := by
  decide +kernel

theorem shape_8379 : search 178 [2015584, 3939194] 5 1514 10 28 5 9 [10, 12] =
    (((((search 177 [2015584, 3939194] 6 1514 10 28 5 9 [10, 12] ++ search 177 [2015584, 3939194] 6 9290 9 27 5 9 [9, 10]) ++ search 177 [2015584, 3939194] 6 17066 8 24 5 9 [8, 8]) ++ search 177 [2015584, 3939194] 6 24842 7 19 5 9 [7, 6]) ++ search 177 [2015584, 3939194] 6 32618 6 12 5 9 [6, 4]) ++ search 177 [2015584, 3939194] 6 40394 5 3 5 9 [5, 2]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8379]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8379_0, step_8379_1, step_8379_2, step_8379_3, step_8379_4, step_8379_5]

theorem empty_8379 : search 178 [2015584, 3939194] 5 1514 10 28 5 9 [10, 12] = [] := by
  rw [shape_8379]
  rw [leaf_8380, leaf_8381, empty_8382, leaf_8403, leaf_8404, leaf_8405]
  rfl
