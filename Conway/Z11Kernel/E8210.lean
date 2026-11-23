import Conway.Z11Kernel
import Conway.Z11Kernel.L8211
import Conway.Z11Kernel.L8212
import Conway.Z11Kernel.L8213
import Conway.Z11Kernel.E8214
import Conway.Z11Kernel.L8239
import Conway.Z11Kernel.L8240

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8210 : rowOpen [2015584, 5377754] 5 1514 10 28 [10, 12] = true := by
  decide +kernel

theorem step_8210_0 : step 0 [2015584, 5377754] 5 1514 10 28 5 [10, 12] = some (6, 1514, 10, 28, 5, [10, 12]) := by
  decide +kernel

theorem step_8210_1 : step 1 [2015584, 5377754] 5 1514 10 28 5 [10, 12] = some (6, 9290, 9, 27, 5, [9, 11]) := by
  decide +kernel

theorem step_8210_2 : step 2 [2015584, 5377754] 5 1514 10 28 5 [10, 12] = some (6, 17066, 8, 24, 5, [8, 10]) := by
  decide +kernel

theorem step_8210_3 : step 3 [2015584, 5377754] 5 1514 10 28 5 [10, 12] = some (6, 24842, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_8210_4 : step 4 [2015584, 5377754] 5 1514 10 28 5 [10, 12] = some (6, 32618, 6, 12, 5, [6, 8]) := by
  decide +kernel

theorem step_8210_5 : step 5 [2015584, 5377754] 5 1514 10 28 5 [10, 12] = some (6, 40394, 5, 3, 5, [5, 7]) := by
  decide +kernel

theorem shape_8210 : search 178 [2015584, 5377754] 5 1514 10 28 5 9 [10, 12] =
    (((((search 177 [2015584, 5377754] 6 1514 10 28 5 9 [10, 12] ++ search 177 [2015584, 5377754] 6 9290 9 27 5 9 [9, 11]) ++ search 177 [2015584, 5377754] 6 17066 8 24 5 9 [8, 10]) ++ search 177 [2015584, 5377754] 6 24842 7 19 5 9 [7, 9]) ++ search 177 [2015584, 5377754] 6 32618 6 12 5 9 [6, 8]) ++ search 177 [2015584, 5377754] 6 40394 5 3 5 9 [5, 7]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8210]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8210_0, step_8210_1, step_8210_2, step_8210_3, step_8210_4, step_8210_5]

theorem empty_8210 : search 178 [2015584, 5377754] 5 1514 10 28 5 9 [10, 12] = [] := by
  rw [shape_8210]
  rw [leaf_8211, leaf_8212, leaf_8213, empty_8214, leaf_8239, leaf_8240]
  rfl
