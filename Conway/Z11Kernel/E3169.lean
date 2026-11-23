import Conway.Z11Kernel
import Conway.Z11Kernel.L3170
import Conway.Z11Kernel.L3171
import Conway.Z11Kernel.E3172

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3169 : rowOpen [2015584, 4116314] 8 586442 2 4 [2, 4] = true := by
  decide +kernel

theorem step_3169_0 : step 0 [2015584, 4116314] 8 586442 2 4 5 [2, 4] = some (9, 586442, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3169_1 : step 1 [2015584, 4116314] 8 586442 2 4 5 [2, 4] = some (9, 2266058, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_3169_2 : step 2 [2015584, 4116314] 8 586442 2 4 5 [2, 4] = some (9, 3945674, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3169_3 : step 3 [2015584, 4116314] 8 586442 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3169_4 : step 4 [2015584, 4116314] 8 586442 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3169_5 : step 5 [2015584, 4116314] 8 586442 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_3169 : search 175 [2015584, 4116314] 8 586442 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4116314] 9 586442 2 4 5 9 [2, 4] ++ search 174 [2015584, 4116314] 9 2266058 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4116314] 9 3945674 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3169]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3169_0, step_3169_1, step_3169_2, step_3169_3, step_3169_4, step_3169_5]

theorem empty_3169 : search 175 [2015584, 4116314] 8 586442 2 4 5 9 [2, 4] = [] := by
  rw [shape_3169]
  rw [leaf_3170, leaf_3171, empty_3172]
  rfl
