import Conway.Z11Kernel
import Conway.Z11Kernel.L7335
import Conway.Z11Kernel.L7336
import Conway.Z11Kernel.L7337
import Conway.Z11Kernel.L7338
import Conway.Z11Kernel.L7339

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7334 : rowOpen [2015584, 2669114, 5392874] 4 487 7 17 [7, 11, 17] = true := by
  decide +kernel

theorem step_7334_0 : step 0 [2015584, 2669114, 5392874] 4 487 7 17 5 [7, 11, 17] = some (5, 487, 7, 17, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_7334_1 : step 1 [2015584, 2669114, 5392874] 4 487 7 17 5 [7, 11, 17] = some (5, 1783, 6, 16, 5, [6, 10, 14]) := by
  decide +kernel

theorem step_7334_2 : step 2 [2015584, 2669114, 5392874] 4 487 7 17 5 [7, 11, 17] = some (5, 3079, 5, 13, 5, [5, 9, 11]) := by
  decide +kernel

theorem step_7334_3 : step 3 [2015584, 2669114, 5392874] 4 487 7 17 5 [7, 11, 17] = some (5, 4375, 4, 8, 5, [4, 8, 8]) := by
  decide +kernel

theorem step_7334_4 : step 4 [2015584, 2669114, 5392874] 4 487 7 17 5 [7, 11, 17] = some (5, 5671, 3, 1, 5, [3, 7, 5]) := by
  decide +kernel

theorem step_7334_5 : step 5 [2015584, 2669114, 5392874] 4 487 7 17 5 [7, 11, 17] = none := by
  decide +kernel

theorem shape_7334 : search 172 [2015584, 2669114, 5392874] 4 487 7 17 5 9 [7, 11, 17] =
    (((((search 171 [2015584, 2669114, 5392874] 5 487 7 17 5 9 [7, 11, 17] ++ search 171 [2015584, 2669114, 5392874] 5 1783 6 16 5 9 [6, 10, 14]) ++ search 171 [2015584, 2669114, 5392874] 5 3079 5 13 5 9 [5, 9, 11]) ++ search 171 [2015584, 2669114, 5392874] 5 4375 4 8 5 9 [4, 8, 8]) ++ search 171 [2015584, 2669114, 5392874] 5 5671 3 1 5 9 [3, 7, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7334]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7334_0, step_7334_1, step_7334_2, step_7334_3, step_7334_4, step_7334_5]

theorem empty_7334 : search 172 [2015584, 2669114, 5392874] 4 487 7 17 5 9 [7, 11, 17] = [] := by
  rw [shape_7334]
  rw [leaf_7335, leaf_7336, leaf_7337, leaf_7338, leaf_7339]
  rfl
