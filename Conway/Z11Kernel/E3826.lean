import Conway.Z11Kernel
import Conway.Z11Kernel.L3827
import Conway.Z11Kernel.E3828

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3826 : rowOpen [2015584, 5392874] 8 989498 1 1 [1, 3] = true := by
  decide +kernel

theorem step_3826_0 : step 0 [2015584, 5392874] 8 989498 1 1 5 [1, 3] = some (9, 989498, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_3826_1 : step 1 [2015584, 5392874] 8 989498 1 1 5 [1, 3] = some (9, 2669114, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3826_2 : step 2 [2015584, 5392874] 8 989498 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_3826_3 : step 3 [2015584, 5392874] 8 989498 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_3826_4 : step 4 [2015584, 5392874] 8 989498 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_3826_5 : step 5 [2015584, 5392874] 8 989498 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_3826 : search 175 [2015584, 5392874] 8 989498 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5392874] 9 989498 1 1 5 9 [1, 3] ++ search 174 [2015584, 5392874] 9 2669114 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3826]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3826_0, step_3826_1, step_3826_2, step_3826_3, step_3826_4, step_3826_5]

theorem empty_3826 : search 175 [2015584, 5392874] 8 989498 1 1 5 9 [1, 3] = [] := by
  rw [shape_3826]
  rw [leaf_3827, empty_3828]
  rfl
