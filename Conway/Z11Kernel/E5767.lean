import Conway.Z11Kernel
import Conway.Z11Kernel.L5768
import Conway.Z11Kernel.L5769
import Conway.Z11Kernel.E5770

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5767 : rowOpen [2015584] 8 866162 2 4 [2] = true := by
  decide +kernel

theorem step_5767_0 : step 0 [2015584] 8 866162 2 4 5 [2] = some (9, 866162, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_5767_1 : step 1 [2015584] 8 866162 2 4 5 [2] = some (9, 2545778, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_5767_2 : step 2 [2015584] 8 866162 2 4 5 [2] = some (9, 4225394, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5767_3 : step 3 [2015584] 8 866162 2 4 5 [2] = none := by
  decide +kernel

theorem step_5767_4 : step 4 [2015584] 8 866162 2 4 5 [2] = none := by
  decide +kernel

theorem step_5767_5 : step 5 [2015584] 8 866162 2 4 5 [2] = none := by
  decide +kernel

theorem shape_5767 : search 183 [2015584] 8 866162 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 866162 2 4 5 9 [2] ++ search 182 [2015584] 9 2545778 1 3 5 9 [1]) ++ search 182 [2015584] 9 4225394 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5767]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5767_0, step_5767_1, step_5767_2, step_5767_3, step_5767_4, step_5767_5]

theorem empty_5767 : search 183 [2015584] 8 866162 2 4 5 9 [2] = [] := by
  rw [shape_5767]
  rw [leaf_5768, leaf_5769, empty_5770]
  rfl
