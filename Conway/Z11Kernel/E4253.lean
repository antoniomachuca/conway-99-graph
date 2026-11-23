import Conway.Z11Kernel
import Conway.Z11Kernel.L4254
import Conway.Z11Kernel.E4255

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4253 : rowOpen [2015584, 5754674] 8 627698 1 1 [1, 3] = true := by
  decide +kernel

theorem step_4253_0 : step 0 [2015584, 5754674] 8 627698 1 1 5 [1, 3] = some (9, 627698, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_4253_1 : step 1 [2015584, 5754674] 8 627698 1 1 5 [1, 3] = some (9, 2307314, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_4253_2 : step 2 [2015584, 5754674] 8 627698 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_4253_3 : step 3 [2015584, 5754674] 8 627698 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_4253_4 : step 4 [2015584, 5754674] 8 627698 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_4253_5 : step 5 [2015584, 5754674] 8 627698 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_4253 : search 175 [2015584, 5754674] 8 627698 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5754674] 9 627698 1 1 5 9 [1, 3] ++ search 174 [2015584, 5754674] 9 2307314 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4253]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4253_0, step_4253_1, step_4253_2, step_4253_3, step_4253_4, step_4253_5]

theorem empty_4253 : search 175 [2015584, 5754674] 8 627698 1 1 5 9 [1, 3] = [] := by
  rw [shape_4253]
  rw [leaf_4254, empty_4255]
  rfl
