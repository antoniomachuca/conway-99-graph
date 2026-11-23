import Conway.Z11Kernel
import Conway.Z11Kernel.L7002
import Conway.Z11Kernel.E7003

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7001 : rowOpen [2015584, 5708234] 8 674138 1 1 [1, 3] = true := by
  decide +kernel

theorem step_7001_0 : step 0 [2015584, 5708234] 8 674138 1 1 5 [1, 3] = some (9, 674138, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_7001_1 : step 1 [2015584, 5708234] 8 674138 1 1 5 [1, 3] = some (9, 2353754, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7001_2 : step 2 [2015584, 5708234] 8 674138 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7001_3 : step 3 [2015584, 5708234] 8 674138 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7001_4 : step 4 [2015584, 5708234] 8 674138 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7001_5 : step 5 [2015584, 5708234] 8 674138 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_7001 : search 175 [2015584, 5708234] 8 674138 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5708234] 9 674138 1 1 5 9 [1, 3] ++ search 174 [2015584, 5708234] 9 2353754 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7001]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7001_0, step_7001_1, step_7001_2, step_7001_3, step_7001_4, step_7001_5]

theorem empty_7001 : search 175 [2015584, 5708234] 8 674138 1 1 5 9 [1, 3] = [] := by
  rw [shape_7001]
  rw [leaf_7002, empty_7003]
  rfl
