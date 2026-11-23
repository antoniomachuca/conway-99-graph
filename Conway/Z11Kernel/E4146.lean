import Conway.Z11Kernel
import Conway.Z11Kernel.L4147
import Conway.Z11Kernel.L4148
import Conway.Z11Kernel.L4149
import Conway.Z11Kernel.E4150

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4146 : rowOpen [2015584, 2353754] 8 669386 3 9 [3, 3] = true := by
  decide +kernel

theorem step_4146_0 : step 0 [2015584, 2353754] 8 669386 3 9 5 [3, 3] = some (9, 669386, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_4146_1 : step 1 [2015584, 2353754] 8 669386 3 9 5 [3, 3] = some (9, 2349002, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_4146_2 : step 2 [2015584, 2353754] 8 669386 3 9 5 [3, 3] = some (9, 4028618, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_4146_3 : step 3 [2015584, 2353754] 8 669386 3 9 5 [3, 3] = some (9, 5708234, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_4146_4 : step 4 [2015584, 2353754] 8 669386 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_4146_5 : step 5 [2015584, 2353754] 8 669386 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_4146 : search 175 [2015584, 2353754] 8 669386 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2353754] 9 669386 3 9 5 9 [3, 3] ++ search 174 [2015584, 2353754] 9 2349002 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2353754] 9 4028618 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2353754] 9 5708234 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4146]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4146_0, step_4146_1, step_4146_2, step_4146_3, step_4146_4, step_4146_5]

theorem empty_4146 : search 175 [2015584, 2353754] 8 669386 3 9 5 9 [3, 3] = [] := by
  rw [shape_4146]
  rw [leaf_4147, leaf_4148, leaf_4149, empty_4150]
  rfl
