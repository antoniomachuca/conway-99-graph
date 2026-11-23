import Conway.Z11Kernel
import Conway.Z11Kernel.L2614
import Conway.Z11Kernel.L2615
import Conway.Z11Kernel.E2616
import Conway.Z11Kernel.L2638

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2613 : rowOpen [2015584] 6 27218 6 12 [6] = true := by
  decide +kernel

theorem step_2613_0 : step 0 [2015584] 6 27218 6 12 5 [6] = some (7, 27218, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_2613_1 : step 1 [2015584] 6 27218 6 12 5 [6] = some (7, 73874, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_2613_2 : step 2 [2015584] 6 27218 6 12 5 [6] = some (7, 120530, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_2613_3 : step 3 [2015584] 6 27218 6 12 5 [6] = some (7, 167186, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_2613_4 : step 4 [2015584] 6 27218 6 12 5 [6] = none := by
  decide +kernel

theorem step_2613_5 : step 5 [2015584] 6 27218 6 12 5 [6] = none := by
  decide +kernel

theorem shape_2613 : search 185 [2015584] 6 27218 6 12 5 9 [6] =
    (((((search 184 [2015584] 7 27218 6 12 5 9 [6] ++ search 184 [2015584] 7 73874 5 11 5 9 [5]) ++ search 184 [2015584] 7 120530 4 8 5 9 [4]) ++ search 184 [2015584] 7 167186 3 3 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2613]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2613_0, step_2613_1, step_2613_2, step_2613_3, step_2613_4, step_2613_5]

theorem empty_2613 : search 185 [2015584] 6 27218 6 12 5 9 [6] = [] := by
  rw [shape_2613]
  rw [leaf_2614, leaf_2615, empty_2616, leaf_2638]
  rfl
