import Conway.Z11Kernel
import Conway.Z11Kernel.E8367
import Conway.Z11Kernel.L8421
import Conway.Z11Kernel.E8422

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8366 : rowOpen [2015584] 6 20090 4 8 [4] = true := by
  decide +kernel

theorem step_8366_0 : step 0 [2015584] 6 20090 4 8 5 [4] = some (7, 20090, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_8366_1 : step 1 [2015584] 6 20090 4 8 5 [4] = some (7, 66746, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_8366_2 : step 2 [2015584] 6 20090 4 8 5 [4] = some (7, 113402, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8366_3 : step 3 [2015584] 6 20090 4 8 5 [4] = none := by
  decide +kernel

theorem step_8366_4 : step 4 [2015584] 6 20090 4 8 5 [4] = none := by
  decide +kernel

theorem step_8366_5 : step 5 [2015584] 6 20090 4 8 5 [4] = none := by
  decide +kernel

theorem shape_8366 : search 185 [2015584] 6 20090 4 8 5 9 [4] =
    (((((search 184 [2015584] 7 20090 4 8 5 9 [4] ++ search 184 [2015584] 7 66746 3 7 5 9 [3]) ++ search 184 [2015584] 7 113402 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8366]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8366_0, step_8366_1, step_8366_2, step_8366_3, step_8366_4, step_8366_5]

theorem empty_8366 : search 185 [2015584] 6 20090 4 8 5 9 [4] = [] := by
  rw [shape_8366]
  rw [empty_8367, leaf_8421, empty_8422]
  rfl
