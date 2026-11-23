import Conway.Z11Kernel
import Conway.Z11Kernel.L4475
import Conway.Z11Kernel.L4476
import Conway.Z11Kernel.E4477
import Conway.Z11Kernel.L4564
import Conway.Z11Kernel.E4565

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4474 : rowOpen [2015584] 6 9506 8 24 [8] = true := by
  decide +kernel

theorem step_4474_0 : step 0 [2015584] 6 9506 8 24 5 [8] = some (7, 9506, 8, 24, 5, [8]) := by
  decide +kernel

theorem step_4474_1 : step 1 [2015584] 6 9506 8 24 5 [8] = some (7, 56162, 7, 23, 5, [7]) := by
  decide +kernel

theorem step_4474_2 : step 2 [2015584] 6 9506 8 24 5 [8] = some (7, 102818, 6, 20, 5, [6]) := by
  decide +kernel

theorem step_4474_3 : step 3 [2015584] 6 9506 8 24 5 [8] = some (7, 149474, 5, 15, 5, [5]) := by
  decide +kernel

theorem step_4474_4 : step 4 [2015584] 6 9506 8 24 5 [8] = some (7, 196130, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_4474_5 : step 5 [2015584] 6 9506 8 24 5 [8] = none := by
  decide +kernel

theorem shape_4474 : search 185 [2015584] 6 9506 8 24 5 9 [8] =
    (((((search 184 [2015584] 7 9506 8 24 5 9 [8] ++ search 184 [2015584] 7 56162 7 23 5 9 [7]) ++ search 184 [2015584] 7 102818 6 20 5 9 [6]) ++ search 184 [2015584] 7 149474 5 15 5 9 [5]) ++ search 184 [2015584] 7 196130 4 8 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4474]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4474_0, step_4474_1, step_4474_2, step_4474_3, step_4474_4, step_4474_5]

theorem empty_4474 : search 185 [2015584] 6 9506 8 24 5 9 [8] = [] := by
  rw [shape_4474]
  rw [leaf_4475, leaf_4476, empty_4477, leaf_4564, empty_4565]
  rfl
