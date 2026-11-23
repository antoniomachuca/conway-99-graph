import Conway.Z11Kernel
import Conway.Z11Kernel.L6615
import Conway.Z11Kernel.L6616
import Conway.Z11Kernel.E6617
import Conway.Z11Kernel.L6636
import Conway.Z11Kernel.L6637

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6614 : rowOpen [2015584, 3480194] 6 9506 8 24 [8, 8] = true := by
  decide +kernel

theorem step_6614_0 : step 0 [2015584, 3480194] 6 9506 8 24 5 [8, 8] = some (7, 9506, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_6614_1 : step 1 [2015584, 3480194] 6 9506 8 24 5 [8, 8] = some (7, 56162, 7, 23, 5, [7, 6]) := by
  decide +kernel

theorem step_6614_2 : step 2 [2015584, 3480194] 6 9506 8 24 5 [8, 8] = some (7, 102818, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_6614_3 : step 3 [2015584, 3480194] 6 9506 8 24 5 [8, 8] = some (7, 149474, 5, 15, 5, [5, 2]) := by
  decide +kernel

theorem step_6614_4 : step 4 [2015584, 3480194] 6 9506 8 24 5 [8, 8] = some (7, 196130, 4, 8, 5, [4, 0]) := by
  decide +kernel

theorem step_6614_5 : step 5 [2015584, 3480194] 6 9506 8 24 5 [8, 8] = none := by
  decide +kernel

theorem shape_6614 : search 177 [2015584, 3480194] 6 9506 8 24 5 9 [8, 8] =
    (((((search 176 [2015584, 3480194] 7 9506 8 24 5 9 [8, 8] ++ search 176 [2015584, 3480194] 7 56162 7 23 5 9 [7, 6]) ++ search 176 [2015584, 3480194] 7 102818 6 20 5 9 [6, 4]) ++ search 176 [2015584, 3480194] 7 149474 5 15 5 9 [5, 2]) ++ search 176 [2015584, 3480194] 7 196130 4 8 5 9 [4, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6614]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6614_0, step_6614_1, step_6614_2, step_6614_3, step_6614_4, step_6614_5]

theorem empty_6614 : search 177 [2015584, 3480194] 6 9506 8 24 5 9 [8, 8] = [] := by
  rw [shape_6614]
  rw [leaf_6615, leaf_6616, empty_6617, leaf_6636, leaf_6637]
  rfl
