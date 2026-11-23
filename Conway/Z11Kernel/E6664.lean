import Conway.Z11Kernel
import Conway.Z11Kernel.L6665
import Conway.Z11Kernel.L6666
import Conway.Z11Kernel.L6667
import Conway.Z11Kernel.L6668
import Conway.Z11Kernel.L6669

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6664 : rowOpen [2015584, 680834] 6 9506 8 24 [8, 8] = true := by
  decide +kernel

theorem step_6664_0 : step 0 [2015584, 680834] 6 9506 8 24 5 [8, 8] = some (7, 9506, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_6664_1 : step 1 [2015584, 680834] 6 9506 8 24 5 [8, 8] = some (7, 56162, 7, 23, 5, [7, 6]) := by
  decide +kernel

theorem step_6664_2 : step 2 [2015584, 680834] 6 9506 8 24 5 [8, 8] = some (7, 102818, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_6664_3 : step 3 [2015584, 680834] 6 9506 8 24 5 [8, 8] = some (7, 149474, 5, 15, 5, [5, 2]) := by
  decide +kernel

theorem step_6664_4 : step 4 [2015584, 680834] 6 9506 8 24 5 [8, 8] = some (7, 196130, 4, 8, 5, [4, 0]) := by
  decide +kernel

theorem step_6664_5 : step 5 [2015584, 680834] 6 9506 8 24 5 [8, 8] = none := by
  decide +kernel

theorem shape_6664 : search 177 [2015584, 680834] 6 9506 8 24 5 9 [8, 8] =
    (((((search 176 [2015584, 680834] 7 9506 8 24 5 9 [8, 8] ++ search 176 [2015584, 680834] 7 56162 7 23 5 9 [7, 6]) ++ search 176 [2015584, 680834] 7 102818 6 20 5 9 [6, 4]) ++ search 176 [2015584, 680834] 7 149474 5 15 5 9 [5, 2]) ++ search 176 [2015584, 680834] 7 196130 4 8 5 9 [4, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6664]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6664_0, step_6664_1, step_6664_2, step_6664_3, step_6664_4, step_6664_5]

theorem empty_6664 : search 177 [2015584, 680834] 6 9506 8 24 5 9 [8, 8] = [] := by
  rw [shape_6664]
  rw [leaf_6665, leaf_6666, leaf_6667, leaf_6668, leaf_6669]
  rfl
