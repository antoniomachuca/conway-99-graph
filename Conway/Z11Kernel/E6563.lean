import Conway.Z11Kernel
import Conway.Z11Kernel.L6564
import Conway.Z11Kernel.L6565
import Conway.Z11Kernel.L6566
import Conway.Z11Kernel.L6567
import Conway.Z11Kernel.E6568

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6563 : rowOpen [2015584, 3946754] 6 9506 8 24 [8, 8] = true := by
  decide +kernel

theorem step_6563_0 : step 0 [2015584, 3946754] 6 9506 8 24 5 [8, 8] = some (7, 9506, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_6563_1 : step 1 [2015584, 3946754] 6 9506 8 24 5 [8, 8] = some (7, 56162, 7, 23, 5, [7, 8]) := by
  decide +kernel

theorem step_6563_2 : step 2 [2015584, 3946754] 6 9506 8 24 5 [8, 8] = some (7, 102818, 6, 20, 5, [6, 8]) := by
  decide +kernel

theorem step_6563_3 : step 3 [2015584, 3946754] 6 9506 8 24 5 [8, 8] = some (7, 149474, 5, 15, 5, [5, 8]) := by
  decide +kernel

theorem step_6563_4 : step 4 [2015584, 3946754] 6 9506 8 24 5 [8, 8] = some (7, 196130, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_6563_5 : step 5 [2015584, 3946754] 6 9506 8 24 5 [8, 8] = none := by
  decide +kernel

theorem shape_6563 : search 177 [2015584, 3946754] 6 9506 8 24 5 9 [8, 8] =
    (((((search 176 [2015584, 3946754] 7 9506 8 24 5 9 [8, 8] ++ search 176 [2015584, 3946754] 7 56162 7 23 5 9 [7, 8]) ++ search 176 [2015584, 3946754] 7 102818 6 20 5 9 [6, 8]) ++ search 176 [2015584, 3946754] 7 149474 5 15 5 9 [5, 8]) ++ search 176 [2015584, 3946754] 7 196130 4 8 5 9 [4, 8]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6563]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6563_0, step_6563_1, step_6563_2, step_6563_3, step_6563_4, step_6563_5]

theorem empty_6563 : search 177 [2015584, 3946754] 6 9506 8 24 5 9 [8, 8] = [] := by
  rw [shape_6563]
  rw [leaf_6564, leaf_6565, leaf_6566, leaf_6567, empty_6568]
  rfl
