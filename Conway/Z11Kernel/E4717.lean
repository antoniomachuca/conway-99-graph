import Conway.Z11Kernel
import Conway.Z11Kernel.L4718
import Conway.Z11Kernel.L4719
import Conway.Z11Kernel.E4720
import Conway.Z11Kernel.L4745
import Conway.Z11Kernel.L4746
import Conway.Z11Kernel.L4747

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4717 : rowOpen [2015584, 7108994] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_4717_0 : step 0 [2015584, 7108994] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_4717_1 : step 1 [2015584, 7108994] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 16]) := by
  decide +kernel

theorem step_4717_2 : step 2 [2015584, 7108994] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_4717_3 : step 3 [2015584, 7108994] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 12]) := by
  decide +kernel

theorem step_4717_4 : step 4 [2015584, 7108994] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 10]) := by
  decide +kernel

theorem step_4717_5 : step 5 [2015584, 7108994] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 8]) := by
  decide +kernel

theorem shape_4717 : search 180 [2015584, 7108994] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 7108994] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 7108994] 4 218 11 29 5 9 [11, 16]) ++ search 179 [2015584, 7108994] 4 434 10 26 5 9 [10, 14]) ++ search 179 [2015584, 7108994] 4 650 9 21 5 9 [9, 12]) ++ search 179 [2015584, 7108994] 4 866 8 14 5 9 [8, 10]) ++ search 179 [2015584, 7108994] 4 1082 7 5 5 9 [7, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4717]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4717_0, step_4717_1, step_4717_2, step_4717_3, step_4717_4, step_4717_5]

theorem empty_4717 : search 180 [2015584, 7108994] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_4717]
  rw [leaf_4718, leaf_4719, empty_4720, leaf_4745, leaf_4746, leaf_4747]
  rfl
