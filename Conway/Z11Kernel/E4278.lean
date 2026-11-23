import Conway.Z11Kernel
import Conway.Z11Kernel.L4279
import Conway.Z11Kernel.L4280
import Conway.Z11Kernel.E4281
import Conway.Z11Kernel.L4310
import Conway.Z11Kernel.L4311
import Conway.Z11Kernel.L4312

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4278 : rowOpen [2015584, 4354994] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_4278_0 : step 0 [2015584, 4354994] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_4278_1 : step 1 [2015584, 4354994] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 16]) := by
  decide +kernel

theorem step_4278_2 : step 2 [2015584, 4354994] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_4278_3 : step 3 [2015584, 4354994] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 12]) := by
  decide +kernel

theorem step_4278_4 : step 4 [2015584, 4354994] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 10]) := by
  decide +kernel

theorem step_4278_5 : step 5 [2015584, 4354994] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 8]) := by
  decide +kernel

theorem shape_4278 : search 180 [2015584, 4354994] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 4354994] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 4354994] 4 218 11 29 5 9 [11, 16]) ++ search 179 [2015584, 4354994] 4 434 10 26 5 9 [10, 14]) ++ search 179 [2015584, 4354994] 4 650 9 21 5 9 [9, 12]) ++ search 179 [2015584, 4354994] 4 866 8 14 5 9 [8, 10]) ++ search 179 [2015584, 4354994] 4 1082 7 5 5 9 [7, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4278]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4278_0, step_4278_1, step_4278_2, step_4278_3, step_4278_4, step_4278_5]

theorem empty_4278 : search 180 [2015584, 4354994] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_4278]
  rw [leaf_4279, leaf_4280, empty_4281, leaf_4310, leaf_4311, leaf_4312]
  rfl
