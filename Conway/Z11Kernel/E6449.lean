import Conway.Z11Kernel
import Conway.Z11Kernel.L6450
import Conway.Z11Kernel.L6451
import Conway.Z11Kernel.L6452
import Conway.Z11Kernel.L6453
import Conway.Z11Kernel.E6454

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6449 : rowOpen [2015584, 952994] 8 390530 4 16 [4, 0] = true := by
  decide +kernel

theorem step_6449_0 : step 0 [2015584, 952994] 8 390530 4 16 5 [4, 0] = some (9, 390530, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_6449_1 : step 1 [2015584, 952994] 8 390530 4 16 5 [4, 0] = some (9, 2070146, 3, 15, 5, [3, 0]) := by
  decide +kernel

theorem step_6449_2 : step 2 [2015584, 952994] 8 390530 4 16 5 [4, 0] = some (9, 3749762, 2, 12, 5, [2, 0]) := by
  decide +kernel

theorem step_6449_3 : step 3 [2015584, 952994] 8 390530 4 16 5 [4, 0] = some (9, 5429378, 1, 7, 5, [1, 0]) := by
  decide +kernel

theorem step_6449_4 : step 4 [2015584, 952994] 8 390530 4 16 5 [4, 0] = some (9, 7108994, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6449_5 : step 5 [2015584, 952994] 8 390530 4 16 5 [4, 0] = none := by
  decide +kernel

theorem shape_6449 : search 175 [2015584, 952994] 8 390530 4 16 5 9 [4, 0] =
    (((((search 174 [2015584, 952994] 9 390530 4 16 5 9 [4, 0] ++ search 174 [2015584, 952994] 9 2070146 3 15 5 9 [3, 0]) ++ search 174 [2015584, 952994] 9 3749762 2 12 5 9 [2, 0]) ++ search 174 [2015584, 952994] 9 5429378 1 7 5 9 [1, 0]) ++ search 174 [2015584, 952994] 9 7108994 0 0 5 9 [0, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6449]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6449_0, step_6449_1, step_6449_2, step_6449_3, step_6449_4, step_6449_5]

theorem empty_6449 : search 175 [2015584, 952994] 8 390530 4 16 5 9 [4, 0] = [] := by
  rw [shape_6449]
  rw [leaf_6450, leaf_6451, leaf_6452, leaf_6453, empty_6454]
  rfl
