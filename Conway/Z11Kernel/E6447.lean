import Conway.Z11Kernel
import Conway.Z11Kernel.L6448
import Conway.Z11Kernel.E6449

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6447 : rowOpen [2015584, 952994] 7 110594 5 17 [5, 3] = true := by
  decide +kernel

theorem step_6447_0 : step 0 [2015584, 952994] 7 110594 5 17 5 [5, 3] = some (8, 110594, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_6447_1 : step 1 [2015584, 952994] 7 110594 5 17 5 [5, 3] = some (8, 390530, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_6447_2 : step 2 [2015584, 952994] 7 110594 5 17 5 [5, 3] = none := by
  decide +kernel

theorem step_6447_3 : step 3 [2015584, 952994] 7 110594 5 17 5 [5, 3] = none := by
  decide +kernel

theorem step_6447_4 : step 4 [2015584, 952994] 7 110594 5 17 5 [5, 3] = none := by
  decide +kernel

theorem step_6447_5 : step 5 [2015584, 952994] 7 110594 5 17 5 [5, 3] = none := by
  decide +kernel

theorem shape_6447 : search 176 [2015584, 952994] 7 110594 5 17 5 9 [5, 3] =
    (((((search 175 [2015584, 952994] 8 110594 5 17 5 9 [5, 3] ++ search 175 [2015584, 952994] 8 390530 4 16 5 9 [4, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6447]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6447_0, step_6447_1, step_6447_2, step_6447_3, step_6447_4, step_6447_5]

theorem empty_6447 : search 176 [2015584, 952994] 7 110594 5 17 5 9 [5, 3] = [] := by
  rw [shape_6447]
  rw [leaf_6448, empty_6449]
  rfl
