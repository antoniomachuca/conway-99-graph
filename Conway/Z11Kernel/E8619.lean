import Conway.Z11Kernel
import Conway.Z11Kernel.L8620
import Conway.Z11Kernel.L8621
import Conway.Z11Kernel.L8622
import Conway.Z11Kernel.L8623
import Conway.Z11Kernel.L8624
import Conway.Z11Kernel.L8625

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8619 : rowOpen [2015584, 3750194] 4 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_8619_0 : step 0 [2015584, 3750194] 4 2 12 30 5 [12, 18] = some (5, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_8619_1 : step 1 [2015584, 3750194] 4 2 12 30 5 [12, 18] = some (5, 1298, 11, 29, 5, [11, 17]) := by
  decide +kernel

theorem step_8619_2 : step 2 [2015584, 3750194] 4 2 12 30 5 [12, 18] = some (5, 2594, 10, 26, 5, [10, 16]) := by
  decide +kernel

theorem step_8619_3 : step 3 [2015584, 3750194] 4 2 12 30 5 [12, 18] = some (5, 3890, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_8619_4 : step 4 [2015584, 3750194] 4 2 12 30 5 [12, 18] = some (5, 5186, 8, 14, 5, [8, 14]) := by
  decide +kernel

theorem step_8619_5 : step 5 [2015584, 3750194] 4 2 12 30 5 [12, 18] = some (5, 6482, 7, 5, 5, [7, 13]) := by
  decide +kernel

theorem shape_8619 : search 179 [2015584, 3750194] 4 2 12 30 5 9 [12, 18] =
    (((((search 178 [2015584, 3750194] 5 2 12 30 5 9 [12, 18] ++ search 178 [2015584, 3750194] 5 1298 11 29 5 9 [11, 17]) ++ search 178 [2015584, 3750194] 5 2594 10 26 5 9 [10, 16]) ++ search 178 [2015584, 3750194] 5 3890 9 21 5 9 [9, 15]) ++ search 178 [2015584, 3750194] 5 5186 8 14 5 9 [8, 14]) ++ search 178 [2015584, 3750194] 5 6482 7 5 5 9 [7, 13]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8619]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8619_0, step_8619_1, step_8619_2, step_8619_3, step_8619_4, step_8619_5]

theorem empty_8619 : search 179 [2015584, 3750194] 4 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_8619]
  rw [leaf_8620, leaf_8621, leaf_8622, leaf_8623, leaf_8624, leaf_8625]
  rfl
