import Conway.Z11Kernel
import Conway.Z11Kernel.L8732
import Conway.Z11Kernel.L8733
import Conway.Z11Kernel.L8734
import Conway.Z11Kernel.L8735
import Conway.Z11Kernel.L8736
import Conway.Z11Kernel.L8737

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8731 : rowOpen [2015584, 3704834] 4 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_8731_0 : step 0 [2015584, 3704834] 4 2 12 30 5 [12, 18] = some (5, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_8731_1 : step 1 [2015584, 3704834] 4 2 12 30 5 [12, 18] = some (5, 1298, 11, 29, 5, [11, 16]) := by
  decide +kernel

theorem step_8731_2 : step 2 [2015584, 3704834] 4 2 12 30 5 [12, 18] = some (5, 2594, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_8731_3 : step 3 [2015584, 3704834] 4 2 12 30 5 [12, 18] = some (5, 3890, 9, 21, 5, [9, 12]) := by
  decide +kernel

theorem step_8731_4 : step 4 [2015584, 3704834] 4 2 12 30 5 [12, 18] = some (5, 5186, 8, 14, 5, [8, 10]) := by
  decide +kernel

theorem step_8731_5 : step 5 [2015584, 3704834] 4 2 12 30 5 [12, 18] = some (5, 6482, 7, 5, 5, [7, 8]) := by
  decide +kernel

theorem shape_8731 : search 179 [2015584, 3704834] 4 2 12 30 5 9 [12, 18] =
    (((((search 178 [2015584, 3704834] 5 2 12 30 5 9 [12, 18] ++ search 178 [2015584, 3704834] 5 1298 11 29 5 9 [11, 16]) ++ search 178 [2015584, 3704834] 5 2594 10 26 5 9 [10, 14]) ++ search 178 [2015584, 3704834] 5 3890 9 21 5 9 [9, 12]) ++ search 178 [2015584, 3704834] 5 5186 8 14 5 9 [8, 10]) ++ search 178 [2015584, 3704834] 5 6482 7 5 5 9 [7, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8731]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8731_0, step_8731_1, step_8731_2, step_8731_3, step_8731_4, step_8731_5]

theorem empty_8731 : search 179 [2015584, 3704834] 4 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_8731]
  rw [leaf_8732, leaf_8733, leaf_8734, leaf_8735, leaf_8736, leaf_8737]
  rfl
