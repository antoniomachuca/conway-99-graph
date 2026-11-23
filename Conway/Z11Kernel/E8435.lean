import Conway.Z11Kernel
import Conway.Z11Kernel.L8436
import Conway.Z11Kernel.L8437
import Conway.Z11Kernel.E8438
import Conway.Z11Kernel.L8456
import Conway.Z11Kernel.L8457

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8435 : rowOpen [2015584, 3472634] 6 17066 8 24 [8, 8] = true := by
  decide +kernel

theorem step_8435_0 : step 0 [2015584, 3472634] 6 17066 8 24 5 [8, 8] = some (7, 17066, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_8435_1 : step 1 [2015584, 3472634] 6 17066 8 24 5 [8, 8] = some (7, 63722, 7, 23, 5, [7, 6]) := by
  decide +kernel

theorem step_8435_2 : step 2 [2015584, 3472634] 6 17066 8 24 5 [8, 8] = some (7, 110378, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_8435_3 : step 3 [2015584, 3472634] 6 17066 8 24 5 [8, 8] = some (7, 157034, 5, 15, 5, [5, 2]) := by
  decide +kernel

theorem step_8435_4 : step 4 [2015584, 3472634] 6 17066 8 24 5 [8, 8] = some (7, 203690, 4, 8, 5, [4, 0]) := by
  decide +kernel

theorem step_8435_5 : step 5 [2015584, 3472634] 6 17066 8 24 5 [8, 8] = none := by
  decide +kernel

theorem shape_8435 : search 177 [2015584, 3472634] 6 17066 8 24 5 9 [8, 8] =
    (((((search 176 [2015584, 3472634] 7 17066 8 24 5 9 [8, 8] ++ search 176 [2015584, 3472634] 7 63722 7 23 5 9 [7, 6]) ++ search 176 [2015584, 3472634] 7 110378 6 20 5 9 [6, 4]) ++ search 176 [2015584, 3472634] 7 157034 5 15 5 9 [5, 2]) ++ search 176 [2015584, 3472634] 7 203690 4 8 5 9 [4, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8435]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8435_0, step_8435_1, step_8435_2, step_8435_3, step_8435_4, step_8435_5]

theorem empty_8435 : search 177 [2015584, 3472634] 6 17066 8 24 5 9 [8, 8] = [] := by
  rw [shape_8435]
  rw [leaf_8436, leaf_8437, empty_8438, leaf_8456, leaf_8457]
  rfl
