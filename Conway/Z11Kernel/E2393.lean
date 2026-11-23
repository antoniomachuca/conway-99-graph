import Conway.Z11Kernel
import Conway.Z11Kernel.E2394
import Conway.Z11Kernel.E8778
import Conway.Z11Kernel.E8785
import Conway.Z11Kernel.L8792
import Conway.Z11Kernel.L8793
import Conway.Z11Kernel.L8794

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2393 : rowOpen [2015584] 2 2 12 30 [12] = true := by
  decide +kernel

theorem step_2393_0 : step 0 [2015584] 2 2 12 30 5 [12] = some (3, 2, 12, 30, 5, [12]) := by
  decide +kernel

theorem step_2393_1 : step 1 [2015584] 2 2 12 30 5 [12] = some (3, 38, 11, 29, 5, [10]) := by
  decide +kernel

theorem step_2393_2 : step 2 [2015584] 2 2 12 30 5 [12] = some (3, 74, 10, 26, 5, [8]) := by
  decide +kernel

theorem step_2393_3 : step 3 [2015584] 2 2 12 30 5 [12] = some (3, 110, 9, 21, 5, [6]) := by
  decide +kernel

theorem step_2393_4 : step 4 [2015584] 2 2 12 30 5 [12] = some (3, 146, 8, 14, 5, [4]) := by
  decide +kernel

theorem step_2393_5 : step 5 [2015584] 2 2 12 30 5 [12] = some (3, 182, 7, 5, 5, [2]) := by
  decide +kernel

theorem shape_2393 : search 189 [2015584] 2 2 12 30 5 9 [12] =
    (((((search 188 [2015584] 3 2 12 30 5 9 [12] ++ search 188 [2015584] 3 38 11 29 5 9 [10]) ++ search 188 [2015584] 3 74 10 26 5 9 [8]) ++ search 188 [2015584] 3 110 9 21 5 9 [6]) ++ search 188 [2015584] 3 146 8 14 5 9 [4]) ++ search 188 [2015584] 3 182 7 5 5 9 [2]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2393]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2393_0, step_2393_1, step_2393_2, step_2393_3, step_2393_4, step_2393_5]

theorem empty_2393 : search 189 [2015584] 2 2 12 30 5 9 [12] = [] := by
  rw [shape_2393]
  rw [empty_2394, empty_8778, empty_8785, leaf_8792, leaf_8793, leaf_8794]
  rfl
