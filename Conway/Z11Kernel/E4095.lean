import Conway.Z11Kernel
import Conway.Z11Kernel.L4096
import Conway.Z11Kernel.L4097
import Conway.Z11Kernel.L4098
import Conway.Z11Kernel.E4099

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4095 : rowOpen [2015584, 3753434] 7 109514 5 13 [5, 7] = true := by
  decide +kernel

theorem step_4095_0 : step 0 [2015584, 3753434] 7 109514 5 13 5 [5, 7] = some (8, 109514, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4095_1 : step 1 [2015584, 3753434] 7 109514 5 13 5 [5, 7] = some (8, 389450, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_4095_2 : step 2 [2015584, 3753434] 7 109514 5 13 5 [5, 7] = some (8, 669386, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_4095_3 : step 3 [2015584, 3753434] 7 109514 5 13 5 [5, 7] = some (8, 949322, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4095_4 : step 4 [2015584, 3753434] 7 109514 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_4095_5 : step 5 [2015584, 3753434] 7 109514 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_4095 : search 176 [2015584, 3753434] 7 109514 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 3753434] 8 109514 5 13 5 9 [5, 7] ++ search 175 [2015584, 3753434] 8 389450 4 12 5 9 [4, 6]) ++ search 175 [2015584, 3753434] 8 669386 3 9 5 9 [3, 5]) ++ search 175 [2015584, 3753434] 8 949322 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4095]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4095_0, step_4095_1, step_4095_2, step_4095_3, step_4095_4, step_4095_5]

theorem empty_4095 : search 176 [2015584, 3753434] 7 109514 5 13 5 9 [5, 7] = [] := by
  rw [shape_4095]
  rw [leaf_4096, leaf_4097, leaf_4098, empty_4099]
  rfl
