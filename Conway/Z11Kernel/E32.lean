import Conway.Z11Kernel
import Conway.Z11Kernel.L33
import Conway.Z11Kernel.L34
import Conway.Z11Kernel.L35
import Conway.Z11Kernel.L36

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_32 : rowOpen [112014] 5 3927 7 15 [10] = true := by
  decide +kernel

theorem step_32_0 : step 0 [112014] 5 3927 7 15 5 [10] = some (6, 3927, 7, 15, 5, [10]) := by
  decide +kernel

theorem step_32_1 : step 1 [112014] 5 3927 7 15 5 [10] = some (6, 11703, 6, 14, 5, [8]) := by
  decide +kernel

theorem step_32_2 : step 2 [112014] 5 3927 7 15 5 [10] = some (6, 19479, 5, 11, 5, [6]) := by
  decide +kernel

theorem step_32_3 : step 3 [112014] 5 3927 7 15 5 [10] = some (6, 27255, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_32_4 : step 4 [112014] 5 3927 7 15 5 [10] = none := by
  decide +kernel

theorem step_32_5 : step 5 [112014] 5 3927 7 15 5 [10] = none := by
  decide +kernel

theorem shape_32 : search 186 [112014] 5 3927 7 15 5 9 [10] =
    (((((search 185 [112014] 6 3927 7 15 5 9 [10] ++ search 185 [112014] 6 11703 6 14 5 9 [8]) ++ search 185 [112014] 6 19479 5 11 5 9 [6]) ++ search 185 [112014] 6 27255 4 6 5 9 [4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_32]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_32_0, step_32_1, step_32_2, step_32_3, step_32_4, step_32_5]

theorem empty_32 : search 186 [112014] 5 3927 7 15 5 9 [10] = [] := by
  rw [shape_32]
  rw [leaf_33, leaf_34, leaf_35, leaf_36]
  rfl
