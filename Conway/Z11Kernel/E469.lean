import Conway.Z11Kernel
import Conway.Z11Kernel.L470
import Conway.Z11Kernel.L471
import Conway.Z11Kernel.L472

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_469 : rowOpen [112014, 5057259] 2 9 10 24 [16, 10] = true := by
  decide +kernel

theorem step_469_0 : step 0 [112014, 5057259] 2 9 10 24 5 [16, 10] = some (3, 9, 10, 24, 5, [16, 10]) := by
  decide +kernel

theorem step_469_1 : step 1 [112014, 5057259] 2 9 10 24 5 [16, 10] = none := by
  decide +kernel

theorem step_469_2 : step 2 [112014, 5057259] 2 9 10 24 5 [16, 10] = some (3, 81, 8, 18, 5, [10, 8]) := by
  decide +kernel

theorem step_469_3 : step 3 [112014, 5057259] 2 9 10 24 5 [16, 10] = none := by
  decide +kernel

theorem step_469_4 : step 4 [112014, 5057259] 2 9 10 24 5 [16, 10] = some (3, 153, 6, 4, 5, [4, 6]) := by
  decide +kernel

theorem step_469_5 : step 5 [112014, 5057259] 2 9 10 24 5 [16, 10] = none := by
  decide +kernel

theorem shape_469 : search 181 [112014, 5057259] 2 9 10 24 5 9 [16, 10] =
    (((((search 180 [112014, 5057259] 3 9 10 24 5 9 [16, 10] ++ []) ++ search 180 [112014, 5057259] 3 81 8 18 5 9 [10, 8]) ++ []) ++ search 180 [112014, 5057259] 3 153 6 4 5 9 [4, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_469]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_469_0, step_469_1, step_469_2, step_469_3, step_469_4, step_469_5]

theorem empty_469 : search 181 [112014, 5057259] 2 9 10 24 5 9 [16, 10] = [] := by
  rw [shape_469]
  rw [leaf_470, leaf_471, leaf_472]
  rfl
