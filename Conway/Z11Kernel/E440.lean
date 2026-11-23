import Conway.Z11Kernel
import Conway.Z11Kernel.L441
import Conway.Z11Kernel.L442
import Conway.Z11Kernel.E443

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_440 : rowOpen [112014] 6 2859 5 13 [4] = true := by
  decide +kernel

theorem step_440_0 : step 0 [112014] 6 2859 5 13 5 [4] = some (7, 2859, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_440_1 : step 1 [112014] 6 2859 5 13 5 [4] = some (7, 49515, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_440_2 : step 2 [112014] 6 2859 5 13 5 [4] = some (7, 96171, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_440_3 : step 3 [112014] 6 2859 5 13 5 [4] = none := by
  decide +kernel

theorem step_440_4 : step 4 [112014] 6 2859 5 13 5 [4] = none := by
  decide +kernel

theorem step_440_5 : step 5 [112014] 6 2859 5 13 5 [4] = none := by
  decide +kernel

theorem shape_440 : search 185 [112014] 6 2859 5 13 5 9 [4] =
    (((((search 184 [112014] 7 2859 5 13 5 9 [4] ++ search 184 [112014] 7 49515 4 12 5 9 [2]) ++ search 184 [112014] 7 96171 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_440]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_440_0, step_440_1, step_440_2, step_440_3, step_440_4, step_440_5]

theorem empty_440 : search 185 [112014] 6 2859 5 13 5 9 [4] = [] := by
  rw [shape_440]
  rw [leaf_441, leaf_442, empty_443]
  rfl
