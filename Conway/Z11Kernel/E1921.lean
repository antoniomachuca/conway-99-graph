import Conway.Z11Kernel
import Conway.Z11Kernel.L1922
import Conway.Z11Kernel.L1923
import Conway.Z11Kernel.L1924
import Conway.Z11Kernel.L1925

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1921 : rowOpen [57584] 7 101535 4 10 [0] = true := by
  decide +kernel

theorem step_1921_0 : step 0 [57584] 7 101535 4 10 5 [0] = some (8, 101535, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1921_1 : step 1 [57584] 7 101535 4 10 5 [0] = some (8, 381471, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1921_2 : step 2 [57584] 7 101535 4 10 5 [0] = some (8, 661407, 2, 6, 5, [0]) := by
  decide +kernel

theorem step_1921_3 : step 3 [57584] 7 101535 4 10 5 [0] = some (8, 941343, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1921_4 : step 4 [57584] 7 101535 4 10 5 [0] = none := by
  decide +kernel

theorem step_1921_5 : step 5 [57584] 7 101535 4 10 5 [0] = none := by
  decide +kernel

theorem shape_1921 : search 184 [57584] 7 101535 4 10 5 9 [0] =
    (((((search 183 [57584] 8 101535 4 10 5 9 [0] ++ search 183 [57584] 8 381471 3 9 5 9 [0]) ++ search 183 [57584] 8 661407 2 6 5 9 [0]) ++ search 183 [57584] 8 941343 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1921]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1921_0, step_1921_1, step_1921_2, step_1921_3, step_1921_4, step_1921_5]

theorem empty_1921 : search 184 [57584] 7 101535 4 10 5 9 [0] = [] := by
  rw [shape_1921]
  rw [leaf_1922, leaf_1923, leaf_1924, leaf_1925]
  rfl
