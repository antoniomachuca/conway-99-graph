import Conway.Z11Kernel
import Conway.Z11Kernel.L1905
import Conway.Z11Kernel.L1906
import Conway.Z11Kernel.L1907
import Conway.Z11Kernel.L1908

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1904 : rowOpen [57584] 7 49479 5 13 [0] = true := by
  decide +kernel

theorem step_1904_0 : step 0 [57584] 7 49479 5 13 5 [0] = some (8, 49479, 5, 13, 5, [0]) := by
  decide +kernel

theorem step_1904_1 : step 1 [57584] 7 49479 5 13 5 [0] = some (8, 329415, 4, 12, 5, [0]) := by
  decide +kernel

theorem step_1904_2 : step 2 [57584] 7 49479 5 13 5 [0] = some (8, 609351, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1904_3 : step 3 [57584] 7 49479 5 13 5 [0] = some (8, 889287, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1904_4 : step 4 [57584] 7 49479 5 13 5 [0] = none := by
  decide +kernel

theorem step_1904_5 : step 5 [57584] 7 49479 5 13 5 [0] = none := by
  decide +kernel

theorem shape_1904 : search 184 [57584] 7 49479 5 13 5 9 [0] =
    (((((search 183 [57584] 8 49479 5 13 5 9 [0] ++ search 183 [57584] 8 329415 4 12 5 9 [0]) ++ search 183 [57584] 8 609351 3 9 5 9 [0]) ++ search 183 [57584] 8 889287 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1904]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1904_0, step_1904_1, step_1904_2, step_1904_3, step_1904_4, step_1904_5]

theorem empty_1904 : search 184 [57584] 7 49479 5 13 5 9 [0] = [] := by
  rw [shape_1904]
  rw [leaf_1905, leaf_1906, leaf_1907, leaf_1908]
  rfl
