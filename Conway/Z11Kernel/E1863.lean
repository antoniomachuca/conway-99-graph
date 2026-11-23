import Conway.Z11Kernel
import Conway.Z11Kernel.E1864
import Conway.Z11Kernel.L1883
import Conway.Z11Kernel.L1884
import Conway.Z11Kernel.E1885

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1863 : rowOpen [57584] 5 1527 7 17 [3] = true := by
  decide +kernel

theorem step_1863_0 : step 0 [57584] 5 1527 7 17 5 [3] = some (6, 1527, 7, 17, 5, [3]) := by
  decide +kernel

theorem step_1863_1 : step 1 [57584] 5 1527 7 17 5 [3] = some (6, 9303, 6, 16, 5, [2]) := by
  decide +kernel

theorem step_1863_2 : step 2 [57584] 5 1527 7 17 5 [3] = some (6, 17079, 5, 13, 5, [1]) := by
  decide +kernel

theorem step_1863_3 : step 3 [57584] 5 1527 7 17 5 [3] = some (6, 24855, 4, 8, 5, [0]) := by
  decide +kernel

theorem step_1863_4 : step 4 [57584] 5 1527 7 17 5 [3] = none := by
  decide +kernel

theorem step_1863_5 : step 5 [57584] 5 1527 7 17 5 [3] = none := by
  decide +kernel

theorem shape_1863 : search 186 [57584] 5 1527 7 17 5 9 [3] =
    (((((search 185 [57584] 6 1527 7 17 5 9 [3] ++ search 185 [57584] 6 9303 6 16 5 9 [2]) ++ search 185 [57584] 6 17079 5 13 5 9 [1]) ++ search 185 [57584] 6 24855 4 8 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1863]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1863_0, step_1863_1, step_1863_2, step_1863_3, step_1863_4, step_1863_5]

theorem empty_1863 : search 186 [57584] 5 1527 7 17 5 9 [3] = [] := by
  rw [shape_1863]
  rw [empty_1864, leaf_1883, leaf_1884, empty_1885]
  rfl
