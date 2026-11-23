import Conway.Z11Kernel
import Conway.Z11Kernel.L1929
import Conway.Z11Kernel.L1930
import Conway.Z11Kernel.L1931
import Conway.Z11Kernel.L1932

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1928 : rowOpen [57584] 7 62655 4 10 [0] = true := by
  decide +kernel

theorem step_1928_0 : step 0 [57584] 7 62655 4 10 5 [0] = some (8, 62655, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1928_1 : step 1 [57584] 7 62655 4 10 5 [0] = some (8, 342591, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1928_2 : step 2 [57584] 7 62655 4 10 5 [0] = some (8, 622527, 2, 6, 5, [0]) := by
  decide +kernel

theorem step_1928_3 : step 3 [57584] 7 62655 4 10 5 [0] = some (8, 902463, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1928_4 : step 4 [57584] 7 62655 4 10 5 [0] = none := by
  decide +kernel

theorem step_1928_5 : step 5 [57584] 7 62655 4 10 5 [0] = none := by
  decide +kernel

theorem shape_1928 : search 184 [57584] 7 62655 4 10 5 9 [0] =
    (((((search 183 [57584] 8 62655 4 10 5 9 [0] ++ search 183 [57584] 8 342591 3 9 5 9 [0]) ++ search 183 [57584] 8 622527 2 6 5 9 [0]) ++ search 183 [57584] 8 902463 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1928]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1928_0, step_1928_1, step_1928_2, step_1928_3, step_1928_4, step_1928_5]

theorem empty_1928 : search 184 [57584] 7 62655 4 10 5 9 [0] = [] := by
  rw [shape_1928]
  rw [leaf_1929, leaf_1930, leaf_1931, leaf_1932]
  rfl
