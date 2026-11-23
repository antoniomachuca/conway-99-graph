import Conway.Z11Kernel
import Conway.Z11Kernel.L1911
import Conway.Z11Kernel.L1912
import Conway.Z11Kernel.L1913
import Conway.Z11Kernel.L1914

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1910 : rowOpen [57584] 7 10599 5 13 [0] = true := by
  decide +kernel

theorem step_1910_0 : step 0 [57584] 7 10599 5 13 5 [0] = some (8, 10599, 5, 13, 5, [0]) := by
  decide +kernel

theorem step_1910_1 : step 1 [57584] 7 10599 5 13 5 [0] = some (8, 290535, 4, 12, 5, [0]) := by
  decide +kernel

theorem step_1910_2 : step 2 [57584] 7 10599 5 13 5 [0] = some (8, 570471, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1910_3 : step 3 [57584] 7 10599 5 13 5 [0] = some (8, 850407, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1910_4 : step 4 [57584] 7 10599 5 13 5 [0] = none := by
  decide +kernel

theorem step_1910_5 : step 5 [57584] 7 10599 5 13 5 [0] = none := by
  decide +kernel

theorem shape_1910 : search 184 [57584] 7 10599 5 13 5 9 [0] =
    (((((search 183 [57584] 8 10599 5 13 5 9 [0] ++ search 183 [57584] 8 290535 4 12 5 9 [0]) ++ search 183 [57584] 8 570471 3 9 5 9 [0]) ++ search 183 [57584] 8 850407 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1910]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1910_0, step_1910_1, step_1910_2, step_1910_3, step_1910_4, step_1910_5]

theorem empty_1910 : search 184 [57584] 7 10599 5 13 5 9 [0] = [] := by
  rw [shape_1910]
  rw [leaf_1911, leaf_1912, leaf_1913, leaf_1914]
  rfl
