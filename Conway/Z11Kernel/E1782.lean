import Conway.Z11Kernel
import Conway.Z11Kernel.L1783
import Conway.Z11Kernel.L1784
import Conway.Z11Kernel.L1785
import Conway.Z11Kernel.E1786

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1782 : rowOpen [57584] 8 297471 3 9 [0] = true := by
  decide +kernel

theorem step_1782_0 : step 0 [57584] 8 297471 3 9 5 [0] = some (9, 297471, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1782_1 : step 1 [57584] 8 297471 3 9 5 [0] = some (9, 1977087, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_1782_2 : step 2 [57584] 8 297471 3 9 5 [0] = some (9, 3656703, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_1782_3 : step 3 [57584] 8 297471 3 9 5 [0] = some (9, 5336319, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1782_4 : step 4 [57584] 8 297471 3 9 5 [0] = none := by
  decide +kernel

theorem step_1782_5 : step 5 [57584] 8 297471 3 9 5 [0] = none := by
  decide +kernel

theorem shape_1782 : search 183 [57584] 8 297471 3 9 5 9 [0] =
    (((((search 182 [57584] 9 297471 3 9 5 9 [0] ++ search 182 [57584] 9 1977087 2 8 5 9 [0]) ++ search 182 [57584] 9 3656703 1 5 5 9 [0]) ++ search 182 [57584] 9 5336319 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1782]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1782_0, step_1782_1, step_1782_2, step_1782_3, step_1782_4, step_1782_5]

theorem empty_1782 : search 183 [57584] 8 297471 3 9 5 9 [0] = [] := by
  rw [shape_1782]
  rw [leaf_1783, leaf_1784, leaf_1785, empty_1786]
  rfl
