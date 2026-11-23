import Conway.Z11Kernel
import Conway.Z11Kernel.L1665
import Conway.Z11Kernel.E1666

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1664 : rowOpen [57584] 6 27255 4 6 [1] = true := by
  decide +kernel

theorem step_1664_0 : step 0 [57584] 6 27255 4 6 5 [1] = some (7, 27255, 4, 6, 5, [1]) := by
  decide +kernel

theorem step_1664_1 : step 1 [57584] 6 27255 4 6 5 [1] = some (7, 73911, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_1664_2 : step 2 [57584] 6 27255 4 6 5 [1] = none := by
  decide +kernel

theorem step_1664_3 : step 3 [57584] 6 27255 4 6 5 [1] = none := by
  decide +kernel

theorem step_1664_4 : step 4 [57584] 6 27255 4 6 5 [1] = none := by
  decide +kernel

theorem step_1664_5 : step 5 [57584] 6 27255 4 6 5 [1] = none := by
  decide +kernel

theorem shape_1664 : search 185 [57584] 6 27255 4 6 5 9 [1] =
    (((((search 184 [57584] 7 27255 4 6 5 9 [1] ++ search 184 [57584] 7 73911 3 5 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1664]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1664_0, step_1664_1, step_1664_2, step_1664_3, step_1664_4, step_1664_5]

theorem empty_1664 : search 185 [57584] 6 27255 4 6 5 9 [1] = [] := by
  rw [shape_1664]
  rw [leaf_1665, empty_1666]
  rfl
