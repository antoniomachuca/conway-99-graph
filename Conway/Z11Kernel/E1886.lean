import Conway.Z11Kernel
import Conway.Z11Kernel.L1887
import Conway.Z11Kernel.L1888
import Conway.Z11Kernel.E1889

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1886 : rowOpen [57584] 7 24855 4 8 [0] = true := by
  decide +kernel

theorem step_1886_0 : step 0 [57584] 7 24855 4 8 5 [0] = some (8, 24855, 4, 8, 5, [0]) := by
  decide +kernel

theorem step_1886_1 : step 1 [57584] 7 24855 4 8 5 [0] = some (8, 304791, 3, 7, 5, [0]) := by
  decide +kernel

theorem step_1886_2 : step 2 [57584] 7 24855 4 8 5 [0] = some (8, 584727, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1886_3 : step 3 [57584] 7 24855 4 8 5 [0] = none := by
  decide +kernel

theorem step_1886_4 : step 4 [57584] 7 24855 4 8 5 [0] = none := by
  decide +kernel

theorem step_1886_5 : step 5 [57584] 7 24855 4 8 5 [0] = none := by
  decide +kernel

theorem shape_1886 : search 184 [57584] 7 24855 4 8 5 9 [0] =
    (((((search 183 [57584] 8 24855 4 8 5 9 [0] ++ search 183 [57584] 8 304791 3 7 5 9 [0]) ++ search 183 [57584] 8 584727 2 4 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1886]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1886_0, step_1886_1, step_1886_2, step_1886_3, step_1886_4, step_1886_5]

theorem empty_1886 : search 184 [57584] 7 24855 4 8 5 9 [0] = [] := by
  rw [shape_1886]
  rw [leaf_1887, leaf_1888, empty_1889]
  rfl
