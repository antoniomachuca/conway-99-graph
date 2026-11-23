import Conway.Z11Kernel
import Conway.Z11Kernel.E598
import Conway.Z11Kernel.L612
import Conway.Z11Kernel.E613

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_597 : rowOpen [112014] 4 699 5 9 [4] = true := by
  decide +kernel

theorem step_597_0 : step 0 [112014] 4 699 5 9 5 [4] = some (5, 699, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_597_1 : step 1 [112014] 4 699 5 9 5 [4] = some (5, 1995, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_597_2 : step 2 [112014] 4 699 5 9 5 [4] = some (5, 3291, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_597_3 : step 3 [112014] 4 699 5 9 5 [4] = none := by
  decide +kernel

theorem step_597_4 : step 4 [112014] 4 699 5 9 5 [4] = none := by
  decide +kernel

theorem step_597_5 : step 5 [112014] 4 699 5 9 5 [4] = none := by
  decide +kernel

theorem shape_597 : search 187 [112014] 4 699 5 9 5 9 [4] =
    (((((search 186 [112014] 5 699 5 9 5 9 [4] ++ search 186 [112014] 5 1995 4 8 5 9 [2]) ++ search 186 [112014] 5 3291 3 5 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_597]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_597_0, step_597_1, step_597_2, step_597_3, step_597_4, step_597_5]

theorem empty_597 : search 187 [112014] 4 699 5 9 5 9 [4] = [] := by
  rw [shape_597]
  rw [empty_598, leaf_612, empty_613]
  rfl
