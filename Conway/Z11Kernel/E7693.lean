import Conway.Z11Kernel
import Conway.Z11Kernel.E7694
import Conway.Z11Kernel.L7799
import Conway.Z11Kernel.E7800
import Conway.Z11Kernel.E7899

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7693 : rowOpen [2015584] 6 18794 5 13 [5] = true := by
  decide +kernel

theorem step_7693_0 : step 0 [2015584] 6 18794 5 13 5 [5] = some (7, 18794, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_7693_1 : step 1 [2015584] 6 18794 5 13 5 [5] = some (7, 65450, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_7693_2 : step 2 [2015584] 6 18794 5 13 5 [5] = some (7, 112106, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_7693_3 : step 3 [2015584] 6 18794 5 13 5 [5] = some (7, 158762, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_7693_4 : step 4 [2015584] 6 18794 5 13 5 [5] = none := by
  decide +kernel

theorem step_7693_5 : step 5 [2015584] 6 18794 5 13 5 [5] = none := by
  decide +kernel

theorem shape_7693 : search 185 [2015584] 6 18794 5 13 5 9 [5] =
    (((((search 184 [2015584] 7 18794 5 13 5 9 [5] ++ search 184 [2015584] 7 65450 4 12 5 9 [4]) ++ search 184 [2015584] 7 112106 3 9 5 9 [3]) ++ search 184 [2015584] 7 158762 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7693]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7693_0, step_7693_1, step_7693_2, step_7693_3, step_7693_4, step_7693_5]

theorem empty_7693 : search 185 [2015584] 6 18794 5 13 5 9 [5] = [] := by
  rw [shape_7693]
  rw [empty_7694, leaf_7799, empty_7800, empty_7899]
  rfl
