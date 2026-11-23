import Conway.Z11Kernel
import Conway.Z11Kernel.E6472
import Conway.Z11Kernel.L6523
import Conway.Z11Kernel.E6524

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6471 : rowOpen [2015584] 7 159842 2 4 [2] = true := by
  decide +kernel

theorem step_6471_0 : step 0 [2015584] 7 159842 2 4 5 [2] = some (8, 159842, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6471_1 : step 1 [2015584] 7 159842 2 4 5 [2] = some (8, 439778, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_6471_2 : step 2 [2015584] 7 159842 2 4 5 [2] = some (8, 719714, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6471_3 : step 3 [2015584] 7 159842 2 4 5 [2] = none := by
  decide +kernel

theorem step_6471_4 : step 4 [2015584] 7 159842 2 4 5 [2] = none := by
  decide +kernel

theorem step_6471_5 : step 5 [2015584] 7 159842 2 4 5 [2] = none := by
  decide +kernel

theorem shape_6471 : search 184 [2015584] 7 159842 2 4 5 9 [2] =
    (((((search 183 [2015584] 8 159842 2 4 5 9 [2] ++ search 183 [2015584] 8 439778 1 3 5 9 [1]) ++ search 183 [2015584] 8 719714 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6471]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6471_0, step_6471_1, step_6471_2, step_6471_3, step_6471_4, step_6471_5]

theorem empty_6471 : search 184 [2015584] 7 159842 2 4 5 9 [2] = [] := by
  rw [shape_6471]
  rw [empty_6472, leaf_6523, empty_6524]
  rfl
