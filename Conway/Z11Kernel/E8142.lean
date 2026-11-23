import Conway.Z11Kernel
import Conway.Z11Kernel.L8143
import Conway.Z11Kernel.L8144
import Conway.Z11Kernel.E8145

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8142 : rowOpen [2015584] 7 97850 4 8 [4] = true := by
  decide +kernel

theorem step_8142_0 : step 0 [2015584] 7 97850 4 8 5 [4] = some (8, 97850, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_8142_1 : step 1 [2015584] 7 97850 4 8 5 [4] = some (8, 377786, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_8142_2 : step 2 [2015584] 7 97850 4 8 5 [4] = some (8, 657722, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8142_3 : step 3 [2015584] 7 97850 4 8 5 [4] = none := by
  decide +kernel

theorem step_8142_4 : step 4 [2015584] 7 97850 4 8 5 [4] = none := by
  decide +kernel

theorem step_8142_5 : step 5 [2015584] 7 97850 4 8 5 [4] = none := by
  decide +kernel

theorem shape_8142 : search 184 [2015584] 7 97850 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 97850 4 8 5 9 [4] ++ search 183 [2015584] 8 377786 3 7 5 9 [3]) ++ search 183 [2015584] 8 657722 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8142]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8142_0, step_8142_1, step_8142_2, step_8142_3, step_8142_4, step_8142_5]

theorem empty_8142 : search 184 [2015584] 7 97850 4 8 5 9 [4] = [] := by
  rw [shape_8142]
  rw [leaf_8143, leaf_8144, empty_8145]
  rfl
