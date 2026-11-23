import Conway.Z11Kernel
import Conway.Z11Kernel.L8786
import Conway.Z11Kernel.L8787
import Conway.Z11Kernel.L8788
import Conway.Z11Kernel.L8789
import Conway.Z11Kernel.L8790
import Conway.Z11Kernel.L8791

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8785 : rowOpen [2015584] 3 74 10 26 [8] = true := by
  decide +kernel

theorem step_8785_0 : step 0 [2015584] 3 74 10 26 5 [8] = some (4, 74, 10, 26, 5, [8]) := by
  decide +kernel

theorem step_8785_1 : step 1 [2015584] 3 74 10 26 5 [8] = some (4, 290, 9, 25, 5, [7]) := by
  decide +kernel

theorem step_8785_2 : step 2 [2015584] 3 74 10 26 5 [8] = some (4, 506, 8, 22, 5, [6]) := by
  decide +kernel

theorem step_8785_3 : step 3 [2015584] 3 74 10 26 5 [8] = some (4, 722, 7, 17, 5, [5]) := by
  decide +kernel

theorem step_8785_4 : step 4 [2015584] 3 74 10 26 5 [8] = some (4, 938, 6, 10, 5, [4]) := by
  decide +kernel

theorem step_8785_5 : step 5 [2015584] 3 74 10 26 5 [8] = some (4, 1154, 5, 1, 5, [3]) := by
  decide +kernel

theorem shape_8785 : search 188 [2015584] 3 74 10 26 5 9 [8] =
    (((((search 187 [2015584] 4 74 10 26 5 9 [8] ++ search 187 [2015584] 4 290 9 25 5 9 [7]) ++ search 187 [2015584] 4 506 8 22 5 9 [6]) ++ search 187 [2015584] 4 722 7 17 5 9 [5]) ++ search 187 [2015584] 4 938 6 10 5 9 [4]) ++ search 187 [2015584] 4 1154 5 1 5 9 [3]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8785]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8785_0, step_8785_1, step_8785_2, step_8785_3, step_8785_4, step_8785_5]

theorem empty_8785 : search 188 [2015584] 3 74 10 26 5 9 [8] = [] := by
  rw [shape_8785]
  rw [leaf_8786, leaf_8787, leaf_8788, leaf_8789, leaf_8790, leaf_8791]
  rfl
