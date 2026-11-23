import Conway.Z11Kernel
import Conway.Z11Kernel.L2905
import Conway.Z11Kernel.E2906
import Conway.Z11Kernel.L2926
import Conway.Z11Kernel.L2927

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2904 : rowOpen [2015584, 5483594] 6 12314 5 11 [5, 9] = true := by
  decide +kernel

theorem step_2904_0 : step 0 [2015584, 5483594] 6 12314 5 11 5 [5, 9] = some (7, 12314, 5, 11, 5, [5, 9]) := by
  decide +kernel

theorem step_2904_1 : step 1 [2015584, 5483594] 6 12314 5 11 5 [5, 9] = some (7, 58970, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_2904_2 : step 2 [2015584, 5483594] 6 12314 5 11 5 [5, 9] = some (7, 105626, 3, 7, 5, [3, 3]) := by
  decide +kernel

theorem step_2904_3 : step 3 [2015584, 5483594] 6 12314 5 11 5 [5, 9] = some (7, 152282, 2, 2, 5, [2, 0]) := by
  decide +kernel

theorem step_2904_4 : step 4 [2015584, 5483594] 6 12314 5 11 5 [5, 9] = none := by
  decide +kernel

theorem step_2904_5 : step 5 [2015584, 5483594] 6 12314 5 11 5 [5, 9] = none := by
  decide +kernel

theorem shape_2904 : search 177 [2015584, 5483594] 6 12314 5 11 5 9 [5, 9] =
    (((((search 176 [2015584, 5483594] 7 12314 5 11 5 9 [5, 9] ++ search 176 [2015584, 5483594] 7 58970 4 10 5 9 [4, 6]) ++ search 176 [2015584, 5483594] 7 105626 3 7 5 9 [3, 3]) ++ search 176 [2015584, 5483594] 7 152282 2 2 5 9 [2, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2904]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2904_0, step_2904_1, step_2904_2, step_2904_3, step_2904_4, step_2904_5]

theorem empty_2904 : search 177 [2015584, 5483594] 6 12314 5 11 5 9 [5, 9] = [] := by
  rw [shape_2904]
  rw [leaf_2905, empty_2906, leaf_2926, leaf_2927]
  rfl
