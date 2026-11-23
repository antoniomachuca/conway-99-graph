import Conway.Z11Kernel
import Conway.Z11Kernel.L811
import Conway.Z11Kernel.E812
import Conway.Z11Kernel.L828
import Conway.Z11Kernel.L829

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_810 : rowOpen [337734] 4 447 7 15 [7] = true := by
  decide +kernel

theorem step_810_0 : step 0 [337734] 4 447 7 15 5 [7] = some (5, 447, 7, 15, 5, [7]) := by
  decide +kernel

theorem step_810_1 : step 1 [337734] 4 447 7 15 5 [7] = some (5, 1743, 6, 14, 5, [5]) := by
  decide +kernel

theorem step_810_2 : step 2 [337734] 4 447 7 15 5 [7] = some (5, 3039, 5, 11, 5, [3]) := by
  decide +kernel

theorem step_810_3 : step 3 [337734] 4 447 7 15 5 [7] = some (5, 4335, 4, 6, 5, [1]) := by
  decide +kernel

theorem step_810_4 : step 4 [337734] 4 447 7 15 5 [7] = none := by
  decide +kernel

theorem step_810_5 : step 5 [337734] 4 447 7 15 5 [7] = none := by
  decide +kernel

theorem shape_810 : search 187 [337734] 4 447 7 15 5 9 [7] =
    (((((search 186 [337734] 5 447 7 15 5 9 [7] ++ search 186 [337734] 5 1743 6 14 5 9 [5]) ++ search 186 [337734] 5 3039 5 11 5 9 [3]) ++ search 186 [337734] 5 4335 4 6 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_810]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_810_0, step_810_1, step_810_2, step_810_3, step_810_4, step_810_5]

theorem empty_810 : search 187 [337734] 4 447 7 15 5 9 [7] = [] := by
  rw [shape_810]
  rw [leaf_811, empty_812, leaf_828, leaf_829]
  rfl
