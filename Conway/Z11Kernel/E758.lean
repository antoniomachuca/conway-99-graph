import Conway.Z11Kernel
import Conway.Z11Kernel.L759
import Conway.Z11Kernel.L760
import Conway.Z11Kernel.L761
import Conway.Z11Kernel.L762

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_758 : rowOpen [337734] 5 1623 6 14 [5] = true := by
  decide +kernel

theorem step_758_0 : step 0 [337734] 5 1623 6 14 5 [5] = some (6, 1623, 6, 14, 5, [5]) := by
  decide +kernel

theorem step_758_1 : step 1 [337734] 5 1623 6 14 5 [5] = some (6, 9399, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_758_2 : step 2 [337734] 5 1623 6 14 5 [5] = some (6, 17175, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_758_3 : step 3 [337734] 5 1623 6 14 5 [5] = some (6, 24951, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_758_4 : step 4 [337734] 5 1623 6 14 5 [5] = none := by
  decide +kernel

theorem step_758_5 : step 5 [337734] 5 1623 6 14 5 [5] = none := by
  decide +kernel

theorem shape_758 : search 186 [337734] 5 1623 6 14 5 9 [5] =
    (((((search 185 [337734] 6 1623 6 14 5 9 [5] ++ search 185 [337734] 6 9399 5 13 5 9 [4]) ++ search 185 [337734] 6 17175 4 10 5 9 [3]) ++ search 185 [337734] 6 24951 3 5 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_758]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_758_0, step_758_1, step_758_2, step_758_3, step_758_4, step_758_5]

theorem empty_758 : search 186 [337734] 5 1623 6 14 5 9 [5] = [] := by
  rw [shape_758]
  rw [leaf_759, leaf_760, leaf_761, leaf_762]
  rfl
