import Conway.Z11Kernel
import Conway.Z11Kernel.L834
import Conway.Z11Kernel.L835
import Conway.Z11Kernel.L836
import Conway.Z11Kernel.L837

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_833 : rowOpen [337734] 6 8439 5 9 [3] = true := by
  decide +kernel

theorem step_833_0 : step 0 [337734] 6 8439 5 9 5 [3] = some (7, 8439, 5, 9, 5, [3]) := by
  decide +kernel

theorem step_833_1 : step 1 [337734] 6 8439 5 9 5 [3] = some (7, 55095, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_833_2 : step 2 [337734] 6 8439 5 9 5 [3] = some (7, 101751, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_833_3 : step 3 [337734] 6 8439 5 9 5 [3] = some (7, 148407, 2, 0, 5, [0]) := by
  decide +kernel

theorem step_833_4 : step 4 [337734] 6 8439 5 9 5 [3] = none := by
  decide +kernel

theorem step_833_5 : step 5 [337734] 6 8439 5 9 5 [3] = none := by
  decide +kernel

theorem shape_833 : search 185 [337734] 6 8439 5 9 5 9 [3] =
    (((((search 184 [337734] 7 8439 5 9 5 9 [3] ++ search 184 [337734] 7 55095 4 8 5 9 [2]) ++ search 184 [337734] 7 101751 3 5 5 9 [1]) ++ search 184 [337734] 7 148407 2 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_833]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_833_0, step_833_1, step_833_2, step_833_3, step_833_4, step_833_5]

theorem empty_833 : search 185 [337734] 6 8439 5 9 5 9 [3] = [] := by
  rw [shape_833]
  rw [leaf_834, leaf_835, leaf_836, leaf_837]
  rfl
