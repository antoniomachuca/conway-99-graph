import Conway.Z11Kernel
import Conway.Z11Kernel.L685
import Conway.Z11Kernel.L686
import Conway.Z11Kernel.L687
import Conway.Z11Kernel.L688

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_684 : rowOpen [337734] 6 17535 4 10 [3] = true := by
  decide +kernel

theorem step_684_0 : step 0 [337734] 6 17535 4 10 5 [3] = some (7, 17535, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_684_1 : step 1 [337734] 6 17535 4 10 5 [3] = some (7, 64191, 3, 9, 5, [2]) := by
  decide +kernel

theorem step_684_2 : step 2 [337734] 6 17535 4 10 5 [3] = some (7, 110847, 2, 6, 5, [1]) := by
  decide +kernel

theorem step_684_3 : step 3 [337734] 6 17535 4 10 5 [3] = some (7, 157503, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_684_4 : step 4 [337734] 6 17535 4 10 5 [3] = none := by
  decide +kernel

theorem step_684_5 : step 5 [337734] 6 17535 4 10 5 [3] = none := by
  decide +kernel

theorem shape_684 : search 185 [337734] 6 17535 4 10 5 9 [3] =
    (((((search 184 [337734] 7 17535 4 10 5 9 [3] ++ search 184 [337734] 7 64191 3 9 5 9 [2]) ++ search 184 [337734] 7 110847 2 6 5 9 [1]) ++ search 184 [337734] 7 157503 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_684]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_684_0, step_684_1, step_684_2, step_684_3, step_684_4, step_684_5]

theorem empty_684 : search 185 [337734] 6 17535 4 10 5 9 [3] = [] := by
  rw [shape_684]
  rw [leaf_685, leaf_686, leaf_687, leaf_688]
  rfl
