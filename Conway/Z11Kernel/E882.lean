import Conway.Z11Kernel
import Conway.Z11Kernel.L883
import Conway.Z11Kernel.L884
import Conway.Z11Kernel.L885
import Conway.Z11Kernel.L886

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_882 : rowOpen [337734] 6 2859 5 13 [3] = true := by
  decide +kernel

theorem step_882_0 : step 0 [337734] 6 2859 5 13 5 [3] = some (7, 2859, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_882_1 : step 1 [337734] 6 2859 5 13 5 [3] = some (7, 49515, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_882_2 : step 2 [337734] 6 2859 5 13 5 [3] = some (7, 96171, 3, 9, 5, [1]) := by
  decide +kernel

theorem step_882_3 : step 3 [337734] 6 2859 5 13 5 [3] = some (7, 142827, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_882_4 : step 4 [337734] 6 2859 5 13 5 [3] = none := by
  decide +kernel

theorem step_882_5 : step 5 [337734] 6 2859 5 13 5 [3] = none := by
  decide +kernel

theorem shape_882 : search 185 [337734] 6 2859 5 13 5 9 [3] =
    (((((search 184 [337734] 7 2859 5 13 5 9 [3] ++ search 184 [337734] 7 49515 4 12 5 9 [2]) ++ search 184 [337734] 7 96171 3 9 5 9 [1]) ++ search 184 [337734] 7 142827 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_882]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_882_0, step_882_1, step_882_2, step_882_3, step_882_4, step_882_5]

theorem empty_882 : search 185 [337734] 6 2859 5 13 5 9 [3] = [] := by
  rw [shape_882]
  rw [leaf_883, leaf_884, leaf_885, leaf_886]
  rfl
