import Conway.Z11Kernel
import Conway.Z11Kernel.L899
import Conway.Z11Kernel.L900
import Conway.Z11Kernel.L901
import Conway.Z11Kernel.L902

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_898 : rowOpen [337734] 6 8259 5 13 [3] = true := by
  decide +kernel

theorem step_898_0 : step 0 [337734] 6 8259 5 13 5 [3] = some (7, 8259, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_898_1 : step 1 [337734] 6 8259 5 13 5 [3] = some (7, 54915, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_898_2 : step 2 [337734] 6 8259 5 13 5 [3] = some (7, 101571, 3, 9, 5, [1]) := by
  decide +kernel

theorem step_898_3 : step 3 [337734] 6 8259 5 13 5 [3] = some (7, 148227, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_898_4 : step 4 [337734] 6 8259 5 13 5 [3] = none := by
  decide +kernel

theorem step_898_5 : step 5 [337734] 6 8259 5 13 5 [3] = none := by
  decide +kernel

theorem shape_898 : search 185 [337734] 6 8259 5 13 5 9 [3] =
    (((((search 184 [337734] 7 8259 5 13 5 9 [3] ++ search 184 [337734] 7 54915 4 12 5 9 [2]) ++ search 184 [337734] 7 101571 3 9 5 9 [1]) ++ search 184 [337734] 7 148227 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_898]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_898_0, step_898_1, step_898_2, step_898_3, step_898_4, step_898_5]

theorem empty_898 : search 185 [337734] 6 8259 5 13 5 9 [3] = [] := by
  rw [shape_898]
  rw [leaf_899, leaf_900, leaf_901, leaf_902]
  rfl
