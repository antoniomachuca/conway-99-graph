import Conway.Z11Kernel
import Conway.Z11Kernel.L855
import Conway.Z11Kernel.L856
import Conway.Z11Kernel.L857
import Conway.Z11Kernel.L858

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_854 : rowOpen [337734] 6 18195 4 10 [4] = true := by
  decide +kernel

theorem step_854_0 : step 0 [337734] 6 18195 4 10 5 [4] = some (7, 18195, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_854_1 : step 1 [337734] 6 18195 4 10 5 [4] = some (7, 64851, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_854_2 : step 2 [337734] 6 18195 4 10 5 [4] = some (7, 111507, 2, 6, 5, [2]) := by
  decide +kernel

theorem step_854_3 : step 3 [337734] 6 18195 4 10 5 [4] = some (7, 158163, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_854_4 : step 4 [337734] 6 18195 4 10 5 [4] = none := by
  decide +kernel

theorem step_854_5 : step 5 [337734] 6 18195 4 10 5 [4] = none := by
  decide +kernel

theorem shape_854 : search 185 [337734] 6 18195 4 10 5 9 [4] =
    (((((search 184 [337734] 7 18195 4 10 5 9 [4] ++ search 184 [337734] 7 64851 3 9 5 9 [3]) ++ search 184 [337734] 7 111507 2 6 5 9 [2]) ++ search 184 [337734] 7 158163 1 1 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_854]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_854_0, step_854_1, step_854_2, step_854_3, step_854_4, step_854_5]

theorem empty_854 : search 185 [337734] 6 18195 4 10 5 9 [4] = [] := by
  rw [shape_854]
  rw [leaf_855, leaf_856, leaf_857, leaf_858]
  rfl
