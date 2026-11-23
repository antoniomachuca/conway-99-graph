import Conway.Z11Kernel
import Conway.Z11Kernel.L676
import Conway.Z11Kernel.E677
import Conway.Z11Kernel.L693
import Conway.Z11Kernel.L694

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_675 : rowOpen [337734] 4 687 7 15 [7] = true := by
  decide +kernel

theorem step_675_0 : step 0 [337734] 4 687 7 15 5 [7] = some (5, 687, 7, 15, 5, [7]) := by
  decide +kernel

theorem step_675_1 : step 1 [337734] 4 687 7 15 5 [7] = some (5, 1983, 6, 14, 5, [5]) := by
  decide +kernel

theorem step_675_2 : step 2 [337734] 4 687 7 15 5 [7] = some (5, 3279, 5, 11, 5, [3]) := by
  decide +kernel

theorem step_675_3 : step 3 [337734] 4 687 7 15 5 [7] = some (5, 4575, 4, 6, 5, [1]) := by
  decide +kernel

theorem step_675_4 : step 4 [337734] 4 687 7 15 5 [7] = none := by
  decide +kernel

theorem step_675_5 : step 5 [337734] 4 687 7 15 5 [7] = none := by
  decide +kernel

theorem shape_675 : search 187 [337734] 4 687 7 15 5 9 [7] =
    (((((search 186 [337734] 5 687 7 15 5 9 [7] ++ search 186 [337734] 5 1983 6 14 5 9 [5]) ++ search 186 [337734] 5 3279 5 11 5 9 [3]) ++ search 186 [337734] 5 4575 4 6 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_675]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_675_0, step_675_1, step_675_2, step_675_3, step_675_4, step_675_5]

theorem empty_675 : search 187 [337734] 4 687 7 15 5 9 [7] = [] := by
  rw [shape_675]
  rw [leaf_676, empty_677, leaf_693, leaf_694]
  rfl
