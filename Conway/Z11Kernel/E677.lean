import Conway.Z11Kernel
import Conway.Z11Kernel.E678
import Conway.Z11Kernel.L683
import Conway.Z11Kernel.E684
import Conway.Z11Kernel.E689

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_677 : rowOpen [337734] 5 1983 6 14 [5] = true := by
  decide +kernel

theorem step_677_0 : step 0 [337734] 5 1983 6 14 5 [5] = some (6, 1983, 6, 14, 5, [5]) := by
  decide +kernel

theorem step_677_1 : step 1 [337734] 5 1983 6 14 5 [5] = some (6, 9759, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_677_2 : step 2 [337734] 5 1983 6 14 5 [5] = some (6, 17535, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_677_3 : step 3 [337734] 5 1983 6 14 5 [5] = some (6, 25311, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_677_4 : step 4 [337734] 5 1983 6 14 5 [5] = none := by
  decide +kernel

theorem step_677_5 : step 5 [337734] 5 1983 6 14 5 [5] = none := by
  decide +kernel

theorem shape_677 : search 186 [337734] 5 1983 6 14 5 9 [5] =
    (((((search 185 [337734] 6 1983 6 14 5 9 [5] ++ search 185 [337734] 6 9759 5 13 5 9 [4]) ++ search 185 [337734] 6 17535 4 10 5 9 [3]) ++ search 185 [337734] 6 25311 3 5 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_677]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_677_0, step_677_1, step_677_2, step_677_3, step_677_4, step_677_5]

theorem empty_677 : search 186 [337734] 5 1983 6 14 5 9 [5] = [] := by
  rw [shape_677]
  rw [empty_678, leaf_683, empty_684, empty_689]
  rfl
