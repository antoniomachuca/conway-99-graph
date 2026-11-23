import Conway.Z11Kernel
import Conway.Z11Kernel.E813
import Conway.Z11Kernel.L818
import Conway.Z11Kernel.E819
import Conway.Z11Kernel.E824

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_812 : rowOpen [337734] 5 1743 6 14 [5] = true := by
  decide +kernel

theorem step_812_0 : step 0 [337734] 5 1743 6 14 5 [5] = some (6, 1743, 6, 14, 5, [5]) := by
  decide +kernel

theorem step_812_1 : step 1 [337734] 5 1743 6 14 5 [5] = some (6, 9519, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_812_2 : step 2 [337734] 5 1743 6 14 5 [5] = some (6, 17295, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_812_3 : step 3 [337734] 5 1743 6 14 5 [5] = some (6, 25071, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_812_4 : step 4 [337734] 5 1743 6 14 5 [5] = none := by
  decide +kernel

theorem step_812_5 : step 5 [337734] 5 1743 6 14 5 [5] = none := by
  decide +kernel

theorem shape_812 : search 186 [337734] 5 1743 6 14 5 9 [5] =
    (((((search 185 [337734] 6 1743 6 14 5 9 [5] ++ search 185 [337734] 6 9519 5 13 5 9 [4]) ++ search 185 [337734] 6 17295 4 10 5 9 [3]) ++ search 185 [337734] 6 25071 3 5 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_812]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_812_0, step_812_1, step_812_2, step_812_3, step_812_4, step_812_5]

theorem empty_812 : search 186 [337734] 5 1743 6 14 5 9 [5] = [] := by
  rw [shape_812]
  rw [empty_813, leaf_818, empty_819, empty_824]
  rfl
