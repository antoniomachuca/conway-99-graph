import Conway.Z11Kernel
import Conway.Z11Kernel.L7916
import Conway.Z11Kernel.L7917
import Conway.Z11Kernel.L7918
import Conway.Z11Kernel.L7919
import Conway.Z11Kernel.E7920

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7915 : rowOpen [2015584, 3517994] 7 65018 6 20 [6, 4] = true := by
  decide +kernel

theorem step_7915_0 : step 0 [2015584, 3517994] 7 65018 6 20 5 [6, 4] = some (8, 65018, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_7915_1 : step 1 [2015584, 3517994] 7 65018 6 20 5 [6, 4] = some (8, 344954, 5, 19, 5, [5, 4]) := by
  decide +kernel

theorem step_7915_2 : step 2 [2015584, 3517994] 7 65018 6 20 5 [6, 4] = some (8, 624890, 4, 16, 5, [4, 4]) := by
  decide +kernel

theorem step_7915_3 : step 3 [2015584, 3517994] 7 65018 6 20 5 [6, 4] = some (8, 904826, 3, 11, 5, [3, 4]) := by
  decide +kernel

theorem step_7915_4 : step 4 [2015584, 3517994] 7 65018 6 20 5 [6, 4] = some (8, 1184762, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_7915_5 : step 5 [2015584, 3517994] 7 65018 6 20 5 [6, 4] = none := by
  decide +kernel

theorem shape_7915 : search 176 [2015584, 3517994] 7 65018 6 20 5 9 [6, 4] =
    (((((search 175 [2015584, 3517994] 8 65018 6 20 5 9 [6, 4] ++ search 175 [2015584, 3517994] 8 344954 5 19 5 9 [5, 4]) ++ search 175 [2015584, 3517994] 8 624890 4 16 5 9 [4, 4]) ++ search 175 [2015584, 3517994] 8 904826 3 11 5 9 [3, 4]) ++ search 175 [2015584, 3517994] 8 1184762 2 4 5 9 [2, 4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7915]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7915_0, step_7915_1, step_7915_2, step_7915_3, step_7915_4, step_7915_5]

theorem empty_7915 : search 176 [2015584, 3517994] 7 65018 6 20 5 9 [6, 4] = [] := by
  rw [shape_7915]
  rw [leaf_7916, leaf_7917, leaf_7918, leaf_7919, empty_7920]
  rfl
