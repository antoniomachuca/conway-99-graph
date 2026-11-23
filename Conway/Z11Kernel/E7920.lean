import Conway.Z11Kernel
import Conway.Z11Kernel.L7921
import Conway.Z11Kernel.L7922
import Conway.Z11Kernel.E7923

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7920 : rowOpen [2015584, 3517994] 8 1184762 2 4 [2, 4] = true := by
  decide +kernel

theorem step_7920_0 : step 0 [2015584, 3517994] 8 1184762 2 4 5 [2, 4] = some (9, 1184762, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_7920_1 : step 1 [2015584, 3517994] 8 1184762 2 4 5 [2, 4] = some (9, 2864378, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_7920_2 : step 2 [2015584, 3517994] 8 1184762 2 4 5 [2, 4] = some (9, 4543994, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7920_3 : step 3 [2015584, 3517994] 8 1184762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_7920_4 : step 4 [2015584, 3517994] 8 1184762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_7920_5 : step 5 [2015584, 3517994] 8 1184762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_7920 : search 175 [2015584, 3517994] 8 1184762 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3517994] 9 1184762 2 4 5 9 [2, 4] ++ search 174 [2015584, 3517994] 9 2864378 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3517994] 9 4543994 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7920]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7920_0, step_7920_1, step_7920_2, step_7920_3, step_7920_4, step_7920_5]

theorem empty_7920 : search 175 [2015584, 3517994] 8 1184762 2 4 5 9 [2, 4] = [] := by
  rw [shape_7920]
  rw [leaf_7921, leaf_7922, empty_7923]
  rfl
