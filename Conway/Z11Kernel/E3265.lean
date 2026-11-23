import Conway.Z11Kernel
import Conway.Z11Kernel.L3266
import Conway.Z11Kernel.L3267
import Conway.Z11Kernel.E3268

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3265 : rowOpen [2015584, 4543994] 8 158762 2 4 [2, 4] = true := by
  decide +kernel

theorem step_3265_0 : step 0 [2015584, 4543994] 8 158762 2 4 5 [2, 4] = some (9, 158762, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3265_1 : step 1 [2015584, 4543994] 8 158762 2 4 5 [2, 4] = some (9, 1838378, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_3265_2 : step 2 [2015584, 4543994] 8 158762 2 4 5 [2, 4] = some (9, 3517994, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3265_3 : step 3 [2015584, 4543994] 8 158762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3265_4 : step 4 [2015584, 4543994] 8 158762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3265_5 : step 5 [2015584, 4543994] 8 158762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_3265 : search 175 [2015584, 4543994] 8 158762 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4543994] 9 158762 2 4 5 9 [2, 4] ++ search 174 [2015584, 4543994] 9 1838378 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4543994] 9 3517994 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3265]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3265_0, step_3265_1, step_3265_2, step_3265_3, step_3265_4, step_3265_5]

theorem empty_3265 : search 175 [2015584, 4543994] 8 158762 2 4 5 9 [2, 4] = [] := by
  rw [shape_3265]
  rw [leaf_3266, leaf_3267, empty_3268]
  rfl
