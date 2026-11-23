import Conway.Z11Kernel
import Conway.Z11Kernel.L3020
import Conway.Z11Kernel.L3021
import Conway.Z11Kernel.E3022

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3019 : rowOpen [2015584, 4045034] 8 657722 2 4 [2, 4] = true := by
  decide +kernel

theorem step_3019_0 : step 0 [2015584, 4045034] 8 657722 2 4 5 [2, 4] = some (9, 657722, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3019_1 : step 1 [2015584, 4045034] 8 657722 2 4 5 [2, 4] = some (9, 2337338, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_3019_2 : step 2 [2015584, 4045034] 8 657722 2 4 5 [2, 4] = some (9, 4016954, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3019_3 : step 3 [2015584, 4045034] 8 657722 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3019_4 : step 4 [2015584, 4045034] 8 657722 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3019_5 : step 5 [2015584, 4045034] 8 657722 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_3019 : search 175 [2015584, 4045034] 8 657722 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4045034] 9 657722 2 4 5 9 [2, 4] ++ search 174 [2015584, 4045034] 9 2337338 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4045034] 9 4016954 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3019]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3019_0, step_3019_1, step_3019_2, step_3019_3, step_3019_4, step_3019_5]

theorem empty_3019 : search 175 [2015584, 4045034] 8 657722 2 4 5 9 [2, 4] = [] := by
  rw [shape_3019]
  rw [leaf_3020, leaf_3021, empty_3022]
  rfl
