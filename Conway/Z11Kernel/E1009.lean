import Conway.Z11Kernel
import Conway.Z11Kernel.L1010
import Conway.Z11Kernel.E1011

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1009 : rowOpen [345264] 6 18652 2 2 [2] = true := by
  decide +kernel

theorem step_1009_0 : step 0 [345264] 6 18652 2 2 5 [2] = some (7, 18652, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_1009_1 : step 1 [345264] 6 18652 2 2 5 [2] = some (7, 65308, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_1009_2 : step 2 [345264] 6 18652 2 2 5 [2] = none := by
  decide +kernel

theorem step_1009_3 : step 3 [345264] 6 18652 2 2 5 [2] = none := by
  decide +kernel

theorem step_1009_4 : step 4 [345264] 6 18652 2 2 5 [2] = none := by
  decide +kernel

theorem step_1009_5 : step 5 [345264] 6 18652 2 2 5 [2] = none := by
  decide +kernel

theorem shape_1009 : search 185 [345264] 6 18652 2 2 5 9 [2] =
    (((((search 184 [345264] 7 18652 2 2 5 9 [2] ++ search 184 [345264] 7 65308 1 1 5 9 [1]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1009]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1009_0, step_1009_1, step_1009_2, step_1009_3, step_1009_4, step_1009_5]

theorem empty_1009 : search 185 [345264] 6 18652 2 2 5 9 [2] = [] := by
  rw [shape_1009]
  rw [leaf_1010, empty_1011]
  rfl
