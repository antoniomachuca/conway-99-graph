import Conway.Z11Kernel
import Conway.Z11Kernel.E1014

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1013 : rowOpen [345264] 8 345244 0 0 [0] = true := by
  decide +kernel

theorem step_1013_0 : step 0 [345264] 8 345244 0 0 5 [0] = some (9, 345244, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1013_1 : step 1 [345264] 8 345244 0 0 5 [0] = none := by
  decide +kernel

theorem step_1013_2 : step 2 [345264] 8 345244 0 0 5 [0] = none := by
  decide +kernel

theorem step_1013_3 : step 3 [345264] 8 345244 0 0 5 [0] = none := by
  decide +kernel

theorem step_1013_4 : step 4 [345264] 8 345244 0 0 5 [0] = none := by
  decide +kernel

theorem step_1013_5 : step 5 [345264] 8 345244 0 0 5 [0] = none := by
  decide +kernel

theorem shape_1013 : search 183 [345264] 8 345244 0 0 5 9 [0] =
    (((((search 182 [345264] 9 345244 0 0 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1013]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1013_0, step_1013_1, step_1013_2, step_1013_3, step_1013_4, step_1013_5]

theorem empty_1013 : search 183 [345264] 8 345244 0 0 5 9 [0] = [] := by
  rw [shape_1013]
  rw [empty_1014]
  rfl
