import Conway.Z11Kernel
import Conway.Z11Kernel.L4187
import Conway.Z11Kernel.L4188
import Conway.Z11Kernel.L4189
import Conway.Z11Kernel.E4190

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4186 : rowOpen [2015584] 8 949106 3 9 [3] = true := by
  decide +kernel

theorem step_4186_0 : step 0 [2015584] 8 949106 3 9 5 [3] = some (9, 949106, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_4186_1 : step 1 [2015584] 8 949106 3 9 5 [3] = some (9, 2628722, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_4186_2 : step 2 [2015584] 8 949106 3 9 5 [3] = some (9, 4308338, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_4186_3 : step 3 [2015584] 8 949106 3 9 5 [3] = some (9, 5987954, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_4186_4 : step 4 [2015584] 8 949106 3 9 5 [3] = none := by
  decide +kernel

theorem step_4186_5 : step 5 [2015584] 8 949106 3 9 5 [3] = none := by
  decide +kernel

theorem shape_4186 : search 183 [2015584] 8 949106 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 949106 3 9 5 9 [3] ++ search 182 [2015584] 9 2628722 2 8 5 9 [2]) ++ search 182 [2015584] 9 4308338 1 5 5 9 [1]) ++ search 182 [2015584] 9 5987954 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4186]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4186_0, step_4186_1, step_4186_2, step_4186_3, step_4186_4, step_4186_5]

theorem empty_4186 : search 183 [2015584] 8 949106 3 9 5 9 [3] = [] := by
  rw [shape_4186]
  rw [leaf_4187, leaf_4188, leaf_4189, empty_4190]
  rfl
