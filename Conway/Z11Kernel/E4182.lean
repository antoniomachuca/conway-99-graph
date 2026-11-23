import Conway.Z11Kernel
import Conway.Z11Kernel.L4183
import Conway.Z11Kernel.L4184
import Conway.Z11Kernel.L4185
import Conway.Z11Kernel.E4186
import Conway.Z11Kernel.L4227

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4182 : rowOpen [2015584] 7 109298 6 18 [6] = true := by
  decide +kernel

theorem step_4182_0 : step 0 [2015584] 7 109298 6 18 5 [6] = some (8, 109298, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_4182_1 : step 1 [2015584] 7 109298 6 18 5 [6] = some (8, 389234, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_4182_2 : step 2 [2015584] 7 109298 6 18 5 [6] = some (8, 669170, 4, 14, 5, [4]) := by
  decide +kernel

theorem step_4182_3 : step 3 [2015584] 7 109298 6 18 5 [6] = some (8, 949106, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_4182_4 : step 4 [2015584] 7 109298 6 18 5 [6] = some (8, 1229042, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_4182_5 : step 5 [2015584] 7 109298 6 18 5 [6] = none := by
  decide +kernel

theorem shape_4182 : search 184 [2015584] 7 109298 6 18 5 9 [6] =
    (((((search 183 [2015584] 8 109298 6 18 5 9 [6] ++ search 183 [2015584] 8 389234 5 17 5 9 [5]) ++ search 183 [2015584] 8 669170 4 14 5 9 [4]) ++ search 183 [2015584] 8 949106 3 9 5 9 [3]) ++ search 183 [2015584] 8 1229042 2 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4182]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4182_0, step_4182_1, step_4182_2, step_4182_3, step_4182_4, step_4182_5]

theorem empty_4182 : search 184 [2015584] 7 109298 6 18 5 9 [6] = [] := by
  rw [shape_4182]
  rw [leaf_4183, leaf_4184, leaf_4185, empty_4186, leaf_4227]
  rfl
