import Conway.Z11Kernel
import Conway.Z11Kernel.L6047
import Conway.Z11Kernel.E6048

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6046 : rowOpen [2015584] 8 640658 1 1 [1] = true := by
  decide +kernel

theorem step_6046_0 : step 0 [2015584] 8 640658 1 1 5 [1] = some (9, 640658, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_6046_1 : step 1 [2015584] 8 640658 1 1 5 [1] = some (9, 2320274, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6046_2 : step 2 [2015584] 8 640658 1 1 5 [1] = none := by
  decide +kernel

theorem step_6046_3 : step 3 [2015584] 8 640658 1 1 5 [1] = none := by
  decide +kernel

theorem step_6046_4 : step 4 [2015584] 8 640658 1 1 5 [1] = none := by
  decide +kernel

theorem step_6046_5 : step 5 [2015584] 8 640658 1 1 5 [1] = none := by
  decide +kernel

theorem shape_6046 : search 183 [2015584] 8 640658 1 1 5 9 [1] =
    (((((search 182 [2015584] 9 640658 1 1 5 9 [1] ++ search 182 [2015584] 9 2320274 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6046]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6046_0, step_6046_1, step_6046_2, step_6046_3, step_6046_4, step_6046_5]

theorem empty_6046 : search 183 [2015584] 8 640658 1 1 5 9 [1] = [] := by
  rw [shape_6046]
  rw [leaf_6047, empty_6048]
  rfl
