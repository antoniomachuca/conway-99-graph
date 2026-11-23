import Conway.Z11Kernel
import Conway.Z11Kernel.L8558
import Conway.Z11Kernel.L8559
import Conway.Z11Kernel.E8560

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8557 : rowOpen [2015584] 8 663122 2 4 [2] = true := by
  decide +kernel

theorem step_8557_0 : step 0 [2015584] 8 663122 2 4 5 [2] = some (9, 663122, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8557_1 : step 1 [2015584] 8 663122 2 4 5 [2] = some (9, 2342738, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_8557_2 : step 2 [2015584] 8 663122 2 4 5 [2] = some (9, 4022354, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_8557_3 : step 3 [2015584] 8 663122 2 4 5 [2] = none := by
  decide +kernel

theorem step_8557_4 : step 4 [2015584] 8 663122 2 4 5 [2] = none := by
  decide +kernel

theorem step_8557_5 : step 5 [2015584] 8 663122 2 4 5 [2] = none := by
  decide +kernel

theorem shape_8557 : search 183 [2015584] 8 663122 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 663122 2 4 5 9 [2] ++ search 182 [2015584] 9 2342738 1 3 5 9 [1]) ++ search 182 [2015584] 9 4022354 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8557]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8557_0, step_8557_1, step_8557_2, step_8557_3, step_8557_4, step_8557_5]

theorem empty_8557 : search 183 [2015584] 8 663122 2 4 5 9 [2] = [] := by
  rw [shape_8557]
  rw [leaf_8558, leaf_8559, empty_8560]
  rfl
