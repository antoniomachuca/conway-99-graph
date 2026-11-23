import Conway.Z11Kernel
import Conway.Z11Kernel.L3635
import Conway.Z11Kernel.L3636
import Conway.Z11Kernel.L3637
import Conway.Z11Kernel.E3638

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3634 : rowOpen [2015584] 8 898346 3 9 [3] = true := by
  decide +kernel

theorem step_3634_0 : step 0 [2015584] 8 898346 3 9 5 [3] = some (9, 898346, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_3634_1 : step 1 [2015584] 8 898346 3 9 5 [3] = some (9, 2577962, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_3634_2 : step 2 [2015584] 8 898346 3 9 5 [3] = some (9, 4257578, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_3634_3 : step 3 [2015584] 8 898346 3 9 5 [3] = some (9, 5937194, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_3634_4 : step 4 [2015584] 8 898346 3 9 5 [3] = none := by
  decide +kernel

theorem step_3634_5 : step 5 [2015584] 8 898346 3 9 5 [3] = none := by
  decide +kernel

theorem shape_3634 : search 183 [2015584] 8 898346 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 898346 3 9 5 9 [3] ++ search 182 [2015584] 9 2577962 2 8 5 9 [2]) ++ search 182 [2015584] 9 4257578 1 5 5 9 [1]) ++ search 182 [2015584] 9 5937194 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3634]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3634_0, step_3634_1, step_3634_2, step_3634_3, step_3634_4, step_3634_5]

theorem empty_3634 : search 183 [2015584] 8 898346 3 9 5 9 [3] = [] := by
  rw [shape_3634]
  rw [leaf_3635, leaf_3636, leaf_3637, empty_3638]
  rfl
