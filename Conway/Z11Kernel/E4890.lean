import Conway.Z11Kernel
import Conway.Z11Kernel.L4891
import Conway.Z11Kernel.L4892
import Conway.Z11Kernel.E4893

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4890 : rowOpen [2015584] 8 639362 2 4 [2] = true := by
  decide +kernel

theorem step_4890_0 : step 0 [2015584] 8 639362 2 4 5 [2] = some (9, 639362, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4890_1 : step 1 [2015584] 8 639362 2 4 5 [2] = some (9, 2318978, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_4890_2 : step 2 [2015584] 8 639362 2 4 5 [2] = some (9, 3998594, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_4890_3 : step 3 [2015584] 8 639362 2 4 5 [2] = none := by
  decide +kernel

theorem step_4890_4 : step 4 [2015584] 8 639362 2 4 5 [2] = none := by
  decide +kernel

theorem step_4890_5 : step 5 [2015584] 8 639362 2 4 5 [2] = none := by
  decide +kernel

theorem shape_4890 : search 183 [2015584] 8 639362 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 639362 2 4 5 9 [2] ++ search 182 [2015584] 9 2318978 1 3 5 9 [1]) ++ search 182 [2015584] 9 3998594 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4890]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4890_0, step_4890_1, step_4890_2, step_4890_3, step_4890_4, step_4890_5]

theorem empty_4890 : search 183 [2015584] 8 639362 2 4 5 9 [2] = [] := by
  rw [shape_4890]
  rw [leaf_4891, leaf_4892, empty_4893]
  rfl
