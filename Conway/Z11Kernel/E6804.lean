import Conway.Z11Kernel
import Conway.Z11Kernel.L6805
import Conway.Z11Kernel.L6806
import Conway.Z11Kernel.E6807
import Conway.Z11Kernel.L6816

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6804 : rowOpen [2015584, 2346194] 7 117074 5 13 [5, 7] = true := by
  decide +kernel

theorem step_6804_0 : step 0 [2015584, 2346194] 7 117074 5 13 5 [5, 7] = some (8, 117074, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_6804_1 : step 1 [2015584, 2346194] 7 117074 5 13 5 [5, 7] = some (8, 397010, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_6804_2 : step 2 [2015584, 2346194] 7 117074 5 13 5 [5, 7] = some (8, 676946, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_6804_3 : step 3 [2015584, 2346194] 7 117074 5 13 5 [5, 7] = some (8, 956882, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_6804_4 : step 4 [2015584, 2346194] 7 117074 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_6804_5 : step 5 [2015584, 2346194] 7 117074 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_6804 : search 176 [2015584, 2346194] 7 117074 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 2346194] 8 117074 5 13 5 9 [5, 7] ++ search 175 [2015584, 2346194] 8 397010 4 12 5 9 [4, 5]) ++ search 175 [2015584, 2346194] 8 676946 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2346194] 8 956882 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6804]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6804_0, step_6804_1, step_6804_2, step_6804_3, step_6804_4, step_6804_5]

theorem empty_6804 : search 176 [2015584, 2346194] 7 117074 5 13 5 9 [5, 7] = [] := by
  rw [shape_6804]
  rw [leaf_6805, leaf_6806, empty_6807, leaf_6816]
  rfl
