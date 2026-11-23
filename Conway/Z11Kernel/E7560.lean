import Conway.Z11Kernel
import Conway.Z11Kernel.L7561
import Conway.Z11Kernel.E7562

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7560 : rowOpen [2015584, 5695274] 8 687098 1 1 [1, 3] = true := by
  decide +kernel

theorem step_7560_0 : step 0 [2015584, 5695274] 8 687098 1 1 5 [1, 3] = some (9, 687098, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_7560_1 : step 1 [2015584, 5695274] 8 687098 1 1 5 [1, 3] = some (9, 2366714, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7560_2 : step 2 [2015584, 5695274] 8 687098 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7560_3 : step 3 [2015584, 5695274] 8 687098 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7560_4 : step 4 [2015584, 5695274] 8 687098 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7560_5 : step 5 [2015584, 5695274] 8 687098 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_7560 : search 175 [2015584, 5695274] 8 687098 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5695274] 9 687098 1 1 5 9 [1, 3] ++ search 174 [2015584, 5695274] 9 2366714 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7560]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7560_0, step_7560_1, step_7560_2, step_7560_3, step_7560_4, step_7560_5]

theorem empty_7560 : search 175 [2015584, 5695274] 8 687098 1 1 5 9 [1, 3] = [] := by
  rw [shape_7560]
  rw [leaf_7561, empty_7562]
  rfl
