import Conway.Z11Kernel
import Conway.Z11Kernel.L8115
import Conway.Z11Kernel.L8116
import Conway.Z11Kernel.L8117
import Conway.Z11Kernel.L8118
import Conway.Z11Kernel.E8119

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8114 : rowOpen [2015584, 679754] 8 663770 4 16 [4, 0] = true := by
  decide +kernel

theorem step_8114_0 : step 0 [2015584, 679754] 8 663770 4 16 5 [4, 0] = some (9, 663770, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_8114_1 : step 1 [2015584, 679754] 8 663770 4 16 5 [4, 0] = some (9, 2343386, 3, 15, 5, [3, 0]) := by
  decide +kernel

theorem step_8114_2 : step 2 [2015584, 679754] 8 663770 4 16 5 [4, 0] = some (9, 4023002, 2, 12, 5, [2, 0]) := by
  decide +kernel

theorem step_8114_3 : step 3 [2015584, 679754] 8 663770 4 16 5 [4, 0] = some (9, 5702618, 1, 7, 5, [1, 0]) := by
  decide +kernel

theorem step_8114_4 : step 4 [2015584, 679754] 8 663770 4 16 5 [4, 0] = some (9, 7382234, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_8114_5 : step 5 [2015584, 679754] 8 663770 4 16 5 [4, 0] = none := by
  decide +kernel

theorem shape_8114 : search 175 [2015584, 679754] 8 663770 4 16 5 9 [4, 0] =
    (((((search 174 [2015584, 679754] 9 663770 4 16 5 9 [4, 0] ++ search 174 [2015584, 679754] 9 2343386 3 15 5 9 [3, 0]) ++ search 174 [2015584, 679754] 9 4023002 2 12 5 9 [2, 0]) ++ search 174 [2015584, 679754] 9 5702618 1 7 5 9 [1, 0]) ++ search 174 [2015584, 679754] 9 7382234 0 0 5 9 [0, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8114]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8114_0, step_8114_1, step_8114_2, step_8114_3, step_8114_4, step_8114_5]

theorem empty_8114 : search 175 [2015584, 679754] 8 663770 4 16 5 9 [4, 0] = [] := by
  rw [shape_8114]
  rw [leaf_8115, leaf_8116, leaf_8117, leaf_8118, empty_8119]
  rfl
