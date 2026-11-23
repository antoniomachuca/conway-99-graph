import Conway.Z11Kernel
import Conway.Z11Kernel.L8219
import Conway.Z11Kernel.L8220
import Conway.Z11Kernel.L8221
import Conway.Z11Kernel.E8222

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8218 : rowOpen [2015584, 5377754] 7 164810 4 10 [4, 6] = true := by
  decide +kernel

theorem step_8218_0 : step 0 [2015584, 5377754] 7 164810 4 10 5 [4, 6] = some (8, 164810, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_8218_1 : step 1 [2015584, 5377754] 7 164810 4 10 5 [4, 6] = some (8, 444746, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_8218_2 : step 2 [2015584, 5377754] 7 164810 4 10 5 [4, 6] = some (8, 724682, 2, 6, 5, [2, 4]) := by
  decide +kernel

theorem step_8218_3 : step 3 [2015584, 5377754] 7 164810 4 10 5 [4, 6] = some (8, 1004618, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_8218_4 : step 4 [2015584, 5377754] 7 164810 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_8218_5 : step 5 [2015584, 5377754] 7 164810 4 10 5 [4, 6] = none := by
  decide +kernel

theorem shape_8218 : search 176 [2015584, 5377754] 7 164810 4 10 5 9 [4, 6] =
    (((((search 175 [2015584, 5377754] 8 164810 4 10 5 9 [4, 6] ++ search 175 [2015584, 5377754] 8 444746 3 9 5 9 [3, 5]) ++ search 175 [2015584, 5377754] 8 724682 2 6 5 9 [2, 4]) ++ search 175 [2015584, 5377754] 8 1004618 1 1 5 9 [1, 3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8218]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8218_0, step_8218_1, step_8218_2, step_8218_3, step_8218_4, step_8218_5]

theorem empty_8218 : search 176 [2015584, 5377754] 7 164810 4 10 5 9 [4, 6] = [] := by
  rw [shape_8218]
  rw [leaf_8219, leaf_8220, leaf_8221, empty_8222]
  rfl
