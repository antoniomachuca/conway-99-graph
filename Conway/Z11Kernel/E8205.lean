import Conway.Z11Kernel
import Conway.Z11Kernel.E8206
import Conway.Z11Kernel.E8249
import Conway.Z11Kernel.L8255

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8205 : rowOpen [2015584, 5377754] 2 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_8205_0 : step 0 [2015584, 5377754] 2 2 12 30 5 [12, 18] = some (3, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_8205_1 : step 1 [2015584, 5377754] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_8205_2 : step 2 [2015584, 5377754] 2 2 12 30 5 [12, 18] = some (3, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_8205_3 : step 3 [2015584, 5377754] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_8205_4 : step 4 [2015584, 5377754] 2 2 12 30 5 [12, 18] = some (3, 146, 8, 10, 5, [4, 18]) := by
  decide +kernel

theorem step_8205_5 : step 5 [2015584, 5377754] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem shape_8205 : search 181 [2015584, 5377754] 2 2 12 30 5 9 [12, 18] =
    (((((search 180 [2015584, 5377754] 3 2 12 30 5 9 [12, 18] ++ []) ++ search 180 [2015584, 5377754] 3 74 10 24 5 9 [8, 18]) ++ []) ++ search 180 [2015584, 5377754] 3 146 8 10 5 9 [4, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8205]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8205_0, step_8205_1, step_8205_2, step_8205_3, step_8205_4, step_8205_5]

theorem empty_8205 : search 181 [2015584, 5377754] 2 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_8205]
  rw [empty_8206, empty_8249, leaf_8255]
  rfl
