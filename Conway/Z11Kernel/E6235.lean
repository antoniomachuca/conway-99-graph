import Conway.Z11Kernel
import Conway.Z11Kernel.E6236
import Conway.Z11Kernel.E6274
import Conway.Z11Kernel.L6280

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6235 : rowOpen [2015584, 4063394] 2 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_6235_0 : step 0 [2015584, 4063394] 2 2 12 30 5 [12, 18] = some (3, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_6235_1 : step 1 [2015584, 4063394] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_6235_2 : step 2 [2015584, 4063394] 2 2 12 30 5 [12, 18] = some (3, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_6235_3 : step 3 [2015584, 4063394] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_6235_4 : step 4 [2015584, 4063394] 2 2 12 30 5 [12, 18] = some (3, 146, 8, 10, 5, [4, 18]) := by
  decide +kernel

theorem step_6235_5 : step 5 [2015584, 4063394] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem shape_6235 : search 181 [2015584, 4063394] 2 2 12 30 5 9 [12, 18] =
    (((((search 180 [2015584, 4063394] 3 2 12 30 5 9 [12, 18] ++ []) ++ search 180 [2015584, 4063394] 3 74 10 24 5 9 [8, 18]) ++ []) ++ search 180 [2015584, 4063394] 3 146 8 10 5 9 [4, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6235]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6235_0, step_6235_1, step_6235_2, step_6235_3, step_6235_4, step_6235_5]

theorem empty_6235 : search 181 [2015584, 4063394] 2 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_6235]
  rw [empty_6236, empty_6274, leaf_6280]
  rfl
