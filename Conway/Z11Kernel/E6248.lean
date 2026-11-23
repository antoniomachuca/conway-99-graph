import Conway.Z11Kernel
import Conway.Z11Kernel.L6249
import Conway.Z11Kernel.L6250
import Conway.Z11Kernel.E6251

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6248 : rowOpen [2015584, 4063394] 7 79490 4 8 [4, 8] = true := by
  decide +kernel

theorem step_6248_0 : step 0 [2015584, 4063394] 7 79490 4 8 5 [4, 8] = some (8, 79490, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_6248_1 : step 1 [2015584, 4063394] 7 79490 4 8 5 [4, 8] = some (8, 359426, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_6248_2 : step 2 [2015584, 4063394] 7 79490 4 8 5 [4, 8] = some (8, 639362, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6248_3 : step 3 [2015584, 4063394] 7 79490 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_6248_4 : step 4 [2015584, 4063394] 7 79490 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_6248_5 : step 5 [2015584, 4063394] 7 79490 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_6248 : search 176 [2015584, 4063394] 7 79490 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 4063394] 8 79490 4 8 5 9 [4, 8] ++ search 175 [2015584, 4063394] 8 359426 3 7 5 9 [3, 6]) ++ search 175 [2015584, 4063394] 8 639362 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6248]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6248_0, step_6248_1, step_6248_2, step_6248_3, step_6248_4, step_6248_5]

theorem empty_6248 : search 176 [2015584, 4063394] 7 79490 4 8 5 9 [4, 8] = [] := by
  rw [shape_6248]
  rw [leaf_6249, leaf_6250, empty_6251]
  rfl
