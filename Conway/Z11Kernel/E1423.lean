import Conway.Z11Kernel
import Conway.Z11Kernel.E1424
import Conway.Z11Kernel.E1451
import Conway.Z11Kernel.L1477

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1423 : rowOpen [345264] 4 484 5 7 [4] = true := by
  decide +kernel

theorem step_1423_0 : step 0 [345264] 4 484 5 7 5 [4] = some (5, 484, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_1423_1 : step 1 [345264] 4 484 5 7 5 [4] = some (5, 1780, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1423_2 : step 2 [345264] 4 484 5 7 5 [4] = some (5, 3076, 3, 3, 5, [0]) := by
  decide +kernel

theorem step_1423_3 : step 3 [345264] 4 484 5 7 5 [4] = none := by
  decide +kernel

theorem step_1423_4 : step 4 [345264] 4 484 5 7 5 [4] = none := by
  decide +kernel

theorem step_1423_5 : step 5 [345264] 4 484 5 7 5 [4] = none := by
  decide +kernel

theorem shape_1423 : search 187 [345264] 4 484 5 7 5 9 [4] =
    (((((search 186 [345264] 5 484 5 7 5 9 [4] ++ search 186 [345264] 5 1780 4 6 5 9 [2]) ++ search 186 [345264] 5 3076 3 3 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1423]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1423_0, step_1423_1, step_1423_2, step_1423_3, step_1423_4, step_1423_5]

theorem empty_1423 : search 187 [345264] 4 484 5 7 5 9 [4] = [] := by
  rw [shape_1423]
  rw [empty_1424, empty_1451, leaf_1477]
  rfl
