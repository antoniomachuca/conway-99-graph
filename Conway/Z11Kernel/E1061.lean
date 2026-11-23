import Conway.Z11Kernel
import Conway.Z11Kernel.E1062
import Conway.Z11Kernel.E1148
import Conway.Z11Kernel.E1479
import Conway.Z11Kernel.L1486

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1061 : rowOpen [345264] 2 16 8 12 [10] = true := by
  decide +kernel

theorem step_1061_0 : step 0 [345264] 2 16 8 12 5 [10] = some (3, 16, 8, 12, 5, [10]) := by
  decide +kernel

theorem step_1061_1 : step 1 [345264] 2 16 8 12 5 [10] = some (3, 52, 7, 11, 5, [8]) := by
  decide +kernel

theorem step_1061_2 : step 2 [345264] 2 16 8 12 5 [10] = some (3, 88, 6, 8, 5, [6]) := by
  decide +kernel

theorem step_1061_3 : step 3 [345264] 2 16 8 12 5 [10] = some (3, 124, 5, 3, 5, [4]) := by
  decide +kernel

theorem step_1061_4 : step 4 [345264] 2 16 8 12 5 [10] = none := by
  decide +kernel

theorem step_1061_5 : step 5 [345264] 2 16 8 12 5 [10] = none := by
  decide +kernel

theorem shape_1061 : search 189 [345264] 2 16 8 12 5 9 [10] =
    (((((search 188 [345264] 3 16 8 12 5 9 [10] ++ search 188 [345264] 3 52 7 11 5 9 [8]) ++ search 188 [345264] 3 88 6 8 5 9 [6]) ++ search 188 [345264] 3 124 5 3 5 9 [4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1061]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1061_0, step_1061_1, step_1061_2, step_1061_3, step_1061_4, step_1061_5]

theorem empty_1061 : search 189 [345264] 2 16 8 12 5 9 [10] = [] := by
  rw [shape_1061]
  rw [empty_1062, empty_1148, empty_1479, leaf_1486]
  rfl
