import Conway.Z11Kernel
import Conway.Z11Kernel.E1349

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1348 : rowOpen [345264] 7 102652 2 4 [0] = true := by
  decide +kernel

theorem step_1348_0 : step 0 [345264] 7 102652 2 4 5 [0] = some (8, 102652, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1348_1 : step 1 [345264] 7 102652 2 4 5 [0] = none := by
  decide +kernel

theorem step_1348_2 : step 2 [345264] 7 102652 2 4 5 [0] = none := by
  decide +kernel

theorem step_1348_3 : step 3 [345264] 7 102652 2 4 5 [0] = none := by
  decide +kernel

theorem step_1348_4 : step 4 [345264] 7 102652 2 4 5 [0] = none := by
  decide +kernel

theorem step_1348_5 : step 5 [345264] 7 102652 2 4 5 [0] = none := by
  decide +kernel

theorem shape_1348 : search 184 [345264] 7 102652 2 4 5 9 [0] =
    (((((search 183 [345264] 8 102652 2 4 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1348]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1348_0, step_1348_1, step_1348_2, step_1348_3, step_1348_4, step_1348_5]

theorem empty_1348 : search 184 [345264] 7 102652 2 4 5 9 [0] = [] := by
  rw [shape_1348]
  rw [empty_1349]
  rfl
