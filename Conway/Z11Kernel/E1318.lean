import Conway.Z11Kernel
import Conway.Z11Kernel.E1319
import Conway.Z11Kernel.L1347
import Conway.Z11Kernel.E1348

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1318 : rowOpen [345264] 6 9340 4 8 [2] = true := by
  decide +kernel

theorem step_1318_0 : step 0 [345264] 6 9340 4 8 5 [2] = some (7, 9340, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_1318_1 : step 1 [345264] 6 9340 4 8 5 [2] = some (7, 55996, 3, 7, 5, [1]) := by
  decide +kernel

theorem step_1318_2 : step 2 [345264] 6 9340 4 8 5 [2] = some (7, 102652, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1318_3 : step 3 [345264] 6 9340 4 8 5 [2] = none := by
  decide +kernel

theorem step_1318_4 : step 4 [345264] 6 9340 4 8 5 [2] = none := by
  decide +kernel

theorem step_1318_5 : step 5 [345264] 6 9340 4 8 5 [2] = none := by
  decide +kernel

theorem shape_1318 : search 185 [345264] 6 9340 4 8 5 9 [2] =
    (((((search 184 [345264] 7 9340 4 8 5 9 [2] ++ search 184 [345264] 7 55996 3 7 5 9 [1]) ++ search 184 [345264] 7 102652 2 4 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1318]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1318_0, step_1318_1, step_1318_2, step_1318_3, step_1318_4, step_1318_5]

theorem empty_1318 : search 185 [345264] 6 9340 4 8 5 9 [2] = [] := by
  rw [shape_1318]
  rw [empty_1319, leaf_1347, empty_1348]
  rfl
