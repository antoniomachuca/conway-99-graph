import Conway.Z11Kernel
import Conway.Z11Kernel.L1320
import Conway.Z11Kernel.L1321
import Conway.Z11Kernel.E1322

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1319 : rowOpen [345264] 7 9340 4 8 [2] = true := by
  decide +kernel

theorem step_1319_0 : step 0 [345264] 7 9340 4 8 5 [2] = some (8, 9340, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_1319_1 : step 1 [345264] 7 9340 4 8 5 [2] = some (8, 289276, 3, 7, 5, [1]) := by
  decide +kernel

theorem step_1319_2 : step 2 [345264] 7 9340 4 8 5 [2] = some (8, 569212, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1319_3 : step 3 [345264] 7 9340 4 8 5 [2] = none := by
  decide +kernel

theorem step_1319_4 : step 4 [345264] 7 9340 4 8 5 [2] = none := by
  decide +kernel

theorem step_1319_5 : step 5 [345264] 7 9340 4 8 5 [2] = none := by
  decide +kernel

theorem shape_1319 : search 184 [345264] 7 9340 4 8 5 9 [2] =
    (((((search 183 [345264] 8 9340 4 8 5 9 [2] ++ search 183 [345264] 8 289276 3 7 5 9 [1]) ++ search 183 [345264] 8 569212 2 4 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1319]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1319_0, step_1319_1, step_1319_2, step_1319_3, step_1319_4, step_1319_5]

theorem empty_1319 : search 184 [345264] 7 9340 4 8 5 9 [2] = [] := by
  rw [shape_1319]
  rw [leaf_1320, leaf_1321, empty_1322]
  rfl
