import Conway.Z11Kernel
import Conway.Z11Kernel.L1944
import Conway.Z11Kernel.L1945
import Conway.Z11Kernel.L1946
import Conway.Z11Kernel.L1947

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1943 : rowOpen [57584] 7 9519 5 13 [0] = true := by
  decide +kernel

theorem step_1943_0 : step 0 [57584] 7 9519 5 13 5 [0] = some (8, 9519, 5, 13, 5, [0]) := by
  decide +kernel

theorem step_1943_1 : step 1 [57584] 7 9519 5 13 5 [0] = some (8, 289455, 4, 12, 5, [0]) := by
  decide +kernel

theorem step_1943_2 : step 2 [57584] 7 9519 5 13 5 [0] = some (8, 569391, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1943_3 : step 3 [57584] 7 9519 5 13 5 [0] = some (8, 849327, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1943_4 : step 4 [57584] 7 9519 5 13 5 [0] = none := by
  decide +kernel

theorem step_1943_5 : step 5 [57584] 7 9519 5 13 5 [0] = none := by
  decide +kernel

theorem shape_1943 : search 184 [57584] 7 9519 5 13 5 9 [0] =
    (((((search 183 [57584] 8 9519 5 13 5 9 [0] ++ search 183 [57584] 8 289455 4 12 5 9 [0]) ++ search 183 [57584] 8 569391 3 9 5 9 [0]) ++ search 183 [57584] 8 849327 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1943]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1943_0, step_1943_1, step_1943_2, step_1943_3, step_1943_4, step_1943_5]

theorem empty_1943 : search 184 [57584] 7 9519 5 13 5 9 [0] = [] := by
  rw [shape_1943]
  rw [leaf_1944, leaf_1945, leaf_1946, leaf_1947]
  rfl
