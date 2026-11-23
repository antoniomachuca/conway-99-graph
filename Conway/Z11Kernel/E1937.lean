import Conway.Z11Kernel
import Conway.Z11Kernel.L1938
import Conway.Z11Kernel.L1939
import Conway.Z11Kernel.L1940
import Conway.Z11Kernel.L1941

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1937 : rowOpen [57584] 7 48399 5 13 [0] = true := by
  decide +kernel

theorem step_1937_0 : step 0 [57584] 7 48399 5 13 5 [0] = some (8, 48399, 5, 13, 5, [0]) := by
  decide +kernel

theorem step_1937_1 : step 1 [57584] 7 48399 5 13 5 [0] = some (8, 328335, 4, 12, 5, [0]) := by
  decide +kernel

theorem step_1937_2 : step 2 [57584] 7 48399 5 13 5 [0] = some (8, 608271, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1937_3 : step 3 [57584] 7 48399 5 13 5 [0] = some (8, 888207, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1937_4 : step 4 [57584] 7 48399 5 13 5 [0] = none := by
  decide +kernel

theorem step_1937_5 : step 5 [57584] 7 48399 5 13 5 [0] = none := by
  decide +kernel

theorem shape_1937 : search 184 [57584] 7 48399 5 13 5 9 [0] =
    (((((search 183 [57584] 8 48399 5 13 5 9 [0] ++ search 183 [57584] 8 328335 4 12 5 9 [0]) ++ search 183 [57584] 8 608271 3 9 5 9 [0]) ++ search 183 [57584] 8 888207 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1937]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1937_0, step_1937_1, step_1937_2, step_1937_3, step_1937_4, step_1937_5]

theorem empty_1937 : search 184 [57584] 7 48399 5 13 5 9 [0] = [] := by
  rw [shape_1937]
  rw [leaf_1938, leaf_1939, leaf_1940, leaf_1941]
  rfl
