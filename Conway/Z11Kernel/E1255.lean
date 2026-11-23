import Conway.Z11Kernel
import Conway.Z11Kernel.L1256
import Conway.Z11Kernel.E1257
import Conway.Z11Kernel.L1289

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1255 : rowOpen [345264] 6 15820 4 6 [2] = true := by
  decide +kernel

theorem step_1255_0 : step 0 [345264] 6 15820 4 6 5 [2] = some (7, 15820, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1255_1 : step 1 [345264] 6 15820 4 6 5 [2] = some (7, 62476, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_1255_2 : step 2 [345264] 6 15820 4 6 5 [2] = some (7, 109132, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_1255_3 : step 3 [345264] 6 15820 4 6 5 [2] = none := by
  decide +kernel

theorem step_1255_4 : step 4 [345264] 6 15820 4 6 5 [2] = none := by
  decide +kernel

theorem step_1255_5 : step 5 [345264] 6 15820 4 6 5 [2] = none := by
  decide +kernel

theorem shape_1255 : search 185 [345264] 6 15820 4 6 5 9 [2] =
    (((((search 184 [345264] 7 15820 4 6 5 9 [2] ++ search 184 [345264] 7 62476 3 5 5 9 [1]) ++ search 184 [345264] 7 109132 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1255]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1255_0, step_1255_1, step_1255_2, step_1255_3, step_1255_4, step_1255_5]

theorem empty_1255 : search 185 [345264] 6 15820 4 6 5 9 [2] = [] := by
  rw [shape_1255]
  rw [leaf_1256, empty_1257, leaf_1289]
  rfl
