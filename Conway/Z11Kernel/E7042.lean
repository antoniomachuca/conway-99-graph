import Conway.Z11Kernel
import Conway.Z11Kernel.L7043
import Conway.Z11Kernel.L7044
import Conway.Z11Kernel.E7045
import Conway.Z11Kernel.L7061

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7042 : rowOpen [2015584, 4308554] 6 20954 5 9 [5, 11] = true := by
  decide +kernel

theorem step_7042_0 : step 0 [2015584, 4308554] 6 20954 5 9 5 [5, 11] = some (7, 20954, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_7042_1 : step 1 [2015584, 4308554] 6 20954 5 9 5 [5, 11] = some (7, 67610, 4, 8, 5, [4, 9]) := by
  decide +kernel

theorem step_7042_2 : step 2 [2015584, 4308554] 6 20954 5 9 5 [5, 11] = some (7, 114266, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_7042_3 : step 3 [2015584, 4308554] 6 20954 5 9 5 [5, 11] = some (7, 160922, 2, 0, 5, [2, 5]) := by
  decide +kernel

theorem step_7042_4 : step 4 [2015584, 4308554] 6 20954 5 9 5 [5, 11] = none := by
  decide +kernel

theorem step_7042_5 : step 5 [2015584, 4308554] 6 20954 5 9 5 [5, 11] = none := by
  decide +kernel

theorem shape_7042 : search 177 [2015584, 4308554] 6 20954 5 9 5 9 [5, 11] =
    (((((search 176 [2015584, 4308554] 7 20954 5 9 5 9 [5, 11] ++ search 176 [2015584, 4308554] 7 67610 4 8 5 9 [4, 9]) ++ search 176 [2015584, 4308554] 7 114266 3 5 5 9 [3, 7]) ++ search 176 [2015584, 4308554] 7 160922 2 0 5 9 [2, 5]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7042]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7042_0, step_7042_1, step_7042_2, step_7042_3, step_7042_4, step_7042_5]

theorem empty_7042 : search 177 [2015584, 4308554] 6 20954 5 9 5 9 [5, 11] = [] := by
  rw [shape_7042]
  rw [leaf_7043, leaf_7044, empty_7045, leaf_7061]
  rfl
