import Conway.Z11Kernel
import Conway.Z11Kernel.L4180
import Conway.Z11Kernel.L4181
import Conway.Z11Kernel.E4182
import Conway.Z11Kernel.E4228
import Conway.Z11Kernel.L4320

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4179 : rowOpen [2015584] 6 15986 8 22 [8] = true := by
  decide +kernel

theorem step_4179_0 : step 0 [2015584] 6 15986 8 22 5 [8] = some (7, 15986, 8, 22, 5, [8]) := by
  decide +kernel

theorem step_4179_1 : step 1 [2015584] 6 15986 8 22 5 [8] = some (7, 62642, 7, 21, 5, [7]) := by
  decide +kernel

theorem step_4179_2 : step 2 [2015584] 6 15986 8 22 5 [8] = some (7, 109298, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_4179_3 : step 3 [2015584] 6 15986 8 22 5 [8] = some (7, 155954, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_4179_4 : step 4 [2015584] 6 15986 8 22 5 [8] = some (7, 202610, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_4179_5 : step 5 [2015584] 6 15986 8 22 5 [8] = none := by
  decide +kernel

theorem shape_4179 : search 185 [2015584] 6 15986 8 22 5 9 [8] =
    (((((search 184 [2015584] 7 15986 8 22 5 9 [8] ++ search 184 [2015584] 7 62642 7 21 5 9 [7]) ++ search 184 [2015584] 7 109298 6 18 5 9 [6]) ++ search 184 [2015584] 7 155954 5 13 5 9 [5]) ++ search 184 [2015584] 7 202610 4 6 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4179]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4179_0, step_4179_1, step_4179_2, step_4179_3, step_4179_4, step_4179_5]

theorem empty_4179 : search 185 [2015584] 6 15986 8 22 5 9 [8] = [] := by
  rw [shape_4179]
  rw [leaf_4180, leaf_4181, empty_4182, empty_4228, leaf_4320]
  rfl
