import Conway.Z11Kernel
import Conway.Z11Kernel.L3801
import Conway.Z11Kernel.E3802
import Conway.Z11Kernel.L3914
import Conway.Z11Kernel.E3915

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3800 : rowOpen [2015584] 6 27434 5 11 [5] = true := by
  decide +kernel

theorem step_3800_0 : step 0 [2015584] 6 27434 5 11 5 [5] = some (7, 27434, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_3800_1 : step 1 [2015584] 6 27434 5 11 5 [5] = some (7, 74090, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_3800_2 : step 2 [2015584] 6 27434 5 11 5 [5] = some (7, 120746, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_3800_3 : step 3 [2015584] 6 27434 5 11 5 [5] = some (7, 167402, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_3800_4 : step 4 [2015584] 6 27434 5 11 5 [5] = none := by
  decide +kernel

theorem step_3800_5 : step 5 [2015584] 6 27434 5 11 5 [5] = none := by
  decide +kernel

theorem shape_3800 : search 185 [2015584] 6 27434 5 11 5 9 [5] =
    (((((search 184 [2015584] 7 27434 5 11 5 9 [5] ++ search 184 [2015584] 7 74090 4 10 5 9 [4]) ++ search 184 [2015584] 7 120746 3 7 5 9 [3]) ++ search 184 [2015584] 7 167402 2 2 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3800]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3800_0, step_3800_1, step_3800_2, step_3800_3, step_3800_4, step_3800_5]

theorem empty_3800 : search 185 [2015584] 6 27434 5 11 5 9 [5] = [] := by
  rw [shape_3800]
  rw [leaf_3801, empty_3802, leaf_3914, empty_3915]
  rfl
