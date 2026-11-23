import Conway.Z11Kernel
import Conway.Z11Kernel.L3803
import Conway.Z11Kernel.E3804
import Conway.Z11Kernel.L3859
import Conway.Z11Kernel.E3860

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3802 : rowOpen [2015584] 7 74090 4 10 [4] = true := by
  decide +kernel

theorem step_3802_0 : step 0 [2015584] 7 74090 4 10 5 [4] = some (8, 74090, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_3802_1 : step 1 [2015584] 7 74090 4 10 5 [4] = some (8, 354026, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_3802_2 : step 2 [2015584] 7 74090 4 10 5 [4] = some (8, 633962, 2, 6, 5, [2]) := by
  decide +kernel

theorem step_3802_3 : step 3 [2015584] 7 74090 4 10 5 [4] = some (8, 913898, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_3802_4 : step 4 [2015584] 7 74090 4 10 5 [4] = none := by
  decide +kernel

theorem step_3802_5 : step 5 [2015584] 7 74090 4 10 5 [4] = none := by
  decide +kernel

theorem shape_3802 : search 184 [2015584] 7 74090 4 10 5 9 [4] =
    (((((search 183 [2015584] 8 74090 4 10 5 9 [4] ++ search 183 [2015584] 8 354026 3 9 5 9 [3]) ++ search 183 [2015584] 8 633962 2 6 5 9 [2]) ++ search 183 [2015584] 8 913898 1 1 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3802]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3802_0, step_3802_1, step_3802_2, step_3802_3, step_3802_4, step_3802_5]

theorem empty_3802 : search 184 [2015584] 7 74090 4 10 5 9 [4] = [] := by
  rw [shape_3802]
  rw [leaf_3803, empty_3804, leaf_3859, empty_3860]
  rfl
