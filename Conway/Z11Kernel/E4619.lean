import Conway.Z11Kernel
import Conway.Z11Kernel.L4620
import Conway.Z11Kernel.L4621
import Conway.Z11Kernel.E4622
import Conway.Z11Kernel.L4658
import Conway.Z11Kernel.E4659

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4619 : rowOpen [2015584] 7 63938 6 20 [6] = true := by
  decide +kernel

theorem step_4619_0 : step 0 [2015584] 7 63938 6 20 5 [6] = some (8, 63938, 6, 20, 5, [6]) := by
  decide +kernel

theorem step_4619_1 : step 1 [2015584] 7 63938 6 20 5 [6] = some (8, 343874, 5, 19, 5, [5]) := by
  decide +kernel

theorem step_4619_2 : step 2 [2015584] 7 63938 6 20 5 [6] = some (8, 623810, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_4619_3 : step 3 [2015584] 7 63938 6 20 5 [6] = some (8, 903746, 3, 11, 5, [3]) := by
  decide +kernel

theorem step_4619_4 : step 4 [2015584] 7 63938 6 20 5 [6] = some (8, 1183682, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4619_5 : step 5 [2015584] 7 63938 6 20 5 [6] = none := by
  decide +kernel

theorem shape_4619 : search 184 [2015584] 7 63938 6 20 5 9 [6] =
    (((((search 183 [2015584] 8 63938 6 20 5 9 [6] ++ search 183 [2015584] 8 343874 5 19 5 9 [5]) ++ search 183 [2015584] 8 623810 4 16 5 9 [4]) ++ search 183 [2015584] 8 903746 3 11 5 9 [3]) ++ search 183 [2015584] 8 1183682 2 4 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4619]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4619_0, step_4619_1, step_4619_2, step_4619_3, step_4619_4, step_4619_5]

theorem empty_4619 : search 184 [2015584] 7 63938 6 20 5 9 [6] = [] := by
  rw [shape_4619]
  rw [leaf_4620, leaf_4621, empty_4622, leaf_4658, empty_4659]
  rfl
