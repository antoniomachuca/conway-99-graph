import Conway.Z11Kernel
import Conway.Z11Kernel.L4299
import Conway.Z11Kernel.L4300
import Conway.Z11Kernel.L4301
import Conway.Z11Kernel.L4302
import Conway.Z11Kernel.L4303

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4298 : rowOpen [2015584, 4354994, 3706994] 4 85 9 25 [9, 18, 18] = true := by
  decide +kernel

theorem step_4298_0 : step 0 [2015584, 4354994, 3706994] 4 85 9 25 5 [9, 18, 18] = some (5, 85, 9, 25, 5, [9, 18, 18]) := by
  decide +kernel

theorem step_4298_1 : step 1 [2015584, 4354994, 3706994] 4 85 9 25 5 [9, 18, 18] = some (5, 1381, 8, 24, 5, [8, 18, 14]) := by
  decide +kernel

theorem step_4298_2 : step 2 [2015584, 4354994, 3706994] 4 85 9 25 5 [9, 18, 18] = some (5, 2677, 7, 21, 5, [7, 18, 10]) := by
  decide +kernel

theorem step_4298_3 : step 3 [2015584, 4354994, 3706994] 4 85 9 25 5 [9, 18, 18] = some (5, 3973, 6, 16, 5, [6, 18, 6]) := by
  decide +kernel

theorem step_4298_4 : step 4 [2015584, 4354994, 3706994] 4 85 9 25 5 [9, 18, 18] = some (5, 5269, 5, 9, 5, [5, 18, 2]) := by
  decide +kernel

theorem step_4298_5 : step 5 [2015584, 4354994, 3706994] 4 85 9 25 5 [9, 18, 18] = none := by
  decide +kernel

theorem shape_4298 : search 172 [2015584, 4354994, 3706994] 4 85 9 25 5 9 [9, 18, 18] =
    (((((search 171 [2015584, 4354994, 3706994] 5 85 9 25 5 9 [9, 18, 18] ++ search 171 [2015584, 4354994, 3706994] 5 1381 8 24 5 9 [8, 18, 14]) ++ search 171 [2015584, 4354994, 3706994] 5 2677 7 21 5 9 [7, 18, 10]) ++ search 171 [2015584, 4354994, 3706994] 5 3973 6 16 5 9 [6, 18, 6]) ++ search 171 [2015584, 4354994, 3706994] 5 5269 5 9 5 9 [5, 18, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4298]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4298_0, step_4298_1, step_4298_2, step_4298_3, step_4298_4, step_4298_5]

theorem empty_4298 : search 172 [2015584, 4354994, 3706994] 4 85 9 25 5 9 [9, 18, 18] = [] := by
  rw [shape_4298]
  rw [leaf_4299, leaf_4300, leaf_4301, leaf_4302, leaf_4303]
  rfl
