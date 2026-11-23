import Conway.Z11Kernel
import Conway.Z11Kernel.L4177
import Conway.Z11Kernel.L4178
import Conway.Z11Kernel.E4179
import Conway.Z11Kernel.E4321
import Conway.Z11Kernel.L4470
import Conway.Z11Kernel.L4471

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4176 : rowOpen [2015584] 5 434 10 26 [10] = true := by
  decide +kernel

theorem step_4176_0 : step 0 [2015584] 5 434 10 26 5 [10] = some (6, 434, 10, 26, 5, [10]) := by
  decide +kernel

theorem step_4176_1 : step 1 [2015584] 5 434 10 26 5 [10] = some (6, 8210, 9, 25, 5, [9]) := by
  decide +kernel

theorem step_4176_2 : step 2 [2015584] 5 434 10 26 5 [10] = some (6, 15986, 8, 22, 5, [8]) := by
  decide +kernel

theorem step_4176_3 : step 3 [2015584] 5 434 10 26 5 [10] = some (6, 23762, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_4176_4 : step 4 [2015584] 5 434 10 26 5 [10] = some (6, 31538, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_4176_5 : step 5 [2015584] 5 434 10 26 5 [10] = some (6, 39314, 5, 1, 5, [5]) := by
  decide +kernel

theorem shape_4176 : search 186 [2015584] 5 434 10 26 5 9 [10] =
    (((((search 185 [2015584] 6 434 10 26 5 9 [10] ++ search 185 [2015584] 6 8210 9 25 5 9 [9]) ++ search 185 [2015584] 6 15986 8 22 5 9 [8]) ++ search 185 [2015584] 6 23762 7 17 5 9 [7]) ++ search 185 [2015584] 6 31538 6 10 5 9 [6]) ++ search 185 [2015584] 6 39314 5 1 5 9 [5]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4176]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4176_0, step_4176_1, step_4176_2, step_4176_3, step_4176_4, step_4176_5]

theorem empty_4176 : search 186 [2015584] 5 434 10 26 5 9 [10] = [] := by
  rw [shape_4176]
  rw [leaf_4177, leaf_4178, empty_4179, empty_4321, leaf_4470, leaf_4471]
  rfl
