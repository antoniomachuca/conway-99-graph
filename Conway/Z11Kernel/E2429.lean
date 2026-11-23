import Conway.Z11Kernel
import Conway.Z11Kernel.L2430
import Conway.Z11Kernel.L2431
import Conway.Z11Kernel.E2432
import Conway.Z11Kernel.E2452

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2429 : rowOpen [2015584] 7 158114 5 13 [5] = true := by
  decide +kernel

theorem step_2429_0 : step 0 [2015584] 7 158114 5 13 5 [5] = some (8, 158114, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_2429_1 : step 1 [2015584] 7 158114 5 13 5 [5] = some (8, 438050, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_2429_2 : step 2 [2015584] 7 158114 5 13 5 [5] = some (8, 717986, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_2429_3 : step 3 [2015584] 7 158114 5 13 5 [5] = some (8, 997922, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_2429_4 : step 4 [2015584] 7 158114 5 13 5 [5] = none := by
  decide +kernel

theorem step_2429_5 : step 5 [2015584] 7 158114 5 13 5 [5] = none := by
  decide +kernel

theorem shape_2429 : search 184 [2015584] 7 158114 5 13 5 9 [5] =
    (((((search 183 [2015584] 8 158114 5 13 5 9 [5] ++ search 183 [2015584] 8 438050 4 12 5 9 [4]) ++ search 183 [2015584] 8 717986 3 9 5 9 [3]) ++ search 183 [2015584] 8 997922 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2429]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2429_0, step_2429_1, step_2429_2, step_2429_3, step_2429_4, step_2429_5]

theorem empty_2429 : search 184 [2015584] 7 158114 5 13 5 9 [5] = [] := by
  rw [shape_2429]
  rw [leaf_2430, leaf_2431, empty_2432, empty_2452]
  rfl
