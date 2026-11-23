import Conway.Z11Kernel
import Conway.Z11Kernel.L2402
import Conway.Z11Kernel.L2403
import Conway.Z11Kernel.E2404
import Conway.Z11Kernel.E2429
import Conway.Z11Kernel.L2471

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2401 : rowOpen [2015584] 6 18146 8 22 [8] = true := by
  decide +kernel

theorem step_2401_0 : step 0 [2015584] 6 18146 8 22 5 [8] = some (7, 18146, 8, 22, 5, [8]) := by
  decide +kernel

theorem step_2401_1 : step 1 [2015584] 6 18146 8 22 5 [8] = some (7, 64802, 7, 21, 5, [7]) := by
  decide +kernel

theorem step_2401_2 : step 2 [2015584] 6 18146 8 22 5 [8] = some (7, 111458, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_2401_3 : step 3 [2015584] 6 18146 8 22 5 [8] = some (7, 158114, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_2401_4 : step 4 [2015584] 6 18146 8 22 5 [8] = some (7, 204770, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_2401_5 : step 5 [2015584] 6 18146 8 22 5 [8] = none := by
  decide +kernel

theorem shape_2401 : search 185 [2015584] 6 18146 8 22 5 9 [8] =
    (((((search 184 [2015584] 7 18146 8 22 5 9 [8] ++ search 184 [2015584] 7 64802 7 21 5 9 [7]) ++ search 184 [2015584] 7 111458 6 18 5 9 [6]) ++ search 184 [2015584] 7 158114 5 13 5 9 [5]) ++ search 184 [2015584] 7 204770 4 6 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2401]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2401_0, step_2401_1, step_2401_2, step_2401_3, step_2401_4, step_2401_5]

theorem empty_2401 : search 185 [2015584] 6 18146 8 22 5 9 [8] = [] := by
  rw [shape_2401]
  rw [leaf_2402, leaf_2403, empty_2404, empty_2429, leaf_2471]
  rfl
