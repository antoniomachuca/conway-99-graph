import Conway.Z11Kernel
import Conway.Z11Kernel.E2393
import Conway.Z11Kernel.E8795
import Conway.Z11Kernel.L8806

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2392 : rowOpen [2015584] 1 2 12 30 [12] = true := by
  decide +kernel

theorem step_2392_0 : step 0 [2015584] 1 2 12 30 5 [12] = some (2, 2, 12, 30, 5, [12]) := by
  decide +kernel

theorem step_2392_1 : step 1 [2015584] 1 2 12 30 5 [12] = none := by
  decide +kernel

theorem step_2392_2 : step 2 [2015584] 1 2 12 30 5 [12] = some (2, 14, 10, 24, 5, [8]) := by
  decide +kernel

theorem step_2392_3 : step 3 [2015584] 1 2 12 30 5 [12] = none := by
  decide +kernel

theorem step_2392_4 : step 4 [2015584] 1 2 12 30 5 [12] = some (2, 26, 8, 10, 5, [4]) := by
  decide +kernel

theorem step_2392_5 : step 5 [2015584] 1 2 12 30 5 [12] = none := by
  decide +kernel

theorem shape_2392 : search 190 [2015584] 1 2 12 30 5 9 [12] =
    (((((search 189 [2015584] 2 2 12 30 5 9 [12] ++ []) ++ search 189 [2015584] 2 14 10 24 5 9 [8]) ++ []) ++ search 189 [2015584] 2 26 8 10 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (1 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2392]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2392_0, step_2392_1, step_2392_2, step_2392_3, step_2392_4, step_2392_5]

theorem empty_2392 : search 190 [2015584] 1 2 12 30 5 9 [12] = [] := by
  rw [shape_2392]
  rw [empty_2393, empty_8795, leaf_8806]
  rfl
