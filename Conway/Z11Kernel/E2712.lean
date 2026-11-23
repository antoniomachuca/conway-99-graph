import Conway.Z11Kernel
import Conway.Z11Kernel.E2713
import Conway.Z11Kernel.E2725
import Conway.Z11Kernel.L2731

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2712 : rowOpen [2015584, 7388714] 2 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_2712_0 : step 0 [2015584, 7388714] 2 2 12 30 5 [12, 18] = some (3, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_2712_1 : step 1 [2015584, 7388714] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_2712_2 : step 2 [2015584, 7388714] 2 2 12 30 5 [12, 18] = some (3, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_2712_3 : step 3 [2015584, 7388714] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_2712_4 : step 4 [2015584, 7388714] 2 2 12 30 5 [12, 18] = some (3, 146, 8, 10, 5, [4, 18]) := by
  decide +kernel

theorem step_2712_5 : step 5 [2015584, 7388714] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem shape_2712 : search 181 [2015584, 7388714] 2 2 12 30 5 9 [12, 18] =
    (((((search 180 [2015584, 7388714] 3 2 12 30 5 9 [12, 18] ++ []) ++ search 180 [2015584, 7388714] 3 74 10 24 5 9 [8, 18]) ++ []) ++ search 180 [2015584, 7388714] 3 146 8 10 5 9 [4, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2712]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2712_0, step_2712_1, step_2712_2, step_2712_3, step_2712_4, step_2712_5]

theorem empty_2712 : search 181 [2015584, 7388714] 2 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_2712]
  rw [empty_2713, empty_2725, leaf_2731]
  rfl
