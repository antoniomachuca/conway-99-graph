import Conway.Z11Kernel
import Conway.Z11Kernel.E7544
import Conway.Z11Kernel.E7581
import Conway.Z11Kernel.L7587

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7543 : rowOpen [2015584, 5695274] 2 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_7543_0 : step 0 [2015584, 5695274] 2 2 12 30 5 [12, 18] = some (3, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_7543_1 : step 1 [2015584, 5695274] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_7543_2 : step 2 [2015584, 5695274] 2 2 12 30 5 [12, 18] = some (3, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_7543_3 : step 3 [2015584, 5695274] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem step_7543_4 : step 4 [2015584, 5695274] 2 2 12 30 5 [12, 18] = some (3, 146, 8, 10, 5, [4, 18]) := by
  decide +kernel

theorem step_7543_5 : step 5 [2015584, 5695274] 2 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem shape_7543 : search 181 [2015584, 5695274] 2 2 12 30 5 9 [12, 18] =
    (((((search 180 [2015584, 5695274] 3 2 12 30 5 9 [12, 18] ++ []) ++ search 180 [2015584, 5695274] 3 74 10 24 5 9 [8, 18]) ++ []) ++ search 180 [2015584, 5695274] 3 146 8 10 5 9 [4, 18]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7543]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7543_0, step_7543_1, step_7543_2, step_7543_3, step_7543_4, step_7543_5]

theorem empty_7543 : search 181 [2015584, 5695274] 2 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_7543]
  rw [empty_7544, empty_7581, leaf_7587]
  rfl
