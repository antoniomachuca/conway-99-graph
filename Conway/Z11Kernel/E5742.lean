import Conway.Z11Kernel
import Conway.Z11Kernel.L5743
import Conway.Z11Kernel.L5744
import Conway.Z11Kernel.E5745

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5742 : rowOpen [2015584, 5625074] 7 197426 3 5 [3, 7] = true := by
  decide +kernel

theorem step_5742_0 : step 0 [2015584, 5625074] 7 197426 3 5 5 [3, 7] = some (8, 197426, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_5742_1 : step 1 [2015584, 5625074] 7 197426 3 5 5 [3, 7] = some (8, 477362, 2, 4, 5, [2, 5]) := by
  decide +kernel

theorem step_5742_2 : step 2 [2015584, 5625074] 7 197426 3 5 5 [3, 7] = some (8, 757298, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_5742_3 : step 3 [2015584, 5625074] 7 197426 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_5742_4 : step 4 [2015584, 5625074] 7 197426 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_5742_5 : step 5 [2015584, 5625074] 7 197426 3 5 5 [3, 7] = none := by
  decide +kernel

theorem shape_5742 : search 176 [2015584, 5625074] 7 197426 3 5 5 9 [3, 7] =
    (((((search 175 [2015584, 5625074] 8 197426 3 5 5 9 [3, 7] ++ search 175 [2015584, 5625074] 8 477362 2 4 5 9 [2, 5]) ++ search 175 [2015584, 5625074] 8 757298 1 1 5 9 [1, 3]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5742]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5742_0, step_5742_1, step_5742_2, step_5742_3, step_5742_4, step_5742_5]

theorem empty_5742 : search 176 [2015584, 5625074] 7 197426 3 5 5 9 [3, 7] = [] := by
  rw [shape_5742]
  rw [leaf_5743, leaf_5744, empty_5745]
  rfl
