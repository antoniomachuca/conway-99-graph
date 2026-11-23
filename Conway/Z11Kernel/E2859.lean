import Conway.Z11Kernel
import Conway.Z11Kernel.E2860
import Conway.Z11Kernel.E2866
import Conway.Z11Kernel.L2871

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2859 : rowOpen [2015584, 5950154, 2111834] 3 115 9 23 [9, 19, 17] = true := by
  decide +kernel

theorem step_2859_0 : step 0 [2015584, 5950154, 2111834] 3 115 9 23 5 [9, 19, 17] = some (4, 115, 9, 23, 5, [9, 19, 17]) := by
  decide +kernel

theorem step_2859_1 : step 1 [2015584, 5950154, 2111834] 3 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem step_2859_2 : step 2 [2015584, 5950154, 2111834] 3 115 9 23 5 [9, 19, 17] = some (4, 547, 7, 17, 5, [7, 17, 11]) := by
  decide +kernel

theorem step_2859_3 : step 3 [2015584, 5950154, 2111834] 3 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem step_2859_4 : step 4 [2015584, 5950154, 2111834] 3 115 9 23 5 [9, 19, 17] = some (4, 979, 5, 3, 5, [5, 15, 5]) := by
  decide +kernel

theorem step_2859_5 : step 5 [2015584, 5950154, 2111834] 3 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem shape_2859 : search 173 [2015584, 5950154, 2111834] 3 115 9 23 5 9 [9, 19, 17] =
    (((((search 172 [2015584, 5950154, 2111834] 4 115 9 23 5 9 [9, 19, 17] ++ []) ++ search 172 [2015584, 5950154, 2111834] 4 547 7 17 5 9 [7, 17, 11]) ++ []) ++ search 172 [2015584, 5950154, 2111834] 4 979 5 3 5 9 [5, 15, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2859]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2859_0, step_2859_1, step_2859_2, step_2859_3, step_2859_4, step_2859_5]

theorem empty_2859 : search 173 [2015584, 5950154, 2111834] 3 115 9 23 5 9 [9, 19, 17] = [] := by
  rw [shape_2859]
  rw [empty_2860, empty_2866, leaf_2871]
  rfl
