import Conway.Z11Kernel
import Conway.Z11Kernel.L8388
import Conway.Z11Kernel.L8389
import Conway.Z11Kernel.E8390

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8387 : rowOpen [2015584, 3939194] 7 203690 4 8 [4, 8] = true := by
  decide +kernel

theorem step_8387_0 : step 0 [2015584, 3939194] 7 203690 4 8 5 [4, 8] = some (8, 203690, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_8387_1 : step 1 [2015584, 3939194] 7 203690 4 8 5 [4, 8] = some (8, 483626, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_8387_2 : step 2 [2015584, 3939194] 7 203690 4 8 5 [4, 8] = some (8, 763562, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_8387_3 : step 3 [2015584, 3939194] 7 203690 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_8387_4 : step 4 [2015584, 3939194] 7 203690 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_8387_5 : step 5 [2015584, 3939194] 7 203690 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_8387 : search 176 [2015584, 3939194] 7 203690 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 3939194] 8 203690 4 8 5 9 [4, 8] ++ search 175 [2015584, 3939194] 8 483626 3 7 5 9 [3, 6]) ++ search 175 [2015584, 3939194] 8 763562 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8387]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8387_0, step_8387_1, step_8387_2, step_8387_3, step_8387_4, step_8387_5]

theorem empty_8387 : search 176 [2015584, 3939194] 7 203690 4 8 5 9 [4, 8] = [] := by
  rw [shape_8387]
  rw [leaf_8388, leaf_8389, empty_8390]
  rfl
