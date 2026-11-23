import Conway.Z11Kernel
import Conway.Z11Kernel.L7383
import Conway.Z11Kernel.L7384
import Conway.Z11Kernel.L7385
import Conway.Z11Kernel.E7386

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7382 : rowOpen [2015584, 5390714] 7 151850 4 10 [4, 6] = true := by
  decide +kernel

theorem step_7382_0 : step 0 [2015584, 5390714] 7 151850 4 10 5 [4, 6] = some (8, 151850, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_7382_1 : step 1 [2015584, 5390714] 7 151850 4 10 5 [4, 6] = some (8, 431786, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_7382_2 : step 2 [2015584, 5390714] 7 151850 4 10 5 [4, 6] = some (8, 711722, 2, 6, 5, [2, 4]) := by
  decide +kernel

theorem step_7382_3 : step 3 [2015584, 5390714] 7 151850 4 10 5 [4, 6] = some (8, 991658, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_7382_4 : step 4 [2015584, 5390714] 7 151850 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_7382_5 : step 5 [2015584, 5390714] 7 151850 4 10 5 [4, 6] = none := by
  decide +kernel

theorem shape_7382 : search 176 [2015584, 5390714] 7 151850 4 10 5 9 [4, 6] =
    (((((search 175 [2015584, 5390714] 8 151850 4 10 5 9 [4, 6] ++ search 175 [2015584, 5390714] 8 431786 3 9 5 9 [3, 5]) ++ search 175 [2015584, 5390714] 8 711722 2 6 5 9 [2, 4]) ++ search 175 [2015584, 5390714] 8 991658 1 1 5 9 [1, 3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7382]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7382_0, step_7382_1, step_7382_2, step_7382_3, step_7382_4, step_7382_5]

theorem empty_7382 : search 176 [2015584, 5390714] 7 151850 4 10 5 9 [4, 6] = [] := by
  rw [shape_7382]
  rw [leaf_7383, leaf_7384, leaf_7385, empty_7386]
  rfl
