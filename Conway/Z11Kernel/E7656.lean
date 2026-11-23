import Conway.Z11Kernel
import Conway.Z11Kernel.L7657
import Conway.Z11Kernel.E7658
import Conway.Z11Kernel.L7674
import Conway.Z11Kernel.L7675

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7656 : rowOpen [2015584, 4062314] 6 33914 5 9 [5, 11] = true := by
  decide +kernel

theorem step_7656_0 : step 0 [2015584, 4062314] 6 33914 5 9 5 [5, 11] = some (7, 33914, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_7656_1 : step 1 [2015584, 4062314] 6 33914 5 9 5 [5, 11] = some (7, 80570, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_7656_2 : step 2 [2015584, 4062314] 6 33914 5 9 5 [5, 11] = some (7, 127226, 3, 5, 5, [3, 5]) := by
  decide +kernel

theorem step_7656_3 : step 3 [2015584, 4062314] 6 33914 5 9 5 [5, 11] = some (7, 173882, 2, 0, 5, [2, 2]) := by
  decide +kernel

theorem step_7656_4 : step 4 [2015584, 4062314] 6 33914 5 9 5 [5, 11] = none := by
  decide +kernel

theorem step_7656_5 : step 5 [2015584, 4062314] 6 33914 5 9 5 [5, 11] = none := by
  decide +kernel

theorem shape_7656 : search 177 [2015584, 4062314] 6 33914 5 9 5 9 [5, 11] =
    (((((search 176 [2015584, 4062314] 7 33914 5 9 5 9 [5, 11] ++ search 176 [2015584, 4062314] 7 80570 4 8 5 9 [4, 8]) ++ search 176 [2015584, 4062314] 7 127226 3 5 5 9 [3, 5]) ++ search 176 [2015584, 4062314] 7 173882 2 0 5 9 [2, 2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7656]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7656_0, step_7656_1, step_7656_2, step_7656_3, step_7656_4, step_7656_5]

theorem empty_7656 : search 177 [2015584, 4062314] 6 33914 5 9 5 9 [5, 11] = [] := by
  rw [shape_7656]
  rw [leaf_7657, empty_7658, leaf_7674, leaf_7675]
  rfl
