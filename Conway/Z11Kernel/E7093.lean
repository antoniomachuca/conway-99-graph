import Conway.Z11Kernel
import Conway.Z11Kernel.L7094
import Conway.Z11Kernel.E7095
import Conway.Z11Kernel.L7111
import Conway.Z11Kernel.L7112

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7093 : rowOpen [2015584, 4075274] 6 20954 5 9 [5, 11] = true := by
  decide +kernel

theorem step_7093_0 : step 0 [2015584, 4075274] 6 20954 5 9 5 [5, 11] = some (7, 20954, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_7093_1 : step 1 [2015584, 4075274] 6 20954 5 9 5 [5, 11] = some (7, 67610, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_7093_2 : step 2 [2015584, 4075274] 6 20954 5 9 5 [5, 11] = some (7, 114266, 3, 5, 5, [3, 5]) := by
  decide +kernel

theorem step_7093_3 : step 3 [2015584, 4075274] 6 20954 5 9 5 [5, 11] = some (7, 160922, 2, 0, 5, [2, 2]) := by
  decide +kernel

theorem step_7093_4 : step 4 [2015584, 4075274] 6 20954 5 9 5 [5, 11] = none := by
  decide +kernel

theorem step_7093_5 : step 5 [2015584, 4075274] 6 20954 5 9 5 [5, 11] = none := by
  decide +kernel

theorem shape_7093 : search 177 [2015584, 4075274] 6 20954 5 9 5 9 [5, 11] =
    (((((search 176 [2015584, 4075274] 7 20954 5 9 5 9 [5, 11] ++ search 176 [2015584, 4075274] 7 67610 4 8 5 9 [4, 8]) ++ search 176 [2015584, 4075274] 7 114266 3 5 5 9 [3, 5]) ++ search 176 [2015584, 4075274] 7 160922 2 0 5 9 [2, 2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7093]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7093_0, step_7093_1, step_7093_2, step_7093_3, step_7093_4, step_7093_5]

theorem empty_7093 : search 177 [2015584, 4075274] 6 20954 5 9 5 9 [5, 11] = [] := by
  rw [shape_7093]
  rw [leaf_7094, empty_7095, leaf_7111, leaf_7112]
  rfl
