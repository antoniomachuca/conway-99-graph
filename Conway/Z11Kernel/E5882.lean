import Conway.Z11Kernel
import Conway.Z11Kernel.L5883
import Conway.Z11Kernel.L5884
import Conway.Z11Kernel.L5885
import Conway.Z11Kernel.L5886
import Conway.Z11Kernel.E5887

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5882 : rowOpen [2015584, 959474] 8 384050 4 16 [4, 0] = true := by
  decide +kernel

theorem step_5882_0 : step 0 [2015584, 959474] 8 384050 4 16 5 [4, 0] = some (9, 384050, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_5882_1 : step 1 [2015584, 959474] 8 384050 4 16 5 [4, 0] = some (9, 2063666, 3, 15, 5, [3, 0]) := by
  decide +kernel

theorem step_5882_2 : step 2 [2015584, 959474] 8 384050 4 16 5 [4, 0] = some (9, 3743282, 2, 12, 5, [2, 0]) := by
  decide +kernel

theorem step_5882_3 : step 3 [2015584, 959474] 8 384050 4 16 5 [4, 0] = some (9, 5422898, 1, 7, 5, [1, 0]) := by
  decide +kernel

theorem step_5882_4 : step 4 [2015584, 959474] 8 384050 4 16 5 [4, 0] = some (9, 7102514, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5882_5 : step 5 [2015584, 959474] 8 384050 4 16 5 [4, 0] = none := by
  decide +kernel

theorem shape_5882 : search 175 [2015584, 959474] 8 384050 4 16 5 9 [4, 0] =
    (((((search 174 [2015584, 959474] 9 384050 4 16 5 9 [4, 0] ++ search 174 [2015584, 959474] 9 2063666 3 15 5 9 [3, 0]) ++ search 174 [2015584, 959474] 9 3743282 2 12 5 9 [2, 0]) ++ search 174 [2015584, 959474] 9 5422898 1 7 5 9 [1, 0]) ++ search 174 [2015584, 959474] 9 7102514 0 0 5 9 [0, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5882]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5882_0, step_5882_1, step_5882_2, step_5882_3, step_5882_4, step_5882_5]

theorem empty_5882 : search 175 [2015584, 959474] 8 384050 4 16 5 9 [4, 0] = [] := by
  rw [shape_5882]
  rw [leaf_5883, leaf_5884, leaf_5885, leaf_5886, empty_5887]
  rfl
