import Conway.Z11Kernel
import Conway.Z11Kernel.L7086
import Conway.Z11Kernel.L7087
import Conway.Z11Kernel.L7088
import Conway.Z11Kernel.L7089
import Conway.Z11Kernel.E7090
import Conway.Z11Kernel.L7114

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7085 : rowOpen [2015584, 4075274] 4 218 11 29 [11, 15] = true := by
  decide +kernel

theorem step_7085_0 : step 0 [2015584, 4075274] 4 218 11 29 5 [11, 15] = some (5, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_7085_1 : step 1 [2015584, 4075274] 4 218 11 29 5 [11, 15] = some (5, 1514, 10, 28, 5, [10, 15]) := by
  decide +kernel

theorem step_7085_2 : step 2 [2015584, 4075274] 4 218 11 29 5 [11, 15] = some (5, 2810, 9, 25, 5, [9, 15]) := by
  decide +kernel

theorem step_7085_3 : step 3 [2015584, 4075274] 4 218 11 29 5 [11, 15] = some (5, 4106, 8, 20, 5, [8, 15]) := by
  decide +kernel

theorem step_7085_4 : step 4 [2015584, 4075274] 4 218 11 29 5 [11, 15] = some (5, 5402, 7, 13, 5, [7, 15]) := by
  decide +kernel

theorem step_7085_5 : step 5 [2015584, 4075274] 4 218 11 29 5 [11, 15] = some (5, 6698, 6, 4, 5, [6, 15]) := by
  decide +kernel

theorem shape_7085 : search 179 [2015584, 4075274] 4 218 11 29 5 9 [11, 15] =
    (((((search 178 [2015584, 4075274] 5 218 11 29 5 9 [11, 15] ++ search 178 [2015584, 4075274] 5 1514 10 28 5 9 [10, 15]) ++ search 178 [2015584, 4075274] 5 2810 9 25 5 9 [9, 15]) ++ search 178 [2015584, 4075274] 5 4106 8 20 5 9 [8, 15]) ++ search 178 [2015584, 4075274] 5 5402 7 13 5 9 [7, 15]) ++ search 178 [2015584, 4075274] 5 6698 6 4 5 9 [6, 15]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7085]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7085_0, step_7085_1, step_7085_2, step_7085_3, step_7085_4, step_7085_5]

theorem empty_7085 : search 179 [2015584, 4075274] 4 218 11 29 5 9 [11, 15] = [] := by
  rw [shape_7085]
  rw [leaf_7086, leaf_7087, leaf_7088, leaf_7089, empty_7090, leaf_7114]
  rfl
