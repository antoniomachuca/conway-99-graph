import Conway.Z11Kernel
import Conway.Z11Kernel.L7148
import Conway.Z11Kernel.L7149
import Conway.Z11Kernel.E7150
import Conway.Z11Kernel.L7166

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7147 : rowOpen [2015584, 4036394] 6 13178 6 12 [6, 12] = true := by
  decide +kernel

theorem step_7147_0 : step 0 [2015584, 4036394] 6 13178 6 12 5 [6, 12] = some (7, 13178, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_7147_1 : step 1 [2015584, 4036394] 6 13178 6 12 5 [6, 12] = some (7, 59834, 5, 11, 5, [5, 10]) := by
  decide +kernel

theorem step_7147_2 : step 2 [2015584, 4036394] 6 13178 6 12 5 [6, 12] = some (7, 106490, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_7147_3 : step 3 [2015584, 4036394] 6 13178 6 12 5 [6, 12] = some (7, 153146, 3, 3, 5, [3, 6]) := by
  decide +kernel

theorem step_7147_4 : step 4 [2015584, 4036394] 6 13178 6 12 5 [6, 12] = none := by
  decide +kernel

theorem step_7147_5 : step 5 [2015584, 4036394] 6 13178 6 12 5 [6, 12] = none := by
  decide +kernel

theorem shape_7147 : search 177 [2015584, 4036394] 6 13178 6 12 5 9 [6, 12] =
    (((((search 176 [2015584, 4036394] 7 13178 6 12 5 9 [6, 12] ++ search 176 [2015584, 4036394] 7 59834 5 11 5 9 [5, 10]) ++ search 176 [2015584, 4036394] 7 106490 4 8 5 9 [4, 8]) ++ search 176 [2015584, 4036394] 7 153146 3 3 5 9 [3, 6]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7147]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7147_0, step_7147_1, step_7147_2, step_7147_3, step_7147_4, step_7147_5]

theorem empty_7147 : search 177 [2015584, 4036394] 6 13178 6 12 5 9 [6, 12] = [] := by
  rw [shape_7147]
  rw [leaf_7148, leaf_7149, empty_7150, leaf_7166]
  rfl
