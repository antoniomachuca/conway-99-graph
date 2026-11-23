import Conway.Z11Kernel
import Conway.Z11Kernel.L8514
import Conway.Z11Kernel.L8515
import Conway.Z11Kernel.L8516
import Conway.Z11Kernel.E8517
import Conway.Z11Kernel.L8530

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8513 : rowOpen [2015584, 2034074] 7 149258 6 18 [6, 6] = true := by
  decide +kernel

theorem step_8513_0 : step 0 [2015584, 2034074] 7 149258 6 18 5 [6, 6] = some (8, 149258, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_8513_1 : step 1 [2015584, 2034074] 7 149258 6 18 5 [6, 6] = some (8, 429194, 5, 17, 5, [5, 5]) := by
  decide +kernel

theorem step_8513_2 : step 2 [2015584, 2034074] 7 149258 6 18 5 [6, 6] = some (8, 709130, 4, 14, 5, [4, 4]) := by
  decide +kernel

theorem step_8513_3 : step 3 [2015584, 2034074] 7 149258 6 18 5 [6, 6] = some (8, 989066, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_8513_4 : step 4 [2015584, 2034074] 7 149258 6 18 5 [6, 6] = some (8, 1269002, 2, 2, 5, [2, 2]) := by
  decide +kernel

theorem step_8513_5 : step 5 [2015584, 2034074] 7 149258 6 18 5 [6, 6] = none := by
  decide +kernel

theorem shape_8513 : search 176 [2015584, 2034074] 7 149258 6 18 5 9 [6, 6] =
    (((((search 175 [2015584, 2034074] 8 149258 6 18 5 9 [6, 6] ++ search 175 [2015584, 2034074] 8 429194 5 17 5 9 [5, 5]) ++ search 175 [2015584, 2034074] 8 709130 4 14 5 9 [4, 4]) ++ search 175 [2015584, 2034074] 8 989066 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2034074] 8 1269002 2 2 5 9 [2, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8513]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8513_0, step_8513_1, step_8513_2, step_8513_3, step_8513_4, step_8513_5]

theorem empty_8513 : search 176 [2015584, 2034074] 7 149258 6 18 5 9 [6, 6] = [] := by
  rw [shape_8513]
  rw [leaf_8514, leaf_8515, leaf_8516, empty_8517, leaf_8530]
  rfl
