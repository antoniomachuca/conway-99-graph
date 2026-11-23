import Conway.Z11Kernel
import Conway.Z11Kernel.L4911
import Conway.Z11Kernel.L4912
import Conway.Z11Kernel.E4913

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4910 : rowOpen [2015584, 3998594] 8 704162 2 4 [2, 4] = true := by
  decide +kernel

theorem step_4910_0 : step 0 [2015584, 3998594] 8 704162 2 4 5 [2, 4] = some (9, 704162, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4910_1 : step 1 [2015584, 3998594] 8 704162 2 4 5 [2, 4] = some (9, 2383778, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_4910_2 : step 2 [2015584, 3998594] 8 704162 2 4 5 [2, 4] = some (9, 4063394, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_4910_3 : step 3 [2015584, 3998594] 8 704162 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4910_4 : step 4 [2015584, 3998594] 8 704162 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4910_5 : step 5 [2015584, 3998594] 8 704162 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_4910 : search 175 [2015584, 3998594] 8 704162 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3998594] 9 704162 2 4 5 9 [2, 4] ++ search 174 [2015584, 3998594] 9 2383778 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3998594] 9 4063394 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4910]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4910_0, step_4910_1, step_4910_2, step_4910_3, step_4910_4, step_4910_5]

theorem empty_4910 : search 175 [2015584, 3998594] 8 704162 2 4 5 9 [2, 4] = [] := by
  rw [shape_4910]
  rw [leaf_4911, leaf_4912, empty_4913]
  rfl
