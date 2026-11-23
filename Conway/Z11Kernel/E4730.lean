import Conway.Z11Kernel
import Conway.Z11Kernel.L4731
import Conway.Z11Kernel.L4732
import Conway.Z11Kernel.L4733
import Conway.Z11Kernel.E4734

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4730 : rowOpen [2015584, 7108994] 7 113186 3 9 [3, 3] = true := by
  decide +kernel

theorem step_4730_0 : step 0 [2015584, 7108994] 7 113186 3 9 5 [3, 3] = some (8, 113186, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_4730_1 : step 1 [2015584, 7108994] 7 113186 3 9 5 [3, 3] = some (8, 393122, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_4730_2 : step 2 [2015584, 7108994] 7 113186 3 9 5 [3, 3] = some (8, 673058, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_4730_3 : step 3 [2015584, 7108994] 7 113186 3 9 5 [3, 3] = some (8, 952994, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_4730_4 : step 4 [2015584, 7108994] 7 113186 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_4730_5 : step 5 [2015584, 7108994] 7 113186 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_4730 : search 176 [2015584, 7108994] 7 113186 3 9 5 9 [3, 3] =
    (((((search 175 [2015584, 7108994] 8 113186 3 9 5 9 [3, 3] ++ search 175 [2015584, 7108994] 8 393122 2 8 5 9 [2, 2]) ++ search 175 [2015584, 7108994] 8 673058 1 5 5 9 [1, 1]) ++ search 175 [2015584, 7108994] 8 952994 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4730]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4730_0, step_4730_1, step_4730_2, step_4730_3, step_4730_4, step_4730_5]

theorem empty_4730 : search 176 [2015584, 7108994] 7 113186 3 9 5 9 [3, 3] = [] := by
  rw [shape_4730]
  rw [leaf_4731, leaf_4732, leaf_4733, empty_4734]
  rfl
