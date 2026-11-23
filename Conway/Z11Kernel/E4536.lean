import Conway.Z11Kernel
import Conway.Z11Kernel.L4537
import Conway.Z11Kernel.L4538
import Conway.Z11Kernel.E4539

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4536 : rowOpen [2015584, 4581794] 8 120962 2 4 [2, 4] = true := by
  decide +kernel

theorem step_4536_0 : step 0 [2015584, 4581794] 8 120962 2 4 5 [2, 4] = some (9, 120962, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4536_1 : step 1 [2015584, 4581794] 8 120962 2 4 5 [2, 4] = some (9, 1800578, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_4536_2 : step 2 [2015584, 4581794] 8 120962 2 4 5 [2, 4] = some (9, 3480194, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_4536_3 : step 3 [2015584, 4581794] 8 120962 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4536_4 : step 4 [2015584, 4581794] 8 120962 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4536_5 : step 5 [2015584, 4581794] 8 120962 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_4536 : search 175 [2015584, 4581794] 8 120962 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4581794] 9 120962 2 4 5 9 [2, 4] ++ search 174 [2015584, 4581794] 9 1800578 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4581794] 9 3480194 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4536]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4536_0, step_4536_1, step_4536_2, step_4536_3, step_4536_4, step_4536_5]

theorem empty_4536 : search 175 [2015584, 4581794] 8 120962 2 4 5 9 [2, 4] = [] := by
  rw [shape_4536]
  rw [leaf_4537, leaf_4538, empty_4539]
  rfl
