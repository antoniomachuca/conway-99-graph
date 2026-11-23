import Conway.Z11Kernel
import Conway.Z11Kernel.L4542
import Conway.Z11Kernel.L4543
import Conway.Z11Kernel.L4544
import Conway.Z11Kernel.L4545
import Conway.Z11Kernel.L4546
import Conway.Z11Kernel.L4547

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4541 : rowOpen [2015584, 4581794, 3480194] 4 85 9 25 [9, 18, 18] = true := by
  decide +kernel

theorem step_4541_0 : step 0 [2015584, 4581794, 3480194] 4 85 9 25 5 [9, 18, 18] = some (5, 85, 9, 25, 5, [9, 18, 18]) := by
  decide +kernel

theorem step_4541_1 : step 1 [2015584, 4581794, 3480194] 4 85 9 25 5 [9, 18, 18] = some (5, 1381, 8, 24, 5, [8, 17, 15]) := by
  decide +kernel

theorem step_4541_2 : step 2 [2015584, 4581794, 3480194] 4 85 9 25 5 [9, 18, 18] = some (5, 2677, 7, 21, 5, [7, 16, 12]) := by
  decide +kernel

theorem step_4541_3 : step 3 [2015584, 4581794, 3480194] 4 85 9 25 5 [9, 18, 18] = some (5, 3973, 6, 16, 5, [6, 15, 9]) := by
  decide +kernel

theorem step_4541_4 : step 4 [2015584, 4581794, 3480194] 4 85 9 25 5 [9, 18, 18] = some (5, 5269, 5, 9, 5, [5, 14, 6]) := by
  decide +kernel

theorem step_4541_5 : step 5 [2015584, 4581794, 3480194] 4 85 9 25 5 [9, 18, 18] = some (5, 6565, 4, 0, 5, [4, 13, 3]) := by
  decide +kernel

theorem shape_4541 : search 172 [2015584, 4581794, 3480194] 4 85 9 25 5 9 [9, 18, 18] =
    (((((search 171 [2015584, 4581794, 3480194] 5 85 9 25 5 9 [9, 18, 18] ++ search 171 [2015584, 4581794, 3480194] 5 1381 8 24 5 9 [8, 17, 15]) ++ search 171 [2015584, 4581794, 3480194] 5 2677 7 21 5 9 [7, 16, 12]) ++ search 171 [2015584, 4581794, 3480194] 5 3973 6 16 5 9 [6, 15, 9]) ++ search 171 [2015584, 4581794, 3480194] 5 5269 5 9 5 9 [5, 14, 6]) ++ search 171 [2015584, 4581794, 3480194] 5 6565 4 0 5 9 [4, 13, 3]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4541]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4541_0, step_4541_1, step_4541_2, step_4541_3, step_4541_4, step_4541_5]

theorem empty_4541 : search 172 [2015584, 4581794, 3480194] 4 85 9 25 5 9 [9, 18, 18] = [] := by
  rw [shape_4541]
  rw [leaf_4542, leaf_4543, leaf_4544, leaf_4545, leaf_4546, leaf_4547]
  rfl
