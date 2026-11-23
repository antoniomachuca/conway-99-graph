import Conway.Z11Kernel
import Conway.Z11Kernel.L1021
import Conway.Z11Kernel.L1022
import Conway.Z11Kernel.L1023
import Conway.Z11Kernel.L1024
import Conway.Z11Kernel.L1025

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1020 : rowOpen [345264, 345244] 5 2606 8 22 [8, 8] = true := by
  decide +kernel

theorem step_1020_0 : step 0 [345264, 345244] 5 2606 8 22 5 [8, 8] = some (6, 2606, 8, 22, 5, [8, 8]) := by
  decide +kernel

theorem step_1020_1 : step 1 [345264, 345244] 5 2606 8 22 5 [8, 8] = some (6, 10382, 7, 21, 5, [6, 6]) := by
  decide +kernel

theorem step_1020_2 : step 2 [345264, 345244] 5 2606 8 22 5 [8, 8] = some (6, 18158, 6, 18, 5, [4, 4]) := by
  decide +kernel

theorem step_1020_3 : step 3 [345264, 345244] 5 2606 8 22 5 [8, 8] = some (6, 25934, 5, 13, 5, [2, 2]) := by
  decide +kernel

theorem step_1020_4 : step 4 [345264, 345244] 5 2606 8 22 5 [8, 8] = some (6, 33710, 4, 6, 5, [0, 0]) := by
  decide +kernel

theorem step_1020_5 : step 5 [345264, 345244] 5 2606 8 22 5 [8, 8] = none := by
  decide +kernel

theorem shape_1020 : search 178 [345264, 345244] 5 2606 8 22 5 9 [8, 8] =
    (((((search 177 [345264, 345244] 6 2606 8 22 5 9 [8, 8] ++ search 177 [345264, 345244] 6 10382 7 21 5 9 [6, 6]) ++ search 177 [345264, 345244] 6 18158 6 18 5 9 [4, 4]) ++ search 177 [345264, 345244] 6 25934 5 13 5 9 [2, 2]) ++ search 177 [345264, 345244] 6 33710 4 6 5 9 [0, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1020]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1020_0, step_1020_1, step_1020_2, step_1020_3, step_1020_4, step_1020_5]

theorem empty_1020 : search 178 [345264, 345244] 5 2606 8 22 5 9 [8, 8] = [] := by
  rw [shape_1020]
  rw [leaf_1021, leaf_1022, leaf_1023, leaf_1024, leaf_1025]
  rfl
