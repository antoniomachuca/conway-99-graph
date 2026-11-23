import Conway.Z11Kernel
import Conway.Z11Kernel.L3831
import Conway.Z11Kernel.L3832
import Conway.Z11Kernel.L3833
import Conway.Z11Kernel.L3834
import Conway.Z11Kernel.L3835

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3830 : rowOpen [2015584, 5392874, 2669114] 4 115 9 23 [9, 19, 17] = true := by
  decide +kernel

theorem step_3830_0 : step 0 [2015584, 5392874, 2669114] 4 115 9 23 5 [9, 19, 17] = some (5, 115, 9, 23, 5, [9, 19, 17]) := by
  decide +kernel

theorem step_3830_1 : step 1 [2015584, 5392874, 2669114] 4 115 9 23 5 [9, 19, 17] = some (5, 1411, 8, 22, 5, [8, 16, 16]) := by
  decide +kernel

theorem step_3830_2 : step 2 [2015584, 5392874, 2669114] 4 115 9 23 5 [9, 19, 17] = some (5, 2707, 7, 19, 5, [7, 13, 15]) := by
  decide +kernel

theorem step_3830_3 : step 3 [2015584, 5392874, 2669114] 4 115 9 23 5 [9, 19, 17] = some (5, 4003, 6, 14, 5, [6, 10, 14]) := by
  decide +kernel

theorem step_3830_4 : step 4 [2015584, 5392874, 2669114] 4 115 9 23 5 [9, 19, 17] = some (5, 5299, 5, 7, 5, [5, 7, 13]) := by
  decide +kernel

theorem step_3830_5 : step 5 [2015584, 5392874, 2669114] 4 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem shape_3830 : search 172 [2015584, 5392874, 2669114] 4 115 9 23 5 9 [9, 19, 17] =
    (((((search 171 [2015584, 5392874, 2669114] 5 115 9 23 5 9 [9, 19, 17] ++ search 171 [2015584, 5392874, 2669114] 5 1411 8 22 5 9 [8, 16, 16]) ++ search 171 [2015584, 5392874, 2669114] 5 2707 7 19 5 9 [7, 13, 15]) ++ search 171 [2015584, 5392874, 2669114] 5 4003 6 14 5 9 [6, 10, 14]) ++ search 171 [2015584, 5392874, 2669114] 5 5299 5 7 5 9 [5, 7, 13]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3830]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3830_0, step_3830_1, step_3830_2, step_3830_3, step_3830_4, step_3830_5]

theorem empty_3830 : search 172 [2015584, 5392874, 2669114] 4 115 9 23 5 9 [9, 19, 17] = [] := by
  rw [shape_3830]
  rw [leaf_3831, leaf_3832, leaf_3833, leaf_3834, leaf_3835]
  rfl
