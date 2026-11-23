import Conway.Z11Kernel
import Conway.Z11Kernel.L3510
import Conway.Z11Kernel.L3511
import Conway.Z11Kernel.L3512
import Conway.Z11Kernel.L3513
import Conway.Z11Kernel.L3514

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3509 : rowOpen [2015584, 3999674, 4062314] 4 115 9 23 [9, 19, 17] = true := by
  decide +kernel

theorem step_3509_0 : step 0 [2015584, 3999674, 4062314] 4 115 9 23 5 [9, 19, 17] = some (5, 115, 9, 23, 5, [9, 19, 17]) := by
  decide +kernel

theorem step_3509_1 : step 1 [2015584, 3999674, 4062314] 4 115 9 23 5 [9, 19, 17] = some (5, 1411, 8, 22, 5, [8, 17, 15]) := by
  decide +kernel

theorem step_3509_2 : step 2 [2015584, 3999674, 4062314] 4 115 9 23 5 [9, 19, 17] = some (5, 2707, 7, 19, 5, [7, 15, 13]) := by
  decide +kernel

theorem step_3509_3 : step 3 [2015584, 3999674, 4062314] 4 115 9 23 5 [9, 19, 17] = some (5, 4003, 6, 14, 5, [6, 13, 11]) := by
  decide +kernel

theorem step_3509_4 : step 4 [2015584, 3999674, 4062314] 4 115 9 23 5 [9, 19, 17] = some (5, 5299, 5, 7, 5, [5, 11, 9]) := by
  decide +kernel

theorem step_3509_5 : step 5 [2015584, 3999674, 4062314] 4 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem shape_3509 : search 172 [2015584, 3999674, 4062314] 4 115 9 23 5 9 [9, 19, 17] =
    (((((search 171 [2015584, 3999674, 4062314] 5 115 9 23 5 9 [9, 19, 17] ++ search 171 [2015584, 3999674, 4062314] 5 1411 8 22 5 9 [8, 17, 15]) ++ search 171 [2015584, 3999674, 4062314] 5 2707 7 19 5 9 [7, 15, 13]) ++ search 171 [2015584, 3999674, 4062314] 5 4003 6 14 5 9 [6, 13, 11]) ++ search 171 [2015584, 3999674, 4062314] 5 5299 5 7 5 9 [5, 11, 9]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3509]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3509_0, step_3509_1, step_3509_2, step_3509_3, step_3509_4, step_3509_5]

theorem empty_3509 : search 172 [2015584, 3999674, 4062314] 4 115 9 23 5 9 [9, 19, 17] = [] := by
  rw [shape_3509]
  rw [leaf_3510, leaf_3511, leaf_3512, leaf_3513, leaf_3514]
  rfl
