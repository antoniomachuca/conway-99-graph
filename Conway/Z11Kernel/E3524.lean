import Conway.Z11Kernel
import Conway.Z11Kernel.L3525
import Conway.Z11Kernel.L3526
import Conway.Z11Kernel.L3527
import Conway.Z11Kernel.L3528
import Conway.Z11Kernel.L3529

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3524 : rowOpen [2015584, 3999674] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_3524_0 : step 0 [2015584, 3999674] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_3524_1 : step 1 [2015584, 3999674] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 17]) := by
  decide +kernel

theorem step_3524_2 : step 2 [2015584, 3999674] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 16]) := by
  decide +kernel

theorem step_3524_3 : step 3 [2015584, 3999674] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 15]) := by
  decide +kernel

theorem step_3524_4 : step 4 [2015584, 3999674] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 14]) := by
  decide +kernel

theorem step_3524_5 : step 5 [2015584, 3999674] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_3524 : search 180 [2015584, 3999674] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 3999674] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 3999674] 4 290 9 23 5 9 [7, 17]) ++ search 179 [2015584, 3999674] 4 506 8 20 5 9 [6, 16]) ++ search 179 [2015584, 3999674] 4 722 7 15 5 9 [5, 15]) ++ search 179 [2015584, 3999674] 4 938 6 8 5 9 [4, 14]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3524]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3524_0, step_3524_1, step_3524_2, step_3524_3, step_3524_4, step_3524_5]

theorem empty_3524 : search 180 [2015584, 3999674] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_3524]
  rw [leaf_3525, leaf_3526, leaf_3527, leaf_3528, leaf_3529]
  rfl
