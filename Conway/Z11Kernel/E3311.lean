import Conway.Z11Kernel
import Conway.Z11Kernel.L3312
import Conway.Z11Kernel.L3313
import Conway.Z11Kernel.E3314
import Conway.Z11Kernel.L3329

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3311 : rowOpen [2015584, 7110074] 6 18794 5 13 [5, 7] = true := by
  decide +kernel

theorem step_3311_0 : step 0 [2015584, 7110074] 6 18794 5 13 5 [5, 7] = some (7, 18794, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3311_1 : step 1 [2015584, 7110074] 6 18794 5 13 5 [5, 7] = some (7, 65450, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_3311_2 : step 2 [2015584, 7110074] 6 18794 5 13 5 [5, 7] = some (7, 112106, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3311_3 : step 3 [2015584, 7110074] 6 18794 5 13 5 [5, 7] = some (7, 158762, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_3311_4 : step 4 [2015584, 7110074] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3311_5 : step 5 [2015584, 7110074] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_3311 : search 177 [2015584, 7110074] 6 18794 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 7110074] 7 18794 5 13 5 9 [5, 7] ++ search 176 [2015584, 7110074] 7 65450 4 12 5 9 [4, 5]) ++ search 176 [2015584, 7110074] 7 112106 3 9 5 9 [3, 3]) ++ search 176 [2015584, 7110074] 7 158762 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3311]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3311_0, step_3311_1, step_3311_2, step_3311_3, step_3311_4, step_3311_5]

theorem empty_3311 : search 177 [2015584, 7110074] 6 18794 5 13 5 9 [5, 7] = [] := by
  rw [shape_3311]
  rw [leaf_3312, leaf_3313, empty_3314, leaf_3329]
  rfl
