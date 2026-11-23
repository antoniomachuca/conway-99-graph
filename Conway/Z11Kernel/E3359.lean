import Conway.Z11Kernel
import Conway.Z11Kernel.L3360
import Conway.Z11Kernel.L3361
import Conway.Z11Kernel.E3362
import Conway.Z11Kernel.L3377

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3359 : rowOpen [2015584, 2911034] 6 18794 5 13 [5, 7] = true := by
  decide +kernel

theorem step_3359_0 : step 0 [2015584, 2911034] 6 18794 5 13 5 [5, 7] = some (7, 18794, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3359_1 : step 1 [2015584, 2911034] 6 18794 5 13 5 [5, 7] = some (7, 65450, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_3359_2 : step 2 [2015584, 2911034] 6 18794 5 13 5 [5, 7] = some (7, 112106, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3359_3 : step 3 [2015584, 2911034] 6 18794 5 13 5 [5, 7] = some (7, 158762, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_3359_4 : step 4 [2015584, 2911034] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3359_5 : step 5 [2015584, 2911034] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_3359 : search 177 [2015584, 2911034] 6 18794 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 2911034] 7 18794 5 13 5 9 [5, 7] ++ search 176 [2015584, 2911034] 7 65450 4 12 5 9 [4, 5]) ++ search 176 [2015584, 2911034] 7 112106 3 9 5 9 [3, 3]) ++ search 176 [2015584, 2911034] 7 158762 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3359]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3359_0, step_3359_1, step_3359_2, step_3359_3, step_3359_4, step_3359_5]

theorem empty_3359 : search 177 [2015584, 2911034] 6 18794 5 13 5 9 [5, 7] = [] := by
  rw [shape_3359]
  rw [leaf_3360, leaf_3361, empty_3362, leaf_3377]
  rfl
