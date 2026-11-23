import Conway.Z11Kernel
import Conway.Z11Kernel.L3364
import Conway.Z11Kernel.L3365
import Conway.Z11Kernel.L3366
import Conway.Z11Kernel.E3367

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3363 : rowOpen [2015584, 2911034] 8 112106 3 9 [3, 3] = true := by
  decide +kernel

theorem step_3363_0 : step 0 [2015584, 2911034] 8 112106 3 9 5 [3, 3] = some (9, 112106, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3363_1 : step 1 [2015584, 2911034] 8 112106 3 9 5 [3, 3] = some (9, 1791722, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_3363_2 : step 2 [2015584, 2911034] 8 112106 3 9 5 [3, 3] = some (9, 3471338, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_3363_3 : step 3 [2015584, 2911034] 8 112106 3 9 5 [3, 3] = some (9, 5150954, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3363_4 : step 4 [2015584, 2911034] 8 112106 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_3363_5 : step 5 [2015584, 2911034] 8 112106 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_3363 : search 175 [2015584, 2911034] 8 112106 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2911034] 9 112106 3 9 5 9 [3, 3] ++ search 174 [2015584, 2911034] 9 1791722 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2911034] 9 3471338 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2911034] 9 5150954 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3363]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3363_0, step_3363_1, step_3363_2, step_3363_3, step_3363_4, step_3363_5]

theorem empty_3363 : search 175 [2015584, 2911034] 8 112106 3 9 5 9 [3, 3] = [] := by
  rw [shape_3363]
  rw [leaf_3364, leaf_3365, leaf_3366, empty_3367]
  rfl
