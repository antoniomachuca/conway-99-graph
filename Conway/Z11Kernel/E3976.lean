import Conway.Z11Kernel
import Conway.Z11Kernel.L3977
import Conway.Z11Kernel.L3978
import Conway.Z11Kernel.E3979

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3976 : rowOpen [2015584] 8 666362 2 4 [2] = true := by
  decide +kernel

theorem step_3976_0 : step 0 [2015584] 8 666362 2 4 5 [2] = some (9, 666362, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_3976_1 : step 1 [2015584] 8 666362 2 4 5 [2] = some (9, 2345978, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_3976_2 : step 2 [2015584] 8 666362 2 4 5 [2] = some (9, 4025594, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_3976_3 : step 3 [2015584] 8 666362 2 4 5 [2] = none := by
  decide +kernel

theorem step_3976_4 : step 4 [2015584] 8 666362 2 4 5 [2] = none := by
  decide +kernel

theorem step_3976_5 : step 5 [2015584] 8 666362 2 4 5 [2] = none := by
  decide +kernel

theorem shape_3976 : search 183 [2015584] 8 666362 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 666362 2 4 5 9 [2] ++ search 182 [2015584] 9 2345978 1 3 5 9 [1]) ++ search 182 [2015584] 9 4025594 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3976]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3976_0, step_3976_1, step_3976_2, step_3976_3, step_3976_4, step_3976_5]

theorem empty_3976 : search 183 [2015584] 8 666362 2 4 5 9 [2] = [] := by
  rw [shape_3976]
  rw [leaf_3977, leaf_3978, empty_3979]
  rfl
