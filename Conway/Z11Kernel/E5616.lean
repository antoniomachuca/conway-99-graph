import Conway.Z11Kernel
import Conway.Z11Kernel.L5617
import Conway.Z11Kernel.E5618

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5616 : rowOpen [2015584, 5197394] 8 1184978 1 1 [1, 3] = true := by
  decide +kernel

theorem step_5616_0 : step 0 [2015584, 5197394] 8 1184978 1 1 5 [1, 3] = some (9, 1184978, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_5616_1 : step 1 [2015584, 5197394] 8 1184978 1 1 5 [1, 3] = some (9, 2864594, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5616_2 : step 2 [2015584, 5197394] 8 1184978 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_5616_3 : step 3 [2015584, 5197394] 8 1184978 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_5616_4 : step 4 [2015584, 5197394] 8 1184978 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_5616_5 : step 5 [2015584, 5197394] 8 1184978 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_5616 : search 175 [2015584, 5197394] 8 1184978 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5197394] 9 1184978 1 1 5 9 [1, 3] ++ search 174 [2015584, 5197394] 9 2864594 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5616]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5616_0, step_5616_1, step_5616_2, step_5616_3, step_5616_4, step_5616_5]

theorem empty_5616 : search 175 [2015584, 5197394] 8 1184978 1 1 5 9 [1, 3] = [] := by
  rw [shape_5616]
  rw [leaf_5617, empty_5618]
  rfl
