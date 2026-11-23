import Conway.Z11Kernel
import Conway.Z11Kernel.E7564
import Conway.Z11Kernel.L7570
import Conway.Z11Kernel.L7571

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7563 : rowOpen [2015584, 5695274, 2366714] 3 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_7563_0 : step 0 [2015584, 5695274, 2366714] 3 55 9 23 5 [9, 17, 19] = some (4, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_7563_1 : step 1 [2015584, 5695274, 2366714] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem step_7563_2 : step 2 [2015584, 5695274, 2366714] 3 55 9 23 5 [9, 17, 19] = some (4, 487, 7, 17, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_7563_3 : step 3 [2015584, 5695274, 2366714] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem step_7563_4 : step 4 [2015584, 5695274, 2366714] 3 55 9 23 5 [9, 17, 19] = some (4, 919, 5, 3, 5, [5, 5, 15]) := by
  decide +kernel

theorem step_7563_5 : step 5 [2015584, 5695274, 2366714] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_7563 : search 173 [2015584, 5695274, 2366714] 3 55 9 23 5 9 [9, 17, 19] =
    (((((search 172 [2015584, 5695274, 2366714] 4 55 9 23 5 9 [9, 17, 19] ++ []) ++ search 172 [2015584, 5695274, 2366714] 4 487 7 17 5 9 [7, 11, 17]) ++ []) ++ search 172 [2015584, 5695274, 2366714] 4 919 5 3 5 9 [5, 5, 15]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7563]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7563_0, step_7563_1, step_7563_2, step_7563_3, step_7563_4, step_7563_5]

theorem empty_7563 : search 173 [2015584, 5695274, 2366714] 3 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_7563]
  rw [empty_7564, leaf_7570, leaf_7571]
  rfl
