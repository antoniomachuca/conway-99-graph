import Conway.Z11Kernel
import Conway.Z11Kernel.L672
import Conway.Z11Kernel.L673

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_671 : rowOpen [337734] 6 27687 2 2 [1] = true := by
  decide +kernel

theorem step_671_0 : step 0 [337734] 6 27687 2 2 5 [1] = some (7, 27687, 2, 2, 5, [1]) := by
  decide +kernel

theorem step_671_1 : step 1 [337734] 6 27687 2 2 5 [1] = some (7, 74343, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_671_2 : step 2 [337734] 6 27687 2 2 5 [1] = none := by
  decide +kernel

theorem step_671_3 : step 3 [337734] 6 27687 2 2 5 [1] = none := by
  decide +kernel

theorem step_671_4 : step 4 [337734] 6 27687 2 2 5 [1] = none := by
  decide +kernel

theorem step_671_5 : step 5 [337734] 6 27687 2 2 5 [1] = none := by
  decide +kernel

theorem shape_671 : search 185 [337734] 6 27687 2 2 5 9 [1] =
    (((((search 184 [337734] 7 27687 2 2 5 9 [1] ++ search 184 [337734] 7 74343 1 1 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_671]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_671_0, step_671_1, step_671_2, step_671_3, step_671_4, step_671_5]

theorem empty_671 : search 185 [337734] 6 27687 2 2 5 9 [1] = [] := by
  rw [shape_671]
  rw [leaf_672, leaf_673]
  rfl
