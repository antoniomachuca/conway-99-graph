import Conway.Z11Kernel
import Conway.Z11Kernel.L8140
import Conway.Z11Kernel.L8141
import Conway.Z11Kernel.E8142
import Conway.Z11Kernel.L8195

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8139 : rowOpen [2015584] 6 4538 6 12 [6] = true := by
  decide +kernel

theorem step_8139_0 : step 0 [2015584] 6 4538 6 12 5 [6] = some (7, 4538, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_8139_1 : step 1 [2015584] 6 4538 6 12 5 [6] = some (7, 51194, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_8139_2 : step 2 [2015584] 6 4538 6 12 5 [6] = some (7, 97850, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_8139_3 : step 3 [2015584] 6 4538 6 12 5 [6] = some (7, 144506, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_8139_4 : step 4 [2015584] 6 4538 6 12 5 [6] = none := by
  decide +kernel

theorem step_8139_5 : step 5 [2015584] 6 4538 6 12 5 [6] = none := by
  decide +kernel

theorem shape_8139 : search 185 [2015584] 6 4538 6 12 5 9 [6] =
    (((((search 184 [2015584] 7 4538 6 12 5 9 [6] ++ search 184 [2015584] 7 51194 5 11 5 9 [5]) ++ search 184 [2015584] 7 97850 4 8 5 9 [4]) ++ search 184 [2015584] 7 144506 3 3 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8139]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8139_0, step_8139_1, step_8139_2, step_8139_3, step_8139_4, step_8139_5]

theorem empty_8139 : search 185 [2015584] 6 4538 6 12 5 9 [6] = [] := by
  rw [shape_8139]
  rw [leaf_8140, leaf_8141, empty_8142, leaf_8195]
  rfl
