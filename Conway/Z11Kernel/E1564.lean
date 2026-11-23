import Conway.Z11Kernel
import Conway.Z11Kernel.L1565
import Conway.Z11Kernel.E1566
import Conway.Z11Kernel.L1573

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1564 : rowOpen [2015844] 5 2644 5 7 [5] = true := by
  decide +kernel

theorem step_1564_0 : step 0 [2015844] 5 2644 5 7 5 [5] = some (6, 2644, 5, 7, 5, [5]) := by
  decide +kernel

theorem step_1564_1 : step 1 [2015844] 5 2644 5 7 5 [5] = some (6, 10420, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_1564_2 : step 2 [2015844] 5 2644 5 7 5 [5] = some (6, 18196, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_1564_3 : step 3 [2015844] 5 2644 5 7 5 [5] = none := by
  decide +kernel

theorem step_1564_4 : step 4 [2015844] 5 2644 5 7 5 [5] = none := by
  decide +kernel

theorem step_1564_5 : step 5 [2015844] 5 2644 5 7 5 [5] = none := by
  decide +kernel

theorem shape_1564 : search 186 [2015844] 5 2644 5 7 5 9 [5] =
    (((((search 185 [2015844] 6 2644 5 7 5 9 [5] ++ search 185 [2015844] 6 10420 4 6 5 9 [4]) ++ search 185 [2015844] 6 18196 3 3 5 9 [3]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1564]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1564_0, step_1564_1, step_1564_2, step_1564_3, step_1564_4, step_1564_5]

theorem empty_1564 : search 186 [2015844] 5 2644 5 7 5 9 [5] = [] := by
  rw [shape_1564]
  rw [leaf_1565, empty_1566, leaf_1573]
  rfl
