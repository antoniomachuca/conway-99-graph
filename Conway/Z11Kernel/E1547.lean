import Conway.Z11Kernel
import Conway.Z11Kernel.L1548
import Conway.Z11Kernel.L1549
import Conway.Z11Kernel.L1550

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1547 : rowOpen [2015844, 3974884] 2 9 10 24 [15, 7] = true := by
  decide +kernel

theorem step_1547_0 : step 0 [2015844, 3974884] 2 9 10 24 5 [15, 7] = some (3, 9, 10, 24, 5, [15, 7]) := by
  decide +kernel

theorem step_1547_1 : step 1 [2015844, 3974884] 2 9 10 24 5 [15, 7] = none := by
  decide +kernel

theorem step_1547_2 : step 2 [2015844, 3974884] 2 9 10 24 5 [15, 7] = some (3, 81, 8, 18, 5, [9, 5]) := by
  decide +kernel

theorem step_1547_3 : step 3 [2015844, 3974884] 2 9 10 24 5 [15, 7] = none := by
  decide +kernel

theorem step_1547_4 : step 4 [2015844, 3974884] 2 9 10 24 5 [15, 7] = some (3, 153, 6, 4, 5, [3, 3]) := by
  decide +kernel

theorem step_1547_5 : step 5 [2015844, 3974884] 2 9 10 24 5 [15, 7] = none := by
  decide +kernel

theorem shape_1547 : search 181 [2015844, 3974884] 2 9 10 24 5 9 [15, 7] =
    (((((search 180 [2015844, 3974884] 3 9 10 24 5 9 [15, 7] ++ []) ++ search 180 [2015844, 3974884] 3 81 8 18 5 9 [9, 5]) ++ []) ++ search 180 [2015844, 3974884] 3 153 6 4 5 9 [3, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1547]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1547_0, step_1547_1, step_1547_2, step_1547_3, step_1547_4, step_1547_5]

theorem empty_1547 : search 181 [2015844, 3974884] 2 9 10 24 5 9 [15, 7] = [] := by
  rw [shape_1547]
  rw [leaf_1548, leaf_1549, leaf_1550]
  rfl
