import Conway.Z11Kernel
import Conway.Z11Kernel.L8008
import Conway.Z11Kernel.L8009
import Conway.Z11Kernel.L8010
import Conway.Z11Kernel.L8011
import Conway.Z11Kernel.E8012

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8007 : rowOpen [2015584, 3945674] 6 10586 8 24 [8, 8] = true := by
  decide +kernel

theorem step_8007_0 : step 0 [2015584, 3945674] 6 10586 8 24 5 [8, 8] = some (7, 10586, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_8007_1 : step 1 [2015584, 3945674] 6 10586 8 24 5 [8, 8] = some (7, 57242, 7, 23, 5, [7, 8]) := by
  decide +kernel

theorem step_8007_2 : step 2 [2015584, 3945674] 6 10586 8 24 5 [8, 8] = some (7, 103898, 6, 20, 5, [6, 8]) := by
  decide +kernel

theorem step_8007_3 : step 3 [2015584, 3945674] 6 10586 8 24 5 [8, 8] = some (7, 150554, 5, 15, 5, [5, 8]) := by
  decide +kernel

theorem step_8007_4 : step 4 [2015584, 3945674] 6 10586 8 24 5 [8, 8] = some (7, 197210, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_8007_5 : step 5 [2015584, 3945674] 6 10586 8 24 5 [8, 8] = none := by
  decide +kernel

theorem shape_8007 : search 177 [2015584, 3945674] 6 10586 8 24 5 9 [8, 8] =
    (((((search 176 [2015584, 3945674] 7 10586 8 24 5 9 [8, 8] ++ search 176 [2015584, 3945674] 7 57242 7 23 5 9 [7, 8]) ++ search 176 [2015584, 3945674] 7 103898 6 20 5 9 [6, 8]) ++ search 176 [2015584, 3945674] 7 150554 5 15 5 9 [5, 8]) ++ search 176 [2015584, 3945674] 7 197210 4 8 5 9 [4, 8]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8007]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8007_0, step_8007_1, step_8007_2, step_8007_3, step_8007_4, step_8007_5]

theorem empty_8007 : search 177 [2015584, 3945674] 6 10586 8 24 5 9 [8, 8] = [] := by
  rw [shape_8007]
  rw [leaf_8008, leaf_8009, leaf_8010, leaf_8011, empty_8012]
  rfl
