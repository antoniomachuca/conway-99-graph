import Conway.Z11Kernel
import Conway.Z11Kernel.L5466
import Conway.Z11Kernel.L5467
import Conway.Z11Kernel.E5468
import Conway.Z11Kernel.L5493
import Conway.Z11Kernel.L5494
import Conway.Z11Kernel.L5495

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5465 : rowOpen [2015584, 5897234] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_5465_0 : step 0 [2015584, 5897234] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_5465_1 : step 1 [2015584, 5897234] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 16]) := by
  decide +kernel

theorem step_5465_2 : step 2 [2015584, 5897234] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_5465_3 : step 3 [2015584, 5897234] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 12]) := by
  decide +kernel

theorem step_5465_4 : step 4 [2015584, 5897234] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 10]) := by
  decide +kernel

theorem step_5465_5 : step 5 [2015584, 5897234] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 8]) := by
  decide +kernel

theorem shape_5465 : search 180 [2015584, 5897234] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 5897234] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 5897234] 4 218 11 29 5 9 [11, 16]) ++ search 179 [2015584, 5897234] 4 434 10 26 5 9 [10, 14]) ++ search 179 [2015584, 5897234] 4 650 9 21 5 9 [9, 12]) ++ search 179 [2015584, 5897234] 4 866 8 14 5 9 [8, 10]) ++ search 179 [2015584, 5897234] 4 1082 7 5 5 9 [7, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5465]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5465_0, step_5465_1, step_5465_2, step_5465_3, step_5465_4, step_5465_5]

theorem empty_5465 : search 180 [2015584, 5897234] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_5465]
  rw [leaf_5466, leaf_5467, empty_5468, leaf_5493, leaf_5494, leaf_5495]
  rfl
