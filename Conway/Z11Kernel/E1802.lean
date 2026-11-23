import Conway.Z11Kernel
import Conway.Z11Kernel.E1803
import Conway.Z11Kernel.E1843
import Conway.Z11Kernel.E1915
import Conway.Z11Kernel.L1948

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1802 : rowOpen [57584] 3 15 9 19 [7] = true := by
  decide +kernel

theorem step_1802_0 : step 0 [57584] 3 15 9 19 5 [7] = some (4, 15, 9, 19, 5, [7]) := by
  decide +kernel

theorem step_1802_1 : step 1 [57584] 3 15 9 19 5 [7] = some (4, 231, 8, 18, 5, [5]) := by
  decide +kernel

theorem step_1802_2 : step 2 [57584] 3 15 9 19 5 [7] = some (4, 447, 7, 15, 5, [3]) := by
  decide +kernel

theorem step_1802_3 : step 3 [57584] 3 15 9 19 5 [7] = some (4, 663, 6, 10, 5, [1]) := by
  decide +kernel

theorem step_1802_4 : step 4 [57584] 3 15 9 19 5 [7] = none := by
  decide +kernel

theorem step_1802_5 : step 5 [57584] 3 15 9 19 5 [7] = none := by
  decide +kernel

theorem shape_1802 : search 188 [57584] 3 15 9 19 5 9 [7] =
    (((((search 187 [57584] 4 15 9 19 5 9 [7] ++ search 187 [57584] 4 231 8 18 5 9 [5]) ++ search 187 [57584] 4 447 7 15 5 9 [3]) ++ search 187 [57584] 4 663 6 10 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1802]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1802_0, step_1802_1, step_1802_2, step_1802_3, step_1802_4, step_1802_5]

theorem empty_1802 : search 188 [57584] 3 15 9 19 5 9 [7] = [] := by
  rw [shape_1802]
  rw [empty_1803, empty_1843, empty_1915, leaf_1948]
  rfl
