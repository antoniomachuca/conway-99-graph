import Conway.Z11Kernel
import Conway.Z11Kernel.L6689
import Conway.Z11Kernel.L6690
import Conway.Z11Kernel.E6691

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6688 : rowOpen [2015584] 8 619922 2 4 [2] = true := by
  decide +kernel

theorem step_6688_0 : step 0 [2015584] 8 619922 2 4 5 [2] = some (9, 619922, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6688_1 : step 1 [2015584] 8 619922 2 4 5 [2] = some (9, 2299538, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_6688_2 : step 2 [2015584] 8 619922 2 4 5 [2] = some (9, 3979154, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6688_3 : step 3 [2015584] 8 619922 2 4 5 [2] = none := by
  decide +kernel

theorem step_6688_4 : step 4 [2015584] 8 619922 2 4 5 [2] = none := by
  decide +kernel

theorem step_6688_5 : step 5 [2015584] 8 619922 2 4 5 [2] = none := by
  decide +kernel

theorem shape_6688 : search 183 [2015584] 8 619922 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 619922 2 4 5 9 [2] ++ search 182 [2015584] 9 2299538 1 3 5 9 [1]) ++ search 182 [2015584] 9 3979154 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6688]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6688_0, step_6688_1, step_6688_2, step_6688_3, step_6688_4, step_6688_5]

theorem empty_6688 : search 183 [2015584] 8 619922 2 4 5 9 [2] = [] := by
  rw [shape_6688]
  rw [leaf_6689, leaf_6690, empty_6691]
  rfl
