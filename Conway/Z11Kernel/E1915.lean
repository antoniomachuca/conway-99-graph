import Conway.Z11Kernel
import Conway.Z11Kernel.E1916
import Conway.Z11Kernel.E1934

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1915 : rowOpen [57584] 4 447 7 15 [3] = true := by
  decide +kernel

theorem step_1915_0 : step 0 [57584] 4 447 7 15 5 [3] = some (5, 447, 7, 15, 5, [3]) := by
  decide +kernel

theorem step_1915_1 : step 1 [57584] 4 447 7 15 5 [3] = some (5, 1743, 6, 14, 5, [1]) := by
  decide +kernel

theorem step_1915_2 : step 2 [57584] 4 447 7 15 5 [3] = none := by
  decide +kernel

theorem step_1915_3 : step 3 [57584] 4 447 7 15 5 [3] = none := by
  decide +kernel

theorem step_1915_4 : step 4 [57584] 4 447 7 15 5 [3] = none := by
  decide +kernel

theorem step_1915_5 : step 5 [57584] 4 447 7 15 5 [3] = none := by
  decide +kernel

theorem shape_1915 : search 187 [57584] 4 447 7 15 5 9 [3] =
    (((((search 186 [57584] 5 447 7 15 5 9 [3] ++ search 186 [57584] 5 1743 6 14 5 9 [1]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1915]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1915_0, step_1915_1, step_1915_2, step_1915_3, step_1915_4, step_1915_5]

theorem empty_1915 : search 187 [57584] 4 447 7 15 5 9 [3] = [] := by
  rw [shape_1915]
  rw [empty_1916, empty_1934]
  rfl
