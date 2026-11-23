import Conway.Z11Kernel
import Conway.Z11Kernel.E1844
import Conway.Z11Kernel.E1863
import Conway.Z11Kernel.E1901

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1843 : rowOpen [57584] 4 231 8 18 [5] = true := by
  decide +kernel

theorem step_1843_0 : step 0 [57584] 4 231 8 18 5 [5] = some (5, 231, 8, 18, 5, [5]) := by
  decide +kernel

theorem step_1843_1 : step 1 [57584] 4 231 8 18 5 [5] = some (5, 1527, 7, 17, 5, [3]) := by
  decide +kernel

theorem step_1843_2 : step 2 [57584] 4 231 8 18 5 [5] = some (5, 2823, 6, 14, 5, [1]) := by
  decide +kernel

theorem step_1843_3 : step 3 [57584] 4 231 8 18 5 [5] = none := by
  decide +kernel

theorem step_1843_4 : step 4 [57584] 4 231 8 18 5 [5] = none := by
  decide +kernel

theorem step_1843_5 : step 5 [57584] 4 231 8 18 5 [5] = none := by
  decide +kernel

theorem shape_1843 : search 187 [57584] 4 231 8 18 5 9 [5] =
    (((((search 186 [57584] 5 231 8 18 5 9 [5] ++ search 186 [57584] 5 1527 7 17 5 9 [3]) ++ search 186 [57584] 5 2823 6 14 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1843]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1843_0, step_1843_1, step_1843_2, step_1843_3, step_1843_4, step_1843_5]

theorem empty_1843 : search 187 [57584] 4 231 8 18 5 9 [5] = [] := by
  rw [shape_1843]
  rw [empty_1844, empty_1863, empty_1901]
  rfl
