import Conway.Z11Kernel
import Conway.Z11Kernel.L6835
import Conway.Z11Kernel.L6836
import Conway.Z11Kernel.E6837

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6834 : rowOpen [2015584] 8 347762 2 4 [2] = true := by
  decide +kernel

theorem step_6834_0 : step 0 [2015584] 8 347762 2 4 5 [2] = some (9, 347762, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6834_1 : step 1 [2015584] 8 347762 2 4 5 [2] = some (9, 2027378, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_6834_2 : step 2 [2015584] 8 347762 2 4 5 [2] = some (9, 3706994, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6834_3 : step 3 [2015584] 8 347762 2 4 5 [2] = none := by
  decide +kernel

theorem step_6834_4 : step 4 [2015584] 8 347762 2 4 5 [2] = none := by
  decide +kernel

theorem step_6834_5 : step 5 [2015584] 8 347762 2 4 5 [2] = none := by
  decide +kernel

theorem shape_6834 : search 183 [2015584] 8 347762 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 347762 2 4 5 9 [2] ++ search 182 [2015584] 9 2027378 1 3 5 9 [1]) ++ search 182 [2015584] 9 3706994 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6834]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6834_0, step_6834_1, step_6834_2, step_6834_3, step_6834_4, step_6834_5]

theorem empty_6834 : search 183 [2015584] 8 347762 2 4 5 9 [2] = [] := by
  rw [shape_6834]
  rw [leaf_6835, leaf_6836, empty_6837]
  rfl
