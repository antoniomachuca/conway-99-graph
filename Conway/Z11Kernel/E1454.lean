import Conway.Z11Kernel
import Conway.Z11Kernel.L1455
import Conway.Z11Kernel.E1456

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1454 : rowOpen [345264] 7 48436 3 5 [1] = true := by
  decide +kernel

theorem step_1454_0 : step 0 [345264] 7 48436 3 5 5 [1] = some (8, 48436, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_1454_1 : step 1 [345264] 7 48436 3 5 5 [1] = some (8, 328372, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1454_2 : step 2 [345264] 7 48436 3 5 5 [1] = none := by
  decide +kernel

theorem step_1454_3 : step 3 [345264] 7 48436 3 5 5 [1] = none := by
  decide +kernel

theorem step_1454_4 : step 4 [345264] 7 48436 3 5 5 [1] = none := by
  decide +kernel

theorem step_1454_5 : step 5 [345264] 7 48436 3 5 5 [1] = none := by
  decide +kernel

theorem shape_1454 : search 184 [345264] 7 48436 3 5 5 9 [1] =
    (((((search 183 [345264] 8 48436 3 5 5 9 [1] ++ search 183 [345264] 8 328372 2 4 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1454]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1454_0, step_1454_1, step_1454_2, step_1454_3, step_1454_4, step_1454_5]

theorem empty_1454 : search 184 [345264] 7 48436 3 5 5 9 [1] = [] := by
  rw [shape_1454]
  rw [leaf_1455, empty_1456]
  rfl
