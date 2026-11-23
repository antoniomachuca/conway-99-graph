import Conway.Z11Kernel
import Conway.Z11Kernel.L233
import Conway.Z11Kernel.E234

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_232 : rowOpen [112014] 7 64407 2 2 [0] = true := by
  decide +kernel

theorem step_232_0 : step 0 [112014] 7 64407 2 2 5 [0] = some (8, 64407, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_232_1 : step 1 [112014] 7 64407 2 2 5 [0] = some (8, 344343, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_232_2 : step 2 [112014] 7 64407 2 2 5 [0] = none := by
  decide +kernel

theorem step_232_3 : step 3 [112014] 7 64407 2 2 5 [0] = none := by
  decide +kernel

theorem step_232_4 : step 4 [112014] 7 64407 2 2 5 [0] = none := by
  decide +kernel

theorem step_232_5 : step 5 [112014] 7 64407 2 2 5 [0] = none := by
  decide +kernel

theorem shape_232 : search 184 [112014] 7 64407 2 2 5 9 [0] =
    (((((search 183 [112014] 8 64407 2 2 5 9 [0] ++ search 183 [112014] 8 344343 1 1 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_232]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_232_0, step_232_1, step_232_2, step_232_3, step_232_4, step_232_5]

theorem empty_232 : search 184 [112014] 7 64407 2 2 5 9 [0] = [] := by
  rw [shape_232]
  rw [leaf_233, empty_234]
  rfl
