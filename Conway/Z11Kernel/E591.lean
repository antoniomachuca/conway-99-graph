import Conway.Z11Kernel
import Conway.Z11Kernel.E592

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_591 : rowOpen [112014] 5 4371 3 5 [0] = true := by
  decide +kernel

theorem step_591_0 : step 0 [112014] 5 4371 3 5 5 [0] = some (6, 4371, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_591_1 : step 1 [112014] 5 4371 3 5 5 [0] = none := by
  decide +kernel

theorem step_591_2 : step 2 [112014] 5 4371 3 5 5 [0] = none := by
  decide +kernel

theorem step_591_3 : step 3 [112014] 5 4371 3 5 5 [0] = none := by
  decide +kernel

theorem step_591_4 : step 4 [112014] 5 4371 3 5 5 [0] = none := by
  decide +kernel

theorem step_591_5 : step 5 [112014] 5 4371 3 5 5 [0] = none := by
  decide +kernel

theorem shape_591 : search 186 [112014] 5 4371 3 5 5 9 [0] =
    (((((search 185 [112014] 6 4371 3 5 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_591]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_591_0, step_591_1, step_591_2, step_591_3, step_591_4, step_591_5]

theorem empty_591 : search 186 [112014] 5 4371 3 5 5 9 [0] = [] := by
  rw [shape_591]
  rw [empty_592]
  rfl
