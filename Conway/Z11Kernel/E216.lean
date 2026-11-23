import Conway.Z11Kernel
import Conway.Z11Kernel.L217
import Conway.Z11Kernel.E218
import Conway.Z11Kernel.E230

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_216 : rowOpen [112014] 5 2199 5 7 [6] = true := by
  decide +kernel

theorem step_216_0 : step 0 [112014] 5 2199 5 7 5 [6] = some (6, 2199, 5, 7, 5, [6]) := by
  decide +kernel

theorem step_216_1 : step 1 [112014] 5 2199 5 7 5 [6] = some (6, 9975, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_216_2 : step 2 [112014] 5 2199 5 7 5 [6] = some (6, 17751, 3, 3, 5, [2]) := by
  decide +kernel

theorem step_216_3 : step 3 [112014] 5 2199 5 7 5 [6] = none := by
  decide +kernel

theorem step_216_4 : step 4 [112014] 5 2199 5 7 5 [6] = none := by
  decide +kernel

theorem step_216_5 : step 5 [112014] 5 2199 5 7 5 [6] = none := by
  decide +kernel

theorem shape_216 : search 186 [112014] 5 2199 5 7 5 9 [6] =
    (((((search 185 [112014] 6 2199 5 7 5 9 [6] ++ search 185 [112014] 6 9975 4 6 5 9 [4]) ++ search 185 [112014] 6 17751 3 3 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_216]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_216_0, step_216_1, step_216_2, step_216_3, step_216_4, step_216_5]

theorem empty_216 : search 186 [112014] 5 2199 5 7 5 9 [6] = [] := by
  rw [shape_216]
  rw [leaf_217, empty_218, empty_230]
  rfl
