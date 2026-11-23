import Conway.Z11Kernel
import Conway.Z11Kernel.L215
import Conway.Z11Kernel.E216
import Conway.Z11Kernel.E241

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_214 : rowOpen [112014] 4 903 6 8 [8] = true := by
  decide +kernel

theorem step_214_0 : step 0 [112014] 4 903 6 8 5 [8] = some (5, 903, 6, 8, 5, [8]) := by
  decide +kernel

theorem step_214_1 : step 1 [112014] 4 903 6 8 5 [8] = some (5, 2199, 5, 7, 5, [6]) := by
  decide +kernel

theorem step_214_2 : step 2 [112014] 4 903 6 8 5 [8] = some (5, 3495, 4, 4, 5, [4]) := by
  decide +kernel

theorem step_214_3 : step 3 [112014] 4 903 6 8 5 [8] = none := by
  decide +kernel

theorem step_214_4 : step 4 [112014] 4 903 6 8 5 [8] = none := by
  decide +kernel

theorem step_214_5 : step 5 [112014] 4 903 6 8 5 [8] = none := by
  decide +kernel

theorem shape_214 : search 187 [112014] 4 903 6 8 5 9 [8] =
    (((((search 186 [112014] 5 903 6 8 5 9 [8] ++ search 186 [112014] 5 2199 5 7 5 9 [6]) ++ search 186 [112014] 5 3495 4 4 5 9 [4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_214]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_214_0, step_214_1, step_214_2, step_214_3, step_214_4, step_214_5]

theorem empty_214 : search 187 [112014] 4 903 6 8 5 9 [8] = [] := by
  rw [shape_214]
  rw [leaf_215, empty_216, empty_241]
  rfl
