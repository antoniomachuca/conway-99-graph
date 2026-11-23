import Conway.Z11Kernel
import Conway.Z11Kernel.L174
import Conway.Z11Kernel.E175
import Conway.Z11Kernel.L186

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_173 : rowOpen [112014] 5 5655 4 4 [4] = true := by
  decide +kernel

theorem step_173_0 : step 0 [112014] 5 5655 4 4 5 [4] = some (6, 5655, 4, 4, 5, [4]) := by
  decide +kernel

theorem step_173_1 : step 1 [112014] 5 5655 4 4 5 [4] = some (6, 13431, 3, 3, 5, [2]) := by
  decide +kernel

theorem step_173_2 : step 2 [112014] 5 5655 4 4 5 [4] = some (6, 21207, 2, 0, 5, [0]) := by
  decide +kernel

theorem step_173_3 : step 3 [112014] 5 5655 4 4 5 [4] = none := by
  decide +kernel

theorem step_173_4 : step 4 [112014] 5 5655 4 4 5 [4] = none := by
  decide +kernel

theorem step_173_5 : step 5 [112014] 5 5655 4 4 5 [4] = none := by
  decide +kernel

theorem shape_173 : search 186 [112014] 5 5655 4 4 5 9 [4] =
    (((((search 185 [112014] 6 5655 4 4 5 9 [4] ++ search 185 [112014] 6 13431 3 3 5 9 [2]) ++ search 185 [112014] 6 21207 2 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_173]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_173_0, step_173_1, step_173_2, step_173_3, step_173_4, step_173_5]

theorem empty_173 : search 186 [112014] 5 5655 4 4 5 9 [4] = [] := by
  rw [shape_173]
  rw [leaf_174, empty_175, leaf_186]
  rfl
