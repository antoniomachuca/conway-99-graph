import Conway.Z11Kernel
import Conway.Z11Kernel.E2221
import Conway.Z11Kernel.L2242
import Conway.Z11Kernel.E2243

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2220 : rowOpen [336194] 6 18400 4 8 [2] = true := by
  decide +kernel

theorem step_2220_0 : step 0 [336194] 6 18400 4 8 5 [2] = some (7, 18400, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_2220_1 : step 1 [336194] 6 18400 4 8 5 [2] = some (7, 65056, 3, 7, 5, [1]) := by
  decide +kernel

theorem step_2220_2 : step 2 [336194] 6 18400 4 8 5 [2] = some (7, 111712, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2220_3 : step 3 [336194] 6 18400 4 8 5 [2] = none := by
  decide +kernel

theorem step_2220_4 : step 4 [336194] 6 18400 4 8 5 [2] = none := by
  decide +kernel

theorem step_2220_5 : step 5 [336194] 6 18400 4 8 5 [2] = none := by
  decide +kernel

theorem shape_2220 : search 185 [336194] 6 18400 4 8 5 9 [2] =
    (((((search 184 [336194] 7 18400 4 8 5 9 [2] ++ search 184 [336194] 7 65056 3 7 5 9 [1]) ++ search 184 [336194] 7 111712 2 4 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2220]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2220_0, step_2220_1, step_2220_2, step_2220_3, step_2220_4, step_2220_5]

theorem empty_2220 : search 185 [336194] 6 18400 4 8 5 9 [2] = [] := by
  rw [shape_2220]
  rw [empty_2221, leaf_2242, empty_2243]
  rfl
