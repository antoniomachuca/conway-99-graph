import Conway.Z11Kernel
import Conway.Z11Kernel.L8013
import Conway.Z11Kernel.L8014
import Conway.Z11Kernel.E8015

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8012 : rowOpen [2015584, 3945674] 7 197210 4 8 [4, 8] = true := by
  decide +kernel

theorem step_8012_0 : step 0 [2015584, 3945674] 7 197210 4 8 5 [4, 8] = some (8, 197210, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_8012_1 : step 1 [2015584, 3945674] 7 197210 4 8 5 [4, 8] = some (8, 477146, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_8012_2 : step 2 [2015584, 3945674] 7 197210 4 8 5 [4, 8] = some (8, 757082, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_8012_3 : step 3 [2015584, 3945674] 7 197210 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_8012_4 : step 4 [2015584, 3945674] 7 197210 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_8012_5 : step 5 [2015584, 3945674] 7 197210 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_8012 : search 176 [2015584, 3945674] 7 197210 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 3945674] 8 197210 4 8 5 9 [4, 8] ++ search 175 [2015584, 3945674] 8 477146 3 7 5 9 [3, 6]) ++ search 175 [2015584, 3945674] 8 757082 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8012]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8012_0, step_8012_1, step_8012_2, step_8012_3, step_8012_4, step_8012_5]

theorem empty_8012 : search 176 [2015584, 3945674] 7 197210 4 8 5 9 [4, 8] = [] := by
  rw [shape_8012]
  rw [leaf_8013, leaf_8014, empty_8015]
  rfl
