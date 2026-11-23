import Conway.Z11Kernel
import Conway.Z11Kernel.E8796
import Conway.Z11Kernel.L8802
import Conway.Z11Kernel.L8803
import Conway.Z11Kernel.L8804
import Conway.Z11Kernel.L8805

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8795 : rowOpen [2015584] 2 14 10 24 [8] = true := by
  decide +kernel

theorem step_8795_0 : step 0 [2015584] 2 14 10 24 5 [8] = some (3, 14, 10, 24, 5, [8]) := by
  decide +kernel

theorem step_8795_1 : step 1 [2015584] 2 14 10 24 5 [8] = some (3, 50, 9, 23, 5, [6]) := by
  decide +kernel

theorem step_8795_2 : step 2 [2015584] 2 14 10 24 5 [8] = some (3, 86, 8, 20, 5, [4]) := by
  decide +kernel

theorem step_8795_3 : step 3 [2015584] 2 14 10 24 5 [8] = some (3, 122, 7, 15, 5, [2]) := by
  decide +kernel

theorem step_8795_4 : step 4 [2015584] 2 14 10 24 5 [8] = some (3, 158, 6, 8, 5, [0]) := by
  decide +kernel

theorem step_8795_5 : step 5 [2015584] 2 14 10 24 5 [8] = none := by
  decide +kernel

theorem shape_8795 : search 189 [2015584] 2 14 10 24 5 9 [8] =
    (((((search 188 [2015584] 3 14 10 24 5 9 [8] ++ search 188 [2015584] 3 50 9 23 5 9 [6]) ++ search 188 [2015584] 3 86 8 20 5 9 [4]) ++ search 188 [2015584] 3 122 7 15 5 9 [2]) ++ search 188 [2015584] 3 158 6 8 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8795]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8795_0, step_8795_1, step_8795_2, step_8795_3, step_8795_4, step_8795_5]

theorem empty_8795 : search 189 [2015584] 2 14 10 24 5 9 [8] = [] := by
  rw [shape_8795]
  rw [empty_8796, leaf_8802, leaf_8803, leaf_8804, leaf_8805]
  rfl
