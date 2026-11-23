import Conway.Z11Kernel
import Conway.Z11Kernel.L7261
import Conway.Z11Kernel.L7262
import Conway.Z11Kernel.L7263
import Conway.Z11Kernel.E7264
import Conway.Z11Kernel.L7289

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7260 : rowOpen [2015584, 5468474] 5 4106 8 20 [8, 12] = true := by
  decide +kernel

theorem step_7260_0 : step 0 [2015584, 5468474] 5 4106 8 20 5 [8, 12] = some (6, 4106, 8, 20, 5, [8, 12]) := by
  decide +kernel

theorem step_7260_1 : step 1 [2015584, 5468474] 5 4106 8 20 5 [8, 12] = some (6, 11882, 7, 19, 5, [7, 11]) := by
  decide +kernel

theorem step_7260_2 : step 2 [2015584, 5468474] 5 4106 8 20 5 [8, 12] = some (6, 19658, 6, 16, 5, [6, 10]) := by
  decide +kernel

theorem step_7260_3 : step 3 [2015584, 5468474] 5 4106 8 20 5 [8, 12] = some (6, 27434, 5, 11, 5, [5, 9]) := by
  decide +kernel

theorem step_7260_4 : step 4 [2015584, 5468474] 5 4106 8 20 5 [8, 12] = some (6, 35210, 4, 4, 5, [4, 8]) := by
  decide +kernel

theorem step_7260_5 : step 5 [2015584, 5468474] 5 4106 8 20 5 [8, 12] = none := by
  decide +kernel

theorem shape_7260 : search 178 [2015584, 5468474] 5 4106 8 20 5 9 [8, 12] =
    (((((search 177 [2015584, 5468474] 6 4106 8 20 5 9 [8, 12] ++ search 177 [2015584, 5468474] 6 11882 7 19 5 9 [7, 11]) ++ search 177 [2015584, 5468474] 6 19658 6 16 5 9 [6, 10]) ++ search 177 [2015584, 5468474] 6 27434 5 11 5 9 [5, 9]) ++ search 177 [2015584, 5468474] 6 35210 4 4 5 9 [4, 8]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7260]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7260_0, step_7260_1, step_7260_2, step_7260_3, step_7260_4, step_7260_5]

theorem empty_7260 : search 178 [2015584, 5468474] 5 4106 8 20 5 9 [8, 12] = [] := by
  rw [shape_7260]
  rw [leaf_7261, leaf_7262, leaf_7263, empty_7264, leaf_7289]
  rfl
