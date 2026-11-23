import Conway.Z11Kernel
import Conway.Z11Kernel.L7724
import Conway.Z11Kernel.L7725
import Conway.Z11Kernel.L7726
import Conway.Z11Kernel.L7727
import Conway.Z11Kernel.L7728

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7723 : rowOpen [2015584, 5617514, 2444474] 4 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_7723_0 : step 0 [2015584, 5617514, 2444474] 4 55 9 23 5 [9, 17, 19] = some (5, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_7723_1 : step 1 [2015584, 5617514, 2444474] 4 55 9 23 5 [9, 17, 19] = some (5, 1351, 8, 22, 5, [8, 15, 17]) := by
  decide +kernel

theorem step_7723_2 : step 2 [2015584, 5617514, 2444474] 4 55 9 23 5 [9, 17, 19] = some (5, 2647, 7, 19, 5, [7, 13, 15]) := by
  decide +kernel

theorem step_7723_3 : step 3 [2015584, 5617514, 2444474] 4 55 9 23 5 [9, 17, 19] = some (5, 3943, 6, 14, 5, [6, 11, 13]) := by
  decide +kernel

theorem step_7723_4 : step 4 [2015584, 5617514, 2444474] 4 55 9 23 5 [9, 17, 19] = some (5, 5239, 5, 7, 5, [5, 9, 11]) := by
  decide +kernel

theorem step_7723_5 : step 5 [2015584, 5617514, 2444474] 4 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_7723 : search 172 [2015584, 5617514, 2444474] 4 55 9 23 5 9 [9, 17, 19] =
    (((((search 171 [2015584, 5617514, 2444474] 5 55 9 23 5 9 [9, 17, 19] ++ search 171 [2015584, 5617514, 2444474] 5 1351 8 22 5 9 [8, 15, 17]) ++ search 171 [2015584, 5617514, 2444474] 5 2647 7 19 5 9 [7, 13, 15]) ++ search 171 [2015584, 5617514, 2444474] 5 3943 6 14 5 9 [6, 11, 13]) ++ search 171 [2015584, 5617514, 2444474] 5 5239 5 7 5 9 [5, 9, 11]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7723]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7723_0, step_7723_1, step_7723_2, step_7723_3, step_7723_4, step_7723_5]

theorem empty_7723 : search 172 [2015584, 5617514, 2444474] 4 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_7723]
  rw [leaf_7724, leaf_7725, leaf_7726, leaf_7727, leaf_7728]
  rfl
