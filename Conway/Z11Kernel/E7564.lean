import Conway.Z11Kernel
import Conway.Z11Kernel.L7565
import Conway.Z11Kernel.L7566
import Conway.Z11Kernel.L7567
import Conway.Z11Kernel.L7568
import Conway.Z11Kernel.L7569

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7564 : rowOpen [2015584, 5695274, 2366714] 4 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_7564_0 : step 0 [2015584, 5695274, 2366714] 4 55 9 23 5 [9, 17, 19] = some (5, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_7564_1 : step 1 [2015584, 5695274, 2366714] 4 55 9 23 5 [9, 17, 19] = some (5, 1351, 8, 22, 5, [8, 15, 17]) := by
  decide +kernel

theorem step_7564_2 : step 2 [2015584, 5695274, 2366714] 4 55 9 23 5 [9, 17, 19] = some (5, 2647, 7, 19, 5, [7, 13, 15]) := by
  decide +kernel

theorem step_7564_3 : step 3 [2015584, 5695274, 2366714] 4 55 9 23 5 [9, 17, 19] = some (5, 3943, 6, 14, 5, [6, 11, 13]) := by
  decide +kernel

theorem step_7564_4 : step 4 [2015584, 5695274, 2366714] 4 55 9 23 5 [9, 17, 19] = some (5, 5239, 5, 7, 5, [5, 9, 11]) := by
  decide +kernel

theorem step_7564_5 : step 5 [2015584, 5695274, 2366714] 4 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_7564 : search 172 [2015584, 5695274, 2366714] 4 55 9 23 5 9 [9, 17, 19] =
    (((((search 171 [2015584, 5695274, 2366714] 5 55 9 23 5 9 [9, 17, 19] ++ search 171 [2015584, 5695274, 2366714] 5 1351 8 22 5 9 [8, 15, 17]) ++ search 171 [2015584, 5695274, 2366714] 5 2647 7 19 5 9 [7, 13, 15]) ++ search 171 [2015584, 5695274, 2366714] 5 3943 6 14 5 9 [6, 11, 13]) ++ search 171 [2015584, 5695274, 2366714] 5 5239 5 7 5 9 [5, 9, 11]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7564]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7564_0, step_7564_1, step_7564_2, step_7564_3, step_7564_4, step_7564_5]

theorem empty_7564 : search 172 [2015584, 5695274, 2366714] 4 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_7564]
  rw [leaf_7565, leaf_7566, leaf_7567, leaf_7568, leaf_7569]
  rfl
