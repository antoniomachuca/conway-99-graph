import Conway.Z11Kernel
import Conway.Z11Kernel.L3600
import Conway.Z11Kernel.L3601
import Conway.Z11Kernel.L3602
import Conway.Z11Kernel.E3603

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3599 : rowOpen [2015584, 2366714] 8 656426 3 9 [3, 3] = true := by
  decide +kernel

theorem step_3599_0 : step 0 [2015584, 2366714] 8 656426 3 9 5 [3, 3] = some (9, 656426, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3599_1 : step 1 [2015584, 2366714] 8 656426 3 9 5 [3, 3] = some (9, 2336042, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_3599_2 : step 2 [2015584, 2366714] 8 656426 3 9 5 [3, 3] = some (9, 4015658, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_3599_3 : step 3 [2015584, 2366714] 8 656426 3 9 5 [3, 3] = some (9, 5695274, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3599_4 : step 4 [2015584, 2366714] 8 656426 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_3599_5 : step 5 [2015584, 2366714] 8 656426 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_3599 : search 175 [2015584, 2366714] 8 656426 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2366714] 9 656426 3 9 5 9 [3, 3] ++ search 174 [2015584, 2366714] 9 2336042 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2366714] 9 4015658 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2366714] 9 5695274 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3599]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3599_0, step_3599_1, step_3599_2, step_3599_3, step_3599_4, step_3599_5]

theorem empty_3599 : search 175 [2015584, 2366714] 8 656426 3 9 5 9 [3, 3] = [] := by
  rw [shape_3599]
  rw [leaf_3600, leaf_3601, leaf_3602, empty_3603]
  rfl
