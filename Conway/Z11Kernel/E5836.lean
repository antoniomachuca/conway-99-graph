import Conway.Z11Kernel
import Conway.Z11Kernel.L5837
import Conway.Z11Kernel.L5838
import Conway.Z11Kernel.L5839
import Conway.Z11Kernel.L5840
import Conway.Z11Kernel.E5841

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5836 : rowOpen [2015584, 5158514] 7 104114 5 17 [5, 3] = true := by
  decide +kernel

theorem step_5836_0 : step 0 [2015584, 5158514] 7 104114 5 17 5 [5, 3] = some (8, 104114, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_5836_1 : step 1 [2015584, 5158514] 7 104114 5 17 5 [5, 3] = some (8, 384050, 4, 16, 5, [4, 3]) := by
  decide +kernel

theorem step_5836_2 : step 2 [2015584, 5158514] 7 104114 5 17 5 [5, 3] = some (8, 663986, 3, 13, 5, [3, 3]) := by
  decide +kernel

theorem step_5836_3 : step 3 [2015584, 5158514] 7 104114 5 17 5 [5, 3] = some (8, 943922, 2, 8, 5, [2, 3]) := by
  decide +kernel

theorem step_5836_4 : step 4 [2015584, 5158514] 7 104114 5 17 5 [5, 3] = some (8, 1223858, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_5836_5 : step 5 [2015584, 5158514] 7 104114 5 17 5 [5, 3] = none := by
  decide +kernel

theorem shape_5836 : search 176 [2015584, 5158514] 7 104114 5 17 5 9 [5, 3] =
    (((((search 175 [2015584, 5158514] 8 104114 5 17 5 9 [5, 3] ++ search 175 [2015584, 5158514] 8 384050 4 16 5 9 [4, 3]) ++ search 175 [2015584, 5158514] 8 663986 3 13 5 9 [3, 3]) ++ search 175 [2015584, 5158514] 8 943922 2 8 5 9 [2, 3]) ++ search 175 [2015584, 5158514] 8 1223858 1 1 5 9 [1, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5836]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5836_0, step_5836_1, step_5836_2, step_5836_3, step_5836_4, step_5836_5]

theorem empty_5836 : search 176 [2015584, 5158514] 7 104114 5 17 5 9 [5, 3] = [] := by
  rw [shape_5836]
  rw [leaf_5837, leaf_5838, leaf_5839, leaf_5840, empty_5841]
  rfl
