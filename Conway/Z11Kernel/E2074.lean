import Conway.Z11Kernel
import Conway.Z11Kernel.L2075
import Conway.Z11Kernel.L2076
import Conway.Z11Kernel.L2077
import Conway.Z11Kernel.L2078
import Conway.Z11Kernel.L2079

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2074 : rowOpen [336194, 2350984] 5 512 7 19 [4, 11] = true := by
  decide +kernel

theorem step_2074_0 : step 0 [336194, 2350984] 5 512 7 19 5 [4, 11] = some (6, 512, 7, 19, 5, [4, 11]) := by
  decide +kernel

theorem step_2074_1 : step 1 [336194, 2350984] 5 512 7 19 5 [4, 11] = some (6, 8288, 6, 18, 5, [3, 9]) := by
  decide +kernel

theorem step_2074_2 : step 2 [336194, 2350984] 5 512 7 19 5 [4, 11] = some (6, 16064, 5, 15, 5, [2, 7]) := by
  decide +kernel

theorem step_2074_3 : step 3 [336194, 2350984] 5 512 7 19 5 [4, 11] = some (6, 23840, 4, 10, 5, [1, 5]) := by
  decide +kernel

theorem step_2074_4 : step 4 [336194, 2350984] 5 512 7 19 5 [4, 11] = some (6, 31616, 3, 3, 5, [0, 3]) := by
  decide +kernel

theorem step_2074_5 : step 5 [336194, 2350984] 5 512 7 19 5 [4, 11] = none := by
  decide +kernel

theorem shape_2074 : search 178 [336194, 2350984] 5 512 7 19 5 9 [4, 11] =
    (((((search 177 [336194, 2350984] 6 512 7 19 5 9 [4, 11] ++ search 177 [336194, 2350984] 6 8288 6 18 5 9 [3, 9]) ++ search 177 [336194, 2350984] 6 16064 5 15 5 9 [2, 7]) ++ search 177 [336194, 2350984] 6 23840 4 10 5 9 [1, 5]) ++ search 177 [336194, 2350984] 6 31616 3 3 5 9 [0, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2074]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2074_0, step_2074_1, step_2074_2, step_2074_3, step_2074_4, step_2074_5]

theorem empty_2074 : search 178 [336194, 2350984] 5 512 7 19 5 9 [4, 11] = [] := by
  rw [shape_2074]
  rw [leaf_2075, leaf_2076, leaf_2077, leaf_2078, leaf_2079]
  rfl
