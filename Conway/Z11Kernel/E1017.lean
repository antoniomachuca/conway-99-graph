import Conway.Z11Kernel
import Conway.Z11Kernel.L1018
import Conway.Z11Kernel.L1019
import Conway.Z11Kernel.E1020
import Conway.Z11Kernel.L1026
import Conway.Z11Kernel.L1027
import Conway.Z11Kernel.L1028

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1017 : rowOpen [345264, 345244] 4 14 10 26 [12, 12] = true := by
  decide +kernel

theorem step_1017_0 : step 0 [345264, 345244] 4 14 10 26 5 [12, 12] = some (5, 14, 10, 26, 5, [12, 12]) := by
  decide +kernel

theorem step_1017_1 : step 1 [345264, 345244] 4 14 10 26 5 [12, 12] = some (5, 1310, 9, 25, 5, [10, 10]) := by
  decide +kernel

theorem step_1017_2 : step 2 [345264, 345244] 4 14 10 26 5 [12, 12] = some (5, 2606, 8, 22, 5, [8, 8]) := by
  decide +kernel

theorem step_1017_3 : step 3 [345264, 345244] 4 14 10 26 5 [12, 12] = some (5, 3902, 7, 17, 5, [6, 6]) := by
  decide +kernel

theorem step_1017_4 : step 4 [345264, 345244] 4 14 10 26 5 [12, 12] = some (5, 5198, 6, 10, 5, [4, 4]) := by
  decide +kernel

theorem step_1017_5 : step 5 [345264, 345244] 4 14 10 26 5 [12, 12] = some (5, 6494, 5, 1, 5, [2, 2]) := by
  decide +kernel

theorem shape_1017 : search 179 [345264, 345244] 4 14 10 26 5 9 [12, 12] =
    (((((search 178 [345264, 345244] 5 14 10 26 5 9 [12, 12] ++ search 178 [345264, 345244] 5 1310 9 25 5 9 [10, 10]) ++ search 178 [345264, 345244] 5 2606 8 22 5 9 [8, 8]) ++ search 178 [345264, 345244] 5 3902 7 17 5 9 [6, 6]) ++ search 178 [345264, 345244] 5 5198 6 10 5 9 [4, 4]) ++ search 178 [345264, 345244] 5 6494 5 1 5 9 [2, 2]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1017]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1017_0, step_1017_1, step_1017_2, step_1017_3, step_1017_4, step_1017_5]

theorem empty_1017 : search 179 [345264, 345244] 4 14 10 26 5 9 [12, 12] = [] := by
  rw [shape_1017]
  rw [leaf_1018, leaf_1019, empty_1020, leaf_1026, leaf_1027, leaf_1028]
  rfl
