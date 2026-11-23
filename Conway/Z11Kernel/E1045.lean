import Conway.Z11Kernel
import Conway.Z11Kernel.E1046
import Conway.Z11Kernel.L1052
import Conway.Z11Kernel.L1053
import Conway.Z11Kernel.L1054
import Conway.Z11Kernel.L1055

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1045 : rowOpen [345264, 345244] 3 86 8 20 [8, 8] = true := by
  decide +kernel

theorem step_1045_0 : step 0 [345264, 345244] 3 86 8 20 5 [8, 8] = some (4, 86, 8, 20, 5, [8, 8]) := by
  decide +kernel

theorem step_1045_1 : step 1 [345264, 345244] 3 86 8 20 5 [8, 8] = some (4, 302, 7, 19, 5, [6, 6]) := by
  decide +kernel

theorem step_1045_2 : step 2 [345264, 345244] 3 86 8 20 5 [8, 8] = some (4, 518, 6, 16, 5, [4, 4]) := by
  decide +kernel

theorem step_1045_3 : step 3 [345264, 345244] 3 86 8 20 5 [8, 8] = some (4, 734, 5, 11, 5, [2, 2]) := by
  decide +kernel

theorem step_1045_4 : step 4 [345264, 345244] 3 86 8 20 5 [8, 8] = some (4, 950, 4, 4, 5, [0, 0]) := by
  decide +kernel

theorem step_1045_5 : step 5 [345264, 345244] 3 86 8 20 5 [8, 8] = none := by
  decide +kernel

theorem shape_1045 : search 180 [345264, 345244] 3 86 8 20 5 9 [8, 8] =
    (((((search 179 [345264, 345244] 4 86 8 20 5 9 [8, 8] ++ search 179 [345264, 345244] 4 302 7 19 5 9 [6, 6]) ++ search 179 [345264, 345244] 4 518 6 16 5 9 [4, 4]) ++ search 179 [345264, 345244] 4 734 5 11 5 9 [2, 2]) ++ search 179 [345264, 345244] 4 950 4 4 5 9 [0, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1045]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1045_0, step_1045_1, step_1045_2, step_1045_3, step_1045_4, step_1045_5]

theorem empty_1045 : search 180 [345264, 345244] 3 86 8 20 5 9 [8, 8] = [] := by
  rw [shape_1045]
  rw [empty_1046, leaf_1052, leaf_1053, leaf_1054, leaf_1055]
  rfl
