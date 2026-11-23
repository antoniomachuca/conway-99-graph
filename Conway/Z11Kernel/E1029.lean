import Conway.Z11Kernel
import Conway.Z11Kernel.L1030
import Conway.Z11Kernel.L1031
import Conway.Z11Kernel.L1032
import Conway.Z11Kernel.L1033
import Conway.Z11Kernel.L1034
import Conway.Z11Kernel.L1035

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1029 : rowOpen [345264, 345244] 4 230 9 25 [10, 10] = true := by
  decide +kernel

theorem step_1029_0 : step 0 [345264, 345244] 4 230 9 25 5 [10, 10] = some (5, 230, 9, 25, 5, [10, 10]) := by
  decide +kernel

theorem step_1029_1 : step 1 [345264, 345244] 4 230 9 25 5 [10, 10] = some (5, 1526, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_1029_2 : step 2 [345264, 345244] 4 230 9 25 5 [10, 10] = some (5, 2822, 7, 21, 5, [6, 6]) := by
  decide +kernel

theorem step_1029_3 : step 3 [345264, 345244] 4 230 9 25 5 [10, 10] = some (5, 4118, 6, 16, 5, [4, 4]) := by
  decide +kernel

theorem step_1029_4 : step 4 [345264, 345244] 4 230 9 25 5 [10, 10] = some (5, 5414, 5, 9, 5, [2, 2]) := by
  decide +kernel

theorem step_1029_5 : step 5 [345264, 345244] 4 230 9 25 5 [10, 10] = some (5, 6710, 4, 0, 5, [0, 0]) := by
  decide +kernel

theorem shape_1029 : search 179 [345264, 345244] 4 230 9 25 5 9 [10, 10] =
    (((((search 178 [345264, 345244] 5 230 9 25 5 9 [10, 10] ++ search 178 [345264, 345244] 5 1526 8 24 5 9 [8, 8]) ++ search 178 [345264, 345244] 5 2822 7 21 5 9 [6, 6]) ++ search 178 [345264, 345244] 5 4118 6 16 5 9 [4, 4]) ++ search 178 [345264, 345244] 5 5414 5 9 5 9 [2, 2]) ++ search 178 [345264, 345244] 5 6710 4 0 5 9 [0, 0]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1029]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1029_0, step_1029_1, step_1029_2, step_1029_3, step_1029_4, step_1029_5]

theorem empty_1029 : search 179 [345264, 345244] 4 230 9 25 5 9 [10, 10] = [] := by
  rw [shape_1029]
  rw [leaf_1030, leaf_1031, leaf_1032, leaf_1033, leaf_1034, leaf_1035]
  rfl
