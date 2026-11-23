import Conway.Z11Kernel
import Conway.Z11Kernel.L3199
import Conway.Z11Kernel.L3200
import Conway.Z11Kernel.E3201
import Conway.Z11Kernel.L3244
import Conway.Z11Kernel.E3245

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3198 : rowOpen [2015584] 7 65018 6 20 [6] = true := by
  decide +kernel

theorem step_3198_0 : step 0 [2015584] 7 65018 6 20 5 [6] = some (8, 65018, 6, 20, 5, [6]) := by
  decide +kernel

theorem step_3198_1 : step 1 [2015584] 7 65018 6 20 5 [6] = some (8, 344954, 5, 19, 5, [5]) := by
  decide +kernel

theorem step_3198_2 : step 2 [2015584] 7 65018 6 20 5 [6] = some (8, 624890, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_3198_3 : step 3 [2015584] 7 65018 6 20 5 [6] = some (8, 904826, 3, 11, 5, [3]) := by
  decide +kernel

theorem step_3198_4 : step 4 [2015584] 7 65018 6 20 5 [6] = some (8, 1184762, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_3198_5 : step 5 [2015584] 7 65018 6 20 5 [6] = none := by
  decide +kernel

theorem shape_3198 : search 184 [2015584] 7 65018 6 20 5 9 [6] =
    (((((search 183 [2015584] 8 65018 6 20 5 9 [6] ++ search 183 [2015584] 8 344954 5 19 5 9 [5]) ++ search 183 [2015584] 8 624890 4 16 5 9 [4]) ++ search 183 [2015584] 8 904826 3 11 5 9 [3]) ++ search 183 [2015584] 8 1184762 2 4 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3198]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3198_0, step_3198_1, step_3198_2, step_3198_3, step_3198_4, step_3198_5]

theorem empty_3198 : search 184 [2015584] 7 65018 6 20 5 9 [6] = [] := by
  rw [shape_3198]
  rw [leaf_3199, leaf_3200, empty_3201, leaf_3244, empty_3245]
  rfl
