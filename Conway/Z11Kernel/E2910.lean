import Conway.Z11Kernel
import Conway.Z11Kernel.L2911
import Conway.Z11Kernel.E2912

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2910 : rowOpen [2015584, 5483594] 8 898778 1 1 [1, 3] = true := by
  decide +kernel

theorem step_2910_0 : step 0 [2015584, 5483594] 8 898778 1 1 5 [1, 3] = some (9, 898778, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_2910_1 : step 1 [2015584, 5483594] 8 898778 1 1 5 [1, 3] = some (9, 2578394, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_2910_2 : step 2 [2015584, 5483594] 8 898778 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_2910_3 : step 3 [2015584, 5483594] 8 898778 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_2910_4 : step 4 [2015584, 5483594] 8 898778 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_2910_5 : step 5 [2015584, 5483594] 8 898778 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_2910 : search 175 [2015584, 5483594] 8 898778 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5483594] 9 898778 1 1 5 9 [1, 3] ++ search 174 [2015584, 5483594] 9 2578394 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2910]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2910_0, step_2910_1, step_2910_2, step_2910_3, step_2910_4, step_2910_5]

theorem empty_2910 : search 175 [2015584, 5483594] 8 898778 1 1 5 9 [1, 3] = [] := by
  rw [shape_2910]
  rw [leaf_2911, empty_2912]
  rfl
