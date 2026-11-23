import Conway.Z11Kernel
import Conway.Z11Kernel.L4776
import Conway.Z11Kernel.L4777
import Conway.Z11Kernel.L4778
import Conway.Z11Kernel.E4779

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4775 : rowOpen [2015584, 2909954] 8 113186 3 9 [3, 3] = true := by
  decide +kernel

theorem step_4775_0 : step 0 [2015584, 2909954] 8 113186 3 9 5 [3, 3] = some (9, 113186, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_4775_1 : step 1 [2015584, 2909954] 8 113186 3 9 5 [3, 3] = some (9, 1792802, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_4775_2 : step 2 [2015584, 2909954] 8 113186 3 9 5 [3, 3] = some (9, 3472418, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_4775_3 : step 3 [2015584, 2909954] 8 113186 3 9 5 [3, 3] = some (9, 5152034, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_4775_4 : step 4 [2015584, 2909954] 8 113186 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_4775_5 : step 5 [2015584, 2909954] 8 113186 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_4775 : search 175 [2015584, 2909954] 8 113186 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2909954] 9 113186 3 9 5 9 [3, 3] ++ search 174 [2015584, 2909954] 9 1792802 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2909954] 9 3472418 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2909954] 9 5152034 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4775]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4775_0, step_4775_1, step_4775_2, step_4775_3, step_4775_4, step_4775_5]

theorem empty_4775 : search 175 [2015584, 2909954] 8 113186 3 9 5 9 [3, 3] = [] := by
  rw [shape_4775]
  rw [leaf_4776, leaf_4777, leaf_4778, empty_4779]
  rfl
