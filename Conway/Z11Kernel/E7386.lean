import Conway.Z11Kernel
import Conway.Z11Kernel.L7387
import Conway.Z11Kernel.E7388

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7386 : rowOpen [2015584, 5390714] 8 991658 1 1 [1, 3] = true := by
  decide +kernel

theorem step_7386_0 : step 0 [2015584, 5390714] 8 991658 1 1 5 [1, 3] = some (9, 991658, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_7386_1 : step 1 [2015584, 5390714] 8 991658 1 1 5 [1, 3] = some (9, 2671274, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7386_2 : step 2 [2015584, 5390714] 8 991658 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7386_3 : step 3 [2015584, 5390714] 8 991658 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7386_4 : step 4 [2015584, 5390714] 8 991658 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_7386_5 : step 5 [2015584, 5390714] 8 991658 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_7386 : search 175 [2015584, 5390714] 8 991658 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5390714] 9 991658 1 1 5 9 [1, 3] ++ search 174 [2015584, 5390714] 9 2671274 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7386]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7386_0, step_7386_1, step_7386_2, step_7386_3, step_7386_4, step_7386_5]

theorem empty_7386 : search 175 [2015584, 5390714] 8 991658 1 1 5 9 [1, 3] = [] := by
  rw [shape_7386]
  rw [leaf_7387, empty_7388]
  rfl
