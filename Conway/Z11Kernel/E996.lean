import Conway.Z11Kernel
import Conway.Z11Kernel.E997
import Conway.Z11Kernel.E1061

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_996 : rowOpen [345264] 1 4 10 18 [18] = true := by
  decide +kernel

theorem step_996_0 : step 0 [345264] 1 4 10 18 5 [18] = some (2, 4, 10, 18, 5, [18]) := by
  decide +kernel

theorem step_996_1 : step 1 [345264] 1 4 10 18 5 [18] = none := by
  decide +kernel

theorem step_996_2 : step 2 [345264] 1 4 10 18 5 [18] = some (2, 16, 8, 12, 5, [10]) := by
  decide +kernel

theorem step_996_3 : step 3 [345264] 1 4 10 18 5 [18] = none := by
  decide +kernel

theorem step_996_4 : step 4 [345264] 1 4 10 18 5 [18] = none := by
  decide +kernel

theorem step_996_5 : step 5 [345264] 1 4 10 18 5 [18] = none := by
  decide +kernel

theorem shape_996 : search 190 [345264] 1 4 10 18 5 9 [18] =
    (((((search 189 [345264] 2 4 10 18 5 9 [18] ++ []) ++ search 189 [345264] 2 16 8 12 5 9 [10]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (1 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_996]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_996_0, step_996_1, step_996_2, step_996_3, step_996_4, step_996_5]

theorem empty_996 : search 190 [345264] 1 4 10 18 5 9 [18] = [] := by
  rw [shape_996]
  rw [empty_997, empty_1061]
  rfl
