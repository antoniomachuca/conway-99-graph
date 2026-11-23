import Conway.Z11Kernel
import Conway.Z11Kernel.L6855
import Conway.Z11Kernel.L6856
import Conway.Z11Kernel.E6857

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6854 : rowOpen [2015584, 3706994] 8 995762 2 4 [2, 4] = true := by
  decide +kernel

theorem step_6854_0 : step 0 [2015584, 3706994] 8 995762 2 4 5 [2, 4] = some (9, 995762, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6854_1 : step 1 [2015584, 3706994] 8 995762 2 4 5 [2, 4] = some (9, 2675378, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_6854_2 : step 2 [2015584, 3706994] 8 995762 2 4 5 [2, 4] = some (9, 4354994, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6854_3 : step 3 [2015584, 3706994] 8 995762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_6854_4 : step 4 [2015584, 3706994] 8 995762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_6854_5 : step 5 [2015584, 3706994] 8 995762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_6854 : search 175 [2015584, 3706994] 8 995762 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3706994] 9 995762 2 4 5 9 [2, 4] ++ search 174 [2015584, 3706994] 9 2675378 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3706994] 9 4354994 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6854]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6854_0, step_6854_1, step_6854_2, step_6854_3, step_6854_4, step_6854_5]

theorem empty_6854 : search 175 [2015584, 3706994] 8 995762 2 4 5 9 [2, 4] = [] := by
  rw [shape_6854]
  rw [leaf_6855, leaf_6856, empty_6857]
  rfl
