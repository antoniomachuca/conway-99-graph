import Conway.Z11Kernel
import Conway.Z11Kernel.L297
import Conway.Z11Kernel.L298
import Conway.Z11Kernel.E299
import Conway.Z11Kernel.E307
import Conway.Z11Kernel.L314

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_296 : rowOpen [112014] 5 51 8 18 [10] = true := by
  decide +kernel

theorem step_296_0 : step 0 [112014] 5 51 8 18 5 [10] = some (6, 51, 8, 18, 5, [10]) := by
  decide +kernel

theorem step_296_1 : step 1 [112014] 5 51 8 18 5 [10] = some (6, 7827, 7, 17, 5, [8]) := by
  decide +kernel

theorem step_296_2 : step 2 [112014] 5 51 8 18 5 [10] = some (6, 15603, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_296_3 : step 3 [112014] 5 51 8 18 5 [10] = some (6, 23379, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_296_4 : step 4 [112014] 5 51 8 18 5 [10] = some (6, 31155, 4, 2, 5, [2]) := by
  decide +kernel

theorem step_296_5 : step 5 [112014] 5 51 8 18 5 [10] = none := by
  decide +kernel

theorem shape_296 : search 186 [112014] 5 51 8 18 5 9 [10] =
    (((((search 185 [112014] 6 51 8 18 5 9 [10] ++ search 185 [112014] 6 7827 7 17 5 9 [8]) ++ search 185 [112014] 6 15603 6 14 5 9 [6]) ++ search 185 [112014] 6 23379 5 9 5 9 [4]) ++ search 185 [112014] 6 31155 4 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_296]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_296_0, step_296_1, step_296_2, step_296_3, step_296_4, step_296_5]

theorem empty_296 : search 186 [112014] 5 51 8 18 5 9 [10] = [] := by
  rw [shape_296]
  rw [leaf_297, leaf_298, empty_299, empty_307, leaf_314]
  rfl
