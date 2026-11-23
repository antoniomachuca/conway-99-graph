import Conway.Z11Kernel
import Conway.Z11Kernel.L513
import Conway.Z11Kernel.L514
import Conway.Z11Kernel.L515
import Conway.Z11Kernel.E516

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_512 : rowOpen [112014] 8 62691 3 9 [0] = true := by
  decide +kernel

theorem step_512_0 : step 0 [112014] 8 62691 3 9 5 [0] = some (9, 62691, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_512_1 : step 1 [112014] 8 62691 3 9 5 [0] = some (9, 1742307, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_512_2 : step 2 [112014] 8 62691 3 9 5 [0] = some (9, 3421923, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_512_3 : step 3 [112014] 8 62691 3 9 5 [0] = some (9, 5101539, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_512_4 : step 4 [112014] 8 62691 3 9 5 [0] = none := by
  decide +kernel

theorem step_512_5 : step 5 [112014] 8 62691 3 9 5 [0] = none := by
  decide +kernel

theorem shape_512 : search 183 [112014] 8 62691 3 9 5 9 [0] =
    (((((search 182 [112014] 9 62691 3 9 5 9 [0] ++ search 182 [112014] 9 1742307 2 8 5 9 [0]) ++ search 182 [112014] 9 3421923 1 5 5 9 [0]) ++ search 182 [112014] 9 5101539 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_512]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_512_0, step_512_1, step_512_2, step_512_3, step_512_4, step_512_5]

theorem empty_512 : search 183 [112014] 8 62691 3 9 5 9 [0] = [] := by
  rw [shape_512]
  rw [leaf_513, leaf_514, leaf_515, empty_516]
  rfl
