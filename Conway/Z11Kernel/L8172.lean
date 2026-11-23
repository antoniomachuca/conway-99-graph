import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8172 : search 171 [2015584, 4016954, 4045034] 5 1351 8 22 5 9 [8, 14, 18] = [] := by
  decide +kernel
