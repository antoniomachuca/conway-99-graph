import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3026 : search 171 [2015584, 4045034, 4016954] 5 1411 8 22 5 9 [8, 18, 14] = [] := by
  decide +kernel
