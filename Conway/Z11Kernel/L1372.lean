import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1372 : search 179 [345264, 3461884] 4 944 5 7 5 9 [4, 5] = [] := by
  decide +kernel
