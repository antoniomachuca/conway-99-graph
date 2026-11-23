import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1362 : search 178 [345264, 3461884] 5 6704 5 3 5 9 [4, 5] = [] := by
  decide +kernel
