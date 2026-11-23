import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_258 : search 186 [112014] 5 111 8 16 5 9 [10] = [] := by
  decide +kernel
