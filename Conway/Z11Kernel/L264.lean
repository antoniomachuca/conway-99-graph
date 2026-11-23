import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_264 : search 186 [112014] 5 2703 6 12 5 9 [6] = [] := by
  decide +kernel
