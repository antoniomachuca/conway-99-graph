import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_523 : search 183 [112014] 8 902499 0 0 5 9 [0] = [] := by
  decide +kernel
