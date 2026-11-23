import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_605 : search 183 [112014] 8 653883 1 1 5 9 [0] = [] := by
  decide +kernel
