import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_339 : search 185 [112014] 6 24675 4 8 5 9 [2] = [] := by
  decide +kernel
