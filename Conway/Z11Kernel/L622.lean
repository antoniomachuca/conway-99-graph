import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_622 : search 187 [112014] 4 123 6 10 5 9 [4] = [] := by
  decide +kernel
