import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_262 : search 185 [112014] 6 16959 5 11 5 9 [4] = [] := by
  decide +kernel
