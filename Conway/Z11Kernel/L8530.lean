import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8530 : search 175 [2015584, 2034074] 8 1269002 2 2 5 9 [2, 2] = [] := by
  decide +kernel
