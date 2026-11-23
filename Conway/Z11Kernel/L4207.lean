import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4207 : search 175 [2015584, 5987954] 8 114482 2 2 5 9 [2, 6] = [] := by
  decide +kernel
