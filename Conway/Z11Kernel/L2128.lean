import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2128 : search 183 [336194] 8 335920 4 12 5 9 [2] = [] := by
  decide +kernel
