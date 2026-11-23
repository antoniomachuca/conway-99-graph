import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2058 : search 185 [336194] 6 10408 6 12 5 9 [5] = [] := by
  decide +kernel
