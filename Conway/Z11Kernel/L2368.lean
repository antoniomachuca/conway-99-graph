import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2368 : search 188 [336194] 3 148 6 2 5 9 [2] = [] := by
  decide +kernel
