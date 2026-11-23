import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2196 : search 184 [336194] 7 49504 5 11 5 9 [3] = [] := by
  decide +kernel
