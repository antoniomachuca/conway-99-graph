import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2339 : search 186 [336194] 5 4360 4 4 5 9 [1] = [] := by
  decide +kernel
