import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2030 : search 186 [336194] 5 436 8 14 5 9 [6] = [] := by
  decide +kernel
