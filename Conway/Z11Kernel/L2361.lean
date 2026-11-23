import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2361 : search 185 [336194] 6 18220 4 6 5 9 [2] = [] := by
  decide +kernel
