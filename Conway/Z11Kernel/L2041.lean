import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2041 : search 185 [336194] 6 3028 6 10 5 9 [4] = [] := by
  decide +kernel
