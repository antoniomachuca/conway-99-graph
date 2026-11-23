import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2027 : search 186 [336194] 5 4108 6 8 5 9 [5] = [] := by
  decide +kernel
