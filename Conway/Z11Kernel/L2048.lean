import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2048 : search 185 [336194] 6 26356 3 1 5 9 [1] = [] := by
  decide +kernel
