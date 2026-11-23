import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2064 : search 183 [336194] 8 391432 2 4 5 9 [1] = [] := by
  decide +kernel
