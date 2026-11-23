import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2081 : search 178 [336194, 2350984] 5 3104 5 15 5 9 [2, 7] = [] := by
  decide +kernel
