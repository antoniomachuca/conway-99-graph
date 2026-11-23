import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2082 : search 178 [336194, 2350984] 5 4400 4 10 5 9 [1, 5] = [] := by
  decide +kernel
