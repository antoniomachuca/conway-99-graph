import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1411 : search 177 [345264, 3688684] 6 24920 4 12 5 9 [2, 6] = [] := by
  decide +kernel
