import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1389 : search 178 [345264, 3688684] 5 1520 9 27 5 9 [12, 8] = [] := by
  decide +kernel
