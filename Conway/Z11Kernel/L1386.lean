import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1386 : search 179 [345264, 3688684] 4 8 11 29 5 9 [16, 11] = [] := by
  decide +kernel
