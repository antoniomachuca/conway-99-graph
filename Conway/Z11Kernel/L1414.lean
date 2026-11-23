import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1414 : search 178 [345264, 3688684] 5 4184 5 13 5 9 [4, 2] = [] := by
  decide +kernel
