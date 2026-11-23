import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1001 : search 187 [345264] 4 76 8 14 5 9 [14] = [] := by
  decide +kernel
