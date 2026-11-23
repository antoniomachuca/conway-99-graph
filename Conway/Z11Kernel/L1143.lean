import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1143 : search 180 [345264, 3695344] 3 146 8 10 5 9 [12, 14] = [] := by
  decide +kernel
