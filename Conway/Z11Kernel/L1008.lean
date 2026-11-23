import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1008 : search 185 [345264] 6 10876 3 5 5 9 [4] = [] := by
  decide +kernel
