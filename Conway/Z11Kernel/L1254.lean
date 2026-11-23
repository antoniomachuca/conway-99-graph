import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1254 : search 184 [345264] 7 148012 2 0 5 9 [1] = [] := by
  decide +kernel
