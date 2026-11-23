import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_999 : search 188 [345264] 3 40 9 17 5 9 [16] = [] := by
  decide +kernel
