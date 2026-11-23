import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_910 : search 183 [337734] 8 1779 5 13 5 9 [2] = [] := by
  decide +kernel
