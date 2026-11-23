import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_760 : search 185 [337734] 6 9399 5 13 5 9 [4] = [] := by
  decide +kernel
