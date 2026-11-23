import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_662 : search 184 [337734] 7 51015 4 10 5 9 [3] = [] := by
  decide +kernel
