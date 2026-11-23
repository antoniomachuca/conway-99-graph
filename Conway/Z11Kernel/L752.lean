import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_752 : search 186 [337734] 5 1407 7 15 5 9 [8] = [] := by
  decide +kernel
