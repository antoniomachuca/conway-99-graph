import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_829 : search 186 [337734] 5 4335 4 6 5 9 [1] = [] := by
  decide +kernel
