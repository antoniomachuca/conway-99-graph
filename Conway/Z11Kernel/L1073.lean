import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1073 : search 183 [345264] 8 382552 2 4 5 9 [1] = [] := by
  decide +kernel
