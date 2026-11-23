import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4638 : search 177 [2015584, 7342274] 6 12098 6 16 5 9 [6, 9] = [] := by
  decide +kernel
