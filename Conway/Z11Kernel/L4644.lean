import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4644 : search 177 [2015584, 7342274] 6 27650 4 8 5 9 [4, 5] = [] := by
  decide +kernel
