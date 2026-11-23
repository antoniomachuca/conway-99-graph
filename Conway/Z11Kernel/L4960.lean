import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4960 : search 175 [2015584, 3765314] 8 657506 3 9 5 9 [3, 5] = [] := by
  decide +kernel
