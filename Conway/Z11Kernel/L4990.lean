import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4990 : search 180 [2015584, 3765314] 3 146 8 10 5 9 [4, 18] = [] := by
  decide +kernel
