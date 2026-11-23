import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6706 : search 175 [2015584, 3979154] 8 163730 4 8 5 9 [4, 8] = [] := by
  decide +kernel
