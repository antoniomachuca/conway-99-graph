import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3183 : search 176 [2015584, 4116314] 7 119882 2 4 5 9 [2, 0] = [] := by
  decide +kernel
