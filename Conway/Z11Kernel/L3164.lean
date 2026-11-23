import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3164 : search 177 [2015584, 4116314] 6 18794 5 13 5 9 [5, 9] = [] := by
  decide +kernel
