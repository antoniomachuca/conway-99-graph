import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8221 : search 175 [2015584, 5377754] 8 724682 2 6 5 9 [2, 4] = [] := by
  decide +kernel
