import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4015 : search 179 [2015584, 4025594] 4 1082 7 5 5 9 [7, 13] = [] := by
  decide +kernel
