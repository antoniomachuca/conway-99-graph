import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2444 : search 179 [2015584, 5756834] 4 1082 7 5 5 9 [7, 18] = [] := by
  decide +kernel
