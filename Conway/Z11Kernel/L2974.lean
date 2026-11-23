import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2974 : search 171 [2015584, 2684234, 5377754] 5 3139 5 13 5 9 [5, 15, 5] = [] := by
  decide +kernel
