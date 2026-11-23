import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8235 : search 171 [2015584, 5377754, 2684234] 5 3079 5 13 5 9 [5, 5, 15] = [] := by
  decide +kernel
