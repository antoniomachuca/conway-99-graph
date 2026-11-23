import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8230 : search 171 [2015584, 5377754, 2684234] 5 3943 6 14 5 9 [6, 8, 16] = [] := by
  decide +kernel
