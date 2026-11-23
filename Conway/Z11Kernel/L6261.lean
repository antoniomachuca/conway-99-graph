import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6261 : search 171 [2015584, 4063394, 3998594] 5 5269 5 9 5 9 [5, 6, 14] = [] := by
  decide +kernel
