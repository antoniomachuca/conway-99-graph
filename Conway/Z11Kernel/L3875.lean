import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3875 : search 176 [2015584, 2593514] 7 103034 5 15 5 9 [5, 7] = [] := by
  decide +kernel
