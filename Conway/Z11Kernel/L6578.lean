import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6578 : search 171 [2015584, 3946754, 4115234] 5 1381 8 24 5 9 [8, 15, 17] = [] := by
  decide +kernel
