import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6991 : search 178 [2015584, 5708234] 5 4106 8 20 5 9 [8, 15] = [] := by
  decide +kernel
