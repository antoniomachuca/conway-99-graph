import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6996 : search 176 [2015584, 5708234] 7 20954 5 9 5 9 [5, 11] = [] := by
  decide +kernel
