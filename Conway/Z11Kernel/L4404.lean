import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4404 : search 176 [2015584, 4316114] 7 153362 2 0 5 9 [2, 5] = [] := by
  decide +kernel
