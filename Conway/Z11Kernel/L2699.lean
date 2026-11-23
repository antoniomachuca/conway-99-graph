import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2699 : search 184 [2015584] 7 242570 4 2 5 9 [4] = [] := by
  decide +kernel
