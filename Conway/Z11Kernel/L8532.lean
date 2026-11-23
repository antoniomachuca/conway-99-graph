import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8532 : search 176 [2015584, 2034074] 7 242570 4 2 5 9 [4, 4] = [] := by
  decide +kernel
