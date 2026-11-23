import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7259 : search 178 [2015584, 5468474] 5 2810 9 25 5 9 [9, 13] = [] := by
  decide +kernel
