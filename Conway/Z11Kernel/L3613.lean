import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3613 : search 175 [2015584, 2366714] 8 936362 2 4 5 9 [2, 1] = [] := by
  decide +kernel
