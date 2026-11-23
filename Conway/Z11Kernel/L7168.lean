import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7168 : search 177 [2015584, 4036394] 6 28730 4 4 5 9 [4, 6] = [] := by
  decide +kernel
