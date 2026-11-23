import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7151 : search 175 [2015584, 4036394] 8 106490 4 8 5 9 [4, 8] = [] := by
  decide +kernel
