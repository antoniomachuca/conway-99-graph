import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5783 : search 176 [2015584, 4225394] 7 104114 5 17 5 9 [5, 7] = [] := by
  decide +kernel
