import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5786 : search 175 [2015584, 4225394] 8 197426 3 5 5 9 [3, 7] = [] := by
  decide +kernel
