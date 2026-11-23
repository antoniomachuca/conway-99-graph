import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6757 : search 175 [2015584, 3745874] 8 397010 4 12 5 9 [4, 6] = [] := by
  decide +kernel
