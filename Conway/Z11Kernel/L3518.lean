import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3518 : search 177 [2015584, 3999674] 6 11018 6 16 5 9 [6, 7] = [] := by
  decide +kernel
