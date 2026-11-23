import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7672 : search 172 [2015584, 4062314, 3999674] 4 487 7 17 5 9 [7, 11, 17] = [] := by
  decide +kernel
