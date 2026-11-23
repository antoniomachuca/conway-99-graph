import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7668 : search 171 [2015584, 4062314, 3999674] 5 1351 8 22 5 9 [8, 15, 17] = [] := by
  decide +kernel
