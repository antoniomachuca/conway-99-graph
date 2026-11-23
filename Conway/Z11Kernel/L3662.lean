import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3662 : search 171 [2015584, 5937194, 2124794] 5 1411 8 22 5 9 [8, 16, 16] = [] := by
  decide +kernel
