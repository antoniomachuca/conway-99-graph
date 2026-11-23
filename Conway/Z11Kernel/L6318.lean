import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6318 : search 177 [2015584, 5618594] 6 40610 4 0 5 9 [4, 1] = [] := by
  decide +kernel
