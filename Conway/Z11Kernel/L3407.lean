import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3407 : search 175 [2015584, 3844154] 8 298730 4 12 5 9 [4, 6] = [] := by
  decide +kernel
