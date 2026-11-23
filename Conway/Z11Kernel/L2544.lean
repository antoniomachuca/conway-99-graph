import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2544 : search 185 [2015584] 6 11666 8 20 5 9 [8] = [] := by
  decide +kernel
