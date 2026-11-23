import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8528 : search 171 [2015584, 2034074, 6027914] 5 4375 4 8 5 9 [4, 2, 14] = [] := by
  decide +kernel
