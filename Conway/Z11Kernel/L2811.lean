import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2811 : search 171 [2015584, 4122794, 3939194] 5 4003 6 14 5 9 [6, 16, 8] = [] := by
  decide +kernel
