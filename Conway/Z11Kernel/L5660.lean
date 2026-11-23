import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5660 : search 174 [2015584, 998354] 9 3704402 2 12 5 9 [2, 0] = [] := by
  decide +kernel
