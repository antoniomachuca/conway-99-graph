import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2670 : search 177 [2015584, 6027914] 6 12314 5 11 5 9 [5, 11] = [] := by
  decide +kernel
