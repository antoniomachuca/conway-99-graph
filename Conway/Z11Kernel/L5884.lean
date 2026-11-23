import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5884 : search 174 [2015584, 959474] 9 2063666 3 15 5 9 [3, 0] = [] := by
  decide +kernel
