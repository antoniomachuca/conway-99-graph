import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5100 : search 177 [2015584, 5741714] 6 10802 7 21 5 9 [7, 10] = [] := by
  decide +kernel
