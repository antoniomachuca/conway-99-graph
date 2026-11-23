import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2507 : search 179 [2015584, 4318274] 4 650 9 21 5 9 [9, 18] = [] := by
  decide +kernel
