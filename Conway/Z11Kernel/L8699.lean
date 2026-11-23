import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8699 : search 179 [2015584, 3743714] 4 650 9 21 5 9 [9, 6] = [] := by
  decide +kernel
