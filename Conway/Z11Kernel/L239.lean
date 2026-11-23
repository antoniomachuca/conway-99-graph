import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_239 : search 180 [112014, 2023959] 3 81 8 18 5 9 [10, 10] = [] := by
  decide +kernel
