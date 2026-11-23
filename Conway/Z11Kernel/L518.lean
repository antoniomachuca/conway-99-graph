import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_518 : search 180 [112014, 5101539] 3 9 10 24 5 9 [16, 10] = [] := by
  decide +kernel
