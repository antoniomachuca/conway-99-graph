import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2219 : search 185 [336194] 6 10624 5 11 5 9 [3] = [] := by
  decide +kernel
