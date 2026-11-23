import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6941 : search 175 [2015584, 2074034] 8 109298 6 18 5 9 [6, 6] = [] := by
  decide +kernel
