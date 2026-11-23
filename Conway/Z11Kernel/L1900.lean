import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1900 : search 180 [57584, 3943959] 3 147 7 5 5 9 [1, 13] = [] := by
  decide +kernel
