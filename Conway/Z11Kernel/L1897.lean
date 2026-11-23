import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1897 : search 179 [57584, 3943959] 4 291 8 18 5 9 [5, 12] = [] := by
  decide +kernel
