import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1898 : search 179 [57584, 3943959] 4 507 7 15 5 9 [3, 11] = [] := by
  decide +kernel
