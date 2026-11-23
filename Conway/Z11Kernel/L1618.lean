import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1618 : search 186 [57584] 5 5403 6 8 5 9 [3] = [] := by
  decide +kernel
