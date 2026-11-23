import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6618 : search 175 [2015584, 3480194] 8 102818 6 20 5 9 [6, 4] = [] := by
  decide +kernel
