import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8166 : search 174 [2015584, 4016954] 9 685802 2 4 5 9 [2, 4] = [] := by
  decide +kernel
