import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8179 : search 177 [2015584, 4016954] 6 40394 5 3 5 9 [5, 12] = [] := by
  decide +kernel
