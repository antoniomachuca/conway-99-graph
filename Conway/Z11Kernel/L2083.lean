import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2083 : search 178 [336194, 2350984] 5 5696 3 3 5 9 [0, 3] = [] := by
  decide +kernel
