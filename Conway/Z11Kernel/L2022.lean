import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2022 : search 187 [336194] 4 4 10 18 5 9 [10] = [] := by
  decide +kernel
