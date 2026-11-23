import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8161 : search 176 [2015584, 4016954] 7 79274 5 11 5 9 [5, 10] = [] := by
  decide +kernel
