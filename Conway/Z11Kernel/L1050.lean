import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1050 : search 178 [345264, 345244] 5 3974 5 11 5 9 [2, 2] = [] := by
  decide +kernel
