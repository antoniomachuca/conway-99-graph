import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8008 : search 176 [2015584, 3945674] 7 10586 8 24 5 9 [8, 8] = [] := by
  decide +kernel
