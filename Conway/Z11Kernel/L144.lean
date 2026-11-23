import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_144 : search 184 [112014] 7 149511 3 9 5 9 [2] = [] := by
  decide +kernel
