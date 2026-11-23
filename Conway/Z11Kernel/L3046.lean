import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3046 : search 184 [2015584] 7 172586 3 3 5 9 [3] = [] := by
  decide +kernel
