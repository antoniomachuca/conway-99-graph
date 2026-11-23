import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3692 : search 182 [2015584] 9 2111402 2 8 5 9 [2] = [] := by
  decide +kernel
