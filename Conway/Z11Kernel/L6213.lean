import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6213 : search 176 [2015584, 4296674] 7 172802 2 0 5 9 [2, 5] = [] := by
  decide +kernel
