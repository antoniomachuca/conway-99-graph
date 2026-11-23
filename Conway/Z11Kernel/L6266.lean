import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6266 : search 176 [2015584, 4063394] 7 172802 2 0 5 9 [2, 2] = [] := by
  decide +kernel
