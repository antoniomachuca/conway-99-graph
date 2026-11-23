import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6260 : search 171 [2015584, 4063394, 3998594] 5 3973 6 16 5 9 [6, 9, 15] = [] := by
  decide +kernel
