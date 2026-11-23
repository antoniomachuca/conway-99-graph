import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5848 : search 176 [2015584, 5158514] 7 150770 4 12 5 9 [4, 1] = [] := by
  decide +kernel
