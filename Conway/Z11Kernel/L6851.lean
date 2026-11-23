import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6851 : search 175 [2015584, 3706994] 8 155954 5 13 5 9 [5, 7] = [] := by
  decide +kernel
