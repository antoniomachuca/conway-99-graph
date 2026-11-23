import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_761 : search 185 [337734] 6 17175 4 10 5 9 [3] = [] := by
  decide +kernel
