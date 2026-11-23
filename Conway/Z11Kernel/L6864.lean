import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6864 : search 171 [2015584, 3706994, 4354994] 5 5269 5 9 5 9 [5, 2, 18] = [] := by
  decide +kernel
