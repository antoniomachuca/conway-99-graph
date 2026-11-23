import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7781 : search 175 [2015584, 4217834] 8 764858 1 1 5 9 [1, 1] = [] := by
  decide +kernel
